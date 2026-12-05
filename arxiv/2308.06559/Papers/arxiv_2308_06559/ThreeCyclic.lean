module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki, Benjamin
   Sambale, "Common transversals and complements in abelian groups", arXiv:2308.06559,
   https://arxiv.org/abs/2308.06559, DOI: https://doi.org/10.1007/s10801-024-01299-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06559.Complements
public import Papers.arxiv_2308_06559.TwoGroupConstructions

import PaperLib.GroupTheory.FiniteAbelian.MaximalCyclicQuotient

/-!
# Classification and Sylow Reduction for Three Cyclic Subgroups

This module completes the classification of common transversals and common complements for three
cyclic subgroups of a finite abelian group, following Sections 1 and 4 of Aivazidis, Loukaki, and
Sambale (`arXiv:2308.06559`):

* Full $2$-group classification (`commonComplements_nonempty_of_isPGroup_two_k_pos`,
  `three_cyclic_twoGroup_classification`): combining the $k > 0$ common-complement theorem (via the
  cyclic $p$-group criterion) with the $k = 0$ cases ($m = 0$, $m = n > 0$, and $0 < m < n$).
* Sylow reduction for common transversals of three cyclic subgroups
  (`commonTransversals_finThree_nonempty_iff_forall_prime`,
  `commonTransversals_finThree_nonempty_iff_forall_primeFactors`): when $G = ABC$ and
  $A \cap B \cap C = 1$, a common transversal exists in $G$ iff one exists in every Sylow
  $p$-subgroup $G_p$.
* Complete characterization of empty common-transversal sets for three cyclic subgroups of equal
  order (`commonTransversals_finThree_eq_empty_iff`,
  `commonTransversals_finThree_eq_empty_iff_nontrivial`), together with a counterexample to the
  omitted nontriviality side condition (`thmB_literal_counterexample`) and an obstructed witness
  (`thmB_obstructed_witness`).

## Main declarations

* `commonComplements_nonempty_of_isPGroup_two_k_pos`
* `three_cyclic_twoGroup_classification`
* `commonTransversals_finThree_nonempty_iff_forall_prime`
* `commonTransversals_finThree_nonempty_iff_forall_primeFactors`
* `commonTransversals_finThree_eq_empty_iff`
* `commonTransversals_finThree_eq_empty_iff_nontrivial`
* `thmB_literal_counterexample`
* `thmB_obstructed_witness`

## Source correspondence

* `main.tex` (`arXiv:2308.06559`):
  - `\label{Thm:ccrExistencefor3evensubs}` (`L635–654`):
    `commonComplements_nonempty_of_isPGroup_two_k_pos`, `three_cyclic_twoGroup_classification`.
  - `\label{Cor:ReduceToSylow_ccr}` (`L779–792`):
    `commonTransversals_finThree_nonempty_iff_forall_prime`,
    `commonTransversals_finThree_nonempty_iff_forall_primeFactors`.
  - `\label{Thm:B}` (`L199–208`, `L797–811`):
    `commonTransversals_finThree_eq_empty_iff`,
    `commonTransversals_finThree_eq_empty_iff_nontrivial`,
    `thmB_literal_counterexample`, `thmB_obstructed_witness`.

## Formalization Notes

In `\label{Thm:B}` (`arXiv:2308.06559`, `L199–208`), the quotient condition
$A_2 B_2 C_2 / I = A_2 / I \times B_2 / I = A_2 / I \times C_2 / I = B_2 / I \times C_2 / I$
omits the nontriviality requirement $A_2 B_2 C_2 / I \ne 1$ (equivalently, $A_2$, $B_2$, $C_2$ do
not all coincide). When $|A| = |B| = |C|$ is even and $A_2 = B_2 = C_2 = I$, the quotient
$A_2 B_2 C_2 / I$ is trivial so the direct-product equalities hold vacuously even though $A, B, C$
share a common complement and transversal (`thmB_literal_counterexample`). The sharp equivalence
with `Nontrivial (↥X ⧸ I)` is proved in `commonTransversals_finThree_eq_empty_iff` and
`commonTransversals_finThree_eq_empty_iff_nontrivial`.
-/

public section

namespace Papers.arxiv_2308_06559

open Subgroup

/-! ### Private helpers -/

section PrivateHelpers

private lemma isComplement'_iff_disjoint_sup {G : Type*} [CommGroup G] {H K : Subgroup G} :
    H.IsComplement' K ↔ Disjoint H K ∧ H ⊔ K = ⊤ := by
  have h := mem_commonComplements_iff_disjoint_and_sup_eq_top (A := fun _ : Unit ↦ H) (H := K)
  have hc : H.IsComplement' K ↔ K ∈ commonComplements (fun _ : Unit ↦ H) := by
    simp [mem_commonComplements_iff]
  rw [hc, h]
  simp only [forall_const]
  exact ⟨fun ⟨hd, hs⟩ ↦ ⟨hd.symm, sup_comm K H ▸ hs⟩,
    fun ⟨hd, hs⟩ ↦ ⟨hd.symm, sup_comm H K ▸ hs⟩⟩

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma isCyclic_subgroupOf {G : Type*} [Group G] {A K : Subgroup G} (hA : IsCyclic A) :
    IsCyclic (A.subgroupOf K) := by
  let _ : IsCyclic A := hA
  let e : A.subgroupOf K ≃* K.subgroupOf A :=
    { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, y.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact isCyclic_of_surjective e.symm e.symm.surjective

private def subgroupOfPrimaryEquiv {G : Type*} [CommGroup G] (A : Subgroup G) (p : ℕ) :
    ↥(A.subgroupOf (CommGroup.primaryComponent G p)) ≃* CommGroup.primaryComponent A p where
  toFun x := ⟨⟨x.1.1, x.2⟩, let ⟨k, hk⟩ := x.1.2; ⟨k, Subtype.ext hk⟩⟩
  invFun y := ⟨⟨y.1.1, let ⟨k, hk⟩ := y.2; ⟨k, congrArg Subtype.val hk⟩⟩, y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma natCard_subgroupOf_primaryComponent {G : Type*} [CommGroup G] [Finite G]
    (A : Subgroup G) {p : ℕ} (hp : p.Prime) :
    Nat.card ↥(A.subgroupOf (CommGroup.primaryComponent G p)) =
      p ^ (Nat.card A).factorization p := by
  rw [Nat.card_congr (subgroupOfPrimaryEquiv A p).toEquiv, natCard_primaryComponent A hp]

private lemma subgroupOf_sup_primaryComponent_of_prime {G : Type*} [CommGroup G] [Finite G]
    (H K : Subgroup G) {p : ℕ} (hp : p.Prime) :
    (H ⊔ K).subgroupOf (CommGroup.primaryComponent G p) =
      H.subgroupOf (CommGroup.primaryComponent G p) ⊔
        K.subgroupOf (CommGroup.primaryComponent G p) := by
  by_cases hdvd : p ∣ Nat.card G
  · exact subgroupOf_sup_primaryComponent H K
      ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩⟩
  · have hcard : Nat.card (CommGroup.primaryComponent G p) = 1 := by
      rw [natCard_primaryComponent G hp, Nat.factorization_eq_zero_of_not_dvd hdvd, pow_zero]
    have _ : Subsingleton (CommGroup.primaryComponent G p) :=
      Finite.card_le_one_iff_subsingleton.mp hcard.le
    ext x
    simp [Subsingleton.elim x 1]

private lemma nonempty_mulEquiv_of_isCyclic_card_eq {H K : Type*} [CommGroup H] [CommGroup K]
    [Finite H] [Finite K] (hH : IsCyclic H) (hK : IsCyclic K)
    (hcard : Nat.card H = Nat.card K) : Nonempty (H ≃* K) := by
  let _ := hH
  let _ := hK
  have _ : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  have _ : NeZero (Nat.card K) := ⟨Nat.card_pos.ne'⟩
  exact ⟨(zmodCyclicMulEquiv hH).symm.trans
    ((AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcard).toAddEquiv).trans
      (zmodCyclicMulEquiv hK))⟩

private lemma exponent_eq_of_sup_sup_eq_top {G : Type*} [CommGroup G] {d : ℕ}
    {A B C : Subgroup G} (hA : IsCyclic A) (hG_eq : A ⊔ B ⊔ C = ⊤)
    (hA_card : Nat.card A = d) (hB_card : Nat.card B = d) (hC_card : Nat.card C = d) :
    Monoid.exponent G = d := by
  apply Nat.dvd_antisymm
  · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro g
    obtain ⟨ab, hab, c, hc, rfl⟩ := mem_sup.mp (hG_eq ▸ mem_top g)
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hab
    have hpow : ∀ {H : Subgroup G} {x : G}, x ∈ H → Nat.card H = d → x ^ d = 1 :=
      fun {H x} hx hH ↦ orderOf_dvd_iff_pow_eq_one.mp (hH ▸ Subgroup.orderOf_dvd_natCard H hx)
    rw [mul_pow, mul_pow, hpow ha hA_card, hpow hb hB_card, hpow hc hC_card, one_mul, one_mul]
  · obtain ⟨a, ha⟩ := hA
    have hztop : Subgroup.zpowers a = ⊤ := eq_top_iff.mpr fun x _ ↦ ha x
    have ha_ord : orderOf (a : G) = d := by
      rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hztop, card_top, hA_card]
    exact ha_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr (Monoid.pow_exponent_eq_one (a : G))

private lemma exists_isComplement'_of_isCyclic_card_eq_exponent {G : Type*} [CommGroup G]
    [Finite G] {A : Subgroup G} (hA : IsCyclic A) (hcard : Nat.card A = Monoid.exponent G) :
    ∃ K : Subgroup G, A.IsComplement' K := by
  have hA_add_card : Nat.card A.toAddSubgroup = AddMonoid.exponent (Additive G) := by
    have he : A ≃ A.toAddSubgroup :=
      ⟨fun z ↦ ⟨Additive.ofMul z.1, z.2⟩, fun z ↦ ⟨Additive.toMul z.1, z.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Nat.card_congr he, hcard]
    rfl
  have hA_add_cyc : IsAddCyclic A.toAddSubgroup := isAddCyclic_additive_iff.mpr hA
  obtain ⟨K_add, hAK_add⟩ :=
    AddCommGroup.exists_isCompl_of_isAddCyclic_card_eq_exponent hA_add_cyc hA_add_card
  let K : Subgroup G := Subgroup.toAddSubgroup.symm K_add
  have hAK : IsCompl A K :=
    Subgroup.toAddSubgroup.isCompl_iff.mpr (by simpa [K] using hAK_add)
  exact ⟨K, isComplement'_iff_disjoint_sup.mpr ⟨hAK.disjoint, hAK.sup_eq_top⟩⟩

private lemma isComplemented_finThree_of_sup_sup_eq_top {G : Type*} [CommGroup G] [Finite G]
    {d : ℕ} {A B C : Subgroup G} (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hG_eq : A ⊔ B ⊔ C = ⊤) (hA_card : Nat.card A = d) (hB_card : Nat.card B = d)
    (hC_card : Nat.card C = d) :
    ∀ i : Fin 3, ∃ K : Subgroup G, (![A, B, C] i).IsComplement' K := by
  have hexp : Monoid.exponent G = d :=
    exponent_eq_of_sup_sup_eq_top hA hG_eq hA_card hB_card hC_card
  intro i
  fin_cases i
  · exact exists_isComplement'_of_isCyclic_card_eq_exponent hA (hA_card.trans hexp.symm)
  · exact exists_isComplement'_of_isCyclic_card_eq_exponent hB (hB_card.trans hexp.symm)
  · exact exists_isComplement'_of_isCyclic_card_eq_exponent hC (hC_card.trans hexp.symm)

private lemma ohm_card_eq_prime_of_isCyclic_dvd {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} {H : Subgroup G} (hH : IsCyclic H) (hdvd : p ∣ Nat.card H) :
    Nat.card ↥(H.ohm p 1) = p := by
  let _ : IsCyclic H := hH
  let P_ker : Subgroup H := (powMonoidHom (α := H) p).ker
  have hP_card : Nat.card P_ker = p := by
    rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_comm, Nat.gcd_eq_left hdvd]
  have hmap : P_ker.map H.subtype = H.ohm p 1 := by
    ext x
    simp only [Subgroup.mem_map, coe_subtype, Subgroup.mem_ohm_iff_pow_eq_one, pow_one]
    constructor
    · rintro ⟨⟨a, ha⟩, hpa, rfl⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply] at hpa
      exact ⟨ha, by simpa using congrArg Subtype.val hpa⟩
    · rintro ⟨hxH, hxp⟩
      exact ⟨⟨x, hxH⟩, by rw [MonoidHom.mem_ker, powMonoidHom_apply]; exact Subtype.ext hxp, rfl⟩
  exact hmap ▸ (Nat.card_congr (Subgroup.equivMapOfInjective P_ker H.subtype
    H.subtype_injective).symm.toEquiv).trans hP_card

private lemma ohm_eq_and_nontrivial_of_not_disjoint {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {B C : Subgroup G}
    (hB : IsCyclic B) (hC : IsCyclic C) (hBC : ¬ Disjoint B C) :
    B.ohm p 1 = C.ohm p 1 ∧ Nontrivial ↥(B.ohm p 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hne : B ⊓ C ≠ ⊥ := fun h ↦ hBC (disjoint_iff.mpr h)
  have hpdvd : p ∣ Nat.card ↥(B ⊓ C) := by
    obtain ⟨m, hm⟩ := (hG.to_subgroup (B ⊓ C)).exists_card_eq
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
      rw [hm0, pow_zero] at hm
      exact (Finite.one_lt_card_iff_nontrivial.mpr
        ((B ⊓ C).nontrivial_iff_ne_bot.mpr hne)).ne' hm
    exact hm ▸ dvd_pow_self p hm_pos.ne'
  obtain ⟨⟨x, hxB, hxC⟩, hx_ord⟩ := exists_prime_orderOf_dvd_card' p hpdvd
  have hx_ord' : orderOf x = p := (Subgroup.orderOf_coe (⟨x, hxB, hxC⟩ : ↥(B ⊓ C))).trans hx_ord
  have hxp : x ^ p = 1 := hx_ord' ▸ pow_orderOf_eq_one x
  have hB_card : Nat.card ↥(B.ohm p 1) = p :=
    ohm_card_eq_prime_of_isCyclic_dvd hB (dvd_trans hpdvd (card_dvd_of_le inf_le_left))
  have hC_card : Nat.card ↥(C.ohm p 1) = p :=
    ohm_card_eq_prime_of_isCyclic_dvd hC (dvd_trans hpdvd (card_dvd_of_le inf_le_right))
  have hB_eq : Subgroup.zpowers x = B.ohm p 1 :=
    eq_of_le_of_card_ge
      (zpowers_le.mpr (mem_ohm_iff_pow_eq_one.mpr ⟨hxB, by simpa [pow_one] using hxp⟩))
      (by rw [Nat.card_zpowers, hx_ord', hB_card])
  have hC_eq : Subgroup.zpowers x = C.ohm p 1 :=
    eq_of_le_of_card_ge
      (zpowers_le.mpr (mem_ohm_iff_pow_eq_one.mpr ⟨hxC, by simpa [pow_one] using hxp⟩))
      (by rw [Nat.card_zpowers, hx_ord', hC_card])
  exact ⟨hB_eq.symm.trans hC_eq,
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hB_card]; exact hp.one_lt)⟩

private lemma commonComplements_nonempty_of_isPGroup_odd_finThree
    {G : Type*} [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hG : IsPGroup p G) {A B C : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C) (hG_eq : A ⊔ B ⊔ C = ⊤)
    (hAB_card : Nat.card A = Nat.card B) (hBC_card : Nat.card B = Nat.card C) :
    (commonComplements ![A, B, C]).Nonempty := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hcyc : ∀ i : Fin 3, IsCyclic (![A, B, C] i) := fun i ↦ by fin_cases i <;> assumption
  have hcard : ∀ i : Fin 3, Nat.card (![A, B, C] i) = Nat.card A := fun i ↦ by
    fin_cases i
    · rfl
    · exact hAB_card.symm
    · exact (hAB_card.trans hBC_card).symm
  have hcompl := isComplemented_finThree_of_sup_sup_eq_top hA hB hC hG_eq
    rfl hAB_card.symm (hAB_card.trans hBC_card).symm
  refine commonComplements_nonempty_of_isComplemented_iso ![A, B, C] hcompl
    (fun i j ↦ nonempty_mulEquiv_of_isCyclic_card_eq (hcyc i) (hcyc j)
      ((hcard i).trans (hcard j).symm))
    (fun i q hq hqdvd ↦ ?_)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hG.to_subgroup (![A, B, C] i)).exists_card_eq
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hk ▸ hqdvd))
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, hqp]
  exact hp3

private lemma commonTransversals_finThree_nonempty_of_subsingleton {G : Type*} [CommGroup G]
    [Subsingleton G] (A B C : Subgroup G) : (commonTransversals ![A, B, C]).Nonempty := by
  refine ⟨(⊤ : Subgroup G), mem_commonTransversals_of_mem_commonComplements ?_⟩
  rw [mem_commonComplements_iff]
  intro i
  rw [isComplement'_iff_disjoint_sup]
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x _ ↦ mem_bot.mpr (Subsingleton.elim x 1)),
    eq_top_iff.mpr fun x _ ↦ mem_sup_right (mem_top x)⟩

private lemma commonTransversals_finThree_swap01_iff {G : Type*} [Group G] (A B C : Subgroup G) :
    (commonTransversals ![A, B, C]).Nonempty ↔ (commonTransversals ![B, A, C]).Nonempty := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  have hcomp : ![A, B, C] ∘ σ = ![B, A, C] := by
    funext i
    fin_cases i <;> rfl
  constructor <;> rintro ⟨T, hT⟩
  · exact ⟨T, hcomp ▸ (commonTransversals_reindex σ T).mpr hT⟩
  · exact ⟨T, (commonTransversals_reindex σ T).mp (hcomp.symm ▸ hT)⟩

private lemma commonTransversals_finThree_swap02_iff {G : Type*} [Group G] (A B C : Subgroup G) :
    (commonTransversals ![A, B, C]).Nonempty ↔ (commonTransversals ![C, B, A]).Nonempty := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  have hcomp : ![A, B, C] ∘ σ = ![C, B, A] := by
    funext i
    fin_cases i <;> rfl
  constructor <;> rintro ⟨T, hT⟩
  · exact ⟨T, hcomp ▸ (commonTransversals_reindex σ T).mpr hT⟩
  · exact ⟨T, (commonTransversals_reindex σ T).mp (hcomp.symm ▸ hT)⟩

private lemma exists_mem_primaryComponent_quotient_mk_eq {K : Type*} [CommGroup K] [Finite K]
    {N H : Subgroup K} {p : ℕ} (hp : p.Prime) {y : K ⧸ N}
    (hyH : y ∈ H.map (QuotientGroup.mk' N))
    (hyp : y ∈ CommGroup.primaryComponent (K ⧸ N) p) :
    ∃ h : K, h ∈ H ∧ h ∈ CommGroup.primaryComponent K p ∧ QuotientGroup.mk' N h = y := by
  obtain ⟨h, hhH, rfl⟩ := hyH
  obtain ⟨a, ha⟩ := hyp
  let e : ℕ := (Nat.card K).factorization p
  let m : ℕ := Nat.card K / p ^ e
  have hpe_dvd : p ^ e ∣ Nat.card K := Nat.ordProj_dvd (Nat.card K) p
  have hm_mul : m * p ^ e = Nat.card K := Nat.div_mul_cancel hpe_dvd
  have hp_ndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp Nat.card_pos.ne'
  have hcop : Nat.Coprime m (p ^ a) :=
    ((hp.coprime_iff_not_dvd.mpr hp_ndvd_m).symm).pow_right a
  let u : ℤ := Nat.gcdA m (p ^ a)
  let v : ℤ := Nat.gcdB m (p ^ a)
  have hbez : (1 : ℤ) = (m : ℤ) * u + (p ^ a : ℤ) * v := by
    have hg := Nat.gcd_eq_gcd_ab m (p ^ a)
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    exact hg
  let _ := Fintype.ofFinite K
  refine ⟨h ^ ((m : ℤ) * u), H.zpow_mem hhH _, ⟨e, ?_⟩, ?_⟩
  · rw [← zpow_natCast, ← zpow_mul,
      show ((m : ℤ) * u) * (p ^ e : ℕ) = ((m * p ^ e : ℕ) : ℤ) * u by push_cast; ring,
      hm_mul, zpow_mul, zpow_natCast, Nat.card_eq_fintype_card, pow_card_eq_one, one_zpow]
  · rw [map_zpow]
    have hmu : (m : ℤ) * u = 1 + ((p ^ a : ℕ) : ℤ) * (-v) := by push_cast; linarith
    rw [hmu, zpow_add, zpow_one, zpow_mul, zpow_natCast, ha, one_zpow, mul_one]

private lemma isComplement'_map_mulEquiv_iff {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (U V : Subgroup G) :
    (U.map e.toMonoidHom).IsComplement' (V.map e.toMonoidHom) ↔ U.IsComplement' V := by
  constructor
  · intro h
    have h' := map_mem_commonComplements_of_mulEquiv e.symm
      (A := fun _ : Unit ↦ U.map e.toMonoidHom) (K := V.map e.toMonoidHom)
      (mem_commonComplements_iff.mpr fun _ ↦ h)
    simpa [Subgroup.map_map] using mem_commonComplements_iff.mp h' ()
  · intro h
    exact mem_commonComplements_iff.mp (map_mem_commonComplements_of_mulEquiv e
      (A := fun _ : Unit ↦ U) (K := V) (mem_commonComplements_iff.mpr fun _ ↦ h)) ()

private lemma subgroupOf_inf_inf_eq_bot {G : Type*} [Group G] {A B C K : Subgroup G}
    (hinf : A ⊓ B ⊓ C = ⊥) : A.subgroupOf K ⊓ B.subgroupOf K ⊓ C.subgroupOf K = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨hxA, hxB⟩, hxC⟩
  exact mem_bot.mpr (Subtype.ext (mem_bot.mp (hinf ▸ (⟨⟨hxA, hxB⟩, hxC⟩ : (x : G) ∈ A ⊓ B ⊓ C))))

end PrivateHelpers

/-! ### Full classification of three cyclic subgroups in a $2$-group -/

section TwoGroupClassification

/-- If $A, B, C$ are cyclic subgroups of equal order $2^n$ generating a finite abelian $2$-group
$G$ with $|B \cap C| = 2^k$ and $k > 0$, then $A, B, C$ share a common complement in $G$. -/
theorem commonComplements_nonempty_of_isPGroup_two_k_pos
    {G : Type*} [CommGroup G] [Finite G] (hG : IsPGroup 2 G) {n k : ℕ} (hk : 0 < k)
    {A B C : Subgroup G} (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hG_eq : A ⊔ B ⊔ C = ⊤) (hA_card : Nat.card A = 2 ^ n)
    (hB_card : Nat.card B = 2 ^ n) (hC_card : Nat.card C = 2 ^ n)
    (hBC_card : Nat.card ↥(B ⊓ C) = 2 ^ k) :
    (commonComplements ![A, B, C]).Nonempty := by
  have hBC_not_disj : ¬ Disjoint B C := fun hd ↦ by
    rw [disjoint_iff.mp hd, card_bot] at hBC_card
    have hgt : 1 < 2 ^ k := Nat.one_lt_pow hk.ne' (by decide)
    omega
  have hohm_eq : B.ohm 2 1 = C.ohm 2 1 :=
    (ohm_eq_and_nontrivial_of_not_disjoint Nat.prime_two hG hB hC hBC_not_disj).1
  have hrange : Nat.card (Set.range fun i : Fin 3 ↦ (![A, B, C] i).ohm 2 1) ≤ 2 := by
    have hsub : Set.range (fun i : Fin 3 ↦ (![A, B, C] i).ohm 2 1) ⊆
        ({A.ohm 2 1, B.ohm 2 1} : Set (Subgroup G)) := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · exact hohm_eq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hle := Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    have hpair : Nat.card ({A.ohm 2 1, B.ohm 2 1} : Set (Subgroup G)) ≤ 2 := by
      classical
      have hfin : ({A.ohm 2 1, B.ohm 2 1} : Set (Subgroup G)) =
          (({A.ohm 2 1, B.ohm 2 1} : Finset (Subgroup G)) : Set (Subgroup G)) := by simp
      rw [hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact Finset.card_le_two
    exact hle.trans hpair
  refine commonComplements_nonempty_of_isPGroup_isCyclic Nat.prime_two hG ![A, B, C]
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i j ↦ by
      have hi : ∀ u : Fin 3, Nat.card (![A, B, C] u) = 2 ^ n := fun u ↦ by
        fin_cases u <;> assumption
      exact (hi i).trans (hi j).symm)
    (isComplemented_finThree_of_sup_sup_eq_top hA hB hC hG_eq hA_card hB_card hC_card) hrange

/-- Complete classification of common complements and common transversals for three cyclic
subgroups $A, B, C$ of equal order $2^n$ generating a finite abelian $2$-group $G$ with
$A \cap B = A \cap C = 1$, $|A \cap BC| = 2^m$, and $|B \cap C| = 2^k$. -/
theorem three_cyclic_twoGroup_classification {G : Type*} [CommGroup G] [Finite G]
    (hG : IsPGroup 2 G) {n m k : ℕ} {A B C : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hG_eq : A ⊔ B ⊔ C = ⊤) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hA_card : Nat.card A = 2 ^ n) (hB_card : Nat.card B = 2 ^ n)
    (hC_card : Nat.card C = 2 ^ n)
    (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = 2 ^ m)
    (hBC_card : Nat.card ↥(B ⊓ C) = 2 ^ k) :
    (0 < k → (commonComplements ![A, B, C]).Nonempty) ∧
    (k = 0 → m = 0 → (commonComplements ![A, B, C]).Nonempty) ∧
    (k = 0 → 0 < n → m = n → commonTransversals ![A, B, C] = ∅) ∧
    (k = 0 → 0 < m → m < n →
      commonComplements ![A, B, C] = ∅ ∧ (commonTransversals ![A, B, C]).Nonempty) := by
  have hBC_of_k0 : k = 0 → Disjoint B C := fun hk0 ↦
    disjoint_iff.mpr (card_eq_one.mp (by simpa [hk0] using hBC_card))
  refine ⟨fun hk ↦ commonComplements_nonempty_of_isPGroup_two_k_pos hG hk hA hB hC hG_eq
      hA_card hB_card hC_card hBC_card,
    fun hk0 hm0 ↦ commonComplements_nonempty_of_isPGroup_two_m_zero hA hB hC hG_eq
      hA_card hB_card hC_card (hBC_of_k0 hk0) (by simpa [hm0] using hABC_card),
    fun hk0 hn hmn ↦ commonTransversals_eq_empty_of_isPGroup_two_m_eq_n hn hA hB hC hG_eq
      hA_card hB_card hC_card hAB hAC (hBC_of_k0 hk0) (hmn ▸ hABC_card),
    fun hk0 hm hmn ↦ ⟨commonComplements_eq_empty_of_isPGroup_two_lt hm (lt_trans hm hmn)
        hA hB hC hC_card hAB hAC (hBC_of_k0 hk0) hABC_card,
      commonTransversals_nonempty_of_isPGroup_two_lt hmn hA hB hC hG_eq
        hAB hAC (hBC_of_k0 hk0) hA_card hB_card hC_card hABC_card⟩⟩

end TwoGroupClassification

/-! ### Two-group emptiness characterization and Sylow reduction -/

section SylowReduction

private lemma pairwise_isComplement'_of_twoGroup_disjoint_empty
    {H : Type*} [CommGroup H] [Finite H] (hH : IsPGroup 2 H) {n : ℕ}
    {A B C : Subgroup H} (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hH_eq : A ⊔ B ⊔ C = ⊤) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hA_card : Nat.card A = 2 ^ n) (hB_card : Nat.card B = 2 ^ n)
    (hC_card : Nat.card C = 2 ^ n) (hemp : commonTransversals ![A, B, C] = ∅) :
    Nontrivial H ∧ A.IsComplement' B ∧ A.IsComplement' C ∧ B.IsComplement' C := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnt : Nontrivial H := by
    by_contra hnot
    have _ : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnot
    obtain ⟨T, hT⟩ := commonTransversals_finThree_nonempty_of_subsingleton A B C
    rw [hemp] at hT
    exact hT
  obtain ⟨m, hm⟩ := (hH.to_subgroup (A ⊓ (B ⊔ C))).exists_card_eq
  obtain ⟨k, hk⟩ := (hH.to_subgroup (B ⊓ C)).exists_card_eq
  have hcl := three_cyclic_twoGroup_classification hH hA hB hC hH_eq hAB hAC
    hA_card hB_card hC_card hm hk
  have hno_ne : ¬ (commonTransversals ![A, B, C]).Nonempty := by
    rw [hemp]
    exact Set.not_nonempty_empty
  have hk0 : k = 0 := by
    by_contra hk_ne
    obtain ⟨K, hK⟩ := hcl.1 (Nat.pos_of_ne_zero hk_ne)
    exact hno_ne ⟨(K : Set H), mem_commonTransversals_of_mem_commonComplements hK⟩
  have hBC : Disjoint B C := disjoint_iff.mpr (card_eq_one.mp (by simpa [hk0] using hk))
  have hm0 : m ≠ 0 := fun h ↦ by
    obtain ⟨K, hK⟩ := hcl.2.1 hk0 h
    exact hno_ne ⟨(K : Set H), mem_commonTransversals_of_mem_commonComplements hK⟩
  have hmn_le : m ≤ n :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (hm ▸ hA_card ▸ card_dvd_of_le inf_le_left)
  have hmn : m = n := by
    by_contra hne
    exact hno_ne (hcl.2.2.2 hk0 (Nat.pos_of_ne_zero hm0) (lt_of_le_of_ne hmn_le hne)).2
  have hA_le_BC : A ≤ B ⊔ C :=
    inf_eq_left.mp (eq_of_le_of_card_ge inf_le_left (by rw [hm, hmn, hA_card]))
  have hBC_top : B ⊔ C = ⊤ := by
    rw [← hH_eq, sup_assoc]
    exact (sup_eq_right.mpr hA_le_BC).symm
  have hBC_comp : B.IsComplement' C := isComplement'_iff_disjoint_sup.mpr ⟨hBC, hBC_top⟩
  have hH_card : Nat.card H = 2 ^ n * 2 ^ n := by
    have hmul := (Subgroup.isComplement'_iff_card_mul_and_disjoint.mp hBC_comp).1
    rw [hB_card, hC_card] at hmul
    exact hmul.symm
  have hAB_comp : A.IsComplement' B := Subgroup.isComplement'_iff_card_mul_and_disjoint.mpr
    ⟨by rw [hA_card, hB_card, hH_card], hAB⟩
  have hAC_comp : A.IsComplement' C := Subgroup.isComplement'_iff_card_mul_and_disjoint.mpr
    ⟨by rw [hA_card, hC_card, hH_card], hAC⟩
  exact ⟨hnt, hAB_comp, hAC_comp, hBC_comp⟩

private lemma twoGroup_commonTransversals_eq_empty_iff
    {H : Type*} [CommGroup H] [Finite H] (hH : IsPGroup 2 H) {A B C : Subgroup H}
    (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hH_eq : A ⊔ B ⊔ C = ⊤) (hinf : A ⊓ B ⊓ C = ⊥)
    (hAB_card : Nat.card A = Nat.card B) (hBC_card : Nat.card B = Nat.card C) :
    commonTransversals ![A, B, C] = ∅ ↔
      Nontrivial H ∧ A.IsComplement' B ∧ A.IsComplement' C ∧ B.IsComplement' C := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hemp
    obtain ⟨n, hn⟩ := (hH.to_subgroup A).exists_card_eq
    have hB_card : Nat.card B = 2 ^ n := hAB_card.symm.trans hn
    have hC_card : Nat.card C = 2 ^ n := hBC_card.symm.trans hB_card
    have hno_two : ∀ {X Y Z : Subgroup H}, IsCyclic X → IsCyclic Y → IsCyclic Z →
        X ⊓ Y ⊓ Z = ⊥ → ¬ Disjoint X Y → ¬ Disjoint X Z → False :=
      fun {X Y Z} hX hY hZ hXYZ hXY hXZ ↦ by
        obtain ⟨hohmXY, hntX⟩ := ohm_eq_and_nontrivial_of_not_disjoint Nat.prime_two hH hX hY hXY
        obtain ⟨hohmXZ, _⟩ := ohm_eq_and_nontrivial_of_not_disjoint Nat.prime_two hH hX hZ hXZ
        obtain ⟨⟨x, hx⟩, hx1⟩ := exists_ne (1 : ↥(X.ohm 2 1))
        have hx_mem : x ∈ X ⊓ Y ⊓ Z :=
          ⟨⟨ohm_le_self hx, ohm_le_self (hohmXY ▸ hx)⟩, ohm_le_self (hohmXZ ▸ hx)⟩
        rw [hXYZ, mem_bot] at hx_mem
        exact hx1 (Subtype.ext hx_mem)
    have htri : (Disjoint A B ∧ Disjoint A C) ∨ (Disjoint B A ∧ Disjoint B C) ∨
        (Disjoint C A ∧ Disjoint C B) := by
      by_cases hBC : Disjoint B C
      · by_cases hAC : Disjoint A C
        · by_cases hAB : Disjoint A B
          · exact Or.inl ⟨hAB, hAC⟩
          · exact Or.inr (Or.inr ⟨hAC.symm, hBC.symm⟩)
        · by_cases hAB : Disjoint A B
          · exact Or.inr (Or.inl ⟨hAB.symm, hBC⟩)
          · exact (hno_two hA hB hC hinf hAB hAC).elim
      · by_cases hAB : Disjoint A B
        · by_cases hAC : Disjoint A C
          · exact Or.inl ⟨hAB, hAC⟩
          · exact (hno_two hC hA hB (by rw [inf_comm C A, inf_assoc, inf_comm C B, ← inf_assoc,
              hinf]) (fun h ↦ hAC h.symm) (fun h ↦ hBC h.symm)).elim
        · exact (hno_two hB hA hC (by rw [inf_comm B A, hinf]) (fun h ↦ hAB h.symm) hBC).elim
    rcases htri with ⟨hAB, hAC⟩ | ⟨hBA, hBC⟩ | ⟨hCA, hCB⟩
    · exact pairwise_isComplement'_of_twoGroup_disjoint_empty hH hA hB hC hH_eq
        hAB hAC hn hB_card hC_card hemp
    · have hemp' : commonTransversals ![B, A, C] = ∅ := by
        rw [← Set.not_nonempty_iff_eq_empty, ← commonTransversals_finThree_swap01_iff,
          Set.not_nonempty_iff_eq_empty]
        exact hemp
      have hsup' : B ⊔ A ⊔ C = ⊤ := by rw [sup_comm B A, hH_eq]
      obtain ⟨hnt, hBA', hBC', hAC'⟩ := pairwise_isComplement'_of_twoGroup_disjoint_empty hH hB hA
        hC hsup' hBA hBC hB_card hn hC_card hemp'
      exact ⟨hnt, hBA'.symm, hAC', hBC'⟩
    · have hemp' : commonTransversals ![C, B, A] = ∅ := by
        rw [← Set.not_nonempty_iff_eq_empty, ← commonTransversals_finThree_swap02_iff,
          Set.not_nonempty_iff_eq_empty]
        exact hemp
      have hsup' : C ⊔ B ⊔ A = ⊤ := by
        rw [sup_comm C B, sup_comm (B ⊔ C) A, ← sup_assoc, hH_eq]
      obtain ⟨hnt, hCB', hCA', hBA'⟩ := pairwise_isComplement'_of_twoGroup_disjoint_empty hH hC hB
        hA hsup' hCB hCA hC_card hB_card hn hemp'
      exact ⟨hnt, hBA'.symm, hCA'.symm, hCB'.symm⟩
  · rintro ⟨hnt, hAB, hAC, hBC⟩
    have hH2_top : CommGroup.primaryComponent H 2 = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ hH x
    let e : CommGroup.primaryComponent H 2 ≃* H :=
      (MulEquiv.subgroupCongr hH2_top).trans Subgroup.topEquiv
    have hmap (K : Subgroup H) : (K.subgroupOf (CommGroup.primaryComponent H 2)).map
        e.toMonoidHom = K := by
      ext x
      simp only [Subgroup.mem_map, mem_subgroupOf]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hH2_top ▸ mem_top x⟩, hx, rfl⟩⟩
    have hcomp (U V : Subgroup H) (hUV : U.IsComplement' V) :
        (U.subgroupOf (CommGroup.primaryComponent H 2)).IsComplement'
          (V.subgroupOf (CommGroup.primaryComponent H 2)) :=
      (isComplement'_map_mulEquiv_iff e _ _).mp (by rwa [hmap U, hmap V])
    exact commonTransversals_eq_empty_of_sylowTwo_direct_product hA hB hC
      (hcomp A B hAB) (hcomp A C hAC) (hcomp B C hBC) (e.symm.nontrivial_congr.mp hnt)

/-- Sylow reduction for common transversals of three cyclic subgroups (prime-factor subtype form):
if $A, B, C$ are cyclic subgroups generating a finite abelian group $G$ with $A \cap B \cap C = 1$,
then $A, B, C$ share a common left transversal in $G$ if and only if their Sylow $p$-parts
$A_p, B_p, C_p$ share a common left transversal in $G_p$ for every prime factor $p$ of $|G|$. -/
theorem commonTransversals_finThree_nonempty_iff_forall_primeFactors
    {G : Type*} [CommGroup G] [Finite G] {A B C : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hG_eq : A ⊔ B ⊔ C = ⊤) (hinf : A ⊓ B ⊓ C = ⊥) :
    (commonTransversals ![A, B, C]).Nonempty ↔
      ∀ p : (Nat.card G).primeFactors,
        (commonTransversals (fun i : Fin 3 ↦
          (![A, B, C] i).subgroupOf (CommGroup.primaryComponent G p.1))).Nonempty := by
  constructor
  · rintro ⟨T, hT⟩ ⟨p, hp_mem⟩
    have hT_card (i : Fin 3) : Nat.card T * Nat.card (![A, B, C] i) = Nat.card G := by
      simpa using (mem_commonTransversals_iff.mp hT i).card_mul_card
    have hT_pos : 0 < Nat.card T := Nat.pos_of_ne_zero fun h0 ↦ by
      have h := hT_card 0
      rw [h0, zero_mul] at h
      exact Nat.card_pos.ne' h.symm
    have hAB_card : Nat.card A = Nat.card B :=
      Nat.mul_left_cancel hT_pos ((hT_card 0).trans (hT_card 1).symm)
    have hBC_card : Nat.card B = Nat.card C :=
      Nat.mul_left_cancel hT_pos ((hT_card 1).trans (hT_card 2).symm)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    let Gp := CommGroup.primaryComponent G p
    let Ap := A.subgroupOf Gp
    let Bp := B.subgroupOf Gp
    let Cp := C.subgroupOf Gp
    have hGp_p : IsPGroup p Gp := fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
    have hfam : (fun i : Fin 3 ↦ (![A, B, C] i).subgroupOf Gp) = ![Ap, Bp, Cp] := by
      funext i
      fin_cases i <;> rfl
    rw [hfam]
    have hGp_eq : Ap ⊔ Bp ⊔ Cp = ⊤ := by
      rw [← subgroupOf_sup_primaryComponent A B ⟨p, hp_mem⟩,
        ← subgroupOf_sup_primaryComponent (A ⊔ B) C ⟨p, hp_mem⟩, hG_eq, top_subgroupOf]
    have hAp_card : Nat.card Ap = Nat.card Bp := by
      rw [natCard_subgroupOf_primaryComponent A hp, natCard_subgroupOf_primaryComponent B hp,
        hAB_card]
    have hBp_card : Nat.card Bp = Nat.card Cp := by
      rw [natCard_subgroupOf_primaryComponent B hp, natCard_subgroupOf_primaryComponent C hp,
        hBC_card]
    by_cases hp2 : p = 2
    · subst hp2
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty] at hnot
      have hinf_p : Ap ⊓ Bp ⊓ Cp = ⊥ := subgroupOf_inf_inf_eq_bot hinf
      obtain ⟨hnt, hAB', hAC', hBC'⟩ :=
        (twoGroup_commonTransversals_eq_empty_iff hGp_p (isCyclic_subgroupOf hA)
          (isCyclic_subgroupOf hB) (isCyclic_subgroupOf hC) hGp_eq hinf_p hAp_card hBp_card).mp hnot
      have hempG : commonTransversals ![A, B, C] = ∅ :=
        commonTransversals_eq_empty_of_sylowTwo_direct_product hA hB hC hAB' hAC' hBC' hnt
      rw [hempG] at hT
      exact hT
    · obtain ⟨K, hK⟩ := commonComplements_nonempty_of_isPGroup_odd_finThree hp hp2 hGp_p
        (isCyclic_subgroupOf hA) (isCyclic_subgroupOf hB) (isCyclic_subgroupOf hC)
        hGp_eq hAp_card hBp_card
      exact ⟨(K : Set Gp), mem_commonTransversals_of_mem_commonComplements hK⟩
  · intro h
    choose T hT using h
    exact ⟨_, sylowTransversalProd_mem_commonTransversals ![A, B, C] T hT⟩

/-- Sylow reduction for common transversals of three cyclic subgroups: if $A, B, C$ are cyclic
subgroups generating a finite abelian group $G$ with $A \cap B \cap C = 1$, then $A, B, C$ share a
common left transversal in $G$ if and only if their Sylow $p$-parts $A_p, B_p, C_p$ share a common
left transversal in $G_p$ for every prime divisor $p$ of $|G|$. -/
theorem commonTransversals_finThree_nonempty_iff_forall_prime
    {G : Type*} [CommGroup G] [Finite G] {A B C : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hG_eq : A ⊔ B ⊔ C = ⊤) (hinf : A ⊓ B ⊓ C = ⊥) :
    (commonTransversals ![A, B, C]).Nonempty ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card G →
        (commonTransversals (fun i : Fin 3 ↦
          (![A, B, C] i).subgroupOf (CommGroup.primaryComponent G p))).Nonempty := by
  rw [commonTransversals_finThree_nonempty_iff_forall_primeFactors hA hB hC hG_eq hinf]
  constructor
  · intro h p hp hdvd
    exact h ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩⟩
  · rintro h ⟨p, hp⟩
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

end SylowReduction

/-! ### Complete characterization of empty common transversals for three cyclic subgroups -/

section MainCharacterization

/-- Concise characterization of non-existence of a common left transversal for three cyclic
subgroups $A, B, C$ of equal order in a finite abelian group $G$:
$\mathcal{T}_G(A, B, C) = \emptyset$ if and only if the quotient $X / I$ of $X = A_2 B_2 C_2$ by
$I = A_2 \cap B_2 \cap C_2$ is nontrivial and $A_2/I, B_2/I, C_2/I$ pairwise complement one
another in $X / I$. -/
theorem commonTransversals_finThree_eq_empty_iff_nontrivial
    {G : Type*} [CommGroup G] [Finite G] {A B C : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hAB_card : Nat.card A = Nat.card B) (hBC_card : Nat.card B = Nat.card C) :
    let G₂ := CommGroup.primaryComponent G 2
    let A₂ := A.subgroupOf G₂
    let B₂ := B.subgroupOf G₂
    let C₂ := C.subgroupOf G₂
    let X : Subgroup G₂ := A₂ ⊔ B₂ ⊔ C₂
    let I : Subgroup X := (A₂ ⊓ B₂ ⊓ C₂).subgroupOf X
    let π := QuotientGroup.mk' I
    let qA := (A₂.subgroupOf X).map π
    let qB := (B₂.subgroupOf X).map π
    let qC := (C₂.subgroupOf X).map π
    commonTransversals ![A, B, C] = ∅ ↔
      Nontrivial (↥X ⧸ I) ∧
        qA.IsComplement' qB ∧ qA.IsComplement' qC ∧ qB.IsComplement' qC := by
  intro G₂ A₂ B₂ C₂ X I π qA qB qC
  let K : Subgroup G := ⨆ i : Fin 3, ![A, B, C] i
  have hK_eq : K = A ⊔ B ⊔ C := by
    apply le_antisymm
    · refine iSup_le fun i ↦ ?_
      fin_cases i
      · exact le_sup_of_le_left le_sup_left
      · exact le_sup_of_le_left le_sup_right
      · exact le_sup_right
    · exact sup_le (sup_le (le_iSup (fun i : Fin 3 ↦ ![A, B, C] i) 0)
        (le_iSup (fun i : Fin 3 ↦ ![A, B, C] i) 1))
        (le_iSup (fun i : Fin 3 ↦ ![A, B, C] i) 2)
  let A_K : Subgroup K := A.subgroupOf K
  let B_K : Subgroup K := B.subgroupOf K
  let C_K : Subgroup K := C.subgroupOf K
  have hA_le_K : A ≤ K := hK_eq ▸ le_sup_of_le_left le_sup_left
  have hB_le_K : B ≤ K := hK_eq ▸ le_sup_of_le_left le_sup_right
  have hC_le_K : C ≤ K := hK_eq ▸ le_sup_right
  have hAK_sup : A_K ⊔ B_K ⊔ C_K = ⊤ := by
    apply eq_top_iff.mpr
    rintro ⟨x, hx⟩ _
    obtain ⟨ab, hab, c, hc, rfl⟩ := mem_sup.mp (hK_eq ▸ hx)
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hab
    have haK : a ∈ K := hA_le_K ha
    have hbK : b ∈ K := hB_le_K hb
    have hcK : c ∈ K := hC_le_K hc
    have hprod : (⟨a * b * c, hx⟩ : K) = ⟨a, haK⟩ * ⟨b, hbK⟩ * ⟨c, hcK⟩ := Subtype.ext rfl
    rw [hprod]
    exact mul_mem (mul_mem (mem_sup_left (mem_sup_left ha)) (mem_sup_left (mem_sup_right hb)))
      (mem_sup_right hc)
  have hAK_card : Nat.card A_K = Nat.card B_K := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hA_le_K).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hB_le_K).toEquiv, hAB_card]
  have hBK_card : Nat.card B_K = Nat.card C_K := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hB_le_K).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hC_le_K).toEquiv, hBC_card]
  let N : Subgroup K := A_K ⊓ B_K ⊓ C_K
  let Q := ↥K ⧸ N
  let π_K : K →* Q := QuotientGroup.mk' N
  let A_Q : Subgroup Q := A_K.map π_K
  let B_Q : Subgroup Q := B_K.map π_K
  let C_Q : Subgroup Q := C_K.map π_K
  have hNA : N ≤ A_K := inf_le_of_left_le inf_le_left
  have hNB : N ≤ B_K := inf_le_of_left_le inf_le_right
  have hNC : N ≤ C_K := inf_le_right
  have hAQ_cyc : IsCyclic A_Q := by
    let _ : IsCyclic A_K := isCyclic_subgroupOf hA
    exact isCyclic_of_surjective (π_K.subgroupMap A_K) (π_K.subgroupMap_surjective A_K)
  have hBQ_cyc : IsCyclic B_Q := by
    let _ : IsCyclic B_K := isCyclic_subgroupOf hB
    exact isCyclic_of_surjective (π_K.subgroupMap B_K) (π_K.subgroupMap_surjective B_K)
  have hCQ_cyc : IsCyclic C_Q := by
    let _ : IsCyclic C_K := isCyclic_subgroupOf hC
    exact isCyclic_of_surjective (π_K.subgroupMap C_K) (π_K.subgroupMap_surjective C_K)
  have hAQ_sup : A_Q ⊔ B_Q ⊔ C_Q = ⊤ := by
    rw [← Subgroup.map_sup, ← Subgroup.map_sup, hAK_sup, Subgroup.map_top, MonoidHom.range_eq_top]
    exact QuotientGroup.mk'_surjective N
  have hmem_map_iff : ∀ {H : Subgroup K}, N ≤ H → ∀ k : K, π_K k ∈ H.map π_K ↔ k ∈ H := by
    intro H hNH k
    constructor
    · rintro ⟨h, hhH, hhk⟩
      have hker : h⁻¹ * k ∈ N := by
        rw [← QuotientGroup.eq_one_iff]
        change π_K (h⁻¹ * k) = 1
        rw [map_mul, map_inv, hhk, inv_mul_cancel]
      simpa [mul_assoc] using H.mul_mem hhH (hNH hker)
    · exact fun hk ↦ ⟨k, hk, rfl⟩
  have hAQ_inf : A_Q ⊓ B_Q ⊓ C_Q = ⊥ := by
    rw [eq_bot_iff]
    rintro q ⟨⟨hqA, hqB⟩, hqC⟩
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective N q
    have hkN : k ∈ N :=
      ⟨⟨(hmem_map_iff hNA k).mp hqA, (hmem_map_iff hNB k).mp hqB⟩, (hmem_map_iff hNC k).mp hqC⟩
    exact mem_bot.mpr ((QuotientGroup.eq_one_iff k).mpr hkN)
  have hmap_card_mul : ∀ {H : Subgroup K}, N ≤ H → Nat.card (H.map π_K) * Nat.card N = Nat.card H :=
    fun {H} hNH ↦ by
      let φ : H →* H.map π_K := π_K.subgroupMap H
      have hsurj : Function.Surjective φ := π_K.subgroupMap_surjective H
      have hker : φ.ker = N.subgroupOf H := by
        ext ⟨h, hh⟩
        rw [MonoidHom.mem_ker, mem_subgroupOf]
        change (⟨π_K h, _⟩ : H.map π_K) = 1 ↔ h ∈ N
        rw [Subtype.ext_iff]
        exact QuotientGroup.eq_one_iff h
      have hmul := φ.ker.card_mul_index
      rw [hker, Nat.card_congr (subgroupOfEquivOfLe hNH).toEquiv, Subgroup.index_eq_card,
        ← hker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
        mul_comm] at hmul
      exact hmul
  have hAQ_card : Nat.card A_Q = Nat.card B_Q :=
    Nat.mul_right_cancel Nat.card_pos ((hmap_card_mul hNA).trans (hAK_card.trans
      (hmap_card_mul hNB).symm))
  have hBQ_card : Nat.card B_Q = Nat.card C_Q :=
    Nat.mul_right_cancel Nat.card_pos ((hmap_card_mul hNB).trans (hBK_card.trans
      (hmap_card_mul hNC).symm))
  have hred1 : (commonTransversals ![A, B, C]).Nonempty ↔
      (commonTransversals ![A_Q, B_Q, C_Q]).Nonempty := by
    rw [commonTransversals_nonempty_iff_iSup ![A, B, C]]
    have hfam1 : (fun i : Fin 3 ↦ (![A, B, C] i).subgroupOf K) = ![A_K, B_K, C_K] := by
      funext i
      fin_cases i <;> rfl
    rw [hfam1, commonTransversals_nonempty_iff_quotient ![A_K, B_K, C_K]
      (N := N) (fun i ↦ by fin_cases i <;> assumption)]
    have hfam2 : (fun i : Fin 3 ↦ (![A_K, B_K, C_K] i).map π_K) = ![A_Q, B_Q, C_Q] := by
      funext i
      fin_cases i <;> rfl
    rw [hfam2]
  let Q₂ := CommGroup.primaryComponent Q 2
  let A_Q2 : Subgroup Q₂ := A_Q.subgroupOf Q₂
  let B_Q2 : Subgroup Q₂ := B_Q.subgroupOf Q₂
  let C_Q2 : Subgroup Q₂ := C_Q.subgroupOf Q₂
  have hQ₂_p : IsPGroup 2 Q₂ := fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
  have hred2 : (commonTransversals ![A_Q, B_Q, C_Q]).Nonempty ↔
      (commonTransversals ![A_Q2, B_Q2, C_Q2]).Nonempty := by
    rw [commonTransversals_finThree_nonempty_iff_forall_prime hAQ_cyc hBQ_cyc hCQ_cyc hAQ_sup
      hAQ_inf]
    have hfam2 : (fun i : Fin 3 ↦ (![A_Q, B_Q, C_Q] i).subgroupOf Q₂) = ![A_Q2, B_Q2, C_Q2] := by
      funext i
      fin_cases i <;> rfl
    constructor
    · intro hall
      by_cases h2 : 2 ∣ Nat.card Q
      · rw [← hfam2]
        exact hall 2 Nat.prime_two h2
      · have hcard1 : Nat.card Q₂ = 1 := by
          rw [natCard_primaryComponent Q Nat.prime_two,
            Nat.factorization_eq_zero_of_not_dvd h2, pow_zero]
        have _ : Subsingleton Q₂ := Finite.card_le_one_iff_subsingleton.mp hcard1.le
        exact commonTransversals_finThree_nonempty_of_subsingleton A_Q2 B_Q2 C_Q2
    · intro h2T p hp hdvd
      by_cases hp2 : p = 2
      · subst hp2
        change (commonTransversals (fun i : Fin 3 ↦ (![A_Q, B_Q, C_Q] i).subgroupOf Q₂)).Nonempty
        rw [hfam2]
        exact h2T
      · let Qp := CommGroup.primaryComponent Q p
        have hQp_p : IsPGroup p Qp := fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
        have hfam_p : (fun i : Fin 3 ↦ (![A_Q, B_Q, C_Q] i).subgroupOf Qp) =
            ![A_Q.subgroupOf Qp, B_Q.subgroupOf Qp, C_Q.subgroupOf Qp] := by
          funext i
          fin_cases i <;> rfl
        rw [hfam_p]
        have hQp_sup : A_Q.subgroupOf Qp ⊔ B_Q.subgroupOf Qp ⊔ C_Q.subgroupOf Qp = ⊤ := by
          rw [← subgroupOf_sup_primaryComponent_of_prime A_Q B_Q hp,
            ← subgroupOf_sup_primaryComponent_of_prime (A_Q ⊔ B_Q) C_Q hp, hAQ_sup, top_subgroupOf]
        have hAp_card : Nat.card (A_Q.subgroupOf Qp) = Nat.card (B_Q.subgroupOf Qp) := by
          rw [natCard_subgroupOf_primaryComponent A_Q hp,
            natCard_subgroupOf_primaryComponent B_Q hp, hAQ_card]
        have hBp_card : Nat.card (B_Q.subgroupOf Qp) = Nat.card (C_Q.subgroupOf Qp) := by
          rw [natCard_subgroupOf_primaryComponent B_Q hp,
            natCard_subgroupOf_primaryComponent C_Q hp, hBQ_card]
        obtain ⟨L, hL⟩ := commonComplements_nonempty_of_isPGroup_odd_finThree hp hp2 hQp_p
          (isCyclic_subgroupOf hAQ_cyc) (isCyclic_subgroupOf hBQ_cyc) (isCyclic_subgroupOf hCQ_cyc)
          hQp_sup hAp_card hBp_card
        exact ⟨(L : Set Qp), mem_commonTransversals_of_mem_commonComplements hL⟩
  have hX_eq : X = K.subgroupOf G₂ := by
    rw [hK_eq, subgroupOf_sup_primaryComponent_of_prime (A ⊔ B) C Nat.prime_two,
      subgroupOf_sup_primaryComponent_of_prime A B Nat.prime_two]
  let φ : X →* Q₂ :=
    { toFun := fun x ↦ ⟨π_K ⟨x.1.1, mem_subgroupOf.mp (hX_eq ▸ x.2)⟩,
        let ⟨a, ha⟩ := x.1.2
        ⟨a, by
          rw [← map_pow]
          have h1 : (⟨x.1.1, mem_subgroupOf.mp (hX_eq ▸ x.2)⟩ : K) ^ 2 ^ a = 1 :=
            Subtype.ext (by simpa using ha)
          rw [h1, map_one]⟩⟩
      map_one' := Subtype.ext (map_one π_K)
      map_mul' := fun x y ↦ Subtype.ext <| by
        change π_K (⟨x.1.1, mem_subgroupOf.mp (hX_eq ▸ x.2)⟩ *
          ⟨y.1.1, mem_subgroupOf.mp (hX_eq ▸ y.2)⟩) = _
        exact map_mul π_K _ _ }
  have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨k, -, hk2, rfl⟩ := exists_mem_primaryComponent_quotient_mk_eq (N := N) (H := ⊤)
      Nat.prime_two ⟨(QuotientGroup.mk'_surjective N y).choose, mem_top _,
        (QuotientGroup.mk'_surjective N y).choose_spec⟩ hy
    have hkG₂ : (k : G) ∈ G₂ := let ⟨a, ha⟩ := hk2; ⟨a, congrArg Subtype.val ha⟩
    have hxX : (⟨(k : G), hkG₂⟩ : G₂) ∈ X := hX_eq ▸ mem_subgroupOf.mpr k.2
    exact ⟨⟨⟨(k : G), hkG₂⟩, hxX⟩, Subtype.ext rfl⟩
  have hφ_ker : φ.ker = I := by
    ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change ((⟨x.1.1, mem_subgroupOf.mp (hX_eq ▸ x.2)⟩ : K) : K ⧸ N) = 1 ↔ x ∈ I
    rw [QuotientGroup.eq_one_iff]
    rfl
  let e : (↥X ⧸ I) ≃* Q₂ :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  have he_apply (x : X) : e (π x) = φ x := rfl
  have he_map : ∀ {H : Subgroup G} (hHK : H ≤ K),
      (((H.subgroupOf G₂).subgroupOf X).map π).map e.toMonoidHom =
        ((H.subgroupOf K).map π_K).subgroupOf Q₂ := fun {H} hHK ↦ by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩
      have hx' : φ x = ⟨y, hy⟩ := by simpa [he_apply] using hxy
      rw [mem_subgroupOf, ← congrArg Subtype.val hx']
      exact ⟨⟨x.1.1, mem_subgroupOf.mp (hX_eq ▸ x.2)⟩, hx, rfl⟩
    · intro hyH
      obtain ⟨k, hkH, hk2, hky⟩ := exists_mem_primaryComponent_quotient_mk_eq (N := N)
        (H := H.subgroupOf K) Nat.prime_two (mem_subgroupOf.mp hyH) hy
      have hkG₂ : (k : G) ∈ G₂ := let ⟨a, ha⟩ := hk2; ⟨a, congrArg Subtype.val ha⟩
      have hxX : (⟨(k : G), hkG₂⟩ : G₂) ∈ X := hX_eq ▸ mem_subgroupOf.mpr k.2
      refine ⟨π ⟨⟨(k : G), hkG₂⟩, hxX⟩, ⟨⟨⟨(k : G), hkG₂⟩, hxX⟩, hkH, rfl⟩, ?_⟩
      exact Subtype.ext hky
  have heA : qA.map e.toMonoidHom = A_Q2 := he_map hA_le_K
  have heB : qB.map e.toMonoidHom = B_Q2 := he_map hB_le_K
  have heC : qC.map e.toMonoidHom = C_Q2 := he_map hC_le_K
  have hQ₂_sup : A_Q2 ⊔ B_Q2 ⊔ C_Q2 = ⊤ := by
    rw [← subgroupOf_sup_primaryComponent_of_prime A_Q B_Q Nat.prime_two,
      ← subgroupOf_sup_primaryComponent_of_prime (A_Q ⊔ B_Q) C_Q Nat.prime_two,
      hAQ_sup, top_subgroupOf]
  have hQ₂_inf : A_Q2 ⊓ B_Q2 ⊓ C_Q2 = ⊥ := subgroupOf_inf_inf_eq_bot hAQ_inf
  have hAQ₂_card : Nat.card A_Q2 = Nat.card B_Q2 := by
    rw [natCard_subgroupOf_primaryComponent A_Q Nat.prime_two,
      natCard_subgroupOf_primaryComponent B_Q Nat.prime_two, hAQ_card]
  have hBQ₂_card : Nat.card B_Q2 = Nat.card C_Q2 := by
    rw [natCard_subgroupOf_primaryComponent B_Q Nat.prime_two,
      natCard_subgroupOf_primaryComponent C_Q Nat.prime_two, hBQ_card]
  have hchain : commonTransversals ![A, B, C] = ∅ ↔ commonTransversals ![A_Q2, B_Q2, C_Q2] = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty, hred1, hred2]
  rw [hchain, twoGroup_commonTransversals_eq_empty_iff hQ₂_p (isCyclic_subgroupOf hAQ_cyc)
    (isCyclic_subgroupOf hBQ_cyc) (isCyclic_subgroupOf hCQ_cyc) hQ₂_sup hQ₂_inf hAQ₂_card hBQ₂_card]
  change Nontrivial Q₂ ∧ A_Q2.IsComplement' B_Q2 ∧ A_Q2.IsComplement' C_Q2 ∧
      B_Q2.IsComplement' C_Q2 ↔ _
  rw [← heA, ← heB, ← heC, e.nontrivial_congr,
    isComplement'_map_mulEquiv_iff e qA qB, isComplement'_map_mulEquiv_iff e qA qC,
    isComplement'_map_mulEquiv_iff e qB qC]

/-- Characterization of non-existence of a common left transversal for three cyclic subgroups
$A, B, C$ of equal order in a finite abelian group $G$: $\mathcal{T}_G(A, B, C) = \emptyset$ if
and only if $|A|$ is even, the quotient $X / I$ of $X = A_2 B_2 C_2$ by $I = A_2 \cap B_2 \cap C_2$
is nontrivial, and $A_2/I, B_2/I, C_2/I$ pairwise complement one another in $X / I$. -/
theorem commonTransversals_finThree_eq_empty_iff {G : Type*} [CommGroup G] [Finite G]
    {A B C : Subgroup G} (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hAB_card : Nat.card A = Nat.card B) (hBC_card : Nat.card B = Nat.card C) :
    let G₂ := CommGroup.primaryComponent G 2
    let A₂ := A.subgroupOf G₂
    let B₂ := B.subgroupOf G₂
    let C₂ := C.subgroupOf G₂
    let X : Subgroup G₂ := A₂ ⊔ B₂ ⊔ C₂
    let I : Subgroup X := (A₂ ⊓ B₂ ⊓ C₂).subgroupOf X
    let π := QuotientGroup.mk' I
    let qA := (A₂.subgroupOf X).map π
    let qB := (B₂.subgroupOf X).map π
    let qC := (C₂.subgroupOf X).map π
    commonTransversals ![A, B, C] = ∅ ↔
      Even (Nat.card A) ∧ Nontrivial (↥X ⧸ I) ∧
        qA.IsComplement' qB ∧ qA.IsComplement' qC ∧ qB.IsComplement' qC := by
  intro G₂ A₂ B₂ C₂ X I π qA qB qC
  have hiff := commonTransversals_finThree_eq_empty_iff_nontrivial hA hB hC hAB_card hBC_card
  dsimp only at hiff
  rw [hiff]
  refine ⟨fun ⟨hnt, hAB, hAC, hBC⟩ ↦ ⟨?_, hnt, hAB, hAC, hBC⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [even_iff_two_dvd]
  by_contra hodd
  have hA2_bot : A₂ = ⊥ := Subgroup.card_eq_one.mp (by
    rw [natCard_subgroupOf_primaryComponent A Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hodd, pow_zero])
  have hB2_bot : B₂ = ⊥ := Subgroup.card_eq_one.mp (by
    rw [natCard_subgroupOf_primaryComponent B Nat.prime_two, ← hAB_card,
      Nat.factorization_eq_zero_of_not_dvd hodd, pow_zero])
  have hC2_bot : C₂ = ⊥ := Subgroup.card_eq_one.mp (by
    rw [natCard_subgroupOf_primaryComponent C Nat.prime_two, ← hBC_card, ← hAB_card,
      Nat.factorization_eq_zero_of_not_dvd hodd, pow_zero])
  have hX_bot : X = ⊥ := by simp [X, hA2_bot, hB2_bot, hC2_bot]
  have _ : Subsingleton X := by
    rw [hX_bot]
    infer_instance
  have _ : Subsingleton (↥X ⧸ I) := (QuotientGroup.mk'_surjective I).subsingleton
  exact false_of_nontrivial_of_subsingleton (↥X ⧸ I)

end MainCharacterization

/-! ### Counterexample to the omitted nontriviality hypothesis and obstructed witness -/

section Witnesses

/-- Counterexample showing that the nontriviality hypothesis `Nontrivial (↥X ⧸ I)` is essential:
in `Multiplicative (ZMod 2 × ZMod 3 × ZMod 3)`, the three distinct cyclic subgroups generated by
`(1, 1, 0)`, `(1, 0, 1)`, and `(1, 1, 1)` all have even order `6` and share the same Sylow
$2$-subgroup so `X / I` is trivial and the quotient pairwise complement conditions hold vacuously,
yet the three subgroups share the common complement `Subgroup.zpowers (ofAdd (0, 1, 2))` and hence
a common transversal. -/
theorem thmB_literal_counterexample :
    let G := Multiplicative (ZMod 2 × ZMod 3 × ZMod 3)
    let A : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (1, 1, 0))
    let B : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (1, 0, 1))
    let C : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (1, 1, 1))
    let G₂ := CommGroup.primaryComponent G 2
    let X : Subgroup G₂ := A.subgroupOf G₂ ⊔ B.subgroupOf G₂ ⊔ C.subgroupOf G₂
    let I : Subgroup X := (A.subgroupOf G₂ ⊓ B.subgroupOf G₂ ⊓ C.subgroupOf G₂).subgroupOf X
    let qA := ((A.subgroupOf G₂).subgroupOf X).map (QuotientGroup.mk' I)
    let qB := ((B.subgroupOf G₂).subgroupOf X).map (QuotientGroup.mk' I)
    let qC := ((C.subgroupOf G₂).subgroupOf X).map (QuotientGroup.mk' I)
    A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      IsCyclic A ∧ IsCyclic B ∧ IsCyclic C ∧
      Nat.card A = 6 ∧ Nat.card B = 6 ∧ Nat.card C = 6 ∧ Even (Nat.card A) ∧
      qA.IsComplement' qB ∧ qA.IsComplement' qC ∧ qB.IsComplement' qC ∧
      (commonComplements ![A, B, C]).Nonempty ∧ (commonTransversals ![A, B, C]).Nonempty := by
  intro G A B C G₂ X I qA qB qC
  let a : G := Multiplicative.ofAdd (1, 1, 0)
  let b : G := Multiplicative.ofAdd (1, 0, 1)
  let c : G := Multiplicative.ofAdd (1, 1, 1)
  let h : G := Multiplicative.ofAdd (0, 1, 2)
  let H : Subgroup G := Subgroup.zpowers h
  have ha_zpow : ∀ k : ℤ, a ^ k = Multiplicative.ofAdd ((k : ZMod 2), (k : ZMod 3), 0) :=
    fun k ↦ Multiplicative.toAdd.injective (by
      change k • ((1, 1, 0) : ZMod 2 × ZMod 3 × ZMod 3) = _; ext <;> simp)
  have hb_zpow : ∀ k : ℤ, b ^ k = Multiplicative.ofAdd ((k : ZMod 2), 0, (k : ZMod 3)) :=
    fun k ↦ Multiplicative.toAdd.injective (by
      change k • ((1, 0, 1) : ZMod 2 × ZMod 3 × ZMod 3) = _; ext <;> simp)
  have hc_zpow : ∀ k : ℤ, c ^ k = Multiplicative.ofAdd ((k : ZMod 2), (k : ZMod 3), (k : ZMod 3)) :=
    fun k ↦ Multiplicative.toAdd.injective (by
      change k • ((1, 1, 1) : ZMod 2 × ZMod 3 × ZMod 3) = _; ext <;> simp)
  have hh_zpow :
      ∀ k : ℤ, h ^ k = Multiplicative.ofAdd (0, (k : ZMod 3), (2 : ZMod 3) * (k : ZMod 3)) :=
    fun k ↦ Multiplicative.toAdd.injective (by
      change k • ((0, 1, 2) : ZMod 2 × ZMod 3 × ZMod 3) = _; ext <;> simp [mul_comm])
  have hord6 : ∀ (x : G) (c2 : G → ZMod 2) (c3 : G → ZMod 3),
      x ^ 6 = 1 → (∀ k : ℕ, c2 (x ^ k) = (k : ZMod 2)) → (∀ k : ℕ, c3 (x ^ k) = (k : ZMod 3)) →
      orderOf x = 6 := fun x c2 c3 hx6 hc2 hc3 ↦
    (orderOf_eq_iff (by decide)).mpr ⟨hx6, fun k hk6 hk0 hxk ↦ by
      have hd2 : 2 ∣ k := (ZMod.natCast_eq_zero_iff k 2).mp <| by
        rw [← hc2 k, hxk]; simpa using hc2 0
      have hd3 : 3 ∣ k := (ZMod.natCast_eq_zero_iff k 3).mp <| by
        rw [← hc3 k, hxk]; simpa using hc3 0
      omega⟩
  have ha_ord : orderOf a = 6 := hord6 a (fun g ↦ g.toAdd.1) (fun g ↦ g.toAdd.2.1)
    (by rw [← zpow_natCast, ha_zpow]; exact Multiplicative.toAdd.injective (by ext <;> decide))
    (fun k ↦ by rw [← zpow_natCast, ha_zpow]; simp)
    (fun k ↦ by rw [← zpow_natCast, ha_zpow]; simp)
  have hb_ord : orderOf b = 6 := hord6 b (fun g ↦ g.toAdd.1) (fun g ↦ g.toAdd.2.2)
    (by rw [← zpow_natCast, hb_zpow]; exact Multiplicative.toAdd.injective (by ext <;> decide))
    (fun k ↦ by rw [← zpow_natCast, hb_zpow]; simp)
    (fun k ↦ by rw [← zpow_natCast, hb_zpow]; simp)
  have hc_ord : orderOf c = 6 := hord6 c (fun g ↦ g.toAdd.1) (fun g ↦ g.toAdd.2.1)
    (by rw [← zpow_natCast, hc_zpow]; exact Multiplicative.toAdd.injective (by ext <;> decide))
    (fun k ↦ by rw [← zpow_natCast, hc_zpow]; simp)
    (fun k ↦ by rw [← zpow_natCast, hc_zpow]; simp)
  have hh_ord : orderOf h = 3 := (orderOf_eq_iff (by decide)).mpr
    ⟨by rw [← zpow_natCast, hh_zpow]; exact Multiplicative.toAdd.injective (by ext <;> decide),
     fun k hk3 hk0 hhk ↦ by
      have hd3 : 3 ∣ k := (ZMod.natCast_eq_zero_iff k 3).mp <| by
        have h2 := congrArg (fun g : G ↦ g.toAdd.2.1) hhk
        rw [← zpow_natCast, hh_zpow] at h2; simpa using h2
      omega⟩
  have hA_card : Nat.card A = 6 := by rw [Nat.card_zpowers, ha_ord]
  have hB_card : Nat.card B = 6 := by rw [Nat.card_zpowers, hb_ord]
  have hC_card : Nat.card C = 6 := by rw [Nat.card_zpowers, hc_ord]
  have hH_card : Nat.card H = 3 := by rw [Nat.card_zpowers, hh_ord]
  have hG_card : Nat.card G = 18 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod,
      Nat.card_zmod, Nat.card_zmod]
  have hAB_ne : A ≠ B := fun hEq ↦ by
    have haB : a ∈ B := hEq ▸ (mem_zpowers a : a ∈ A)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp haB
    rw [hb_zpow] at hk
    have h2 : (0 : ZMod 3) = 1 := congrArg (fun g : G ↦ g.toAdd.2.1) hk
    exact absurd h2 (by decide)
  have hAC_ne : A ≠ C := fun hEq ↦ by
    have haC : a ∈ C := hEq ▸ (mem_zpowers a : a ∈ A)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp haC
    rw [hc_zpow] at hk
    have h2 : (k : ZMod 3) = 1 := congrArg (fun g : G ↦ g.toAdd.2.1) hk
    have h3 : (k : ZMod 3) = 0 := congrArg (fun g : G ↦ g.toAdd.2.2) hk
    exact absurd (h2.symm.trans h3) (by decide)
  have hBC_ne : B ≠ C := fun hEq ↦ by
    have hbC : b ∈ C := hEq ▸ (mem_zpowers b : b ∈ B)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hbC
    rw [hc_zpow] at hk
    have h2 : (k : ZMod 3) = 0 := congrArg (fun g : G ↦ g.toAdd.2.1) hk
    have h3 : (k : ZMod 3) = 1 := congrArg (fun g : G ↦ g.toAdd.2.2) hk
    exact absurd (h2.symm.trans h3) (by decide)
  have hG₂_card : Nat.card G₂ = 2 := by
    rw [natCard_primaryComponent G Nat.prime_two, hG_card, show (18 : ℕ) = 2 * 9 by rfl,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 9)]
    rfl
  let t : G := Multiplicative.ofAdd (1, 0, 0)
  have ht_sq : t ^ 2 = 1 := Multiplicative.toAdd.injective (by
    change (2 : ℕ) • ((1, 0, 0) : ZMod 2 × ZMod 3 × ZMod 3) = (0, 0, 0); ext <;> decide)
  have ht_ord : orderOf t = 2 := (orderOf_eq_iff (by decide)).mpr ⟨ht_sq, fun k hk2 hk0 htk ↦ by
    obtain rfl : k = 1 := by omega
    rw [pow_one] at htk
    exact absurd (congrArg (fun g : G ↦ g.toAdd.1) htk) (by decide)⟩
  have ht_mem : t ∈ G₂ := ⟨1, by simpa using ht_sq⟩
  have htA : t ∈ A := mem_zpowers_iff.mpr ⟨3, by
    rw [ha_zpow]; exact Multiplicative.toAdd.injective (by ext <;> decide)⟩
  have htB : t ∈ B := mem_zpowers_iff.mpr ⟨3, by
    rw [hb_zpow]; exact Multiplicative.toAdd.injective (by ext <;> decide)⟩
  have htC : t ∈ C := mem_zpowers_iff.mpr ⟨3, by
    rw [hc_zpow]; exact Multiplicative.toAdd.injective (by ext <;> decide)⟩
  have hz_card : Nat.card ↥(Subgroup.zpowers (⟨t, ht_mem⟩ : G₂)) = 2 := by
    rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, ht_ord]
  have htop_of_mem : ∀ {D : Subgroup G}, t ∈ D → D.subgroupOf G₂ = ⊤ := fun {D} htD ↦ by
    have hge : Nat.card (⊤ : Subgroup G₂) ≤ Nat.card ↥(D.subgroupOf G₂) := calc
      Nat.card (⊤ : Subgroup G₂) = Nat.card G₂ := card_top
      _ = 2 := hG₂_card
      _ = Nat.card ↥(Subgroup.zpowers (⟨t, ht_mem⟩ : G₂)) := hz_card.symm
      _ ≤ Nat.card ↥(D.subgroupOf G₂) := card_le_of_le (zpowers_le.mpr (mem_subgroupOf.mpr htD))
    exact eq_of_le_of_card_ge le_top hge
  have hI_top : I = ⊤ := by simp [I, htop_of_mem htA, htop_of_mem htB, htop_of_mem htC]
  have _ : Subsingleton (↥X ⧸ I) := ⟨fun x y ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective I x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective I y
    exact QuotientGroup.eq.mpr (hI_top ▸ mem_top _)⟩
  have hcomp_sub : ∀ U V : Subgroup (↥X ⧸ I), U.IsComplement' V := fun U V ↦
    isComplement'_iff_disjoint_sup.mpr
      ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x _ ↦ mem_bot.mpr (Subsingleton.elim x 1)),
        eq_top_iff.mpr fun x _ ↦ by rw [Subsingleton.elim x 1]; exact one_mem _⟩
  have hH_comp : H ∈ commonComplements ![A, B, C] := by
    rw [mem_commonComplements_iff, forall_fin_three]
    change A.IsComplement' H ∧ B.IsComplement' H ∧ C.IsComplement' H
    refine ⟨isComplement'_of_card_mul_and_disjoint (by rw [hA_card, hH_card, hG_card]) ?_,
      isComplement'_of_card_mul_and_disjoint (by rw [hB_card, hH_card, hG_card]) ?_,
      isComplement'_of_card_mul_and_disjoint (by rw [hC_card, hH_card, hG_card]) ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro g ⟨hgA, hgH⟩
      obtain ⟨l, rfl⟩ := mem_zpowers_iff.mp hgA
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hgH
      rw [ha_zpow, hh_zpow] at hk
      have h3 : (2 : ZMod 3) * (k : ZMod 3) = 0 := congrArg (fun x : G ↦ x.toAdd.2.2) hk
      have hk0 : (k : ZMod 3) = 0 := (mul_eq_zero.mp h3).resolve_left (by decide)
      have h2 : (k : ZMod 3) = (l : ZMod 3) := congrArg (fun x : G ↦ x.toAdd.2.1) hk
      have h1 : (0 : ZMod 2) = (l : ZMod 2) := congrArg (fun x : G ↦ x.toAdd.1) hk
      rw [mem_bot, ha_zpow, ← h1, ← h2, hk0]; rfl
    · rw [disjoint_iff, eq_bot_iff]
      rintro g ⟨hgB, hgH⟩
      obtain ⟨l, rfl⟩ := mem_zpowers_iff.mp hgB
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hgH
      rw [hb_zpow, hh_zpow] at hk
      have h2 : (k : ZMod 3) = 0 := congrArg (fun x : G ↦ x.toAdd.2.1) hk
      have h3 : (2 : ZMod 3) * (k : ZMod 3) = (l : ZMod 3) := congrArg (fun x : G ↦ x.toAdd.2.2) hk
      have h1 : (0 : ZMod 2) = (l : ZMod 2) := congrArg (fun x : G ↦ x.toAdd.1) hk
      rw [h2, mul_zero] at h3
      rw [mem_bot, hb_zpow, ← h1, ← h3]; rfl
    · rw [disjoint_iff, eq_bot_iff]
      rintro g ⟨hgC, hgH⟩
      obtain ⟨l, rfl⟩ := mem_zpowers_iff.mp hgC
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hgH
      rw [hc_zpow, hh_zpow] at hk
      have h2 : (k : ZMod 3) = (l : ZMod 3) := congrArg (fun x : G ↦ x.toAdd.2.1) hk
      have h3 : (2 : ZMod 3) * (k : ZMod 3) = (l : ZMod 3) := congrArg (fun x : G ↦ x.toAdd.2.2) hk
      have h1 : (0 : ZMod 2) = (l : ZMod 2) := congrArg (fun x : G ↦ x.toAdd.1) hk
      have hk0 : (k : ZMod 3) = 0 := by
        have hsub : (2 : ZMod 3) * (k : ZMod 3) - (k : ZMod 3) = 0 := by rw [h3, h2, sub_self]
        simpa [two_mul] using hsub
      rw [mem_bot, hc_zpow, ← h1, ← h2, hk0]; rfl
  exact ⟨hAB_ne, hAC_ne, hBC_ne, inferInstance, inferInstance, inferInstance,
    hA_card, hB_card, hC_card, ⟨3, by rw [hA_card]⟩,
    hcomp_sub qA qB, hcomp_sub qA qC, hcomp_sub qB qC,
    ⟨H, hH_comp⟩, ⟨(H : Set G), mem_commonTransversals_of_mem_commonComplements hH_comp⟩⟩

/-- Concrete non-vacuity witness for the obstructed case: in `Multiplicative (ZMod 4 × ZMod 4)`,
the three cyclic subgroups generated by `(1, 0)`, `(0, 1)`, and `(1, 1)` have equal even order `4`,
yield a nontrivial quotient `X / I` in which `qA`, `qB`, `qC` pairwise complement one another, and
admit no common left transversal. -/
theorem thmB_obstructed_witness :
    let G := Multiplicative (ZMod 4 × ZMod 4)
    let A : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (1, 0))
    let B : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (0, 1))
    let C : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (1, 1))
    let G₂ := CommGroup.primaryComponent G 2
    let X : Subgroup G₂ := A.subgroupOf G₂ ⊔ B.subgroupOf G₂ ⊔ C.subgroupOf G₂
    let I : Subgroup X := (A.subgroupOf G₂ ⊓ B.subgroupOf G₂ ⊓ C.subgroupOf G₂).subgroupOf X
    let qA := ((A.subgroupOf G₂).subgroupOf X).map (QuotientGroup.mk' I)
    let qB := ((B.subgroupOf G₂).subgroupOf X).map (QuotientGroup.mk' I)
    let qC := ((C.subgroupOf G₂).subgroupOf X).map (QuotientGroup.mk' I)
    IsCyclic A ∧ IsCyclic B ∧ IsCyclic C ∧
      Nat.card A = 4 ∧ Nat.card B = 4 ∧ Nat.card C = 4 ∧ Even (Nat.card A) ∧
      Nontrivial (↥X ⧸ I) ∧
      qA.IsComplement' qB ∧ qA.IsComplement' qC ∧ qB.IsComplement' qC ∧
      commonTransversals ![A, B, C] = ∅ := by
  intro G A B C G₂ X I qA qB qC
  let a : G := Multiplicative.ofAdd (1, 0)
  let b : G := Multiplicative.ofAdd (0, 1)
  let c : G := Multiplicative.ofAdd (1, 1)
  have ha_zpow : ∀ k : ℤ, a ^ k = Multiplicative.ofAdd ((k : ZMod 4), 0) := fun k ↦
    Multiplicative.toAdd.injective (by change k • ((1, 0) : ZMod 4 × ZMod 4) = _; ext <;> simp)
  have hb_zpow : ∀ k : ℤ, b ^ k = Multiplicative.ofAdd (0, (k : ZMod 4)) := fun k ↦
    Multiplicative.toAdd.injective (by change k • ((0, 1) : ZMod 4 × ZMod 4) = _; ext <;> simp)
  have hc_zpow : ∀ k : ℤ, c ^ k = Multiplicative.ofAdd ((k : ZMod 4), (k : ZMod 4)) := fun k ↦
    Multiplicative.toAdd.injective (by change k • ((1, 1) : ZMod 4 × ZMod 4) = _; ext <;> simp)
  have hord4 : ∀ (x : G) (coord : G → ZMod 4),
      x ^ 4 = 1 → (∀ k : ℕ, coord (x ^ k) = (k : ZMod 4)) → orderOf x = 4 :=
    fun x coord hx4 hcoord ↦ (orderOf_eq_iff (by decide)).mpr ⟨hx4, fun k hk4 hk0 hxk ↦
      Nat.not_dvd_of_pos_of_lt hk0 hk4 ((ZMod.natCast_eq_zero_iff k 4).mp <| by
        rw [← hcoord k, hxk]; simpa using hcoord 0)⟩
  have ha_ord : orderOf a = 4 := hord4 a (fun g ↦ g.toAdd.1)
    (by rw [← zpow_natCast, ha_zpow]; exact Multiplicative.toAdd.injective (by ext <;> decide))
    (fun k ↦ by rw [← zpow_natCast, ha_zpow]; simp)
  have hb_ord : orderOf b = 4 := hord4 b (fun g ↦ g.toAdd.2)
    (by rw [← zpow_natCast, hb_zpow]; exact Multiplicative.toAdd.injective (by ext <;> decide))
    (fun k ↦ by rw [← zpow_natCast, hb_zpow]; simp)
  have hc_ord : orderOf c = 4 := hord4 c (fun g ↦ g.toAdd.1)
    (by rw [← zpow_natCast, hc_zpow]; exact Multiplicative.toAdd.injective (by ext <;> decide))
    (fun k ↦ by rw [← zpow_natCast, hc_zpow]; simp)
  have hA_card : Nat.card A = 4 := by rw [Nat.card_zpowers, ha_ord]
  have hB_card : Nat.card B = 4 := by rw [Nat.card_zpowers, hb_ord]
  have hC_card : Nat.card C = 4 := by rw [Nat.card_zpowers, hc_ord]
  have hG_card : Nat.card G = 16 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hAB : A.IsComplement' B := isComplement'_of_card_mul_and_disjoint
    (by rw [hA_card, hB_card, hG_card])
    (disjoint_iff.mpr (eq_bot_iff.mpr fun g ⟨hgA, hgB⟩ ↦ by
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hgA
      obtain ⟨l, hl⟩ := mem_zpowers_iff.mp hgB
      rw [ha_zpow, hb_zpow] at hl
      have h1 : (0 : ZMod 4) = (k : ZMod 4) := congrArg (fun x : G ↦ x.toAdd.1) hl
      rw [mem_bot, ha_zpow, ← h1]; rfl))
  have hAC : A.IsComplement' C := isComplement'_of_card_mul_and_disjoint
    (by rw [hA_card, hC_card, hG_card])
    (disjoint_iff.mpr (eq_bot_iff.mpr fun g ⟨hgA, hgC⟩ ↦ by
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hgA
      obtain ⟨l, hl⟩ := mem_zpowers_iff.mp hgC
      rw [ha_zpow, hc_zpow] at hl
      have h1 : (l : ZMod 4) = (k : ZMod 4) := congrArg (fun x : G ↦ x.toAdd.1) hl
      have h2 : (l : ZMod 4) = 0 := congrArg (fun x : G ↦ x.toAdd.2) hl
      rw [mem_bot, ha_zpow, ← h1, h2]; rfl))
  have hBC : B.IsComplement' C := isComplement'_of_card_mul_and_disjoint
    (by rw [hB_card, hC_card, hG_card])
    (disjoint_iff.mpr (eq_bot_iff.mpr fun g ⟨hgB, hgC⟩ ↦ by
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hgB
      obtain ⟨l, hl⟩ := mem_zpowers_iff.mp hgC
      rw [hb_zpow, hc_zpow] at hl
      have h1 : (l : ZMod 4) = 0 := congrArg (fun x : G ↦ x.toAdd.1) hl
      have h2 : (l : ZMod 4) = (k : ZMod 4) := congrArg (fun x : G ↦ x.toAdd.2) hl
      rw [mem_bot, hb_zpow, ← h2, h1]; rfl))
  have hG_p : IsPGroup 2 G := fun g ↦ ⟨2, Multiplicative.toAdd.injective (by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    change (4 : ℕ) • (x, y) = (0, 0)
    ext
    · change (4 : ℕ) • x = 0; rw [nsmul_eq_mul]; exact zero_mul x
    · change (4 : ℕ) • y = 0; rw [nsmul_eq_mul]; exact zero_mul y)⟩
  have hG₂_top : G₂ = ⊤ := eq_top_iff.mpr fun g _ ↦ hG_p g
  let e₁ : G₂ ≃* G := (MulEquiv.subgroupCongr hG₂_top).trans Subgroup.topEquiv
  have hmap₁ (K : Subgroup G) : (K.subgroupOf G₂).map e₁.toMonoidHom = K := by
    ext x
    simp only [Subgroup.mem_map, mem_subgroupOf]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hG₂_top ▸ mem_top x⟩, hx, rfl⟩⟩
  have hAB₂ : (A.subgroupOf G₂).IsComplement' (B.subgroupOf G₂) :=
    (isComplement'_map_mulEquiv_iff e₁ _ _).mp (by rwa [hmap₁ A, hmap₁ B])
  have hAC₂ : (A.subgroupOf G₂).IsComplement' (C.subgroupOf G₂) :=
    (isComplement'_map_mulEquiv_iff e₁ _ _).mp (by rwa [hmap₁ A, hmap₁ C])
  have hBC₂ : (B.subgroupOf G₂).IsComplement' (C.subgroupOf G₂) :=
    (isComplement'_map_mulEquiv_iff e₁ _ _).mp (by rwa [hmap₁ B, hmap₁ C])
  have hntG₂ : Nontrivial G₂ := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [Nat.card_congr e₁.toEquiv, hG_card]; decide)
  have hemp : commonTransversals ![A, B, C] = ∅ :=
    commonTransversals_eq_empty_of_sylowTwo_direct_product inferInstance inferInstance inferInstance
      hAB₂ hAC₂ hBC₂ hntG₂
  obtain ⟨heven, hnt, hqAB, hqAC, hqBC⟩ :=
    (commonTransversals_finThree_eq_empty_iff (A := A) (B := B) (C := C) inferInstance inferInstance
      inferInstance (by rw [hA_card, hB_card]) (by rw [hB_card, hC_card])).mp hemp
  exact ⟨inferInstance, inferInstance, inferInstance, hA_card, hB_card, hC_card, heven,
    hnt, hqAB, hqAC, hqBC, hemp⟩

end Witnesses

end Papers.arxiv_2308_06559
