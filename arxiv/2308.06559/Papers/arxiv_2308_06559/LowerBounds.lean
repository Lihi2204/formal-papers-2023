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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2308_06559.Counting

import PaperLib.GroupTheory.FiniteAbelian.MaximalCyclicQuotient

/-!
# Pair Complement Counts, Proportions, and Quantitative Lower Bounds

Formalization of the pair-counting, proportion, and quantitative lower-bound results of Section 3
(Part 2) of Aivazidis, Loukaki, and Sambale (`arXiv:2308.06559`, `L482–L614`): exact counts for
maximal-order cyclic pairs in finite abelian $p$-groups, universal totient proportion lower bounds,
and quantitative inclusion-exclusion lower bounds.

## Main declarations

* `natCard_commonComplements_pair_of_not_disjoint`,
  `natCard_commonComplements_pair_of_disjoint`,
  `natCard_commonComplements_pair_of_isPGroup_isCyclic_eq_exponent`.
* `natCard_complement_of_isCyclic_eq_exponent`,
  `totient_index_le_natCard_commonComplements_pair`,
  `totient_div_index_le_commonComplement_proportion`,
  `one_sub_inv_le_commonComplement_proportion`.
* `natCard_commonComplements_lowerBound_int`,
  `natCard_commonComplements_lowerBound`,
  `natCard_commonComplements_lowerBound_card_int`,
  `natCard_commonComplements_lowerBound_card`.

## Source correspondence

* `main.tex` (`arXiv:2308.06559`, Section 3 Part 2, `L482–L614`):
  - `\label{Prop:NumberCommonComplementAB}`:
    `natCard_commonComplements_pair_of_not_disjoint`,
    `natCard_commonComplements_pair_of_disjoint`,
    `natCard_commonComplements_pair_of_isPGroup_isCyclic_eq_exponent`.
  - Unlabelled proportion corollary (`L509–L553`):
    `natCard_complement_of_isCyclic_eq_exponent`,
    `totient_index_le_natCard_commonComplements_pair`,
    `totient_div_index_le_commonComplement_proportion`,
    `one_sub_inv_le_commonComplement_proportion`.
  - `\label{Thm:LowerBoundInt}`: `natCard_commonComplements_lowerBound_int`,
    `natCard_commonComplements_lowerBound`.
  - `\label{Cor:LowerBoundInt}`: `natCard_commonComplements_lowerBound_card_int`,
    `natCard_commonComplements_lowerBound_card`.

## Formalization Notes

None; note that at $G = 1$ the $\omega = 1$ base case of `\label{Thm:LowerBoundInt}` still holds
since $|\mathcal{X}_1(A)| = 1 = s$ even though $A_1 \cap \cdots \cap A_t = 1$.
-/

public section

namespace Papers.arxiv_2308_06559

open Subgroup

/-! ### Exact count for pairs in $p$-groups -/

section PairPGroup

private theorem isComplement'_iff_disjoint_and_sup_eq_top {G : Type*} [CommGroup G]
    {H K : Subgroup G} : H.IsComplement' K ↔ Disjoint H K ∧ H ⊔ K = ⊤ :=
  ⟨fun h ↦ ⟨h.disjoint, h.sup_eq_top⟩, fun ⟨hd, hs⟩ ↦
    isComplement'_of_disjoint_and_mul_eq_univ hd <| Set.eq_univ_iff_forall.mpr fun g ↦ by
      obtain ⟨h, hh, k, hk, rfl⟩ := Subgroup.mem_sup.mp (hs ▸ mem_top g)
      exact ⟨h, hh, k, hk, rfl⟩⟩

private theorem index_eq_one_of_subsingleton {G : Type*} [Group G] [Subsingleton G]
    (A : Subgroup G) : A.index = 1 := by
  have : Subsingleton (G ⧸ A) := ⟨fun x y ↦ by
    induction x using QuotientGroup.induction_on with | H a =>
    induction y using QuotientGroup.induction_on with | H b =>
    exact congrArg _ (Subsingleton.elim a b)⟩
  rw [Subgroup.index_eq_card, Nat.card_eq_one_iff_unique.mpr ⟨this, inferInstance⟩]

private theorem exists_isComplement'_of_isCyclic_card_eq_exponent {G : Type*} [CommGroup G]
    [Finite G] {A : Subgroup G} (hA : IsCyclic A) (hcard : Nat.card A = Monoid.exponent G) :
    ∃ T : Subgroup G, A.IsComplement' T := by
  have hadd : IsAddCyclic A.toAddSubgroup := isAddCyclic_additive_iff.mpr hA
  have hcardA : Nat.card A.toAddSubgroup = Nat.card A :=
    Nat.card_congr ⟨fun x ↦ ⟨Additive.toMul x.1, x.2⟩, fun x ↦ ⟨Additive.ofMul x.1, x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcard' : Nat.card A.toAddSubgroup = AddMonoid.exponent (Additive G) := by
    rw [hcardA, hcard, AddMonoid.exponent_additive]
  obtain ⟨K, hK⟩ := AddCommGroup.exists_isCompl_of_isAddCyclic_card_eq_exponent hadd hcard'
  refine ⟨Subgroup.toAddSubgroup.symm K, isComplement'_iff_disjoint_and_sup_eq_top.mpr ⟨?_, ?_⟩⟩
  · rw [disjoint_iff]
    exact Subgroup.toAddSubgroup.injective
      (by rw [Subgroup.toAddSubgroup.map_inf, Subgroup.toAddSubgroup.map_bot,
        ← disjoint_iff.mp hK.disjoint]; simp)
  · exact Subgroup.toAddSubgroup.injective (by simpa using hK.sup_eq_top)

private theorem ohm_one_natCard_eq_prime_of_isCyclic_pGroup {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hA : IsPGroup p A) [IsCyclic A] [Nontrivial A] :
    Nat.card ((⊤ : Subgroup A).ohm p 1) = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
  obtain ⟨m, hm⟩ := hA.exists_card_eq
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hm
    exact not_subsingleton A (Nat.card_eq_one_iff_unique.mp hm).1
  have hg_ord : orderOf g = p ^ m := by
    rw [← hm, ← Nat.card_zpowers]
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
    rw [htop, Subgroup.card_top]
  have hohm_eq : (⊤ : Subgroup A).ohm p 1 = Subgroup.zpowers (g ^ (p ^ (m - 1))) := by
    apply le_antisymm
    · rw [Subgroup.ohm_le_iff]
      intro x _ hx
      obtain ⟨k, rfl⟩ := hg x
      have hx' : g ^ (k * (p : ℤ)) = 1 := by
        rw [zpow_mul, zpow_natCast]
        simpa [pow_one] using hx
      have hdvd : (p ^ m : ℤ) ∣ k * (p : ℤ) := by
        have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hx'
        rw [hg_ord] at h1
        simpa [Nat.cast_pow] using h1
      have hsplit : (p ^ m : ℤ) = (p ^ (m - 1) : ℤ) * (p : ℤ) := by
        exact_mod_cast (by rw [← pow_succ, Nat.sub_add_cancel hm_pos] : p ^ m = p ^ (m - 1) * p)
      rw [hsplit] at hdvd
      have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
      obtain ⟨q, hq⟩ := (Int.mul_dvd_mul_iff_right hp_ne).mp hdvd
      refine Subgroup.mem_zpowers_iff.mpr ⟨q, ?_⟩
      rw [hq, ← zpow_natCast, ← zpow_mul]
      simp [Nat.cast_pow]
    · rw [Subgroup.zpowers_le]
      refine Subgroup.mem_ohm_of_pow_eq_one (mem_top _) ?_
      rw [pow_one, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hm_pos, ← hg_ord,
        pow_orderOf_eq_one]
  rw [hohm_eq, Nat.card_zpowers, orderOf_pow, hg_ord,
    Nat.gcd_eq_right (Nat.pow_dvd_pow p (Nat.sub_le m 1))]
  have hsplit : p ^ m = p ^ (m - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hm_pos]
  nth_rw 1 [hsplit]
  exact Nat.mul_div_cancel_left p (pow_pos hp.pos _)

private theorem exists_prime_order_mem_of_ne_bot {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) {H : Subgroup G} (hH : H ≠ ⊥) :
    ∃ z ∈ H, orderOf z = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hwH, hw1⟩ := H.bot_or_exists_ne_one.resolve_left hH
  obtain ⟨m, hm⟩ := hG.exists_orderOf_eq_pow w
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hm
    exact hw1 (orderOf_eq_one_iff.mp hm)
  exact ⟨w ^ (orderOf w / p), H.pow_mem hwH _,
    orderOf_pow_orderOf_div (orderOf_pos w).ne' (hm ▸ dvd_pow_self p hm_pos.ne')⟩

private theorem ohm_one_eq_zpowers_of_mem {G : Type*} [CommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) {C : Subgroup G} (hC : IsCyclic C)
    {z : G} (hzC : z ∈ C) (hz_ord : orderOf z = p) :
    C.ohm p 1 = Subgroup.zpowers z := by
  have hz1 : z ≠ 1 := fun h ↦ hp.ne_one (by rw [h, orderOf_one] at hz_ord; exact hz_ord.symm)
  have : Nontrivial C := ⟨⟨⟨z, hzC⟩, 1, fun h ↦ hz1 (congrArg Subtype.val h)⟩⟩
  have hz_ohm : Subgroup.zpowers z ≤ C.ohm p 1 :=
    Subgroup.zpowers_le.mpr <| Subgroup.mem_ohm_of_pow_eq_one hzC
      (by rw [pow_one, ← hz_ord, pow_orderOf_eq_one])
  have hsub_ohm : ((⊤ : Subgroup C).ohm p 1).map C.subtype = C.ohm p 1 := by
    rw [Subgroup.map_ohm_of_injective C.subtype_injective, ← MonoidHom.range_eq_map,
      C.range_subtype]
  have hcard_ohm : Nat.card (C.ohm p 1) = p := by
    rw [← hsub_ohm, ← Nat.card_congr
      (((⊤ : Subgroup C).ohm p 1).equivMapOfInjective C.subtype C.subtype_injective).toEquiv]
    exact ohm_one_natCard_eq_prime_of_isCyclic_pGroup hp (hG.to_subgroup C)
  exact (Subgroup.eq_of_le_of_card_ge hz_ohm
    (by rw [hcard_ohm, Nat.card_zpowers, hz_ord])).symm

private theorem ohm_one_eq_of_not_disjoint_isCyclic_pGroup {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {A B : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B) (hnd : ¬ Disjoint A B) :
    A.ohm p 1 = B.ohm p 1 := by
  obtain ⟨z, hzAB, hz_ord⟩ := exists_prime_order_mem_of_ne_bot hp hG (disjoint_iff.not.mp hnd)
  exact (ohm_one_eq_zpowers_of_mem hp hG hA hzAB.1 hz_ord).trans
    (ohm_one_eq_zpowers_of_mem hp hG hB hzAB.2 hz_ord).symm

private theorem isComplement'_of_ohm_one_le {G : Type*} [CommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) {A B T : Subgroup G} (hcard : Nat.card A = Nat.card B)
    (hle : B.ohm p 1 ≤ A) (hAT : A.IsComplement' T) : B.IsComplement' T := by
  have hdisj : Disjoint B T := by
    by_contra hnd
    obtain ⟨z, hzBT, hz_ord⟩ := exists_prime_order_mem_of_ne_bot hp hG (disjoint_iff.not.mp hnd)
    have hzA : z ∈ A := hle (Subgroup.mem_ohm_of_pow_eq_one hzBT.1
      (by rw [pow_one, ← hz_ord, pow_orderOf_eq_one]))
    have hz1 : z = 1 := hAT.disjoint.le_bot ⟨hzA, hzBT.2⟩
    rw [hz1, orderOf_one] at hz_ord
    exact hp.ne_one hz_ord.symm
  exact isComplement'_of_card_mul_and_disjoint (hcard ▸ hAT.card_mul_card) hdisj

private theorem exponent_quotient_dvd {G : Type*} [Group G] (A : Subgroup G)
    [A.Normal] : Monoid.exponent (G ⧸ A) ∣ Monoid.exponent G := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A q
  rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]

/-- In a finite abelian $p$-group $G$, if two cyclic subgroups $A, B$ of order $\exp(G)$ meet
nontrivially, then $|\mathcal{X}_G(A, B)| = |G : A|$.
-/
theorem natCard_commonComplements_pair_of_not_disjoint {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {A B : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B)
    (hA_exp : Nat.card A = Monoid.exponent G) (hB_exp : Nat.card B = Monoid.exponent G)
    (hnd : ¬ Disjoint A B) :
    Nat.card (commonComplements ![A, B]) = A.index := by
  have hohm := ohm_one_eq_of_not_disjoint_isCyclic_pGroup hp hG hA hB hnd
  have heq : ↥(commonComplements ![A, B]) ≃ {T : Subgroup G // A.IsComplement' T} :=
    { toFun := fun ⟨T, hT⟩ ↦ ⟨T, (mem_commonComplements_iff.mp hT) 0⟩
      invFun := fun ⟨T, hAT⟩ ↦ ⟨T, mem_commonComplements_iff.mpr fun i ↦ by
        fin_cases i
        · exact hAT
        · exact isComplement'_of_ohm_one_le hp hG (hA_exp.trans hB_exp.symm)
            (hohm ▸ Subgroup.ohm_le_self) hAT⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp := exists_isComplement'_of_isCyclic_card_eq_exponent hA hA_exp
  rw [Nat.card_congr heq, natCard_complement_of_isCyclic hcomp hA,
    gammaSubgroup_eq_top_of_exponent_dvd (hA_exp ▸ exponent_quotient_dvd A),
    Subgroup.card_top, Subgroup.index_eq_card]

private theorem iSupIndep_option_finTwo {G : Type*} [CommGroup G] (A B S : Subgroup G)
    (habs : ∀ a b s : G, a ∈ A → b ∈ B → s ∈ S → a * b * s = 1 → a = 1 ∧ b = 1 ∧ s = 1) :
    iSupIndep (Option.elim' S ![A, B]) := by
  rw [iSupIndep_def]
  rintro (_ | i)
  · have hle : (⨆ (j : Option (Fin 2)) (_ : j ≠ none), Option.elim' S ![A, B] j) ≤ A ⊔ B :=
      iSup₂_le fun j hj ↦ by
        rcases j with _ | i; · exact (hj rfl).elim
        · fin_cases i <;> [exact le_sup_left; exact le_sup_right]
    rw [Option.elim'_none, disjoint_iff_inf_le]
    rintro s ⟨hsS, hsAB⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp (hle hsAB)
    exact (habs a⁻¹ b⁻¹ (a * b) (A.inv_mem ha) (B.inv_mem hb) hsS (by
      calc a⁻¹ * b⁻¹ * (a * b) = (a⁻¹ * a) * (b⁻¹ * b) := by ac_rfl
        _ = 1 := by simp)).2.2
  · fin_cases i
    · have hle : (⨆ (j : Option (Fin 2)) (_ : j ≠ some 0), Option.elim' S ![A, B] j) ≤ B ⊔ S :=
        iSup₂_le fun j hj ↦ by
          rcases j with _ | i'; · exact le_sup_right
          · fin_cases i'; exacts [(hj rfl).elim, le_sup_left]
      change Disjoint A _
      rw [disjoint_iff_inf_le]
      rintro a ⟨haA, haBS⟩
      obtain ⟨b, hb, s, hs, rfl⟩ := Subgroup.mem_sup.mp (hle haBS)
      exact inv_eq_one.mp (habs (b * s)⁻¹ b s (A.inv_mem haA) hb hs (by
        calc (b * s)⁻¹ * b * s = (b * s)⁻¹ * (b * s) := by ac_rfl
          _ = 1 := by simp)).1
    · have hle : (⨆ (j : Option (Fin 2)) (_ : j ≠ some 1), Option.elim' S ![A, B] j) ≤ A ⊔ S :=
        iSup₂_le fun j hj ↦ by
          rcases j with _ | i'; · exact le_sup_right
          · fin_cases i'; exacts [le_sup_left, (hj rfl).elim]
      change Disjoint B _
      rw [disjoint_iff_inf_le]
      rintro b ⟨hbB, hbAS⟩
      obtain ⟨a, ha, s, hs, rfl⟩ := Subgroup.mem_sup.mp (hle hbAS)
      exact inv_eq_one.mp (habs a (a * s)⁻¹ s ha (B.inv_mem hbB) hs (by
        calc a * (a * s)⁻¹ * s = (a * s) * (a * s)⁻¹ := by ac_rfl
          _ = 1 := by simp)).2.1

/-- In a finite abelian $p$-group $G$, if two cyclic subgroups $A, B$ of order $\exp(G)$ are
disjoint, then $|\mathcal{X}_G(A, B)| = \varphi(|G : A|)$. -/
theorem natCard_commonComplements_pair_of_disjoint {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {A B : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B)
    (hA_exp : Nat.card A = Monoid.exponent G) (hB_exp : Nat.card B = Monoid.exponent G)
    (hd : Disjoint A B) :
    Nat.card (commonComplements ![A, B]) = Nat.totient A.index := by
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · have huniq : Unique ↥(commonComplements ![A, B]) :=
      { default := ⟨⊥, mem_commonComplements_iff.mpr fun i ↦ by
          rw [Subsingleton.elim (![A, B] i) ⊥]
          exact isComplement'_iff_disjoint_and_sup_eq_top.mpr
            ⟨disjoint_bot_left, Subsingleton.elim _ _⟩⟩
        uniq := fun ⟨T, _⟩ ↦ Subtype.ext (Subsingleton.elim _ _) }
    rw [Nat.card_unique, index_eq_one_of_subsingleton A, Nat.totient_one]
  · obtain ⟨H, hAH⟩ := exists_isComplement'_of_isCyclic_card_eq_exponent hA hA_exp
    let π : G →* H := hAH.symm.QuotientMulEquiv.toMonoidHom.comp (QuotientGroup.mk' A)
    have hker : π.ker = A := by
      ext g
      simp only [π, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        EmbeddingLike.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    have hπH : ∀ h : H, π (h : G) = h := fun h ↦
      (hAH.symm.QuotientMulEquiv).eq_symm_apply.mp rfl
    let B' : Subgroup H := B.map π
    have hB_inj : Function.Injective (π.comp B.subtype) := (injective_iff_map_eq_one _).mpr
      fun b hb ↦ Subtype.ext (hd.le_bot ⟨hker ▸ hb, b.2⟩)
    let eBB' : B ≃* B' := MulEquiv.ofBijective ((π.comp B.subtype).codRestrict B' fun b ↦
      ⟨b.1, b.2, rfl⟩) ⟨fun _ _ h ↦ hB_inj (congrArg Subtype.val h),
        fun ⟨_, b, hb, rfl⟩ ↦ ⟨⟨b, hb⟩, rfl⟩⟩
    have hB'_cyc : IsCyclic B' := isCyclic_of_surjective eBB'.toMonoidHom eBB'.surjective
    have hB'_card : Nat.card B' = Monoid.exponent G := by
      rw [← Nat.card_congr eBB'.toEquiv, hB_exp]
    have hB'_exp : Nat.card B' = Monoid.exponent H := by
      refine Nat.dvd_antisymm ?_
        (hB'_card ▸ Monoid.exponent_dvd_of_monoidHom H.subtype H.subtype_injective)
      rw [← IsCyclic.exponent_eq_card (α := B')]
      exact Monoid.exponent_dvd_of_monoidHom B'.subtype B'.subtype_injective
    obtain ⟨S', hBS'⟩ := exists_isComplement'_of_isCyclic_card_eq_exponent hB'_cyc hB'_exp
    let S : Subgroup G := S'.map H.subtype
    have h_abs : ∀ a b s : G, a ∈ A → b ∈ B → s ∈ S → a * b * s = 1 → a = 1 ∧ b = 1 ∧ s = 1 := by
      rintro a b _ ha hb ⟨s', hs', rfl⟩ habs
      have hπ1 : π (a * b * (s' : G)) = 1 := by
        rw [show a * b * (s' : G) = 1 from habs, map_one]
      have ha1 : π a = 1 := MonoidHom.mem_ker.mp (hker ▸ ha)
      rw [map_mul, map_mul, ha1, one_mul, hπH s'] at hπ1
      have hs'1 : s' = 1 := hBS'.disjoint.le_bot
        ⟨eq_inv_of_mul_eq_one_right hπ1 ▸ B'.inv_mem ⟨b, hb, rfl⟩, hs'⟩
      have hbker : b ∈ A := hker ▸ MonoidHom.mem_ker.mpr (by simpa [hs'1] using hπ1)
      have hb1 : b = 1 := hd.le_bot ⟨hbker, hb⟩
      exact ⟨by simpa [hb1, hs'1] using habs, hb1, by simp [hs'1]⟩
    have h_sup : (⨆ i : Fin 2, ![A, B] i) ⊔ S = ⊤ := by
      rw [eq_top_iff]
      intro g _
      obtain ⟨a₁, ha₁, h, hh, rfl⟩ := Subgroup.mem_sup.mp (hAH.sup_eq_top ▸ Subgroup.mem_top g)
      obtain ⟨_, ⟨b, hb, rfl⟩, s', hs', hbs'⟩ :=
        Subgroup.mem_sup.mp (hBS'.sup_eq_top ▸ Subgroup.mem_top (⟨h, hh⟩ : H))
      have ha₂ : b * (π b : G)⁻¹ ∈ A := by
        rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hπH (π b), mul_inv_cancel]
      have hsup_AB : (⨆ i : Fin 2, ![A, B] i) = A ⊔ B :=
        le_antisymm (iSup_le fun i ↦ by fin_cases i <;> [exact le_sup_left; exact le_sup_right])
          (sup_le (le_iSup (fun k : Fin 2 ↦ ![A, B] k) 0)
            (le_iSup (fun k : Fin 2 ↦ ![A, B] k) 1))
      have hdecomp : a₁ * h = (a₁ * (b * (π b : G)⁻¹)⁻¹) * b * (s' : G) := by
        rw [show h = (π b : G) * (s' : G) from congrArg Subtype.val hbs'.symm]
        calc a₁ * ((π b : G) * (s' : G))
            = a₁ * ((b * (π b : G)⁻¹)⁻¹ * b) * (s' : G) := by
                rw [mul_inv_rev, inv_inv, mul_assoc (π b : G), inv_mul_cancel, mul_one, mul_assoc]
          _ = a₁ * (b * (π b : G)⁻¹)⁻¹ * b * (s' : G) := by ac_rfl
      rw [hsup_AB, hdecomp]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mul_mem _
        (Subgroup.mem_sup_left (A.mul_mem ha₁ (A.inv_mem ha₂))) (Subgroup.mem_sup_right hb)))
        (Subgroup.mem_sup_right ⟨s', hs', rfl⟩)
    have hcor := natCard_commonComplements_of_isCyclic_iSupIndep (0 : Fin 2) ![A, B] S
      (iSupIndep_option_finTwo A B S h_abs) h_sup (fun i ↦ by fin_cases i <;> assumption)
      (n := Monoid.exponent G) (fun i ↦ by fin_cases i <;> assumption)
    have hS_gamma : gammaSubgroup S (Monoid.exponent G : ℤ) = ⊤ :=
      gammaSubgroup_eq_top_of_exponent_dvd
        (Monoid.exponent_dvd_of_monoidHom S.subtype S.subtype_injective)
    rw [hcor, Fintype.card_fin, show (2 : ℕ) - 1 = 1 from rfl, pow_one, hS_gamma,
      Subgroup.card_top]
    have hS_card : Nat.card S = Nat.card S' :=
      (Nat.card_congr (S'.equivMapOfInjective H.subtype H.subtype_injective).toEquiv).symm
    have hH_idx : Nat.card H = A.index := by
      have h := hAH.card_mul_card
      rw [← A.card_mul_index] at h
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h
    have hidx_eq : Monoid.exponent G * Nat.card S = A.index := by
      rw [hS_card, ← hB'_card, hBS'.card_mul_card, hH_idx]
    have hp_fact : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, ha⟩ := hG.exists_exponent_eq_pow
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero] at ha
      exact not_subsingleton G ⟨fun x y ↦
        (show x = 1 by simpa [ha] using Monoid.pow_exponent_eq_one x).trans
          (show y = 1 by simpa [ha] using Monoid.pow_exponent_eq_one y).symm⟩
    obtain ⟨b, hb⟩ := (hG.to_subgroup S).exists_card_eq
    rw [← hidx_eq, ha, hb, ← pow_add, Nat.totient_prime_pow hp ha_pos,
      Nat.totient_prime_pow hp (by omega : 0 < a + b),
      show a + b - 1 = a - 1 + b by omega, pow_add]
    ring

/-- Exact formula for $|\mathcal{X}_G(A, B)|$ when $A, B$ are cyclic subgroups of maximal order
in a finite abelian $p$-group $G$. -/
theorem natCard_commonComplements_pair_of_isPGroup_isCyclic_eq_exponent
    {G : Type*} [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    {A B : Subgroup G} (hA : IsCyclic A) (hB : IsCyclic B)
    (hA_exp : Nat.card A = Monoid.exponent G) (hB_exp : Nat.card B = Monoid.exponent G) :
    Nat.card (commonComplements ![A, B]) =
      @ite _ (Disjoint A B) (Classical.propDecidable _) (Nat.totient A.index) A.index := by
  by_cases hd : Disjoint A B
  · simp [hd, natCard_commonComplements_pair_of_disjoint hp hG hA hB hA_exp hB_exp hd]
  · simp [hd, natCard_commonComplements_pair_of_not_disjoint hp hG hA hB hA_exp hB_exp hd]

end PairPGroup

/-! ### Universal proportion bounds (L509–L553) -/

section Proportion

/-- In any finite abelian group $G$, a cyclic subgroup $A$ of order $\exp(G)$ has exactly
$|G : A|$ complements. -/
theorem natCard_complement_of_isCyclic_eq_exponent {G : Type*} [CommGroup G] [Finite G]
    {A : Subgroup G} (hA : IsCyclic A) (hA_exp : Nat.card A = Monoid.exponent G) :
    Nat.card {H : Subgroup G // A.IsComplement' H} = A.index := by
  have hcomp := exists_isComplement'_of_isCyclic_card_eq_exponent hA hA_exp
  rw [natCard_complement_of_isCyclic hcomp hA,
    gammaSubgroup_eq_top_of_exponent_dvd (hA_exp ▸ exponent_quotient_dvd A),
    Subgroup.card_top, Subgroup.index_eq_card]

private theorem isCyclic_subgroupOf_and_card_eq_exponent {G : Type*} [CommGroup G] [Finite G]
    {A : Subgroup G} (hA : IsCyclic A) (hA_exp : Nat.card A = Monoid.exponent G)
    (p : (Nat.card G).primeFactors) :
    IsCyclic (A.subgroupOf (CommGroup.primaryComponent G p.1)) ∧
      Nat.card (A.subgroupOf (CommGroup.primaryComponent G p.1)) =
        Monoid.exponent (CommGroup.primaryComponent G p.1) := by
  let Gp := CommGroup.primaryComponent G p.1
  let Ap := A.subgroupOf Gp
  have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
  let f : Ap →* A :=
    { toFun := fun x ↦ ⟨(x : Gp), Subgroup.mem_subgroupOf.mp x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hAp_cyc : IsCyclic Ap := isCyclic_of_injective f fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun a : A ↦ ((a : G))) h))
  refine ⟨hAp_cyc, Nat.dvd_antisymm ?_ ?_⟩
  · rw [← IsCyclic.exponent_eq_card (α := Ap)]
    exact Monoid.exponent_dvd_of_monoidHom Ap.subtype Ap.subtype_injective
  · have hdvd_G : Monoid.exponent Gp ∣ Nat.card A :=
      hA_exp ▸ Monoid.exponent_dvd_of_monoidHom Gp.subtype Gp.subtype_injective
    rw [natCard_eq_prod_natCard_subgroupOf_primaryComponent A,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)] at hdvd_G
    have hexp_pow : Monoid.exponent Gp ∣ p.1 ^ (Nat.card G).factorization p.1 :=
      natCard_primaryComponent G hp ▸ Group.exponent_dvd_nat_card
    have hcop : Nat.Coprime (Monoid.exponent Gp)
        (∏ q ∈ Finset.univ.erase p,
          Nat.card (A.subgroupOf (CommGroup.primaryComponent G q.1))) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hq' : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
      have hdvd_q : Nat.card (A.subgroupOf (CommGroup.primaryComponent G q.1)) ∣
          q.1 ^ (Nat.card G).factorization q.1 :=
        natCard_primaryComponent G hq' ▸ Subgroup.card_subgroup_dvd_card _
      have hcop_pq := (Nat.coprime_primes hp hq').mpr
        (Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hq).1.symm)
      exact ((hcop_pq.pow _ _).coprime_dvd_left hexp_pow).coprime_dvd_right hdvd_q
    exact hcop.dvd_of_dvd_mul_right hdvd_G

private theorem isPGroup_primaryComponent {G : Type*} [CommGroup G] (p : ℕ) :
    IsPGroup p (CommGroup.primaryComponent G p) := fun x ↦
  let ⟨k, hk⟩ := CommGroup.mem_primaryComponent.mp x.2; ⟨k, Subtype.ext hk⟩

private theorem totient_prod_of_pairwise_coprime {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (h : Pairwise fun i j ↦ Nat.Coprime (f i) (f j)) :
    Nat.totient (∏ i ∈ s, f i) = ∏ i ∈ s, Nat.totient (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Nat.totient_mul, ih]
    exact Nat.Coprime.prod_right fun j hj ↦ h fun haj ↦ has (haj ▸ hj)

/-- For any two cyclic subgroups $A, B$ of maximal order $\exp(G)$ in a finite abelian group $G$,
$|\mathcal{X}_G(A, B)| \ge \varphi(|G : A|)$. -/
theorem totient_index_le_natCard_commonComplements_pair {G : Type*} [CommGroup G] [Finite G]
    {A B : Subgroup G} (hA : IsCyclic A) (hB : IsCyclic B)
    (hA_exp : Nat.card A = Monoid.exponent G) (hB_exp : Nat.card B = Monoid.exponent G) :
    Nat.totient A.index ≤ Nat.card (commonComplements ![A, B]) := by
  rw [Nat.card_congr (commonComplementsPrimaryEquiv ![A, B]), Nat.card_pi]
  have hle : ∀ p : (Nat.card G).primeFactors,
      Nat.totient (A.subgroupOf (CommGroup.primaryComponent G p.1)).index ≤
        Nat.card (commonComplements
          (fun i ↦ (![A, B] i).subgroupOf (CommGroup.primaryComponent G p.1))) := fun p ↦ by
    have hfun : (fun i : Fin 2 ↦ (![A, B] i).subgroupOf (CommGroup.primaryComponent G p.1)) =
        ![A.subgroupOf (CommGroup.primaryComponent G p.1),
          B.subgroupOf (CommGroup.primaryComponent G p.1)] := by
      ext i x; fin_cases i <;> rfl
    rw [hfun]
    have ⟨hAp_cyc, hAp_exp⟩ := isCyclic_subgroupOf_and_card_eq_exponent hA hA_exp p
    have ⟨hBp_cyc, hBp_exp⟩ := isCyclic_subgroupOf_and_card_eq_exponent hB hB_exp p
    rw [natCard_commonComplements_pair_of_isPGroup_isCyclic_eq_exponent
      (Nat.prime_of_mem_primeFactors p.2) (isPGroup_primaryComponent p.1)
      hAp_cyc hBp_cyc hAp_exp hBp_exp]
    split_ifs <;> [exact le_rfl; exact Nat.totient_le _]
  have hprod_idx :
      ∏ p : (Nat.card G).primeFactors,
        (A.subgroupOf (CommGroup.primaryComponent G p.1)).index = A.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := A))
    have hG_prod : ∏ p : (Nat.card G).primeFactors,
        Nat.card (CommGroup.primaryComponent G p.1) = Nat.card G := by
      rw [← Nat.card_pi]
      exact Nat.card_congr (primaryComponentMulEquiv G).toEquiv
    calc (∏ p : (Nat.card G).primeFactors,
            (A.subgroupOf (CommGroup.primaryComponent G p.1)).index) * Nat.card A
        = (∏ p : (Nat.card G).primeFactors,
            (A.subgroupOf (CommGroup.primaryComponent G p.1)).index) *
          (∏ p : (Nat.card G).primeFactors,
            Nat.card (A.subgroupOf (CommGroup.primaryComponent G p.1))) := by
            rw [natCard_eq_prod_natCard_subgroupOf_primaryComponent A]
      _ = ∏ p : (Nat.card G).primeFactors, Nat.card (CommGroup.primaryComponent G p.1) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun p _ ↦ Subgroup.index_mul_card _
      _ = Nat.card G := hG_prod
      _ = A.index * Nat.card A := (Subgroup.index_mul_card A).symm
  have hcop : Pairwise fun p q : (Nat.card G).primeFactors ↦
      Nat.Coprime (A.subgroupOf (CommGroup.primaryComponent G p.1)).index
        (A.subgroupOf (CommGroup.primaryComponent G q.1)).index := fun p q hpq ↦ by
    have hp := Nat.prime_of_mem_primeFactors p.2; have hq := Nat.prime_of_mem_primeFactors q.2
    have hpi := natCard_primaryComponent G hp ▸ Subgroup.index_dvd_card
      (A.subgroupOf (CommGroup.primaryComponent G p.1))
    have hqi := natCard_primaryComponent G hq ▸ Subgroup.index_dvd_card
      (A.subgroupOf (CommGroup.primaryComponent G q.1))
    exact (((Nat.coprime_primes hp hq).mpr (Subtype.coe_ne_coe.mpr hpq)).pow _ _
      |>.coprime_dvd_left hpi).coprime_dvd_right hqi
  calc Nat.totient A.index
      = Nat.totient (∏ p : (Nat.card G).primeFactors,
          (A.subgroupOf (CommGroup.primaryComponent G p.1)).index) := by rw [hprod_idx]
    _ = ∏ p : (Nat.card G).primeFactors,
          Nat.totient (A.subgroupOf (CommGroup.primaryComponent G p.1)).index :=
          totient_prod_of_pairwise_coprime hcop
    _ ≤ ∏ p : (Nat.card G).primeFactors, Nat.card (commonComplements
          (fun i ↦ (![A, B] i).subgroupOf (CommGroup.primaryComponent G p.1))) :=
          Finset.prod_le_prod fun p _ ↦ hle p

/-- The proportion of complements of $A$ that also complement $B$ is at least $\varphi(s)/s$,
where $s = |G : A|$. -/
theorem totient_div_index_le_commonComplement_proportion {G : Type*} [CommGroup G] [Finite G]
    {A B : Subgroup G} (hA : IsCyclic A) (hB : IsCyclic B)
    (hA_exp : Nat.card A = Monoid.exponent G) (hB_exp : Nat.card B = Monoid.exponent G) :
    (Nat.totient A.index : ℝ) / (A.index : ℝ) ≤
      (Nat.card (commonComplements ![A, B]) : ℝ) /
        (Nat.card {H : Subgroup G // A.IsComplement' H} : ℝ) := by
  rw [natCard_complement_of_isCyclic_eq_exponent hA hA_exp]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (totient_index_le_natCard_commonComplements_pair hA hB hA_exp hB_exp))
    (Nat.cast_nonneg _)

/-- When $s = |G : A| = p^a$ is a prime power, the proportion of common complements of $A$ and $B$
is at least $1 - 1/p$. -/
theorem one_sub_inv_le_commonComplement_proportion {G : Type*} [CommGroup G] [Finite G]
    {A B : Subgroup G} (hA : IsCyclic A) (hB : IsCyclic B)
    (hA_exp : Nat.card A = Monoid.exponent G) (hB_exp : Nat.card B = Monoid.exponent G)
    {p a : ℕ} (hp : p.Prime) (hidx : A.index = p ^ a) :
    1 - 1 / (p : ℝ) ≤
      (Nat.card (commonComplements ![A, B]) : ℝ) /
        (Nat.card {H : Subgroup G // A.IsComplement' H} : ℝ) := by
  have h1 : 1 - 1 / (p : ℝ) ≤ (Nat.totient A.index : ℝ) / (A.index : ℝ) := by
    rw [hidx]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [pow_zero, Nat.totient_one, Nat.cast_one, div_one]
      exact sub_le_self 1 (by positivity)
    · rw [Nat.totient_prime_pow hp ha]
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have hpow_ne : (p : ℝ) ^ (a - 1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
      have hpow_eq : (p : ℝ) ^ a = (p : ℝ) ^ (a - 1) * (p : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pred hp.pos, Nat.cast_pow, hpow_eq]
      field_simp [hpow_ne, hp_pos.ne']; exact le_rfl
  exact h1.trans (totient_div_index_le_commonComplement_proportion hA hB hA_exp hB_exp)

end Proportion

/-! ### Quantitative lower bounds -/

section LowerBound

private theorem index_eq_of_card_eq {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (h : Nat.card A = Nat.card B) : A.index = B.index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := A))
  calc A.index * Nat.card A = Nat.card G := Subgroup.index_mul_card A
    _ = B.index * Nat.card B := (Subgroup.index_mul_card B).symm
    _ = B.index * Nat.card A := by rw [h]

private theorem card_filter_coe_eq {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] : (Finset.univ.filter (· ∈ S)).card = Nat.card S := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)

private theorem lowerBound_step {G : Type*} [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) {ι : Type*} (i₀ i₁ : ι) (A : ι → Subgroup G)
    (hcyc : ∀ i, IsCyclic (A i)) (hexp : ∀ i, Nat.card (A i) = Monoid.exponent G)
    (hi₁ : (A i₁).ohm p 1 ≠ (A i₀).ohm p 1) :
    (Nat.card (commonComplements fun i : {i : ι // (A i).ohm p 1 ≠ (A i₀).ohm p 1} ↦ A i.1) : ℤ) +
      Nat.totient (A i₀).index ≤ (A i₀).index + Nat.card (commonComplements A) ∧
      (p : ℤ) * Nat.totient (A i₀).index = ((A i₀).index : ℤ) * ((p : ℤ) - 1) := by
  classical
  let ι₁ := {i : ι // (A i).ohm p 1 ≠ (A i₀).ohm p 1}
  let j₁ : ι₁ := ⟨i₁, hi₁⟩
  have hj₁_idx : (A j₁.1).index = (A i₀).index :=
    index_eq_of_card_eq ((hexp j₁.1).trans (hexp i₀).symm)
  have hdisj_j1_0 : Disjoint (A j₁.1) (A i₀) := by
    by_contra hnd
    exact hi₁ (ohm_one_eq_of_not_disjoint_isCyclic_pGroup hp hG (hcyc i₁) (hcyc i₀) hnd)
  have hs_gt1 : 1 < (A i₀).index := by
    by_contra hs1
    have hs_eq1 : (A i₀).index = 1 := by have := (A i₀).index_pos; omega
    have hAi1_eq : A i₁ = A i₀ := Subgroup.eq_of_le_of_card_ge
      ((Subgroup.index_eq_one.mp hs_eq1) ▸ le_top) (by rw [hexp i₁, hexp i₀])
    exact hi₁ (by rw [hAi1_eq])
  have hp_fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := hG.index (A i₀)
  have ha_pos : 0 < a := by
    by_contra h0; have ha0 : a = 0 := by omega
    rw [ha0, pow_zero] at ha
    exact hs_gt1.ne' ha
  have htot_mul : (p : ℤ) * Nat.totient (A i₀).index = ((A i₀).index : ℤ) * ((p : ℤ) - 1) := by
    have hnat : p * Nat.totient (A i₀).index = (A i₀).index * (p - 1) := by
      rw [ha, Nat.totient_prime_pow hp ha_pos, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha_pos]
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Int.ofNat_sub hp.pos
    simpa [Nat.cast_mul, hp1] using congrArg (Nat.cast (R := ℤ)) hnat
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let X₁ := Finset.univ.filter fun H : Subgroup G ↦ H ∈ commonComplements (fun i : ι₁ ↦ A i.1)
  let X₂ := Finset.univ.filter fun H : Subgroup G ↦ (A i₀).IsComplement' H
  let Xj1 := Finset.univ.filter fun H : Subgroup G ↦ (A j₁.1).IsComplement' H
  let X := Finset.univ.filter fun H : Subgroup G ↦ H ∈ commonComplements A
  have hX_inter : X = X₁ ∩ X₂ := by
    ext H
    simp only [X, X₁, X₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_commonComplements_iff]
    refine ⟨fun hH ↦ ⟨fun i ↦ hH i.1, hH i₀⟩, fun ⟨hH₁, hH₀⟩ i ↦ ?_⟩
    by_cases hi : (A i).ohm p 1 = (A i₀).ohm p 1
    · exact isComplement'_of_ohm_one_le hp hG ((hexp i₀).trans (hexp i).symm)
        (hi ▸ Subgroup.ohm_le_self) hH₀
    · exact hH₁ ⟨i, hi⟩
  have hX₁_sub : X₁ ⊆ Xj1 := fun H hH ↦ by
    simp only [X₁, Xj1, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_commonComplements_iff] at hH ⊢
    exact hH j₁
  have hXj1_inter : Xj1 ∩ X₂ =
      Finset.univ.filter fun H ↦ H ∈ commonComplements ![A j₁.1, A i₀] := by
    ext H
    simp only [Xj1, X₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_commonComplements_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcard_Xj1 : Xj1.card = (A i₀).index := by
    rw [← Nat.card_eq_finsetCard, ← hj₁_idx,
      ← natCard_complement_of_isCyclic_eq_exponent (hcyc j₁.1) (hexp j₁.1)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ by simp [Xj1])
  have hcard_inter : (Xj1 ∩ X₂).card = Nat.totient (A i₀).index := by
    rw [hXj1_inter, card_filter_coe_eq, ← hj₁_idx,
      natCard_commonComplements_pair_of_disjoint hp hG (hcyc j₁.1) (hcyc i₀)
        (hexp j₁.1) (hexp i₀) hdisj_j1_0]
  have h_ie1 := Finset.card_union_add_card_inter X₁ X₂
  have h_ie2 := Finset.card_union_add_card_inter Xj1 X₂
  have h_union_le : (X₁ ∪ X₂).card ≤ (Xj1 ∪ X₂).card :=
    Finset.card_le_card (Finset.union_subset_union_left hX₁_sub)
  have h_ineq_int : (X₁.card : ℤ) + ((Xj1 ∩ X₂).card : ℤ) ≤
      (Xj1.card : ℤ) + ((X₁ ∩ X₂).card : ℤ) := by
    exact_mod_cast (show X₁.card + (Xj1 ∩ X₂).card ≤ Xj1.card + (X₁ ∩ X₂).card by omega)
  rw [show X₁.card = Nat.card (commonComplements fun i : ι₁ ↦ A i.1) from card_filter_coe_eq _,
    hcard_Xj1, hcard_inter, ← hX_inter,
    show X.card = Nat.card (commonComplements A) from card_filter_coe_eq _] at h_ineq_int
  exact ⟨h_ineq_int, htot_mul⟩

private theorem lowerBound_int_aux {G : Type*} [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) :
    ∀ (k : ℕ) {ι : Type*} [Finite ι] [Nonempty ι] (i₀ : ι) (A : ι → Subgroup G),
      (∀ i, IsCyclic (A i)) → (∀ i, Nat.card (A i) = Monoid.exponent G) →
      Nat.card (Set.range fun i ↦ (A i).ohm p 1) = k →
      ((A i₀).index : ℤ) * ((p : ℤ) + 1 - k) ≤ (p : ℤ) * Nat.card (commonComplements A) := by
  classical
  intro k
  induction k with
  | zero =>
    intro ι _ _ i₀ A _ _ hk
    have hpos : 0 < Nat.card (Set.range fun i ↦ (A i).ohm p 1) :=
      Nat.card_pos_iff.mpr ⟨⟨_, i₀, rfl⟩, Set.finite_coe_iff.mpr (Set.finite_range _)⟩
    omega
  | succ m ih =>
    intro ι _ hne i₀ A hcyc hexp hk
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rcases subsingleton_or_nontrivial G with hsub | hnt
      · have huniq : Unique ↥(commonComplements A) :=
          { default := ⟨⊥, mem_commonComplements_iff.mpr fun i ↦ by
              rw [Subsingleton.elim (A i) ⊥]
              exact isComplement'_iff_disjoint_and_sup_eq_top.mpr
                ⟨disjoint_bot_left, Subsingleton.elim _ _⟩⟩
            uniq := fun ⟨T, _⟩ ↦ Subtype.ext (Subsingleton.elim _ _) }
        rw [Nat.card_unique, index_eq_one_of_subsingleton (A i₀)]; simp
      · have : Finite ↥(Set.range fun i ↦ (A i).ohm p 1) :=
          Set.finite_coe_iff.mpr (Set.finite_range _)
        have hrange_sub : Subsingleton (Set.range fun i ↦ (A i).ohm p 1) :=
          Finite.card_le_one_iff_subsingleton.mp (by omega)
        have hohm_eq : ∀ i, (A i).ohm p 1 = (A i₀).ohm p 1 := fun i ↦ congrArg Subtype.val
          (Subsingleton.elim (⟨(A i).ohm p 1, i, rfl⟩ : Set.range fun j ↦ (A j).ohm p 1)
            (⟨(A i₀).ohm p 1, i₀, rfl⟩ : Set.range fun j ↦ (A j).ohm p 1))
        have heq_cc : ↥(commonComplements A) ≃ {H : Subgroup G // (A i₀).IsComplement' H} :=
          ⟨fun ⟨H, hH⟩ ↦ ⟨H, (mem_commonComplements_iff.mp hH) i₀⟩,
            fun ⟨H, hH0⟩ ↦ ⟨H, mem_commonComplements_iff.mpr fun i ↦
              isComplement'_of_ohm_one_le hp hG ((hexp i₀).trans (hexp i).symm)
                (hohm_eq i ▸ Subgroup.ohm_le_self) hH0⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Nat.card_congr heq_cc,
          natCard_complement_of_isCyclic_eq_exponent (hcyc i₀) (hexp i₀)]
        change ((A i₀).index : ℤ) * ((p : ℤ) + 1 - 1) ≤ (p : ℤ) * ((A i₀).index : ℤ)
        rw [add_sub_cancel_right, mul_comm]
    · have hex_ne : ∃ i₁ : ι, (A i₁).ohm p 1 ≠ (A i₀).ohm p 1 := by
        by_contra hall; push Not at hall
        have : Finite ↥(Set.range fun i ↦ (A i).ohm p 1) :=
          Set.finite_coe_iff.mpr (Set.finite_range _)
        have hsub : Subsingleton (Set.range fun i ↦ (A i).ohm p 1) :=
          ⟨fun x y ↦ Subtype.ext <| by
            obtain ⟨i, hi⟩ := x.2; obtain ⟨j, hj⟩ := y.2
            exact hi.symm.trans ((hall i).trans (hall j).symm |>.trans hj)⟩
        have hcard1 := Finite.card_le_one_iff_subsingleton.mpr hsub
        omega
      obtain ⟨i₁, hi₁⟩ := hex_ne
      let ι₁ := {i : ι // (A i).ohm p 1 ≠ (A i₀).ohm p 1}
      let j₁ : ι₁ := ⟨i₁, hi₁⟩
      have : Nonempty ι₁ := ⟨j₁⟩
      have hk₁ : Nat.card (Set.range fun i : ι₁ ↦ (A i.1).ohm p 1) = m := by
        have hset : (Set.range fun i : ι₁ ↦ (A i.1).ohm p 1) =
            (Set.range fun i ↦ (A i).ohm p 1) \ {(A i₀).ohm p 1} := by
          ext K; simp only [Set.mem_range, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
          · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨⟨i, hi⟩, rfl⟩
        rw [Nat.card_coe_set_eq, hset,
          Set.ncard_sdiff_singleton_of_mem (s := Set.range fun i ↦ (A i).ohm p 1) ⟨i₀, rfl⟩,
          ← Nat.card_coe_set_eq, hk, Nat.add_sub_cancel]
      have hIH := ih (ι := ι₁) j₁ (fun i : ι₁ ↦ A i.1) (fun i ↦ hcyc i.1)
        (fun i ↦ hexp i.1) hk₁
      rw [index_eq_of_card_eq ((hexp j₁.1).trans (hexp i₀).symm)] at hIH
      obtain ⟨h_ineq_int, htot_mul⟩ := lowerBound_step hp hG i₀ i₁ A hcyc hexp hi₁
      have h_scaled : (p : ℤ) * (Nat.card (commonComplements fun i : ι₁ ↦ A i.1) : ℤ) +
          (p : ℤ) * (Nat.totient (A i₀).index : ℤ) ≤
          (p : ℤ) * ((A i₀).index : ℤ) + (p : ℤ) * (Nat.card (commonComplements A) : ℤ) := by
        have hp_nonneg : (0 : ℤ) ≤ p := Int.natCast_nonneg p
        nlinarith
      have hm_cast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
      rw [hm_cast]
      linarith [hIH, htot_mul, h_scaled]

/-- Quantitative lower bound on the number of common complements of cyclic subgroups of maximal
order in a finite abelian $p$-group (integer cleared-denominator form):
$s (p + 1 - \omega) \le p \cdot |\mathcal{X}_G(A)|$. -/
theorem natCard_commonComplements_lowerBound_int {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {ι : Type*} [Finite ι] [Nonempty ι]
    (i₀ : ι) (A : ι → Subgroup G) (hcyc : ∀ i, IsCyclic (A i))
    (hexp : ∀ i, Nat.card (A i) = Monoid.exponent G) :
    ((A i₀).index : ℤ) * ((p : ℤ) + 1 - Nat.card (Set.range fun i ↦ (A i).ohm p 1)) ≤
      (p : ℤ) * Nat.card (commonComplements A) :=
  lowerBound_int_aux hp hG _ i₀ A hcyc hexp rfl

/-- Quantitative lower bound on the number of common complements of cyclic subgroups of maximal
order in a finite abelian $p$-group:
$|\mathcal{X}_G(A)| \ge s(1 - (\omega - 1)/p)$. -/
theorem natCard_commonComplements_lowerBound {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {ι : Type*} [Finite ι] [Nonempty ι]
    (i₀ : ι) (A : ι → Subgroup G) (hcyc : ∀ i, IsCyclic (A i))
    (hexp : ∀ i, Nat.card (A i) = Monoid.exponent G) :
    ((A i₀).index : ℝ) *
        (1 - ((Nat.card (Set.range fun i ↦ (A i).ohm p 1) : ℝ) - 1) / (p : ℝ)) ≤
      Nat.card (commonComplements A) := by
  have hint : (((A i₀).index : ℤ) * ((p : ℤ) + 1 - Nat.card (Set.range fun i ↦ (A i).ohm p 1)) :
      ℝ) ≤ ((p : ℤ) * Nat.card (commonComplements A) : ℝ) := by
    exact_mod_cast natCard_commonComplements_lowerBound_int hp hG i₀ A hcyc hexp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  push_cast at hint
  calc ((A i₀).index : ℝ) *
        (1 - ((Nat.card (Set.range fun i ↦ (A i).ohm p 1) : ℝ) - 1) / (p : ℝ))
      = ((A i₀).index : ℝ) * ((p : ℝ) + 1 - Nat.card (Set.range fun i ↦ (A i).ohm p 1)) /
          (p : ℝ) := by field_simp [hp_pos.ne']; ring
    _ ≤ Nat.card (commonComplements A) := by
        rw [div_le_iff₀ hp_pos, mul_comm (Nat.card (commonComplements A) : ℝ) (p : ℝ)]
        exact hint

/-- Corollary of `natCard_commonComplements_lowerBound_int` using $|\iota|$ in place of $\omega$
(integer cleared-denominator form). -/
theorem natCard_commonComplements_lowerBound_card_int {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {ι : Type*} [Finite ι] [Nonempty ι]
    (i₀ : ι) (A : ι → Subgroup G) (hcyc : ∀ i, IsCyclic (A i))
    (hexp : ∀ i, Nat.card (A i) = Monoid.exponent G) :
    ((A i₀).index : ℤ) * ((p : ℤ) + 1 - Nat.card ι) ≤
      (p : ℤ) * Nat.card (commonComplements A) := by
  have hle : Nat.card (Set.range fun i ↦ (A i).ohm p 1) ≤ Nat.card ι :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization (f := fun i ↦ (A i).ohm p 1))
      Set.rangeFactorization_surjective
  have hle' : ((p : ℤ) + 1 - Nat.card ι) ≤
      ((p : ℤ) + 1 - Nat.card (Set.range fun i ↦ (A i).ohm p 1)) := by omega
  exact le_trans (mul_le_mul_of_nonneg_left hle' (Int.natCast_nonneg _))
    (natCard_commonComplements_lowerBound_int hp hG i₀ A hcyc hexp)

/-- Corollary of `natCard_commonComplements_lowerBound` using $t = |\iota|$ in place of
$\omega$: $|\mathcal{X}_G(A)| \ge s(1 - (t - 1)/p)$. -/
theorem natCard_commonComplements_lowerBound_card {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) {ι : Type*} [Finite ι] [Nonempty ι]
    (i₀ : ι) (A : ι → Subgroup G) (hcyc : ∀ i, IsCyclic (A i))
    (hexp : ∀ i, Nat.card (A i) = Monoid.exponent G) :
    ((A i₀).index : ℝ) * (1 - ((Nat.card ι : ℝ) - 1) / (p : ℝ)) ≤
      Nat.card (commonComplements A) := by
  have hle : (Nat.card (Set.range fun i ↦ (A i).ohm p 1) : ℝ) ≤ (Nat.card ι : ℝ) :=
    Nat.cast_le.mpr (Nat.card_le_card_of_surjective
      (Set.rangeFactorization (f := fun i ↦ (A i).ohm p 1)) Set.rangeFactorization_surjective)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hdiv : ((Nat.card (Set.range fun i ↦ (A i).ohm p 1) : ℝ) - 1) / (p : ℝ) ≤
      ((Nat.card ι : ℝ) - 1) / (p : ℝ) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hle 1) hp_pos.le
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv 1) (Nat.cast_nonneg _))
    (natCard_commonComplements_lowerBound hp hG i₀ A hcyc hexp)

end LowerBound

end Papers.arxiv_2308_06559
