module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Eisworth, "Galvin’s conjecture and
   weakly precipitous ideals", arXiv:2307.07369, https://arxiv.org/abs/2307.07369, DOI:
   https://doi.org/10.1090/proc/17299. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.NormalIdeal
public import PaperLib.SetTheory.Cardinal.RamseyCardinal
public import PaperLib.SetTheory.Forcing.GenericUltrafilter
public import PaperLib.SetTheory.Forcing.WeaklyPrecipitousGame

import PaperLib.SetTheory.IteratedProperForcing.StrongReflection
import Papers.arxiv_2307_07369.BurkeStationary

/-!
# Ramsey Cardinals and Weakly Precipitous Normal Ideals on $\omega_1$

This module formalizes Subsection 3.2 (Theorem 3.5) of Todd Eisworth,
*Galvin's Conjecture and Weakly Precipitous Ideals* (`arXiv:2307.07369`): if there exists a Ramsey
cardinal, then the collection of all fine normal ideals on `ω₁` is everywhere weakly precipitous
(and in particular every fine normal ideal on `ω₁` is weakly precipitous).

## Main declarations

- `Papers.arxiv_2307_07369.isWeaklyPrecipitous_of_isFineNormal_aleph_one_of_exists_isRamsey`
- `Papers.arxiv_2307_07369.isEverywhereWeaklyPrecipitous_fineNormal_aleph_one_of_exists_isRamsey`

## Source correspondence

- `main.tex` Subsection 3.2:
  - `isWeaklyPrecipitous_of_isFineNormal_aleph_one_of_exists_isRamsey`
  - `isEverywhereWeaklyPrecipitous_fineNormal_aleph_one_of_exists_isRamsey`

## Formalization Notes

- None.
-/

@[expose] public section

open Cardinal Filter Forcing Order Set
open scoped ZFSet

universe u

namespace Papers.arxiv_2307_07369

open Ideal

section GeneralizedStationaryForcing

private lemma aleph_one_lt_of_isRamsey {lam : Cardinal.{u}} (hlam : lam.IsRamsey) :
    (ℵ₁ : Cardinal.{u}) < lam := by
  have hle : (ℵ₁ : Cardinal.{u}) ≤ lam := Cardinal.aleph_one_le_iff.mpr hlam.aleph0_lt
  exact hle.lt_of_ne fun heq ↦ (Cardinal.aleph_one_le_iff.mpr (Cardinal.cantor ℵ₀)).not_gt
    (heq ▸ hlam.isStrongLimit.2 hlam.aleph0_lt)

private lemma burkeTheta_lt_of_isRamsey {lam : Cardinal.{u}} (hlam : lam.IsRamsey) :
    burkeTheta.{u} < lam :=
  (Order.succ_le_of_lt (Cardinal.cantor _)).trans_lt
    (hlam.isStrongLimit.2 (hlam.isStrongLimit.2 (aleph_one_lt_of_isRamsey hlam)))

private noncomputable def inflateBurke (lam : Cardinal.{u})
    (J : Order.Ideal (Set OmegaOne.{u})) : Set (Set (V_ lam.ord : Set ZFSet.{u})) :=
  let B := (H_ burkeTheta.{u} : Set ZFSet.{u})
  let A := (V_ lam.ord : Set ZFSet.{u})
  {X : Set A |
    (∃ hcnt : {z : B | ∃ hV : z.1 ∈ V_ lam.ord, (⟨z.1, hV⟩ : A) ∈ X}.Countable,
      (⟨_, hcnt⟩ : Set.CountableSubset B) ∈ burkeStationary J) ∧
    #{x : A // x ∈ X ∧ x.1 ∈ lam.ord.toZFSet} = Cardinal.lift.{u + 1, u} lam}

private lemma isGenStationary_inflateBurke {lam : Cardinal.{u}} (hlam : lam.IsRamsey)
    {J : Order.Ideal (Set OmegaOne.{u})} (hJ : J.IsFineNormal) :
    Set.IsGenStationary (inflateBurke lam J) :=
  hlam.isCompletelyJonsson.2 burkeTheta.{u} aleph0_lt_burkeTheta
    (burkeTheta_lt_of_isRamsey hlam) isRegular_burkeTheta
    (burkeStationary J) (isStationary_burkeStationary hJ)

private lemma toZFSet_toOrdVal_mem_Vlam {lam : Cardinal.{u}} (hlam : lam.IsRamsey)
    (α : OmegaOne.{u}) : (toOrdVal α).toZFSet ∈ V_ lam.ord := by
  rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
  exact (toOrdVal_lt α).trans
    (Cardinal.ord_lt_ord.mpr (aleph_one_lt_burkeTheta.trans (burkeTheta_lt_of_isRamsey hlam)))

private noncomputable def encodeOrdV {lam : Cardinal.{u}} (hlam : lam.IsRamsey)
    (α : OmegaOne.{u}) : (V_ lam.ord : Set ZFSet.{u}) :=
  ⟨(toOrdVal α).toZFSet, toZFSet_toOrdVal_mem_Vlam hlam α⟩

private lemma encodeOrdV_injective {lam : Cardinal.{u}} (hlam : lam.IsRamsey) :
    Function.Injective (encodeOrdV hlam) := fun _ _ h ↦
  toOrdVal_injective (Ordinal.toZFSet_injective (congrArg Subtype.val h))

private noncomputable def projV {lam : Cardinal.{u}} (hlam : lam.IsRamsey)
    (X : Set (V_ lam.ord : Set ZFSet.{u})) : OmegaOne.{u} := by
  classical
  exact if hcnt : {α : OmegaOne.{u} | encodeOrdV hlam α ∈ X}.Countable then
    countableOmegaSup hcnt
  else omegaOneZero

private lemma projV_eq_projOmegaOne_of_mem_inflateBurke {lam : Cardinal.{u}} (hlam : lam.IsRamsey)
    {J : Order.Ideal (Set OmegaOne.{u})} {X : Set (V_ lam.ord : Set ZFSet.{u})}
    (hX : X ∈ inflateBurke lam J) :
    ∃ (hcnt : {z : (H_ burkeTheta.{u} : Set ZFSet.{u}) |
        ∃ hV : z.1 ∈ V_ lam.ord, (⟨z.1, hV⟩ : (V_ lam.ord : Set ZFSet.{u})) ∈ X}.Countable),
      (⟨_, hcnt⟩ : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u})) ∈ burkeStationary J ∧
      projV hlam X = projOmegaOne ⟨_, hcnt⟩ := by
  classical
  obtain ⟨⟨hcnt, hM⟩, _⟩ := hX
  have heq_set : {α : OmegaOne.{u} | encodeOrdV hlam α ∈ X} =
      {α : OmegaOne.{u} | encodeOrdH α ∈ (⟨_, hcnt⟩ : Set.CountableSubset _)} := by
    ext α; simp only [Set.mem_ofPred_eq, Set.CountableSubset.mem_mk, encodeOrdV, encodeOrdH_val]
    exact ⟨fun h ↦ ⟨toZFSet_toOrdVal_mem_Vlam hlam α, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hα_cnt : {α : OmegaOne.{u} | encodeOrdV hlam α ∈ X}.Countable := by
    rw [heq_set]; exact hcnt.preimage encodeOrdH_injective
  refine ⟨hcnt, hM, ?_⟩
  dsimp only [projV]; rw [dite_eq_left hα_cnt]; congr 1

private lemma exists_isGenClub_trace_subset_of_isClub {lam : Cardinal.{u}} (hlam : lam.IsRamsey)
    {𝒞 : Set (Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u}))}
    (h𝒞 : Set.CountableSubset.IsClub 𝒞) :
    ∃ 𝒢 : Set (Set (V_ lam.ord : Set ZFSet.{u})), Set.IsGenClub 𝒢 ∧
      ∀ (X : Set (V_ lam.ord : Set ZFSet.{u}))
        (hcnt : {z : (H_ burkeTheta.{u} : Set ZFSet.{u}) |
          ∃ hV : z.1 ∈ V_ lam.ord, (⟨z.1, hV⟩ : (V_ lam.ord : Set ZFSet.{u})) ∈ X}.Countable),
        X ∈ 𝒢 → (⟨_, hcnt⟩ : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u})) ∈ 𝒞 := by
  classical
  obtain ⟨hSkol, hSkol_sub⟩ := Set.CountableSubset.exists_skolemClosedSet_subset_of_isClub h𝒞
  let A_V := (V_ lam.ord : Set ZFSet.{u}); let B_H := (H_ burkeTheta.{u} : Set ZFSet.{u})
  have hB_sub_V : H_ burkeTheta.{u} ⊆ V_ lam.ord :=
    (ZFSet.hereditarilyLt_subset_vonNeumann_ord burkeTheta.{u}).trans
      (ZFSet.vonNeumann_subset_of_le (Cardinal.ord_le_ord.mpr (burkeTheta_lt_of_isRamsey hlam).le))
  let embB (z : B_H) : A_V := ⟨z.1, hB_sub_V z.2⟩
  let fallback : A_V := encodeOrdV hlam omegaOneZero
  let nthElem (u' : List B_H) (n : ℕ) : B_H :=
    if hne : (hSkol u' : Set B_H).Nonempty then
      have : Nonempty (hSkol u' : Set B_H) := hne.to_subtype
      have : Countable (hSkol u' : Set B_H) :=
        (Set.CountableSubset.countable_coe (hSkol u')).to_subtype
      let enumFn : ℕ → (hSkol u' : Set B_H) :=
        Classical.choose (exists_surjective_nat (hSkol u' : Set B_H))
      (enumFn n).1
    else encodeOrdH omegaOneZero
  have hnthElem_spec (u' : List B_H) (z : B_H) (hz : z ∈ hSkol u') :
      ∃ n : ℕ, nthElem u' n = z := by
    have hne : (hSkol u' : Set B_H).Nonempty := ⟨z, hz⟩
    have : Nonempty (hSkol u' : Set B_H) := hne.to_subtype
    have : Countable (hSkol u' : Set B_H) :=
      (Set.CountableSubset.countable_coe (hSkol u')).to_subtype
    obtain ⟨n, hn⟩ :=
      (Classical.choose_spec (exists_surjective_nat (hSkol u' : Set B_H))) ⟨z, hz⟩
    refine ⟨n, ?_⟩
    dsimp only [nthElem]; rw [dite_eq_left hne]; exact congrArg Subtype.val hn
  let F (n : ℕ) (u : List A_V) : A_V :=
    if h : ∀ x ∈ u, x.1 ∈ H_ burkeTheta.{u} then
      embB (nthElem (u.attach.map fun x ↦ ⟨x.1.1, h x.1 x.2⟩) n)
    else fallback
  have hlt1 : (1 : Ordinal.{u}) < (ℵ₁ : Cardinal.{u}).ord := by
    have h01 : ((1 : ℕ) : Ordinal.{u}) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 1
    rw [Nat.cast_one] at h01
    exact h01.trans (Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr aleph0_lt_aleph_one)
  have : Nontrivial A_V := ⟨⟨fallback, encodeOrdV hlam (mkOmegaOne hlt1), fun h ↦ by
    have heq := congrArg (fun x : A_V ↦ x.1.rank) h
    simp only [fallback, encodeOrdV, toOrdVal_omegaOneZero, toOrdVal_mkOmegaOne,
      Ordinal.rank_toZFSet] at heq
    exact zero_ne_one heq⟩⟩
  refine ⟨⋂ n : ℕ, Set.skolemClosureSets (F n),
    Set.countable_isGenClub_iInter fun n ↦ Set.isGenClub_skolemClosureSets (F n),
    fun X hcnt hX ↦ hSkol_sub fun u' hu' z hz ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hnthElem_spec u' z hz
  have hall_V : ∀ x ∈ u'.map embB, x ∈ X := by
    intro x hx; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact (hu' w hw).2
  have hall_H : ∀ x ∈ u'.map embB, x.1 ∈ H_ burkeTheta.{u} := by
    intro x hx; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx; exact w.2
  have hu'_eq : (u'.map embB).attach.map (fun x ↦ (⟨x.1.1, hall_H x.1 x.2⟩ : B_H)) = u' := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp [embB]
  have hFn := (Set.mem_iInter.mp hX n) (u'.map embB) hall_V
  dsimp only [F] at hFn; rw [dite_eq_left hall_H, hu'_eq] at hFn
  exact ⟨hB_sub_V (nthElem u' n).2, hFn⟩

private structure GenStatCond (J : Order.Ideal (Set OmegaOne.{u})) (lam : Cardinal.{u}) where
  carrier : Set (Set (V_ lam.ord : Set ZFSet.{u}))
  subset_top : carrier ⊆ inflateBurke lam J
  stationary : Set.IsGenStationary carrier

private instance instPreorderGenStatCond (J : Order.Ideal (Set OmegaOne.{u})) (lam : Cardinal.{u}) :
    Preorder (GenStatCond J lam) where
  le q p := q.carrier ⊆ p.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2

@[instance_reducible]
private noncomputable def genStatOrderTop {lam : Cardinal.{u}} (hlam : lam.IsRamsey)
    {J : Order.Ideal (Set OmegaOne.{u})} (hJ : J.IsFineNormal) :
    OrderTop (GenStatCond J lam) where
  top := ⟨inflateBurke lam J, Subset.rfl, isGenStationary_inflateBurke hlam hJ⟩
  le_top p := p.subset_top

private lemma not_isGenStationary_union_iff {A : Type*} {S₁ S₂ : Set (Set A)} :
    ¬ Set.IsGenStationary (S₁ ∪ S₂) ↔ ¬ Set.IsGenStationary S₁ ∧ ¬ Set.IsGenStationary S₂ := by
  simp only [Set.isGenStationary_iff_forall_isGenClub, not_forall, not_nonempty_iff_eq_empty]
  refine ⟨fun ⟨C, hC, hdisj⟩ ↦ ⟨⟨C, hC, ?_⟩, ⟨C, hC, ?_⟩⟩,
    fun ⟨⟨C₁, hC₁, h1⟩, ⟨C₂, hC₂, h2⟩⟩ ↦ ⟨C₁ ∩ C₂, hC₁.inter hC₂, ?_⟩⟩
  · ext X; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hX1 hXC; exact (Set.eq_empty_iff_forall_notMem.mp hdisj X) ⟨Or.inl hX1, hXC⟩
  · ext X; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hX2 hXC; exact (Set.eq_empty_iff_forall_notMem.mp hdisj X) ⟨Or.inr hX2, hXC⟩
  · ext X; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hX hXC1 hXC2
    rcases (mem_union _ _ _).mp hX with hX1 | hX2
    · exact (Set.eq_empty_iff_forall_notMem.mp h1 X) ⟨hX1, hXC1⟩
    · exact (Set.eq_empty_iff_forall_notMem.mp h2 X) ⟨hX2, hXC2⟩

private noncomputable def burkeRegularOpen {lam : Cardinal.{u}} (hlam : lam.IsRamsey)
    (J : Order.Ideal (Set OmegaOne.{u})) (A : Set OmegaOne.{u}) :
    RegularOpenAlgebra (GenStatCond J lam) where
  val := ⟨{p : GenStatCond J lam |
      ¬ Set.IsGenStationary {X ∈ p.carrier | projV hlam X ∉ A}},
    fun p q hqp hp hstat ↦ hp (hstat.mono fun X hX ↦ ⟨hqp hX.1, hX.2⟩)⟩
  property := by
    rw [LowerSet.isRegular_iff_forall]; intro p hdense; change ¬ Set.IsGenStationary _
    intro hstat
    let q : GenStatCond J lam :=
      ⟨{X ∈ p.carrier | projV hlam X ∉ A},
        Set.Subset.trans (fun _ hX ↦ hX.1) p.subset_top,
        hstat⟩
    obtain ⟨r, hrq, hr_in⟩ := hdense q (fun _ hX ↦ hX.1)
    change ¬ Set.IsGenStationary {X ∈ r.carrier | projV hlam X ∉ A} at hr_in
    have heq : {X ∈ r.carrier | projV hlam X ∉ A} = r.carrier :=
      Subset.antisymm (fun _ hX ↦ hX.1) fun X hX ↦ ⟨hX, (hrq hX).2⟩
    rw [heq] at hr_in
    exact hr_in r.stationary

private noncomputable def burkeGenericUltrafilter {lam : Cardinal.{u}} (hlam : lam.IsRamsey)
    (J : Order.Ideal (Set OmegaOne.{u})) :
    GenericUltrafilter (GenStatCond J lam) OmegaOne.{u} := by
  classical
  have : Nonempty (V_ lam.ord : Set ZFSet.{u}) := ⟨encodeOrdV hlam omegaOneZero⟩
  exact GenericUltrafilter.ofVal (burkeRegularOpen hlam J)
    (Heyting.Regular.coe_injective <| SetLike.ext fun p ↦ by
      change (¬ Set.IsGenStationary {X ∈ p.carrier | projV hlam X ∉ (∅ : Set OmegaOne.{u})}) ↔ False
      have heq : {X ∈ p.carrier | projV hlam X ∉ (∅ : Set OmegaOne.{u})} = p.carrier := by
        ext X; simp
      rw [heq]; exact iff_false_intro (not_not_intro p.stationary))
    (Heyting.Regular.coe_injective <| SetLike.ext fun p ↦ by
      change (¬ Set.IsGenStationary
          {X ∈ p.carrier | projV hlam X ∉ (Set.univ : Set OmegaOne.{u})}) ↔ True
      have heq : {X ∈ p.carrier | projV hlam X ∉ (Set.univ : Set OmegaOne.{u})} = ∅ := by
        ext X; simp
      rw [heq]; exact iff_true_intro Set.not_isGenStationary_empty)
    (fun A B ↦ Heyting.Regular.coe_injective <| SetLike.ext fun p ↦ by
      change (¬ Set.IsGenStationary {X ∈ p.carrier | projV hlam X ∉ A ∩ B}) ↔
        (¬ Set.IsGenStationary {X ∈ p.carrier | projV hlam X ∉ A}) ∧
          (¬ Set.IsGenStationary {X ∈ p.carrier | projV hlam X ∉ B})
      have heq : {X ∈ p.carrier | projV hlam X ∉ A ∩ B} =
          {X ∈ p.carrier | projV hlam X ∉ A} ∪ {X ∈ p.carrier | projV hlam X ∉ B} := by
        ext X; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_union]; tauto
      rw [heq]; exact not_isGenStationary_union_iff)
    (fun A ↦ Heyting.Regular.coe_injective <| SetLike.ext fun p ↦ by
      change (¬ Set.IsGenStationary {X ∈ p.carrier | projV hlam X ∉ Aᶜ}) ↔
        p ∈ ((burkeRegularOpen hlam J A : LowerSet (GenStatCond J lam))ᶜ)
      rw [LowerSet.mem_compl_iff_forall]
      have hcompl_eq : {X ∈ p.carrier | projV hlam X ∉ Aᶜ} =
          {X ∈ p.carrier | projV hlam X ∈ A} := by ext X; simp
      rw [hcompl_eq]
      refine ⟨fun hnot q hqp hq ↦ ?_, fun hall hstat ↦ ?_⟩
      · change ¬ Set.IsGenStationary {X ∈ q.carrier | projV hlam X ∉ A} at hq
        have hunion : q.carrier ⊆
            {X ∈ p.carrier | projV hlam X ∈ A} ∪ {X ∈ q.carrier | projV hlam X ∉ A} :=
          fun X hX ↦ if hXA : projV hlam X ∈ A then Or.inl ⟨hqp hX, hXA⟩ else Or.inr ⟨hX, hXA⟩
        have hnot_q : ¬ Set.IsGenStationary q.carrier := fun hqs ↦
          (not_isGenStationary_union_iff.mpr ⟨hnot, hq⟩) (hqs.mono hunion)
        exact hnot_q q.stationary
      · let q : GenStatCond J lam :=
          ⟨{X ∈ p.carrier | projV hlam X ∈ A},
            Set.Subset.trans (fun _ hX ↦ hX.1) p.subset_top,
            hstat⟩
        refine @hall q (fun _ hX ↦ hX.1) ?_
        change ¬ Set.IsGenStationary {X ∈ q.carrier | projV hlam X ∉ A}
        have hemp : {X ∈ q.carrier | projV hlam X ∉ A} = ∅ := by
          ext X
          simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
          intro hX; exact hX.2
        rw [hemp]; exact Set.not_isGenStationary_empty)

private lemma mem_hopelessIdeal_burkeGenericUltrafilter_iff {lam : Cardinal.{u}}
    (hlam : lam.IsRamsey) (J : Order.Ideal (Set OmegaOne.{u}))
    (p : GenStatCond J lam) (A : Set OmegaOne.{u}) :
    A ∈ (burkeGenericUltrafilter hlam J).hopelessIdeal p ↔
      ¬ Set.IsGenStationary {X ∈ p.carrier | projV hlam X ∈ A} := by
  rw [GenericUltrafilter.mem_hopelessIdeal_iff, GenericUltrafilter.forcesNotMem_iff_forcesMem_compl,
    GenericUltrafilter.forcesMem_iff]
  change toRegularOpen p ≤ burkeRegularOpen hlam J Aᶜ ↔ _
  rw [toRegularOpen_le_iff_mem]
  change (¬ Set.IsGenStationary {X ∈ p.carrier | projV hlam X ∉ Aᶜ}) ↔ _
  have heq : {X ∈ p.carrier | projV hlam X ∉ Aᶜ} =
      {X ∈ p.carrier | projV hlam X ∈ A} := by ext X; simp
  rw [heq]

private lemma burkeGenericUltrafilter_hopelessIdeal_top {lam : Cardinal.{u}}
    (hlam : lam.IsRamsey) {J : Order.Ideal (Set OmegaOne.{u})} (hJ : J.IsFineNormal) :
    let : OrderTop (GenStatCond J lam) := genStatOrderTop hlam hJ
    (burkeGenericUltrafilter hlam J).hopelessIdeal ⊤ = J := by
  let : OrderTop (GenStatCond J lam) := genStatOrderTop hlam hJ
  ext A
  change A ∈ (burkeGenericUltrafilter hlam J).hopelessIdeal ⊤ ↔ A ∈ J
  rw [mem_hopelessIdeal_burkeGenericUltrafilter_iff]
  change (¬ Set.IsGenStationary {X ∈ inflateBurke lam J | projV hlam X ∈ A}) ↔ A ∈ J
  refine ⟨fun hnot ↦ ?_, fun hAJ hstat ↦ ?_⟩
  · by_contra hA_pos
    have hstat_B := isStationary_burkeStationary_inter_preimage hJ hA_pos
    have hinf := hlam.isCompletelyJonsson.2 burkeTheta.{u} aleph0_lt_burkeTheta
      (burkeTheta_lt_of_isRamsey hlam) isRegular_burkeTheta
      {M ∈ burkeStationary J | projOmegaOne M ∈ A} hstat_B
    refine hnot (hinf.mono fun X hX ↦ ?_)
    obtain ⟨⟨hcnt, hM, hproj⟩, hcard⟩ := hX
    refine ⟨⟨⟨hcnt, hM⟩, hcard⟩, ?_⟩
    obtain ⟨hcnt', _, hproj_eq⟩ :=
      projV_eq_projOmegaOne_of_mem_inflateBurke hlam ⟨⟨hcnt, hM⟩, hcard⟩
    have hsub_eq : (⟨_, hcnt'⟩ : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u})) =
        ⟨_, hcnt⟩ := rfl
    rw [hproj_eq, hsub_eq]; exact hproj
  · have hnot_B : ¬ Set.CountableSubset.IsStationary
        {M ∈ burkeStationary J | projOmegaOne M ∈ A} :=
      not_isStationary_burkeStationary_inter_preimage hAJ
    rw [Set.CountableSubset.not_isStationary_iff] at hnot_B
    obtain ⟨𝒞, h𝒞_club, h𝒞_disj⟩ := hnot_B
    obtain ⟨𝒢, h𝒢_club, h𝒢_trace⟩ := exists_isGenClub_trace_subset_of_isClub hlam h𝒞_club
    obtain ⟨X, ⟨hX_inf, hXA⟩, hX_𝒢⟩ :=
      (Set.isGenStationary_iff_forall_isGenClub.mp hstat) 𝒢 h𝒢_club
    obtain ⟨hcnt, hM_burke, hproj_eq⟩ := projV_eq_projOmegaOne_of_mem_inflateBurke hlam hX_inf
    exact (Set.disjoint_left.mp h𝒞_disj ⟨hM_burke, hproj_eq ▸ hXA⟩) (h𝒢_trace X hcnt hX_𝒢)

private lemma burkeGenericUltrafilter_isPreNice {lam : Cardinal.{u}} (hlam : lam.IsRamsey)
    (J : Order.Ideal (Set OmegaOne.{u})) :
    (burkeGenericUltrafilter hlam J).IsPreNice := by
  classical
  intro p
  rw [Order.Ideal.isFineNormal_iff, Order.Ideal.isNormal_iff]
  refine ⟨⟨?_, fun f hf ↦ ?_⟩, fun a ↦ ?_⟩
  · rw [mem_hopelessIdeal_burkeGenericUltrafilter_iff]
    have heq : {X ∈ p.carrier | projV hlam X ∈ (Set.univ : Set OmegaOne.{u})} = p.carrier := by
      ext X; simp
    rw [heq]; exact not_not_intro p.stationary
  · rw [mem_hopelessIdeal_burkeGenericUltrafilter_iff]; intro hstat
    have hf' : ∀ α : OmegaOne.{u},
        ∃ 𝒢 : Set (Set (V_ lam.ord : Set ZFSet.{u})), Set.IsGenClub 𝒢 ∧
          Disjoint {X ∈ p.carrier | projV hlam X ∈ f α} 𝒢 := fun α ↦ by
      have hα := hf α
      rw [mem_hopelessIdeal_burkeGenericUltrafilter_iff,
        Set.isGenStationary_iff_forall_isGenClub, not_forall] at hα
      obtain ⟨𝒢, h𝒢⟩ := hα; push Not at h𝒢
      exact ⟨𝒢, h𝒢.1, Set.disjoint_iff_inter_eq_empty.mpr h𝒢.2⟩
    choose 𝒢 h𝒢_club h𝒢_disj using hf'
    let 𝒢_V : (V_ lam.ord : Set ZFSet.{u}) → Set (Set (V_ lam.ord : Set ZFSet.{u})) := fun x ↦
      if h : ∃ α : OmegaOne.{u}, encodeOrdV hlam α = x then 𝒢 h.choose else Set.univ
    have h𝒢_V_club : ∀ x, Set.IsGenClub (𝒢_V x) := fun x ↦ by
      dsimp only [𝒢_V]; split_ifs with h
      · exact h𝒢_club h.choose
      · exact ⟨fun _ ↦ x, fun _ _ ↦ trivial⟩
    have : Nonempty (V_ lam.ord : Set ZFSet.{u}) := ⟨encodeOrdV hlam omegaOneZero⟩
    obtain ⟨X, ⟨hXp, hXdiag⟩, hXdiag_club⟩ :=
      (Set.isGenStationary_iff_forall_isGenClub.mp hstat) _ (Set.isGenClub_diagInter h𝒢_V_club)
    obtain ⟨α, hα_lt, hproj_fα⟩ := hXdiag
    obtain ⟨hcnt, hM_burke, hproj_eq⟩ :=
      projV_eq_projOmegaOne_of_mem_inflateBurke hlam (p.subset_top hXp)
    have hα_in_M : encodeOrdH α ∈
        (⟨_, hcnt⟩ : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u})) := by
      have : NoMaxOrder OmegaOne.{u} := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
      rw [hproj_eq] at hα_lt
      by_contra hnot
      have hlt_false := hα_lt.not_ge (projOmegaOne_le_of_forall fun β hβ ↦
        le_of_not_gt fun hαβ ↦ hnot (hM_burke.2.1 β hβ α (hαβ.le.trans (Order.le_succ β))))
      exact hlt_false
    have hα_in_X : encodeOrdV hlam α ∈ X := hα_in_M.2
    have hX_in_𝒢V := hXdiag_club (encodeOrdV hlam α) hα_in_X
    have hex : ∃ α' : OmegaOne.{u}, encodeOrdV hlam α' = encodeOrdV hlam α := ⟨α, rfl⟩
    dsimp only [𝒢_V] at hX_in_𝒢V; rw [dite_eq_left hex] at hX_in_𝒢V
    have hα_eq : hex.choose = α := encodeOrdV_injective hlam hex.choose_spec
    rw [hα_eq] at hX_in_𝒢V
    exact Set.disjoint_left.mp (h𝒢_disj α) ⟨hXp, hproj_fα⟩ hX_in_𝒢V
  · rw [mem_hopelessIdeal_burkeGenericUltrafilter_iff]; intro hstat
    obtain ⟨𝒢, h𝒢_club, h𝒢_trace⟩ := exists_isGenClub_trace_subset_of_isClub hlam
      (Set.CountableSubset.isClub_Ici (Set.CountableSubset.singleton (encodeOrdH a)))
    obtain ⟨X, ⟨hXp, hproj_not⟩, hX_𝒢⟩ :=
      (Set.isGenStationary_iff_forall_isGenClub.mp hstat) 𝒢 h𝒢_club
    obtain ⟨hcnt, _, hproj_eq⟩ := projV_eq_projOmegaOne_of_mem_inflateBurke hlam (p.subset_top hXp)
    have ha_in_M : encodeOrdH a ∈
        (⟨_, hcnt⟩ : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u})) :=
      (Set.CountableSubset.singleton_le_iff).mp (h𝒢_trace X hcnt hX_𝒢)
    exact hproj_not (hproj_eq ▸ le_projOmegaOne_of_mem ha_in_M)

private abbrev MagidorCarrier (lam : Cardinal.{u}) {J : Order.Ideal (Set OmegaOne.{u})}
    (X : Set (V_ lam.ord : Set ZFSet.{u})) (_ : X ∈ inflateBurke lam J) :=
  {x : (V_ lam.ord : Set ZFSet.{u}) // x ∈ X ∧ x.1 ∈ lam.ord.toZFSet}

private def magidorRel {lam : Cardinal.{u}} {J : Order.Ideal (Set OmegaOne.{u})}
    {X : Set (V_ lam.ord : Set ZFSet.{u})} (hX : X ∈ inflateBurke lam J)
    (x y : MagidorCarrier lam X hX) : Prop :=
  x.1.1.rank < y.1.1.rank

private instance instIsWellOrderMagidorRel {lam : Cardinal.{u}} {J : Order.Ideal (Set OmegaOne.{u})}
    {X : Set (V_ lam.ord : Set ZFSet.{u})} (hX : X ∈ inflateBurke lam J) :
    IsWellOrder (MagidorCarrier lam X hX) (magidorRel hX) :=
  have : IsTrans (MagidorCarrier lam X hX) (magidorRel hX) :=
    ⟨fun _ _ _ h1 h2 ↦ h1.trans h2⟩
  have : Std.Irrefl (magidorRel hX) := ⟨fun _ h ↦ lt_irrefl _ h⟩
  have : Std.Trichotomous (magidorRel hX) := ⟨fun x y hxy hyx ↦ by
    rcases lt_trichotomy x.1.1.rank y.1.1.rank with hlt | heq | hgt
    · exact absurd hlt hxy
    · refine Subtype.ext (Subtype.ext ?_)
      obtain ⟨ox, _, hox⟩ := Ordinal.mem_toZFSet_iff.mp x.2.2
      obtain ⟨oy, _, hoy⟩ := Ordinal.mem_toZFSet_iff.mp y.2.2
      rw [← hox, ← hoy, Ordinal.rank_toZFSet, Ordinal.rank_toZFSet] at heq
      rw [← hox, ← hoy, heq]
    · exact absurd hgt hyx⟩
  { wf := InvImage.wf (fun x : MagidorCarrier lam X hX ↦ x.1.1.rank) wellFounded_lt }

private noncomputable def magidorElem {lam : Cardinal.{u}} {J : Order.Ideal (Set OmegaOne.{u})}
    (X : Set (V_ lam.ord : Set ZFSet.{u})) (hX : X ∈ inflateBurke lam J)
    (γ : Ordinal.{u}) (hγ : γ < lam.ord) : (V_ lam.ord : Set ZFSet.{u}) :=
  have hcard : #(MagidorCarrier lam X hX) = Cardinal.lift.{u + 1, u} lam := hX.2
  have htype_card : (Ordinal.type (magidorRel hX)).card = Cardinal.lift.{u + 1, u} lam := by
    rw [Ordinal.card_type (magidorRel hX), hcard]
  have hγ_lt : Ordinal.lift.{u + 1, u} γ < Ordinal.type (magidorRel hX) := by
    by_contra! hle
    have hcard_le := Ordinal.card_le_card hle
    have hlift_card : (Ordinal.lift.{u + 1, u} γ).card = Cardinal.lift.{u + 1, u} γ.card := by
      simp
    rw [hlift_card, htype_card, Cardinal.lift_le] at hcard_le
    exact hcard_le.not_gt (Cardinal.lt_ord.mp hγ)
  (Ordinal.enum (magidorRel hX) ⟨Ordinal.lift.{u + 1, u} γ, hγ_lt⟩).1

private lemma magidorElem_mem {lam : Cardinal.{u}} {J : Order.Ideal (Set OmegaOne.{u})}
    {X : Set (V_ lam.ord : Set ZFSet.{u})}
    (hX : X ∈ inflateBurke lam J) (γ : Ordinal.{u}) (hγ : γ < lam.ord) :
    magidorElem X hX γ hγ ∈ X :=
  ((Ordinal.enum (magidorRel hX) _).2).1

private lemma magidorElem_rank_lt {lam : Cardinal.{u}} {J : Order.Ideal (Set OmegaOne.{u})}
    {X : Set (V_ lam.ord : Set ZFSet.{u})}
    (hX : X ∈ inflateBurke lam J) {γ₁ γ₂ : Ordinal.{u}} (h12 : γ₁ < γ₂) (h2 : γ₂ < lam.ord) :
    (magidorElem X hX γ₁ (h12.trans h2)).1.rank < (magidorElem X hX γ₂ h2).1.rank :=
  ((Ordinal.enum (magidorRel hX)).map_rel_iff).mpr (Ordinal.lift_lt.mpr h12)

private lemma burkeGenericUltrafilter_isNiceTo {lam : Cardinal.{u}} (hlam : lam.IsRamsey)
    (J : Order.Ideal (Set OmegaOne.{u})) :
    (burkeGenericUltrafilter hlam J).IsNiceTo lam := by
  classical
  let R : GenStatCond J lam → {f : OmegaOne.{u} → Ordinal.{u} // ∀ x, f x < lam.ord} →
      Ordinal.{u} → Prop := fun q f δ ↦
    ∃ a₀ : (V_ lam.ord : Set ZFSet.{u}), a₀.1.rank = δ ∧
      ∀ (X : Set (V_ lam.ord : Set ZFSet.{u})) (hXq : X ∈ q.carrier),
        magidorElem X (q.subset_top hXq) (f.1 (projV hlam X)) (f.2 (projV hlam X)) = a₀
  refine (burkeGenericUltrafilter_isPreNice hlam J).isNiceTo_of_dense_ordinal_assignment R
    (fun f p ↦ ?_) (fun {p q f g δ₁ δ₂} hRp hRq hqp hlt ↦ ?_)
  · let hatF : Set (V_ lam.ord : Set ZFSet.{u}) → (V_ lam.ord : Set ZFSet.{u}) := fun X ↦
      if hX : X ∈ inflateBurke lam J then
        magidorElem X hX (f.1 (projV hlam X)) (f.2 (projV hlam X))
      else encodeOrdV hlam omegaOneZero
    have hreg : ∀ X ∈ p.carrier, hatF X ∈ X := fun X hX ↦ by
      have hXtop : X ∈ inflateBurke lam J := p.subset_top hX
      dsimp only [hatF]; rw [dite_eq_left hXtop]
      exact magidorElem_mem hXtop _ _
    obtain ⟨a₀, ha₀_stat⟩ := p.stationary.exists_mem_of_regressive hreg
    let q : GenStatCond J lam :=
      ⟨{X ∈ p.carrier | hatF X = a₀},
        Set.Subset.trans (fun _ hX ↦ hX.1) p.subset_top,
        ha₀_stat⟩
    refine ⟨q, fun _ hX ↦ hX.1, a₀.1.rank, a₀, rfl, fun X hX ↦ ?_⟩
    have hXtop : X ∈ inflateBurke lam J := p.subset_top hX.1
    have hEq := hX.2
    dsimp only [hatF] at hEq; rw [dite_eq_left hXtop] at hEq; exact hEq
  · obtain ⟨a₀, rfl, ha₀⟩ := hRp
    obtain ⟨b₀, rfl, hb₀⟩ := hRq
    have hlt_mem : {X ∈ q.carrier | g.1 (projV hlam X) < f.1 (projV hlam X)}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hnot_stat : ¬ Set.IsGenStationary
          {X ∈ q.carrier | projV hlam X ∉ {α : OmegaOne.{u} | g.1 α < f.1 α}} := by
        rw [GenericUltrafilter.ultLtVal_def] at hlt
        dsimp only [burkeGenericUltrafilter] at hlt
        rw [GenericUltrafilter.val_ofVal, toRegularOpen_le_iff_mem] at hlt
        exact hlt
      have heq_q : {X ∈ q.carrier | projV hlam X ∉ {α : OmegaOne.{u} | g.1 α < f.1 α}} =
          q.carrier := by
        ext X; simp only [Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.1, fun hXq ↦ ⟨hXq, fun hgf ↦
          (Set.eq_empty_iff_forall_notMem.mp hemp X) ⟨hXq, hgf⟩⟩⟩
      rw [heq_q] at hnot_stat
      exact hnot_stat q.stationary
    obtain ⟨X, hXq, hgf⟩ := hlt_mem
    rw [← hb₀ X hXq, ← ha₀ X (hqp hXq)]
    exact magidorElem_rank_lt (q.subset_top hXq) hgf (f.2 _)

end GeneralizedStationaryForcing

section MainRamseyTheorem

/-- **Theorem 3.5**: if there exists a Ramsey cardinal `lam : Cardinal.{u}`,
then every fine normal ideal `J` on `(ℵ₁ : Cardinal.{u}).ord.ToType` is weakly precipitous
(the family `{I | I.IsFineNormal ∧ J ≤ I}` is weakly precipitous). -/
theorem isWeaklyPrecipitous_of_isFineNormal_aleph_one_of_exists_isRamsey
    (hram : ∃ lam : Cardinal.{u}, lam.IsRamsey)
    {J : Order.Ideal (Set (ℵ₁ : Cardinal.{u}).ord.ToType)} (hJ : J.IsFineNormal) :
    Order.Ideal.IsWeaklyPrecipitous
      {I : Order.Ideal (Set (ℵ₁ : Cardinal.{u}).ord.ToType) | I.IsFineNormal ∧ J ≤ I} := by
  obtain ⟨lam, hlam⟩ := hram
  let : OrderTop (GenStatCond J lam) := genStatOrderTop hlam hJ
  let t := burkeGenericUltrafilter hlam J
  have hnice_lam : t.IsNiceTo lam := burkeGenericUltrafilter_isNiceTo hlam J
  have hκ_le : Order.succ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ (ℵ₁ : Cardinal.{u}))) ≤ lam :=
    ((Order.succ_le_of_lt (Cardinal.cantor _)).trans_lt
      (hlam.isStrongLimit.2 (hlam.isStrongLimit.2
        (hlam.isStrongLimit.2 (aleph_one_lt_of_isRamsey hlam))))).le
  have hprec_t : Order.Ideal.IsEverywhereWeaklyPrecipitous t.idealFamily :=
    (hnice_lam.mono hκ_le).isEverywhereWeaklyPrecipitous_idealFamily_aleph_one
  have htop_eq : t.hopelessIdeal ⊤ = J := burkeGenericUltrafilter_hopelessIdeal_top hlam hJ
  have hJ_mem : J ∈ t.idealFamily := ⟨⊤, htop_eq⟩
  have hsub_full : t.idealFamily ⊆
      {I : Order.Ideal (Set (ℵ₁ : Cardinal.{u}).ord.ToType) | I.IsFineNormal ∧ J ≤ I} := by
    rintro I ⟨p, rfl⟩
    exact ⟨burkeGenericUltrafilter_isPreNice hlam J p,
      le_of_eq_of_le htop_eq.symm (t.hopelessIdeal_anti le_top)⟩
  refine ⟨⟨fun _ hI ↦ hI.1, ⟨J, ⟨hJ, le_rfl⟩, fun _ hI ↦ hI.2⟩, fun I hI A hA ↦
    ⟨I.restrict A, ⟨hI.1.restrict hA, hI.2.trans (I.le_restrict A)⟩, le_rfl⟩⟩, ?_⟩
  rintro I₀ hI₀ hmin₀ ⟨σ, hwin⟩
  have hI₀_eq : I₀ = J := le_antisymm (hmin₀ J ⟨hJ, le_rfl⟩) hI₀.2
  subst I₀
  have hwin_t : σ.IsWinningFrom t.idealFamily J :=
    ⟨fun n hist hhist ↦ hwin.1 n hist fun k ↦ ⟨hsub_full (hhist k).1, (hhist k).2⟩,
      fun Jseq hresp ↦ hwin.2 Jseq fun n ↦ ⟨hsub_full (hresp n).1, (hresp n).2⟩⟩
  exact hprec_t.2 J hJ_mem ⟨σ, hwin_t⟩

/-- **Theorem 3.5**: if there exists a Ramsey cardinal `lam : Cardinal.{u}`,
then the family of all fine normal ideals on `(ℵ₁ : Cardinal.{u}).ord.ToType` is everywhere
weakly precipitous. -/
theorem isEverywhereWeaklyPrecipitous_fineNormal_aleph_one_of_exists_isRamsey
    (hram : ∃ lam : Cardinal.{u}, lam.IsRamsey) :
    Order.Ideal.IsEverywhereWeaklyPrecipitous
      {I : Order.Ideal (Set (ℵ₁ : Cardinal.{u}).ord.ToType) | I.IsFineNormal} := by
  let Ω₁ := (ℵ₁ : Cardinal.{u}).ord.ToType
  refine ⟨Order.Ideal.isSuitableParam_setOf_isFineNormal_aleph_one.{u}, fun J hJ ⟨σ, hwin⟩ ↦ ?_⟩
  have hweak := isWeaklyPrecipitous_of_isFineNormal_aleph_one_of_exists_isRamsey hram hJ
  have hwin' : σ.IsWinningFrom
      {I : Order.Ideal (Set Ω₁) | I.IsFineNormal ∧ J ≤ I} J :=
    ⟨fun n hist hhist ↦ hwin.1 n hist fun k ↦ ⟨(hhist k).1.1, (hhist k).2⟩,
      fun Jseq hresp ↦ hwin.2 Jseq fun n ↦ ⟨(hresp n).1.1, (hresp n).2⟩⟩
  exact hweak.2 J ⟨hJ, le_rfl⟩ (fun _ hI ↦ hI.2) ⟨σ, hwin'⟩

/-- Corollary of Theorem 3.5: if there exists a Ramsey cardinal
`lam : Cardinal.{u}`, then there exists a nonempty forcing poset `P` and a generic ultrafilter
`t : GenericUltrafilter P (ℵ₁ : Cardinal.{u}).ord.ToType` that is nice to
`(2 ^ (2 ^ ℵ₁))⁺`. -/
theorem exists_isNiceTo_of_exists_isRamsey
    (hram : ∃ lam : Cardinal.{u}, lam.IsRamsey) :
    ∃ (P : Type (u + 1)) (_ : Preorder P) (_ : Nonempty P)
      (t : GenericUltrafilter P (ℵ₁ : Cardinal.{u}).ord.ToType),
      t.IsNiceTo
        (Order.succ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ (ℵ₁ : Cardinal.{u})))) := by
  obtain ⟨lam, hlam⟩ := hram
  let NS := Order.nonstationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType
    Order.cof_aleph_one_ord_toType_ne_aleph0
  have hNS : NS.IsFineNormal := Order.isFineNormal_nonstationaryIdeal_aleph_one.{u}
  let : OrderTop (GenStatCond NS lam) := genStatOrderTop hlam hNS
  have hκ_le : Order.succ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ (ℵ₁ : Cardinal.{u}))) ≤ lam :=
    ((Order.succ_le_of_lt (Cardinal.cantor _)).trans_lt
      (hlam.isStrongLimit.2 (hlam.isStrongLimit.2
        (hlam.isStrongLimit.2 (aleph_one_lt_of_isRamsey hlam))))).le
  exact ⟨GenStatCond NS lam, inferInstance, ⟨⊤⟩, burkeGenericUltrafilter hlam NS,
    (burkeGenericUltrafilter_isNiceTo hlam NS).mono hκ_le⟩

end MainRamseyTheorem

end Papers.arxiv_2307_07369
