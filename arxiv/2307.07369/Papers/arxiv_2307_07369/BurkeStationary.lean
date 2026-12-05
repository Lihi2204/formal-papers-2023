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
public import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily
public import PaperLib.SetTheory.IteratedProperForcing.CountableClub

import PaperLib.SetTheory.IteratedProperForcing.StrongReflection

/-!
# Burke's Stationary Set on `[H(θ)]^ω` for Fine Normal Ideals on `ω₁`

This module formalizes the `[H(θ)]^ω` stationary-set machinery used in Subsection 3.2
(Theorem 3) of Todd Eisworth, *Galvin's Conjecture and Weakly Precipitous Ideals*
(`arXiv:2307.07369`): for `θ = (2^{ℵ₁})⁺` and a fine normal ideal `J` on `ω₁`, the set
`burkeStationary J` of countable subsets `M ⊆ H(θ)` closed under ordinal predecessors and
disjoint from every `A ∈ J` coded in `M` is stationary in `[H(θ)]^ω`, while its trace on
`{M | sup(M ∩ ω₁) ∈ A}` is stationary if and only if `A ∉ J`.

## Main declarations

- `Papers.arxiv_2307_07369.OmegaOne`
- `Papers.arxiv_2307_07369.burkeTheta`
- `Papers.arxiv_2307_07369.encodeOrdH`, `Papers.arxiv_2307_07369.encodeSubH`
- `Papers.arxiv_2307_07369.countableOmegaSup`, `Papers.arxiv_2307_07369.projOmegaOne`
- `Papers.arxiv_2307_07369.IsBurkeModel`, `Papers.arxiv_2307_07369.burkeStationary`
- `Papers.arxiv_2307_07369.isStationary_burkeStationary_inter_preimage`
- `Papers.arxiv_2307_07369.isStationary_burkeStationary`
- `Papers.arxiv_2307_07369.not_isStationary_burkeStationary_inter_preimage`

## Source correspondence

- `main.tex` Subsection 3.2 (Theorem 3):
  - `IsBurkeModel`, `burkeStationary`, `isStationary_burkeStationary_inter_preimage`,
    `isStationary_burkeStationary`, `not_isStationary_burkeStationary_inter_preimage`
-/

@[expose] public section

open Cardinal Filter Order Set
open scoped ZFSet

universe u

namespace Papers.arxiv_2307_07369

open Ideal

section EncodingAndSup

/-- The first uncountable ordinal type `ω₁` in universe `u`. -/
abbrev OmegaOne : Type u := (ℵ₁ : Cardinal.{u}).ord.ToType

/-- The regular cardinal `θ = (2^{ℵ₁})⁺`, so `H(θ)` contains `ω₁` and `𝒫(ω₁)`. -/
noncomputable def burkeTheta : Cardinal.{u} :=
  Order.succ ((2 : Cardinal.{u}) ^ (ℵ₁ : Cardinal.{u}))

lemma aleph_one_lt_burkeTheta : (ℵ₁ : Cardinal.{u}) < burkeTheta.{u} :=
  (Cardinal.cantor ℵ₁).trans (Order.lt_succ _)

lemma aleph0_lt_burkeTheta : (ℵ₀ : Cardinal.{u}) < burkeTheta.{u} :=
  aleph0_lt_aleph_one.trans aleph_one_lt_burkeTheta

lemma isRegular_burkeTheta : burkeTheta.{u}.IsRegular :=
  Cardinal.isRegular_succ (aleph0_lt_aleph_one.le.trans (Cardinal.cantor ℵ₁).le)

/-- Zero element of `OmegaOne`. -/
noncomputable def omegaOneZero : OmegaOne.{u} :=
  Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (aleph0_pos.trans aleph0_lt_aleph_one)⟩

/-- Ordinal value `< ω₁` corresponding to `x : OmegaOne`. -/
noncomputable def toOrdVal (x : OmegaOne.{u}) : Ordinal.{u} :=
  ((Ordinal.ToType.mk (o := (ℵ₁ : Cardinal.{u}).ord)).symm x).1

@[simp] lemma toOrdVal_omegaOneZero : toOrdVal omegaOneZero.{u} = 0 := by
  simp [toOrdVal, omegaOneZero]

lemma toOrdVal_lt (x : OmegaOne.{u}) : toOrdVal x < (ℵ₁ : Cardinal.{u}).ord :=
  ((Ordinal.ToType.mk (o := (ℵ₁ : Cardinal.{u}).ord)).symm x).2

lemma toOrdVal_injective : Function.Injective toOrdVal.{u} := fun _ _ h ↦
  (Ordinal.ToType.mk (o := (ℵ₁ : Cardinal.{u}).ord)).symm.injective (Subtype.ext h)

lemma toOrdVal_le_iff {x y : OmegaOne.{u}} : toOrdVal x ≤ toOrdVal y ↔ x ≤ y :=
  (Ordinal.ToType.mk (o := (ℵ₁ : Cardinal.{u}).ord)).symm.le_iff_le

lemma toOrdVal_lt_iff {x y : OmegaOne.{u}} : toOrdVal x < toOrdVal y ↔ x < y :=
  (Ordinal.ToType.mk (o := (ℵ₁ : Cardinal.{u}).ord)).symm.lt_iff_lt

/-- Construct an element of `OmegaOne` from an ordinal `o < ω₁`. -/
noncomputable def mkOmegaOne {o : Ordinal.{u}} (ho : o < (ℵ₁ : Cardinal.{u}).ord) :
    OmegaOne.{u} :=
  Ordinal.ToType.mk ⟨o, ho⟩

@[simp] lemma toOrdVal_mkOmegaOne {o : Ordinal.{u}} (ho : o < (ℵ₁ : Cardinal.{u}).ord) :
    toOrdVal (mkOmegaOne ho) = o := by
  simp [toOrdVal, mkOmegaOne]

lemma toZFSet_toOrdVal_mem_Hθ (x : OmegaOne.{u}) :
    (toOrdVal x).toZFSet ∈ H_ burkeTheta.{u} := by
  rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet, Ordinal.card_toZFSet]
  exact (Cardinal.lt_ord.mp (toOrdVal_lt x)).trans aleph_one_lt_burkeTheta

/-- Canonical injection of `ω₁` into `H(θ)` via von Neumann ordinals. -/
noncomputable def encodeOrdH (x : OmegaOne.{u}) :
    (H_ burkeTheta.{u} : Set ZFSet.{u}) :=
  ⟨(toOrdVal x).toZFSet, toZFSet_toOrdVal_mem_Hθ x⟩

@[simp] lemma encodeOrdH_val (x : OmegaOne.{u}) :
    (encodeOrdH x).1 = (toOrdVal x).toZFSet := rfl

lemma encodeOrdH_injective : Function.Injective encodeOrdH.{u} := fun _ _ h ↦
  toOrdVal_injective (Ordinal.toZFSet_injective (congrArg Subtype.val h))

/-- ZFC set encoding a subset `A ⊆ ω₁` as `{toZFSet α | α ∈ A}`. -/
noncomputable def encodeSubset (A : Set OmegaOne.{u}) : ZFSet.{u} :=
  ZFSet.range fun a : A ↦ (toOrdVal a.1).toZFSet

lemma encodeSubset_mem_Hθ (A : Set OmegaOne.{u}) :
    encodeSubset A ∈ H_ burkeTheta.{u} := by
  have heq : encodeSubset A = ⋃ a : A, ({(toOrdVal a.1).toZFSet} : ZFSet.{u}) := by
    ext z; simp only [encodeSubset, ZFSet.mem_range, ZFSet.mem_iUnion, ZFSet.mem_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
  rw [heq, ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_iUnion]
  have hA_lt : #A < burkeTheta.{u} := by
    have hle : #A ≤ #OmegaOne.{u} := Cardinal.mk_set_le A
    rw [Cardinal.mk_ord_toType] at hle
    exact hle.trans_lt aleph_one_lt_burkeTheta
  refine (Cardinal.lift_id _ ▸ ZFSet.lift_card_iUnion_le_sum_card.{u, u}).trans_lt ?_
  exact Cardinal.sum_lt_of_isRegular isRegular_burkeTheta hA_lt fun a ↦
    ZFSet.mem_hereditarilyLt_iff.mp
      (ZFSet.singleton_mem_hereditarilyLt aleph0_lt_burkeTheta.le (toZFSet_toOrdVal_mem_Hθ a.1))

/-- Canonical injection of `𝒫(ω₁)` into `H(θ)`. -/
noncomputable def encodeSubH (A : Set OmegaOne.{u}) :
    (H_ burkeTheta.{u} : Set ZFSet.{u}) :=
  ⟨encodeSubset A, encodeSubset_mem_Hθ A⟩

lemma mem_encodeSubset_iff {A : Set OmegaOne.{u}} {x : OmegaOne.{u}} :
    (toOrdVal x).toZFSet ∈ encodeSubset A ↔ x ∈ A := by
  simp only [encodeSubset, ZFSet.mem_range, Subtype.exists]
  refine ⟨fun ⟨a, haA, heq⟩ ↦ ?_, fun hxA ↦ ⟨x, hxA, rfl⟩⟩
  have hxa : a = x := toOrdVal_injective (Ordinal.toZFSet_injective heq)
  exact hxa ▸ haA

lemma encodeSubH_injective : Function.Injective encodeSubH.{u} := fun A B h ↦ by
  have heq : encodeSubset A = encodeSubset B := congrArg Subtype.val h
  ext x; rw [← mem_encodeSubset_iff, heq, mem_encodeSubset_iff]

lemma bddAbove_of_countable_omegaOne {S : Set OmegaOne.{u}} (hS : S.Countable) :
    BddAbove S := by
  obtain ⟨b, hb⟩ :=
    Forcing.exists_gt_of_countable_regular isRegular_aleph_one aleph0_lt_aleph_one hS
  exact ⟨b, fun x hx ↦ (hb x hx).le⟩

lemma sSup_toOrdVal_lt_of_countable {S : Set OmegaOne.{u}} (hS : S.Countable) :
    sSup (toOrdVal '' S) < (ℵ₁ : Cardinal.{u}).ord := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [image_empty, csSup_empty]
    exact Cardinal.ord_pos.mpr (aleph0_pos.trans aleph0_lt_aleph_one)
  · obtain ⟨b, hb⟩ := bddAbove_of_countable_omegaOne hS
    have hle : sSup (toOrdVal '' S) ≤ toOrdVal b := by
      refine csSup_le (hne.image toOrdVal) ?_
      rintro _ ⟨x, hx, rfl⟩; exact toOrdVal_le_iff.mpr (hb hx)
    exact hle.trans_lt (toOrdVal_lt b)

/-- Supremum in `ω₁` of a countable subset `S ⊆ ω₁`. -/
noncomputable def countableOmegaSup {S : Set OmegaOne.{u}} (hS : S.Countable) :
    OmegaOne.{u} :=
  mkOmegaOne (sSup_toOrdVal_lt_of_countable hS)

lemma le_countableOmegaSup {S : Set OmegaOne.{u}} (hS : S.Countable) {x : OmegaOne.{u}}
    (hx : x ∈ S) : x ≤ countableOmegaSup hS := by
  rw [← toOrdVal_le_iff, countableOmegaSup, toOrdVal_mkOmegaOne]
  obtain ⟨b, hb⟩ := bddAbove_of_countable_omegaOne hS
  have hbdd : BddAbove (toOrdVal '' S) :=
    ⟨toOrdVal b, by rintro _ ⟨y, hy, rfl⟩; exact toOrdVal_le_iff.mpr (hb hy)⟩
  exact le_csSup hbdd ⟨x, hx, rfl⟩

lemma countableOmegaSup_le {S : Set OmegaOne.{u}} (hS : S.Countable) {δ : OmegaOne.{u}}
    (h : ∀ x ∈ S, x ≤ δ) : countableOmegaSup hS ≤ δ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [← toOrdVal_le_iff, countableOmegaSup, toOrdVal_mkOmegaOne]
    simp only [image_empty, csSup_empty]; exact bot_le
  · rw [← toOrdVal_le_iff, countableOmegaSup, toOrdVal_mkOmegaOne]
    refine csSup_le (hne.image toOrdVal) ?_
    rintro _ ⟨x, hx, rfl⟩; exact toOrdVal_le_iff.mpr (h x hx)

/-- Characteristic ordinal `sup(M ∩ ω₁) < ω₁` of a countable subset `M ⊆ H(θ)`. -/
noncomputable def projOmegaOne
    (M : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u})) : OmegaOne.{u} :=
  countableOmegaSup ((Set.CountableSubset.countable_coe M).preimage encodeOrdH_injective)

lemma le_projOmegaOne_of_mem
    {M : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u})} {α : OmegaOne.{u}}
    (hα : encodeOrdH α ∈ M) : α ≤ projOmegaOne M :=
  le_countableOmegaSup _ hα

lemma projOmegaOne_le_of_forall
    {M : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u})} {δ : OmegaOne.{u}}
    (h : ∀ α : OmegaOne.{u}, encodeOrdH α ∈ M → α ≤ δ) : projOmegaOne M ≤ δ :=
  countableOmegaSup_le _ h

end EncodingAndSup

section BurkeStationary

/-- `M ∈ [H(θ)]^ω` is a Burke model for a fine normal ideal `J` on `ω₁` if `M ∩ ω₁` is nonempty
and downward closed under successors, and `sup(M ∩ ω₁) ∉ A` for every `A ∈ J` coded in `M`. -/
def IsBurkeModel (J : Order.Ideal (Set OmegaOne.{u}))
    (M : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u})) : Prop :=
  (∃ α : OmegaOne.{u}, encodeOrdH α ∈ M) ∧
    (∀ β : OmegaOne.{u}, encodeOrdH β ∈ M → ∀ α ≤ Order.succ β, encodeOrdH α ∈ M) ∧
    (∀ A ∈ J, encodeSubH A ∈ M → projOmegaOne M ∉ A)

lemma isClub_isBurkeOrdClosed :
    Set.CountableSubset.IsClub
      {M : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u}) |
        (∃ α : OmegaOne.{u}, encodeOrdH α ∈ M) ∧
          ∀ β : OmegaOne.{u}, encodeOrdH β ∈ M → ∀ α ≤ Order.succ β, encodeOrdH α ∈ M} := by
  classical
  have : NoMaxOrder OmegaOne.{u} := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  have h1 : Set.CountableSubset.IsClub
      {M : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u}) |
        ∃ α : OmegaOne.{u}, encodeOrdH α ∈ M} := by
    rw [Set.CountableSubset.isClub_iff]
    refine ⟨fun f _ hf_mem ↦ ?_, fun M ↦ ?_⟩
    · obtain ⟨α₀, hα₀⟩ := hf_mem 0
      exact ⟨α₀, Set.CountableSubset.le_omegaSup f 0 hα₀⟩
    · refine ⟨M ⊔ Set.CountableSubset.singleton (encodeOrdH omegaOneZero),
        ⟨omegaOneZero, (le_sup_right : Set.CountableSubset.singleton (encodeOrdH omegaOneZero) ≤ _)
          ((Set.CountableSubset.mem_singleton_iff).mpr rfl)⟩,
        le_sup_left⟩
  have hIic_cnt : ∀ β : OmegaOne.{u}, (Set.Iic (Order.succ β)).Countable := fun β ↦ by
    have hlt := Forcing.mk_Iio_toType_lt (Order.succ (Order.succ β))
    rw [lt_aleph_one_iff, le_aleph0_iff_set_countable] at hlt
    exact hlt.mono fun x hx ↦ show x < Order.succ (Order.succ β) from Order.lt_succ_iff.mpr hx
  let g : (H_ burkeTheta.{u} : Set ZFSet.{u}) →
      Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u}) := fun z ↦
    if h : ∃ β : OmegaOne.{u}, encodeOrdH β = z then
      ⟨encodeOrdH '' Set.Iic (Order.succ h.choose), (hIic_cnt h.choose).image encodeOrdH⟩
    else ⊥
  have h2_base := Set.CountableSubset.isClub_forall_mem g
  have h2_eq :
      {M : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u}) |
        ∀ β : OmegaOne.{u}, encodeOrdH β ∈ M → ∀ α ≤ Order.succ β, encodeOrdH α ∈ M} =
      {M : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u}) |
        ∀ z ∈ M, g z ≤ M} := by
    ext M; simp only [Set.mem_ofPred_eq]
    refine ⟨fun h z hz ↦ ?_, fun h β hβ α hα ↦ ?_⟩
    · dsimp only [g]; split_ifs with hex
      · rintro _ ⟨α, hα, rfl⟩
        have hchoose_mem : encodeOrdH hex.choose ∈ M := by rw [hex.choose_spec]; exact hz
        exact h hex.choose hchoose_mem α hα
      · exact bot_le
    · have hex : ∃ β' : OmegaOne.{u}, encodeOrdH β' = encodeOrdH β := ⟨β, rfl⟩
      have hsub := h (encodeOrdH β) hβ
      dsimp only [g] at hsub; rw [dite_eq_left hex] at hsub
      have hβ_eq : hex.choose = β := encodeOrdH_injective hex.choose_spec
      have hle_succ : α ≤ Order.succ hex.choose := by rw [hβ_eq]; exact hα
      exact hsub ⟨α, hle_succ, rfl⟩
  have hsplit :
      {M : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u}) |
        (∃ α : OmegaOne.{u}, encodeOrdH α ∈ M) ∧
          ∀ β : OmegaOne.{u}, encodeOrdH β ∈ M → ∀ α ≤ Order.succ β, encodeOrdH α ∈ M} =
      {M | ∃ α : OmegaOne.{u}, encodeOrdH α ∈ M} ∩
        {M | ∀ β : OmegaOne.{u}, encodeOrdH β ∈ M → ∀ α ≤ Order.succ β, encodeOrdH α ∈ M} := rfl
  rw [hsplit, h2_eq]; exact h1.inter h2_base

private lemma exists_strictMono_isLUB_of_isSuccLimit_omegaOne {δ : OmegaOne.{u}}
    (hδ : Order.IsSuccLimit δ) :
    ∃ f : ℕ → OmegaOne.{u}, StrictMono f ∧ IsLUB (Set.range f) δ := by
  classical
  have : NoMaxOrder OmegaOne.{u} := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  have hcnt : (Set.Iio δ).Countable := by
    have hlt := Forcing.mk_Iio_toType_lt δ
    rwa [lt_aleph_one_iff, le_aleph0_iff_set_countable] at hlt
  have hne : Nonempty (Set.Iio δ) :=
    let ⟨x, hx⟩ := not_isMin_iff.mp hδ.not_isMin
    ⟨⟨x, hx⟩⟩
  have : Countable (Set.Iio δ) := hcnt.to_subtype
  let enum := Classical.choose (exists_surjective_nat (Set.Iio δ))
  have henum_surj : Function.Surjective enum :=
    Classical.choose_spec (exists_surjective_nat (Set.Iio δ))
  let g : ℕ → Set.Iio δ := Nat.rec (enum 0) fun n cur ↦
    ⟨max (Order.succ cur.1) (enum (n + 1)).1,
      max_lt (hδ.succ_lt cur.2) (enum (n + 1)).2⟩
  let f : ℕ → OmegaOne.{u} := fun n ↦ (g n).1
  have hf_strict : StrictMono f :=
    strictMono_nat_of_lt_succ fun n ↦ (Order.lt_succ (g n).1).trans_le (le_max_left _ _)
  have henum_le : ∀ m : ℕ, (enum m).1 ≤ f m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  refine ⟨f, hf_strict, ⟨by rintro _ ⟨n, rfl⟩; exact (g n).2.le, fun b hb ↦ ?_⟩⟩
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨m, hm⟩ := henum_surj ⟨Order.succ b, hδ.succ_lt hlt⟩
  have h1 : Order.succ b = (enum m).1 := (congrArg Subtype.val hm).symm
  have h2 : (enum m).1 ≤ b := (henum_le m).trans (hb (Set.mem_range_self m))
  exact (Order.lt_succ b).not_ge (h1 ▸ h2)

/-- For every fine normal ideal `J` on `ω₁` and every `J`-positive set `B ∉ J`, the set of Burke
models `M ∈ [H(θ)]^ω` with `sup(M ∩ ω₁) ∈ B` is stationary in `[H(θ)]^ω`. -/
theorem isStationary_burkeStationary_inter_preimage
    {J : Order.Ideal (Set OmegaOne.{u})} (hJ : J.IsFineNormal)
    {B : Set OmegaOne.{u}} (hB : B ∉ J) :
    Set.CountableSubset.IsStationary
      {M : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u}) |
        IsBurkeModel J M ∧ projOmegaOne M ∈ B} := by
  classical
  have : NoMaxOrder OmegaOne.{u} := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  have hJcc := Order.Ideal.isCountablyComplete_of_isFineNormal_aleph_one hJ
  have hNS_le :
      Order.nonstationaryIdeal OmegaOne.{u} Order.cof_aleph_one_ord_toType_ne_aleph0 ≤ J :=
    Order.nonstationaryIdeal_aleph_one_le_of_isFineNormal hJ
  intro 𝒞 h𝒞
  obtain ⟨hSkol, hSkol_sub⟩ :=
    Set.CountableSubset.exists_skolemClosedSet_subset_of_isClub
      (h𝒞.inter isClub_isBurkeOrdClosed)
  let stepChain : ∀ α : OmegaOne.{u},
      (∀ β < α, Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u})) →
      Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u}) := fun α recFn ↦
    have : Countable (Set.Iio α) := by
      have hlt := Forcing.mk_Iio_toType_lt α
      rw [lt_aleph_one_iff, le_aleph0_iff_set_countable] at hlt
      exact hlt.to_subtype
    Set.CountableSubset.skolemClosure hSkol
      (Set.CountableSubset.singleton (encodeOrdH α) ⊔
        ⟨⋃ β : Set.Iio α, (recFn β.1 β.2 : Set (H_ burkeTheta.{u} : Set ZFSet.{u})),
          Set.countable_iUnion fun β ↦ Set.CountableSubset.countable_coe (recFn β.1 β.2)⟩)
  let Mchain : OmegaOne.{u} → Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u}) :=
    WellFounded.fix (wellFounded_lt (α := OmegaOne.{u})) stepChain
  have hMchain_eq (α : OmegaOne.{u}) : Mchain α = stepChain α fun β _ ↦ Mchain β :=
    WellFounded.fix_eq (wellFounded_lt (α := OmegaOne.{u})) stepChain α
  have hMchain_mono : Monotone Mchain := fun β α hβα ↦ by
    rcases eq_or_lt_of_le hβα with rfl | hlt
    · exact le_rfl
    · rw [hMchain_eq α]
      refine (Set.CountableSubset.le_skolemClosure hSkol _).trans' (le_sup_of_le_right ?_)
      intro z hz; exact Set.mem_iUnion.mpr ⟨⟨β, hlt⟩, hz⟩
  have hMchain_ord (α : OmegaOne.{u}) : encodeOrdH α ∈ Mchain α := by
    rw [hMchain_eq α]
    exact Set.CountableSubset.le_skolemClosure hSkol _
      ((le_sup_left : Set.CountableSubset.singleton (encodeOrdH α) ≤ _)
        ((Set.CountableSubset.mem_singleton_iff).mpr rfl))
  let badIdeal (β : OmegaOne.{u}) : Set OmegaOne.{u} :=
    ⋃ (A : Set OmegaOne.{u}) (_ : A ∈ J ∧ encodeSubH A ∈ Mchain β), A
  have hbadIdeal_mem (β : OmegaOne.{u}) : badIdeal β ∈ J := by
    let idx := {z : (H_ burkeTheta.{u} : Set ZFSet.{u}) //
      z ∈ Mchain β ∧ ∃ A ∈ J, encodeSubH A = z}
    have : Countable idx :=
      ((Set.CountableSubset.countable_coe (Mchain β)).mono
        (fun _ h ↦ h.1 : {z | z ∈ Mchain β ∧ ∃ A ∈ J, encodeSubH A = z} ⊆ _)).to_subtype
    have heq : badIdeal β = ⋃ i : idx, i.2.2.choose := by
      ext x; simp only [badIdeal, mem_iUnion, exists_prop]
      refine ⟨fun ⟨A, ⟨hAJ, hAM⟩, hxA⟩ ↦ ?_, fun ⟨i, hxi⟩ ↦ ?_⟩
      · let i : idx := ⟨encodeSubH A, hAM, A, hAJ, rfl⟩
        have hchoose : i.2.2.choose = A := encodeSubH_injective i.2.2.choose_spec.2
        exact ⟨i, hchoose ▸ hxA⟩
      · exact ⟨i.2.2.choose, ⟨i.2.2.choose_spec.1, i.2.2.choose_spec.2.symm ▸ i.2.1⟩, hxi⟩
    rw [heq]; exact hJcc.iUnion_mem fun i ↦ i.2.2.choose_spec.1
  let diagBad : Set OmegaOne.{u} := Set.diagUnion badIdeal
  have hdiagBad_mem : diagBad ∈ J := hJ.isNormal.diagUnion_mem hbadIdeal_mem
  let C_lim : Set OmegaOne.{u} :=
    {δ : OmegaOne.{u} |
      omegaOneZero < δ ∧ Order.IsSuccLimit δ ∧ ∀ β < δ, projOmegaOne (Mchain β) < δ}
  have hC_lim_club : IsClub C_lim := by
    rw [isClub_iff, dirSupClosed_iff_of_linearOrder]
    refine ⟨fun U hUC ⟨u₀, hu₀⟩ δ hδ_lub ↦ ?_, fun α ↦ ?_⟩
    · have hex_gt : ∀ β < δ, ∃ u ∈ U, β < u := fun β hβ ↦ by
        by_contra! hle
        exact hβ.not_ge (hδ_lub.2 hle)
      refine ⟨(hUC hu₀).1.trans_le (hδ_lub.1 hu₀),
        { not_isMin := fun hmin ↦ by
            have hlt : omegaOneZero < δ := (hUC hu₀).1.trans_le (hδ_lub.1 hu₀)
            exact hlt.not_ge (hmin hlt.le)
          isSuccPrelimit := fun b hcov ↦ by
            obtain ⟨u, huU, hbu⟩ := hex_gt b hcov.lt
            have hle : Order.succ b ≤ δ := (Order.succ_le_of_lt hbu).trans (hδ_lub.1 huU)
            have hlt : Order.succ b < δ := hle.lt_of_ne fun heq ↦ by
              have hu_eq : u = δ := le_antisymm (hδ_lub.1 huU) (heq ▸ Order.succ_le_of_lt hbu)
              exact (hUC (hu_eq ▸ huU)).2.1.isSuccPrelimit b hcov
            exact hcov.2 (Order.lt_succ b) hlt },
        fun β hβ ↦ ?_⟩
      obtain ⟨u, huU, hβu⟩ := hex_gt β hβ
      exact ((hUC huU).2.2 β hβu).trans_le (hδ_lub.1 huU)
    · let seq : ℕ → OmegaOne.{u} := Nat.rec (max α (Order.succ omegaOneZero)) fun _ γ ↦
        max (Order.succ γ) (Order.succ (projOmegaOne (Mchain γ)))
      have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun n ↦
        (Order.lt_succ (seq n)).trans_le (le_max_left _ _)
      have hcnt_seq : (Set.range seq).Countable := Set.countable_range seq
      let δ := countableOmegaSup hcnt_seq
      have hδ_lub : IsLUB (Set.range seq) δ :=
        ⟨by rintro _ ⟨n, rfl⟩; exact le_countableOmegaSup hcnt_seq (Set.mem_range_self n),
         fun b hb ↦ countableOmegaSup_le hcnt_seq fun _ ⟨n, hn⟩ ↦ hn ▸ hb (Set.mem_range_self n)⟩
      have hex_seq_gt : ∀ β < δ, ∃ n : ℕ, β < seq n := fun β hβ ↦ by
        by_contra! hall
        refine hβ.not_ge (hδ_lub.2 ?_)
        rintro _ ⟨n, rfl⟩; exact hall n
      refine ⟨δ, ⟨(Order.lt_succ omegaOneZero).trans_le
          ((le_max_right α _).trans (hδ_lub.1 (Set.mem_range_self 0))),
        { not_isMin := fun hmin ↦ by
            have hlt : seq 0 < δ :=
              (hseq_mono Nat.zero_lt_one).trans_le (hδ_lub.1 (Set.mem_range_self 1))
            exact hlt.not_ge (hmin hlt.le)
          isSuccPrelimit := fun b hcov ↦ by
            obtain ⟨n, hbn⟩ := hex_seq_gt b hcov.lt
            have hle : Order.succ b ≤ δ :=
              (Order.succ_le_of_lt hbn).trans (hδ_lub.1 (Set.mem_range_self n))
            have hlt : Order.succ b < δ := hle.lt_of_ne fun heq ↦ by
              have hsn_eq : seq n = δ :=
                le_antisymm (hδ_lub.1 (Set.mem_range_self n)) (heq ▸ Order.succ_le_of_lt hbn)
              exact ((hseq_mono (Nat.lt_succ_self n)).trans_le
                (hδ_lub.1 (Set.mem_range_self (n + 1)))).not_ge (le_of_eq hsn_eq.symm)
            exact hcov.2 (Order.lt_succ b) hlt },
        fun β hβ ↦ ?_⟩, (le_max_left α _).trans (hδ_lub.1 (Set.mem_range_self 0))⟩
      obtain ⟨n, hβ_lt_sn⟩ := hex_seq_gt β hβ
      have hproj_le : projOmegaOne (Mchain β) ≤ projOmegaOne (Mchain (seq n)) :=
        projOmegaOne_le_of_forall fun γ hγ ↦ le_projOmegaOne_of_mem (hMchain_mono hβ_lt_sn.le hγ)
      exact (hproj_le.trans_lt (Order.lt_succ _)).trans_le
        ((le_max_right _ _).trans (hδ_lub.1 (Set.mem_range_self (n + 1))))
  have hC_lim_dual : C_lim ∈ J.dualFilter := by
    rw [Order.Ideal.mem_dualFilter_iff]
    exact hNS_le ((Order.mem_nonstationaryIdeal_iff).mpr (by
      simpa only [compl_compl] using IsClub.mem_clubFilter hC_lim_club))
  have hnonempty : (B ∩ (C_lim ∩ diagBadᶜ)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : B ⊆ C_limᶜ ∪ diagBad := fun x hxB ↦
      if hxC : x ∈ C_lim then Or.inr (by_contra fun hxD ↦
        (Set.eq_empty_iff_forall_notMem.mp hemp x) ⟨hxB, hxC, hxD⟩)
      else Or.inl hxC
    exact hB (J.lower hsub (J.sup_mem (Order.Ideal.mem_dualFilter_iff.mp hC_lim_dual) hdiagBad_mem))
  obtain ⟨δ, hδB, ⟨_, hδ_lim, hδ_closed⟩, hδ_not_diag⟩ := hnonempty
  let Mδ : Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u}) :=
    have : Countable (Set.Iio δ) := by
      have hlt := Forcing.mk_Iio_toType_lt δ
      rw [lt_aleph_one_iff, le_aleph0_iff_set_countable] at hlt
      exact hlt.to_subtype
    ⟨⋃ β : Set.Iio δ, (Mchain β.1 : Set (H_ burkeTheta.{u} : Set ZFSet.{u})),
      Set.countable_iUnion fun β ↦ Set.CountableSubset.countable_coe (Mchain β.1)⟩
  have hMδ_in_skol : Mδ ∈ Set.CountableSubset.skolemClosedSet hSkol := by
    obtain ⟨f, hf_mono, hf_lub⟩ := exists_strictMono_isLUB_of_isSuccLimit_omegaOne hδ_lim
    have hMδ_eq : Mδ = Set.CountableSubset.omegaSup fun n ↦ Mchain (f n) := by
      ext z
      simp only [Mδ, Set.CountableSubset.mem_omegaSup_iff, Set.CountableSubset.mem_mk,
        Set.mem_iUnion, Subtype.exists]
      refine ⟨fun ⟨β, hβδ, hz⟩ ↦ ?_, fun ⟨n, hz⟩ ↦ ⟨f n, ?_, hz⟩⟩
      · by_contra! hall
        have hub : β ∈ upperBounds (Set.range f) := by
          rintro _ ⟨n, rfl⟩; exact le_of_not_gt fun hβfn ↦ hall n (hMchain_mono hβfn.le hz)
        exact hβδ.not_ge (hf_lub.2 hub)
      · exact (hf_lub.1 (Set.mem_range_self n)).lt_of_ne fun heq ↦
          ((heq ▸ hf_lub.1 (Set.mem_range_self (n + 1))) : f (n + 1) ≤ f n).not_gt
            (hf_mono (Nat.lt_succ_self n))
    rw [hMδ_eq]
    refine (Set.CountableSubset.isClub_skolemClosedSet hSkol).isOmegaChainClosed
      (fun n ↦ Mchain (f n)) (hMchain_mono.comp hf_mono.monotone) fun n ↦ ?_
    rw [hMchain_eq (f n)]; exact Set.CountableSubset.skolemClosure_mem_skolemClosedSet hSkol _
  have hMδ_base := (hSkol_sub hMδ_in_skol).2
  have hproj_eq : projOmegaOne Mδ = δ := by
    refine le_antisymm (projOmegaOne_le_of_forall fun α hα ↦ ?_) ?_
    · obtain ⟨β, hβM⟩ := Set.mem_iUnion.mp hα
      exact ((le_projOmegaOne_of_mem hβM).trans_lt (hδ_closed β.1 β.2)).le
    · refine le_of_not_gt fun hlt ↦ ?_
      have hlub : IsLUB (Set.Iio δ) δ :=
        ⟨fun _ h ↦ h.le, fun b hb ↦ le_of_not_gt fun hlt' ↦
          (Order.lt_succ b).not_ge (hb (hδ_lim.succ_lt hlt'))⟩
      exact hlt.not_ge (hlub.2 fun β hβ ↦
        le_projOmegaOne_of_mem (Set.mem_iUnion.mpr ⟨⟨β, hβ⟩, hMchain_ord β⟩))
  have hMδ_burke : IsBurkeModel J Mδ := by
    refine ⟨hMδ_base.1, hMδ_base.2, fun A hAJ hAM hδA ↦ ?_⟩
    obtain ⟨β, hβAM⟩ := Set.mem_iUnion.mp hAM
    rw [hproj_eq] at hδA
    exact hδ_not_diag (Set.mem_diagUnion_iff.mpr ⟨β.1, β.2,
      Set.mem_iUnion₂.mpr ⟨A, ⟨hAJ, hβAM⟩, hδA⟩⟩)
  exact ⟨Mδ, ⟨hMδ_burke, hproj_eq.symm ▸ hδB⟩, (hSkol_sub hMδ_in_skol).1⟩

/-- Burke's stationary set `S_J = {M ∈ [H(θ)]^ω | IsBurkeModel J M}`. -/
def burkeStationary (J : Order.Ideal (Set OmegaOne.{u})) :
    Set (Set.CountableSubset (H_ burkeTheta.{u} : Set ZFSet.{u})) :=
  {M | IsBurkeModel J M}

/-- For every fine normal ideal `J` on `ω₁`, `burkeStationary J` is stationary in `[H(θ)]^ω`. -/
theorem isStationary_burkeStationary {J : Order.Ideal (Set OmegaOne.{u})}
    (hJ : J.IsFineNormal) : Set.CountableSubset.IsStationary (burkeStationary J) := by
  have heq : burkeStationary J =
      {M ∈ burkeStationary J | projOmegaOne M ∈ (Set.univ : Set OmegaOne.{u})} := by
    ext M; simp [burkeStationary]
  rw [heq]; exact isStationary_burkeStationary_inter_preimage hJ hJ.univ_notMem

/-- If `A ∈ J`, then `{M ∈ burkeStationary J | sup(M ∩ ω₁) ∈ A}` is non-stationary in `[H(θ)]^ω`. -/
theorem not_isStationary_burkeStationary_inter_preimage
    {J : Order.Ideal (Set OmegaOne.{u})} {A : Set OmegaOne.{u}} (hA : A ∈ J) :
    ¬ Set.CountableSubset.IsStationary
      {M ∈ burkeStationary J | projOmegaOne M ∈ A} := by
  rw [Set.CountableSubset.not_isStationary_iff]
  refine ⟨Set.Ici (Set.CountableSubset.singleton (encodeSubH A)),
    Set.CountableSubset.isClub_Ici _, Set.disjoint_left.mpr fun M hM hM_club ↦ ?_⟩
  exact hM.1.2.2 A hA ((Set.CountableSubset.singleton_le_iff).mp hM_club) hM.2

end BurkeStationary

end Papers.arxiv_2307_07369
