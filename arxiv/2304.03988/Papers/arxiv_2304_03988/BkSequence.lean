module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Igor S. Sergeev, "An explicit finite $B_k$-sequence", arXiv:2304.03988 (2023-04-08 preprint),
https://arxiv.org/abs/2304.03988. Original paper copyright (c) 2023 Igor S. Sergeev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.HigherSidon

import Mathlib.Data.Sym.Card

/-!
# Finite $B_k$-Sequences and Elementary Packing Bounds

This module formalizes the Introduction results of Igor S. Sergeev,
*An explicit finite $B_k$-sequence* (`arXiv:2304.03988`, 2023-04-08 preprint), building on
`Set.IsMulSidonOfOrder` and `Set.IsAddSidonOfOrder` from
`PaperLib.Combinatorics.Additive.HigherSidon` (where
`Set.isAddSidonOfOrder_two_one_iff_isAddSidon` identifies $B_2$-sequences with additive Sidon
sequences).

## Main declarations

* `Papers.arxiv_2304_03988.isMulSidonOfOrder_one_iff_multiset_eq`,
  `Papers.arxiv_2304_03988.isAddSidonOfOrder_one_iff_multiset_eq`,
  `Papers.arxiv_2304_03988.prod_eq_iff_multiset_eq_of_isMulSidonOfOrder`,
  `Papers.arxiv_2304_03988.sum_eq_iff_multiset_eq_of_isAddSidonOfOrder`:
  multiset-of-summands / multiset-of-factors characterization of $B_k[1]$ sets.
* `Papers.arxiv_2304_03988.isMulSidonOfOrder_of_monoidHom_injOn`,
  `Papers.arxiv_2304_03988.isAddSidonOfOrder_of_addMonoidHom_injOn`,
  `Papers.arxiv_2304_03988.isMulSidonOfOrder_image_of_monoidHom_injective`,
  `Papers.arxiv_2304_03988.isAddSidonOfOrder_image_of_addMonoidHom_injective`,
  `Papers.arxiv_2304_03988.isAddSidonOfOrder_of_zmod_natCast_lt`:
  homomorphism transfer and lifting from $\mathbb{Z}_N$ to $\mathbb{N}$ and $\mathbb{Z}$.
* `Papers.arxiv_2304_03988.card_mul_sub_one_choose_le_card_of_isMulSidonOfOrder`,
  `Papers.arxiv_2304_03988.card_add_sub_one_choose_le_card_of_isAddSidonOfOrder`,
  `Papers.arxiv_2304_03988.card_add_sub_one_choose_le_of_isAddSidonOfOrder_zmod`,
  `Papers.arxiv_2304_03988.exists_isAddSidonOfOrder_zmod_seven`,
  `Papers.arxiv_2304_03988.not_isAddSidonOfOrder_of_card_three_zmod_five`:
  combinatorial packing lower bound $N \ge \binom{n + k - 1}{k}$ and modular witnesses.
* `Papers.arxiv_2304_03988.expBkFinset`, `Papers.arxiv_2304_03988.expBkFinset_def`,
  `Papers.arxiv_2304_03988.expBkFinset_zero`, `Papers.arxiv_2304_03988.mem_expBkFinset_iff`,
  `Papers.arxiv_2304_03988.card_expBkFinset`, `Papers.arxiv_2304_03988.card_expBkFinset_one`,
  `Papers.arxiv_2304_03988.isAddSidonOfOrder_expBkFinset`,
  `Papers.arxiv_2304_03988.expBkFinset_two_three`,
  `Papers.arxiv_2304_03988.card_expBkFinset_two_three`,
  `Papers.arxiv_2304_03988.isAddSidonOfOrder_expBkFinset_two_three`,
  `Papers.arxiv_2304_03988.expBkFinset_one_three`,
  `Papers.arxiv_2304_03988.card_expBkFinset_one_three`:
  the exponential $B_k$-sequence $\{k, k^2, \dots, k^n\}$ in $\mathbb{N}$ for $2 \le k$,
  together with concrete non-vacuity and $k = 1$ collapse witnesses.
* `Papers.arxiv_2304_03988.intExpBkFinset`, `Papers.arxiv_2304_03988.intExpBkFinset_def`,
  `Papers.arxiv_2304_03988.intExpBkFinset_zero`,
  `Papers.arxiv_2304_03988.mem_intExpBkFinset_iff`,
  `Papers.arxiv_2304_03988.coe_intExpBkFinset`,
  `Papers.arxiv_2304_03988.card_intExpBkFinset`,
  `Papers.arxiv_2304_03988.card_intExpBkFinset_one`,
  `Papers.arxiv_2304_03988.isAddSidonOfOrder_intExpBkFinset`,
  `Papers.arxiv_2304_03988.intExpBkFinset_two_three`,
  `Papers.arxiv_2304_03988.card_intExpBkFinset_two_three`,
  `Papers.arxiv_2304_03988.isAddSidonOfOrder_intExpBkFinset_two_three`,
  `Papers.arxiv_2304_03988.intExpBkFinset_one_three`,
  `Papers.arxiv_2304_03988.card_intExpBkFinset_one_three`:
  the exponential $B_k$-sequence $\{k, k^2, \dots, k^n\}$ in $\mathbb{Z}$ for $2 \le k$,
  together with concrete non-vacuity and $k = 1$ collapse witnesses.

## Source correspondence

Introduction (`{\bf Introduction.}`) of `main.tex`:
* Definition of $\mathcal{B}_k$-sequence via equal $k$-element sums iff equal multisets:
  `Papers.arxiv_2304_03988.isMulSidonOfOrder_one_iff_multiset_eq`,
  `Papers.arxiv_2304_03988.isAddSidonOfOrder_one_iff_multiset_eq`,
  `Papers.arxiv_2304_03988.prod_eq_iff_multiset_eq_of_isMulSidonOfOrder`,
  `Papers.arxiv_2304_03988.sum_eq_iff_multiset_eq_of_isAddSidonOfOrder`.
* Identification of $\mathcal{B}_2$-sequences with Sidon sequences:
  `Set.isAddSidonOfOrder_two_one_iff_isAddSidon` (imported from
  `PaperLib.Combinatorics.Additive.HigherSidon`).
* Modular packing bound $N \ge \binom{n+k-1}{k}$:
  `Papers.arxiv_2304_03988.card_add_sub_one_choose_le_card_of_isAddSidonOfOrder`,
  `Papers.arxiv_2304_03988.card_add_sub_one_choose_le_of_isAddSidonOfOrder_zmod`.
* Exponential example $\{k, k^2, \ldots, k^n\}$:
  `Papers.arxiv_2304_03988.expBkFinset`, `Papers.arxiv_2304_03988.card_expBkFinset`,
  `Papers.arxiv_2304_03988.isAddSidonOfOrder_expBkFinset`,
  `Papers.arxiv_2304_03988.intExpBkFinset`, `Papers.arxiv_2304_03988.card_intExpBkFinset`,
  `Papers.arxiv_2304_03988.isAddSidonOfOrder_intExpBkFinset`.
-/

public section

namespace Papers.arxiv_2304_03988

open Finset

/-! ### Multiset Characterization of $B_k[1]$ Sets -/

section MultisetCharacterization

variable {α : Type*} [CommMonoid α]

/-- A subset `B` of a commutative monoid `α` is a multiplicative $B_k[1]$ set if and only if any
two `k`-tuples in `B` with equal products have identical multisets of factors. -/
@[to_additive isAddSidonOfOrder_one_iff_multiset_eq
/-- A subset `B` of an additive commutative monoid `α` is an additive $B_k[1]$ set if and only if
any two `k`-tuples in `B` with equal sums have identical multisets of summands. -/]
theorem isMulSidonOfOrder_one_iff_multiset_eq {B : Set α} {k : ℕ} :
    Set.IsMulSidonOfOrder B k 1 ↔
      ∀ a b : Fin k → α, (∀ i, a i ∈ B) → (∀ i, b i ∈ B) →
        (∏ i, a i) = ∏ i, b i →
          Multiset.ofList (List.ofFn a) = Multiset.ofList (List.ofFn b) := by
  classical
  refine ⟨fun hB a b ha hb hprod ↦ ?_, fun h p F hF ↦ ?_⟩
  · let m₁ : Sym α k := ⟨Multiset.ofList (List.ofFn a), by simp⟩
    let m₂ : Sym α k := ⟨Multiset.ofList (List.ofFn b), by simp⟩
    have hm₁ : (∀ x ∈ m₁, x ∈ B) ∧ (m₁ : Multiset α).prod = ∏ i, a i := by
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa [m₁] using hx)
        exact ha i
      · change (Multiset.ofList (List.ofFn a)).prod = ∏ i, a i
        rw [Multiset.prod_coe, List.prod_ofFn]
    have hm₂ : (∀ x ∈ m₂, x ∈ B) ∧ (m₂ : Multiset α).prod = ∏ i, a i := by
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (by simpa [m₂] using hx)
        exact hb i
      · change (Multiset.ofList (List.ofFn b)).prod = ∏ i, a i
        rw [Multiset.prod_coe, List.prod_ofFn, hprod]
    have hcard : ({m₁, m₂} : Finset (Sym α k)).card ≤ 1 := hB (∏ i, a i) {m₁, m₂} fun m hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hm₁
      · rw [Finset.mem_singleton.mp hm']
        exact hm₂
    have hm_eq : m₁ = m₂ := Finset.card_le_one.mp hcard m₁
      (Finset.mem_insert_self m₁ {m₂}) m₂
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂))
    exact congrArg Sym.toMultiset hm_eq
  · refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    rcases m₁ with ⟨⟨l₁⟩, hk₁⟩
    rcases m₂ with ⟨⟨l₂⟩, hk₂⟩
    have hl₁ : l₁.length = k := by simpa using hk₁
    have hl₂ : l₂.length = k := by simpa using hk₂
    let a : Fin k → α := fun i ↦ l₁[i.1]'(i.2.trans_eq hl₁.symm)
    let b : Fin k → α := fun i ↦ l₂[i.1]'(i.2.trans_eq hl₂.symm)
    have hfa : List.ofFn a = l₁ := by
      refine List.ext_get (by simp [hl₁]) fun n h₁ h₂ ↦ ?_
      simp [a]
    have hfb : List.ofFn b = l₂ := by
      refine List.ext_get (by simp [hl₂]) fun n h₁ h₂ ↦ ?_
      simp [b]
    have ha : ∀ i, a i ∈ B := fun i ↦ (hF _ hm₁).1 (a i) (by
      change a i ∈ Multiset.ofList l₁
      rw [← hfa, Multiset.mem_coe, List.mem_ofFn]
      exact ⟨i, rfl⟩)
    have hb : ∀ i, b i ∈ B := fun i ↦ (hF _ hm₂).1 (b i) (by
      change b i ∈ Multiset.ofList l₂
      rw [← hfb, Multiset.mem_coe, List.mem_ofFn]
      exact ⟨i, rfl⟩)
    have hprod : (∏ i, a i) = ∏ i, b i := by
      calc ∏ i, a i = (List.ofFn a).prod := (List.prod_ofFn).symm
        _ = (Multiset.ofList l₁).prod := by rw [hfa, Multiset.prod_coe]
        _ = p := (hF _ hm₁).2
        _ = (Multiset.ofList l₂).prod := (hF _ hm₂).2.symm
        _ = (List.ofFn b).prod := by rw [hfb, Multiset.prod_coe]
        _ = ∏ i, b i := List.prod_ofFn
    have hmult : Multiset.ofList l₁ = Multiset.ofList l₂ := by
      simpa [hfa, hfb] using h a b ha hb hprod
    exact Sym.ext hmult

/-- In a multiplicative $B_k[1]$ set `B`, two `k`-tuples with entries in `B` have equal products
if and only if their multisets of factors coincide. -/
@[to_additive
/-- In an additive $B_k[1]$ set `B`, two `k`-tuples with entries in `B` have equal sums if and only
if their multisets of summands coincide. -/]
theorem prod_eq_iff_multiset_eq_of_isMulSidonOfOrder {B : Set α} {k : ℕ}
    (hB : Set.IsMulSidonOfOrder B k 1) {a b : Fin k → α}
    (ha : ∀ i, a i ∈ B) (hb : ∀ i, b i ∈ B) :
    (∏ i, a i) = ∏ i, b i ↔
      Multiset.ofList (List.ofFn a) = Multiset.ofList (List.ofFn b) :=
  ⟨isMulSidonOfOrder_one_iff_multiset_eq.mp hB a b ha hb, fun h ↦ by
    have hprod := congrArg Multiset.prod h
    simpa [Multiset.prod_coe, List.prod_ofFn] using hprod⟩

end MultisetCharacterization

/-! ### Homomorphism Transfer Lemmas -/

section HomomorphismTransfer

private lemma multiset_count_map_eq_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Set α} {f : α → β} (hf : S.InjOn f) {m : Multiset α} (hm : ∀ a ∈ m, a ∈ S)
    {x : α} (hx : x ∈ S) :
    (m.map f).count (f x) = m.count x := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha : a ∈ S := hm a (Multiset.mem_cons_self a m)
    have hm' : ∀ b ∈ m, b ∈ S := fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb)
    simp only [Multiset.map_cons, Multiset.count_cons, ih hm']
    by_cases hxa : x = a
    · subst hxa
      simp
    · have hfxa : f x ≠ f a := fun h ↦ hxa (hf hx ha h)
      simp [hfxa, hxa]

private lemma exists_multiset_preimage_of_forall_mem_image {α β : Type*} {S : Set α} {f : α → β}
    {m : Multiset β} (hm : ∀ b ∈ m, b ∈ f '' S) :
    ∃ m₀ : Multiset α, (∀ a ∈ m₀, a ∈ S) ∧ m₀.map f = m := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons b m ih =>
    obtain ⟨a, haS, rfl⟩ := hm b (Multiset.mem_cons_self b m)
    obtain ⟨m₀, hm₀S, hm₀map⟩ := ih fun c hc ↦ hm c (Multiset.mem_cons_of_mem hc)
    refine ⟨a ::ₘ m₀, fun x hx ↦ ?_, by simp [hm₀map]⟩
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact haS
    · exact hm₀S x hx'

variable {α β : Type*} [CommMonoid α] [CommMonoid β]

/-- If a monoid homomorphism `f : α →* β` is injective on `S` and `f '' S` is a multiplicative
$B_k[g]$ set, then `S` is a multiplicative $B_k[g]$ set. -/
@[to_additive
/-- If an additive monoid homomorphism `f : α →+ β` is injective on `S` and `f '' S` is an
additive $B_k[g]$ set, then `S` is an additive $B_k[g]$ set. -/]
theorem isMulSidonOfOrder_of_monoidHom_injOn {S : Set α} {k g : ℕ} {f : α →* β}
    (hf : S.InjOn f) (hS : Set.IsMulSidonOfOrder (f '' S) k g) :
    Set.IsMulSidonOfOrder S k g := by
  classical
  intro p F hF
  have hinj : (F : Set (Sym α k)).InjOn (Sym.map f) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hmap : (m₁ : Multiset α).map f = (m₂ : Multiset α).map f := by
      simpa only [Sym.coe_map] using congrArg Sym.toMultiset heq
    refine Sym.ext (Multiset.ext.mpr fun x ↦ ?_)
    by_cases hx : x ∈ S
    · have hc₁ : (m₁ : Multiset α).count x = ((m₁ : Multiset α).map f).count (f x) :=
        (multiset_count_map_eq_of_injOn hf (fun a ha ↦ (hF m₁ hm₁).1 a ha) hx).symm
      have hc₂ : (m₂ : Multiset α).count x = ((m₂ : Multiset α).map f).count (f x) :=
        (multiset_count_map_eq_of_injOn hf (fun a ha ↦ (hF m₂ hm₂).1 a ha) hx).symm
      rw [hc₁, hc₂, hmap]
    · have hx₁ : x ∉ (m₁ : Multiset α) := fun hmem ↦ hx ((hF m₁ hm₁).1 x hmem)
      have hx₂ : x ∉ (m₂ : Multiset α) := fun hmem ↦ hx ((hF m₂ hm₂).1 x hmem)
      rw [Multiset.count_eq_zero_of_notMem hx₁, Multiset.count_eq_zero_of_notMem hx₂]
  rw [← Finset.card_image_of_injOn hinj]
  refine hS (f p) (F.image (Sym.map f)) fun m' hm' ↦ ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Sym.mem_map.mp hb
    exact ⟨a, (hF m hm).1 a ha, rfl⟩
  · rw [Sym.coe_map, Multiset.prod_hom (m : Multiset α) f, (hF m hm).2]

/-- If a monoid homomorphism `f : α →* β` is injective and `S` is a multiplicative $B_k[g]$ set,
then `f '' S` is a multiplicative $B_k[g]$ set. -/
@[to_additive
/-- If an additive monoid homomorphism `f : α →+ β` is injective and `S` is an additive $B_k[g]$
set, then `f '' S` is an additive $B_k[g]$ set. -/]
theorem isMulSidonOfOrder_image_of_monoidHom_injective {S : Set α} {k g : ℕ} {f : α →* β}
    (hf : Function.Injective f) (hS : Set.IsMulSidonOfOrder S k g) :
    Set.IsMulSidonOfOrder (f '' S) k g := by
  classical
  intro p F hF
  rcases F.eq_empty_or_nonempty with rfl | ⟨m₁, hm₁⟩
  · simp
  · have hex : ∀ m ∈ F, ∃ m₀ : Sym α k, (∀ a ∈ m₀, a ∈ S) ∧ Sym.map f m₀ = m := by
      intro m hm
      obtain ⟨m₀, hm₀S, hm₀map⟩ := exists_multiset_preimage_of_forall_mem_image (hF m hm).1
      have hcard : m₀.card = k := by
        rw [← Multiset.card_map f m₀, hm₀map]
        exact m.2
      exact ⟨⟨m₀, hcard⟩, hm₀S, Sym.ext hm₀map⟩
    let F₀ : Finset (Sym α k) := F.attach.image fun m ↦ (hex m.1 m.2).choose
    have hcard_le : F.card ≤ F₀.card := by
      refine (Finset.card_le_card fun m hm ↦ ?_).trans (Finset.card_image_le (f := Sym.map f))
      exact Finset.mem_image.mpr
        ⟨(hex m hm).choose, Finset.mem_image_of_mem _ (Finset.mem_attach F ⟨m, hm⟩),
          (hex m hm).choose_spec.2⟩
    let m₀₁ : Sym α k := (hex m₁ hm₁).choose
    let p₀ : α := (m₀₁ : Multiset α).prod
    refine hcard_le.trans (hS p₀ F₀ fun m₀ hm₀ ↦ ?_)
    obtain ⟨m, hmF, rfl⟩ := Finset.mem_image.mp hm₀
    have hspec := (hex m.1 m.2).choose_spec
    refine ⟨hspec.1, hf ?_⟩
    have hm_map : ((hex m.1 m.2).choose : Multiset α).map f = (m.1 : Multiset β) :=
      congrArg Sym.toMultiset hspec.2
    have hm₁_map : (m₀₁ : Multiset α).map f = (m₁ : Multiset β) :=
      congrArg Sym.toMultiset (hex m₁ hm₁).choose_spec.2
    calc f (((hex m.1 m.2).choose : Multiset α).prod)
        = (((hex m.1 m.2).choose : Multiset α).map f).prod :=
          (Multiset.prod_hom _ f).symm
      _ = (m.1 : Multiset β).prod := by rw [hm_map]
      _ = p := (hF m.1 m.2).2
      _ = (m₁ : Multiset β).prod := (hF m₁ hm₁).2.symm
      _ = ((m₀₁ : Multiset α).map f).prod := by rw [hm₁_map]
      _ = f p₀ := Multiset.prod_hom (m₀₁ : Multiset α) f

end HomomorphismTransfer

section ZModLift

/-- If `A : Finset ℕ` has all elements strictly less than `N` and its modular reduction in
`ZMod N` is an additive $B_k[1]$ set, then `A` is an additive $B_k[1]$ set in both `ℕ` and `ℤ`. -/
theorem isAddSidonOfOrder_of_zmod_natCast_lt {A : Finset ℕ} {N k : ℕ}
    (hAN : ∀ a ∈ A, a < N)
    (hA : Set.IsAddSidonOfOrder
      ((A.image (Nat.cast : ℕ → ZMod N) : Finset (ZMod N)) : Set (ZMod N)) k 1) :
    Set.IsAddSidonOfOrder (A : Set ℕ) k 1 ∧
      Set.IsAddSidonOfOrder ((A.image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) k 1 := by
  have himg : ((Nat.castAddMonoidHom (ZMod N) : ℕ →+ ZMod N) '' (A : Set ℕ)) =
      ((A.image (Nat.cast : ℕ → ZMod N) : Finset (ZMod N)) : Set (ZMod N)) := by
    rw [Finset.coe_image]
    rfl
  have hinj : (A : Set ℕ).InjOn (Nat.castAddMonoidHom (ZMod N)) := by
    intro a ha b hb hab
    have hval := congrArg ZMod.val hab
    change (a : ZMod N).val = (b : ZMod N).val at hval
    rwa [ZMod.val_natCast_of_lt (hAN a (Finset.mem_coe.mp ha)),
      ZMod.val_natCast_of_lt (hAN b (Finset.mem_coe.mp hb))] at hval
  have hNat : Set.IsAddSidonOfOrder (A : Set ℕ) k 1 :=
    isAddSidonOfOrder_of_addMonoidHom_injOn hinj (himg ▸ hA)
  have hIntImg : ((Nat.castAddMonoidHom ℤ : ℕ →+ ℤ) '' (A : Set ℕ)) =
      ((A.image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) := by
    rw [Finset.coe_image]
    rfl
  have hInt : Set.IsAddSidonOfOrder
      ((A.image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) k 1 :=
    hIntImg ▸ isAddSidonOfOrder_image_of_addMonoidHom_injective Nat.cast_injective hNat
  exact ⟨hNat, hInt⟩

end ZModLift

/-! ### Combinatorial Packing Lower Bound -/

section PackingBound

private lemma card_sym {α : Type*} [DecidableEq α] (A : Finset α) (k : ℕ) :
    (A.sym k).card = (A.card + k - 1).choose k := by
  have hattach : (A.attach.map (Function.Embedding.subtype (· ∈ A))) = A := by
    ext x
    simp
  have huniv : A.attach = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x ↦ Finset.mem_attach A x
  have hsym : A.sym k =
      ((Finset.univ : Finset A).sym k).map
        ⟨Sym.map (Function.Embedding.subtype (· ∈ A)),
          Sym.map_injective Subtype.coe_injective k⟩ := by
    conv_lhs => rw [← hattach]
    rw [Finset.sym_map, huniv]
  rw [hsym, Finset.card_map, Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose,
    Fintype.card_coe]

/-- Packing lower bound in a finite commutative monoid: if `A : Finset G` is a multiplicative
$B_k[1]$ set, then `(A.card + k - 1).choose k ≤ Fintype.card G`. -/
@[to_additive card_add_sub_one_choose_le_card_of_isAddSidonOfOrder
/-- Packing lower bound in a finite additive commutative monoid: if `A : Finset G` is an additive
$B_k[1]$ set, then `(A.card + k - 1).choose k ≤ Fintype.card G`. -/]
theorem card_mul_sub_one_choose_le_card_of_isMulSidonOfOrder
    {G : Type*} [CommMonoid G] [Fintype G] {A : Finset G} {k : ℕ}
    (hA : Set.IsMulSidonOfOrder (A : Set G) k 1) :
    (A.card + k - 1).choose k ≤ Fintype.card G := by
  classical
  rw [← card_sym A k, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun m : Sym G k ↦ (m : Multiset G).prod)
    (fun _ _ ↦ Finset.mem_univ _) fun m₁ hm₁ m₂ hm₂ hprod ↦ ?_
  have hm₁_mem : ∀ a ∈ m₁, a ∈ (A : Set G) := fun a ha ↦
    Finset.mem_coe.mpr (Finset.mem_sym_iff.mp (Finset.mem_coe.mp hm₁) a ha)
  have hm₂_mem : ∀ a ∈ m₂, a ∈ (A : Set G) := fun a ha ↦
    Finset.mem_coe.mpr (Finset.mem_sym_iff.mp (Finset.mem_coe.mp hm₂) a ha)
  have hcard : ({m₁, m₂} : Finset (Sym G k)).card ≤ 1 :=
    hA (m₁ : Multiset G).prod {m₁, m₂} fun m hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact ⟨hm₁_mem, rfl⟩
      · rw [Finset.mem_singleton.mp hm']
        exact ⟨hm₂_mem, hprod.symm⟩
  exact Finset.card_le_one.mp hcard m₁
    (Finset.mem_insert_self m₁ {m₂}) m₂
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂))

/-- Modular packing lower bound: if `ZMod N` (with `[NeZero N]`) contains an additive $B_k[1]$
subset `A`, then `(A.card + k - 1).choose k ≤ N`. -/
theorem card_add_sub_one_choose_le_of_isAddSidonOfOrder_zmod {N k : ℕ} [NeZero N]
    {A : Finset (ZMod N)} (hA : Set.IsAddSidonOfOrder (A : Set (ZMod N)) k 1) :
    (A.card + k - 1).choose k ≤ N := by
  simpa [ZMod.card] using card_add_sub_one_choose_le_card_of_isAddSidonOfOrder hA

/-- Non-vacuity witness for the modular packing bound: `{0, 1, 3}` is a size-$3$ additive
$B_2[1]$ set in `ZMod 7` (matching $\binom{3 + 2 - 1}{2} = 6 \le 7$). -/
theorem exists_isAddSidonOfOrder_zmod_seven :
    ∃ A : Finset (ZMod 7), A.card = 3 ∧ Set.IsAddSidonOfOrder (A : Set (ZMod 7)) 2 1 :=
  ⟨{0, 1, 3}, by decide⟩

/-- Packing impossibility witness: `ZMod 5` contains no size-$3$ additive $B_2[1]$ set because
$\binom{3 + 2 - 1}{2} = 6 > 5$. -/
theorem not_isAddSidonOfOrder_of_card_three_zmod_five (A : Finset (ZMod 5)) (hA : A.card = 3) :
    ¬ Set.IsAddSidonOfOrder (A : Set (ZMod 5)) 2 1 := by
  intro hSidon
  have hle := card_add_sub_one_choose_le_of_isAddSidonOfOrder_zmod hSidon
  rw [hA] at hle
  revert hle
  decide

end PackingBound

/-! ### The Exponential $B_k$-Sequence `{k, k^2, ..., k^n}` -/

section ExponentialBk

/-- The exponential finite set `{k, k^2, ..., k^n}` in `ℕ`. -/
@[expose] def expBkFinset (k n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).image (fun i ↦ k ^ i)

/-- Definitional equality unfolding `Papers.arxiv_2304_03988.expBkFinset`. -/
theorem expBkFinset_def (k n : ℕ) :
    expBkFinset k n = (Finset.Icc 1 n).image (fun i ↦ k ^ i) :=
  rfl

/-- At `n = 0`, `Papers.arxiv_2304_03988.expBkFinset k 0` is empty. -/
@[simp, grind =]
theorem expBkFinset_zero (k : ℕ) : expBkFinset k 0 = ∅ := by
  simp [expBkFinset]

/-- Membership characterization for `Papers.arxiv_2304_03988.expBkFinset`. -/
@[simp, grind =]
theorem mem_expBkFinset_iff {k n x : ℕ} :
    x ∈ expBkFinset k n ↔ ∃ i ∈ Finset.Icc 1 n, k ^ i = x := by
  simp [expBkFinset]

/-- For `2 ≤ k`, `Papers.arxiv_2304_03988.expBkFinset k n` has cardinality `n`. -/
theorem card_expBkFinset {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (expBkFinset k n).card = n := by
  rw [expBkFinset, Finset.card_image_of_injective _ (Nat.pow_right_injective hk), Nat.card_Icc]
  omega

/-- At `k = 1` and `1 ≤ n`, `Papers.arxiv_2304_03988.expBkFinset 1 n` collapses to `{1}` and
has cardinality `1`. -/
theorem card_expBkFinset_one {n : ℕ} (hn : 1 ≤ n) :
    (expBkFinset 1 n).card = 1 := by
  have hconst : expBkFinset 1 n = {1} := by
    ext x
    simp only [mem_expBkFinset_iff, Finset.mem_Icc, one_pow, Finset.mem_singleton]
    exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; exact ⟨1, ⟨le_rfl, hn⟩, rfl⟩⟩
  rw [hconst, Finset.card_singleton]

private lemma pow_multiset_sum_lt {k : ℕ} (hk : 2 ≤ k) {u v : Multiset ℕ}
    (hcard : u.card = v.card) (hle : u.card ≤ k) (hdisj : ∀ x, x ∈ u → x ∉ v)
    (hu_pow : ∀ x ∈ u, ∃ i, x = k ^ i) (hv_pow : ∀ x ∈ v, ∃ i, x = k ^ i)
    {M : ℕ} (hMu : M ∈ u) (hM_max : ∀ y ∈ v, y ≤ M) :
    v.sum < u.sum := by
  obtain ⟨e, rfl⟩ := hu_pow M hMu
  obtain ⟨u', rfl⟩ := Multiset.exists_cons_of_mem hMu
  have hM_not_v : k ^ e ∉ v := hdisj (k ^ e) (Multiset.mem_cons_self _ _)
  have hk_pos : 1 ≤ k := by omega
  have hu'_ge : u'.card ≤ u'.sum := by
    simpa [smul_eq_mul, mul_one] using
      Multiset.card_nsmul_le_sum (s := u') (a := 1) fun x hx ↦ by
        obtain ⟨i, rfl⟩ := hu_pow x (Multiset.mem_cons_of_mem hx)
        exact Nat.one_le_pow i k hk_pos
  have he_pos : 1 ≤ e := by
    by_contra he0
    have hez : e = 0 := by omega
    subst hez
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hc := hcard
      simp [hv0] at hc
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hv_ne
    obtain ⟨j, rfl⟩ := hv_pow y hy
    have hle1 : k ^ j ≤ 1 := by simpa using hM_max (k ^ j) hy
    have hge1 : 1 ≤ k ^ j := Nat.one_le_pow j k hk_pos
    have heq1 : k ^ j = 1 := le_antisymm hle1 hge1
    rw [heq1] at hy
    exact hM_not_v (by simpa using hy)
  have hv_le : v.sum ≤ v.card * k ^ (e - 1) := by
    simpa [smul_eq_mul] using
      Multiset.sum_le_card_nsmul v (k ^ (e - 1)) fun y hy ↦ by
        obtain ⟨j, rfl⟩ := hv_pow y hy
        have hlt : k ^ j < k ^ e :=
          lt_of_le_of_ne (hM_max (k ^ j) hy) fun heq ↦ hM_not_v (heq ▸ hy)
        have hje : j < e := (Nat.pow_lt_pow_iff_right (by omega : 1 < k)).mp hlt
        exact Nat.pow_le_pow_right hk_pos (by omega)
  have hpow_e : k ^ e = k * k ^ (e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he_pos, pow_add, pow_one, mul_comm]
  have hr_le : v.card ≤ k := hcard ▸ hle
  have ht_pos : 0 < k ^ (e - 1) := Nat.pos_of_ne_zero (by positivity)
  have hcmp : v.card * k ^ (e - 1) < k ^ e + u'.card := by
    rw [hpow_e]
    rcases lt_or_eq_of_le hr_le with hlt | heq
    · have h1 : (v.card + 1) * k ^ (e - 1) ≤ k * k ^ (e - 1) :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_one_mul] at h1
      omega
    · have hc_eq : u'.card + 1 = k := by
        rw [← hcard, Multiset.card_cons] at heq
        exact heq
      rw [heq]
      omega
  have hu_sum : k ^ e + u'.card ≤ (k ^ e ::ₘ u').sum := by
    rw [Multiset.sum_cons]
    exact Nat.add_le_add_left hu'_ge _
  exact lt_of_le_of_lt hv_le (lt_of_lt_of_le hcmp hu_sum)

/-- For `2 ≤ k`, `Papers.arxiv_2304_03988.expBkFinset k n` is an additive $B_k[1]$ set in
`ℕ`. -/
theorem isAddSidonOfOrder_expBkFinset {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Set.IsAddSidonOfOrder (expBkFinset k n : Set ℕ) k 1 := by
  intro p F hF
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  by_contra hne
  have hm_ne : (m₁ : Multiset ℕ) ≠ (m₂ : Multiset ℕ) := fun h ↦ hne (Sym.ext h)
  let a : Multiset ℕ := (m₁ : Multiset ℕ)
  let b : Multiset ℕ := (m₂ : Multiset ℕ)
  let u : Multiset ℕ := a - b
  let v : Multiset ℕ := b - a
  have ha_card : a.card = k := Sym.card_coe
  have hb_card : b.card = k := Sym.card_coe
  have ha_split : u + a ∩ b = a := Multiset.sub_add_inter a b
  have hb_split : v + a ∩ b = b := by
    rw [Multiset.inter_comm]
    exact Multiset.sub_add_inter b a
  have hcard_uv : u.card = v.card := by
    have h1 : u.card + (a ∩ b).card = k := by
      rw [← Multiset.card_add, ha_split, ha_card]
    have h2 : v.card + (a ∩ b).card = k := by
      rw [← Multiset.card_add, hb_split, hb_card]
    omega
  have hu_le : u.card ≤ k := by
    have h1 : u.card + (a ∩ b).card = k := by
      rw [← Multiset.card_add, ha_split, ha_card]
    omega
  have hsum_uv : u.sum = v.sum := by
    have hs1 : u.sum + (a ∩ b).sum = p := by
      rw [← Multiset.sum_add, ha_split]
      exact (hF m₁ hm₁).2
    have hs2 : v.sum + (a ∩ b).sum = p := by
      rw [← Multiset.sum_add, hb_split]
      exact (hF m₂ hm₂).2
    omega
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hu_card0 : u.card = 0 := by rw [hu0, Multiset.card_zero]
    have hv_card0 : v.card = 0 := hcard_uv.symm.trans hu_card0
    have hv0 : v = 0 := Multiset.card_eq_zero.mp hv_card0
    have hab : a = b := by
      calc a = u + a ∩ b := ha_split.symm
        _ = v + a ∩ b := by rw [hu0, hv0]
        _ = b := hb_split
    exact hm_ne hab
  have hdisj_uv : ∀ x, x ∈ u → x ∉ v := fun x hxu hxv ↦ by
    have hcx1 : 0 < u.count x := Multiset.count_pos.mpr hxu
    have hcx2 : 0 < v.count x := Multiset.count_pos.mpr hxv
    simp only [u, v, Multiset.count_sub] at hcx1 hcx2
    omega
  have hdisj_vu : ∀ x, x ∈ v → x ∉ u := fun x hxv hxu ↦ hdisj_uv x hxu hxv
  have ha_pow : ∀ x ∈ a, ∃ i, x = k ^ i := fun x hx ↦ by
    have hx_mem : x ∈ expBkFinset k n := Finset.mem_coe.mp ((hF m₁ hm₁).1 x hx)
    obtain ⟨i, _, rfl⟩ := mem_expBkFinset_iff.mp hx_mem
    exact ⟨i, rfl⟩
  have hb_pow : ∀ x ∈ b, ∃ i, x = k ^ i := fun x hx ↦ by
    have hx_mem : x ∈ expBkFinset k n := Finset.mem_coe.mp ((hF m₂ hm₂).1 x hx)
    obtain ⟨i, _, rfl⟩ := mem_expBkFinset_iff.mp hx_mem
    exact ⟨i, rfl⟩
  have hu_pow : ∀ x ∈ u, ∃ i, x = k ^ i := fun x hx ↦
    ha_pow x (ha_split ▸ Multiset.mem_add.mpr (Or.inl hx))
  have hv_pow : ∀ x ∈ v, ∃ i, x = k ^ i := fun x hx ↦
    hb_pow x (hb_split ▸ Multiset.mem_add.mpr (Or.inl hx))
  let S : Finset ℕ := u.toFinset ∪ v.toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hu_ne
    exact ⟨x, Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hx)⟩
  let M : ℕ := S.max' hS_ne
  have hM_S : M ∈ S := Finset.max'_mem S hS_ne
  have hM_max_u : ∀ x ∈ u, x ≤ M := fun x hx ↦
    Finset.le_max' S x (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hx))
  have hM_max_v : ∀ y ∈ v, y ≤ M := fun y hy ↦
    Finset.le_max' S y (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hy))
  rcases Finset.mem_union.mp hM_S with hMu | hMv
  · have hlt := pow_multiset_sum_lt hk hcard_uv hu_le hdisj_uv hu_pow hv_pow
      (Multiset.mem_toFinset.mp hMu) hM_max_v
    omega
  · have hlt := pow_multiset_sum_lt hk hcard_uv.symm (hcard_uv ▸ hu_le) hdisj_vu hv_pow hu_pow
      (Multiset.mem_toFinset.mp hMv) hM_max_u
    omega

/-- Concrete non-vacuity witness at `k = 2, n = 3`:
`Papers.arxiv_2304_03988.expBkFinset 2 3 = {2, 4, 8}`. -/
theorem expBkFinset_two_three : expBkFinset 2 3 = {2, 4, 8} := by
  decide

/-- Concrete cardinality witness at `k = 2, n = 3`:
`(Papers.arxiv_2304_03988.expBkFinset 2 3).card = 3`. -/
theorem card_expBkFinset_two_three : (expBkFinset 2 3).card = 3 :=
  card_expBkFinset (by decide) 3

/-- Concrete $B_2$-sequence witness at `k = 2, n = 3`: `{2, 4, 8}` is an additive $B_2[1]$ set in
`ℕ`. -/
theorem isAddSidonOfOrder_expBkFinset_two_three :
    Set.IsAddSidonOfOrder (expBkFinset 2 3 : Set ℕ) 2 1 :=
  isAddSidonOfOrder_expBkFinset (by decide) 3

/-- Concrete collapse witness at `k = 1, n = 3`:
`Papers.arxiv_2304_03988.expBkFinset 1 3 = {1}`. -/
theorem expBkFinset_one_three : expBkFinset 1 3 = {1} := by
  decide

/-- Concrete collapse cardinality witness at `k = 1, n = 3`:
`(Papers.arxiv_2304_03988.expBkFinset 1 3).card = 1`. -/
theorem card_expBkFinset_one_three : (expBkFinset 1 3).card = 1 :=
  card_expBkFinset_one (by decide)

/-- The exponential finite set `{k, k^2, ..., k^n}` in `ℤ`. -/
@[expose] def intExpBkFinset (k n : ℕ) : Finset ℤ :=
  (expBkFinset k n).image (Nat.cast : ℕ → ℤ)

/-- Definitional equality unfolding `Papers.arxiv_2304_03988.intExpBkFinset`. -/
theorem intExpBkFinset_def (k n : ℕ) :
    intExpBkFinset k n = (expBkFinset k n).image (Nat.cast : ℕ → ℤ) :=
  rfl

/-- At `n = 0`, `Papers.arxiv_2304_03988.intExpBkFinset k 0` is empty. -/
@[simp, grind =]
theorem intExpBkFinset_zero (k : ℕ) : intExpBkFinset k 0 = ∅ := by
  simp [intExpBkFinset]

/-- Membership characterization for `Papers.arxiv_2304_03988.intExpBkFinset`. -/
@[simp, grind =]
theorem mem_intExpBkFinset_iff {k n : ℕ} {x : ℤ} :
    x ∈ intExpBkFinset k n ↔ ∃ i ∈ Finset.Icc 1 n, ((k : ℤ) ^ i) = x := by
  simp only [intExpBkFinset, Finset.mem_image, mem_expBkFinset_iff]
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by push_cast; rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨k ^ i, ⟨i, hi, rfl⟩, by push_cast; rfl⟩

/-- Coercing `Papers.arxiv_2304_03988.intExpBkFinset k n` to `Set ℤ` equals the `Nat.cast`
image of `Papers.arxiv_2304_03988.expBkFinset k n`. -/
theorem coe_intExpBkFinset (k n : ℕ) :
    (intExpBkFinset k n : Set ℤ) = (Nat.cast : ℕ → ℤ) '' (expBkFinset k n : Set ℕ) := by
  rw [intExpBkFinset, Finset.coe_image]

/-- For `2 ≤ k`, `Papers.arxiv_2304_03988.intExpBkFinset k n` has cardinality `n`. -/
theorem card_intExpBkFinset {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (intExpBkFinset k n).card = n := by
  rw [intExpBkFinset, Finset.card_image_of_injective _ Nat.cast_injective,
    card_expBkFinset hk n]

/-- At `k = 1` and `1 ≤ n`, `Papers.arxiv_2304_03988.intExpBkFinset 1 n` collapses to `{1}`
and has cardinality `1`. -/
theorem card_intExpBkFinset_one {n : ℕ} (hn : 1 ≤ n) :
    (intExpBkFinset 1 n).card = 1 := by
  rw [intExpBkFinset, Finset.card_image_of_injective _ Nat.cast_injective,
    card_expBkFinset_one hn]

/-- For `2 ≤ k`, `Papers.arxiv_2304_03988.intExpBkFinset k n` is an additive $B_k[1]$ set in
`ℤ`. -/
theorem isAddSidonOfOrder_intExpBkFinset {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Set.IsAddSidonOfOrder (intExpBkFinset k n : Set ℤ) k 1 := by
  have himg : (intExpBkFinset k n : Set ℤ) =
      (Nat.castAddMonoidHom ℤ : ℕ →+ ℤ) '' (expBkFinset k n : Set ℕ) :=
    coe_intExpBkFinset k n
  rw [himg]
  exact isAddSidonOfOrder_image_of_addMonoidHom_injective Nat.cast_injective
    (isAddSidonOfOrder_expBkFinset hk n)

/-- Concrete non-vacuity witness at `k = 2, n = 3`:
`Papers.arxiv_2304_03988.intExpBkFinset 2 3 = {2, 4, 8}`. -/
theorem intExpBkFinset_two_three : intExpBkFinset 2 3 = {2, 4, 8} := by
  decide

/-- Concrete cardinality witness at `k = 2, n = 3`:
`(Papers.arxiv_2304_03988.intExpBkFinset 2 3).card = 3`. -/
theorem card_intExpBkFinset_two_three : (intExpBkFinset 2 3).card = 3 :=
  card_intExpBkFinset (by decide) 3

/-- Concrete $B_2$-sequence witness at `k = 2, n = 3`: `{2, 4, 8}` is an additive $B_2[1]$ set in
`ℤ`. -/
theorem isAddSidonOfOrder_intExpBkFinset_two_three :
    Set.IsAddSidonOfOrder (intExpBkFinset 2 3 : Set ℤ) 2 1 :=
  isAddSidonOfOrder_intExpBkFinset (by decide) 3

/-- Concrete collapse witness at `k = 1, n = 3`:
`Papers.arxiv_2304_03988.intExpBkFinset 1 3 = {1}`. -/
theorem intExpBkFinset_one_three : intExpBkFinset 1 3 = {1} := by
  decide

/-- Concrete collapse cardinality witness at `k = 1, n = 3`:
`(Papers.arxiv_2304_03988.intExpBkFinset 1 3).card = 1`. -/
theorem card_intExpBkFinset_one_three : (intExpBkFinset 1 3).card = 1 :=
  card_intExpBkFinset_one (by decide)

end ExponentialBk

end Papers.arxiv_2304_03988
