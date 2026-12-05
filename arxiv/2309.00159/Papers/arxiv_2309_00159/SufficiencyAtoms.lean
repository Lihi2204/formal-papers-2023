module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Duentsch, Rafal Gruszczynski, Paula
   Menchon, "Betweenness algebras", arXiv:2309.00159 (v1), https://arxiv.org/abs/2309.00159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Antichain
public import Papers.arxiv_2309_00159.ComplexAlgebras

import PaperLib.Order.BooleanAlgebra.Atomic
import PaperLib.Order.BooleanAlgebra.FreeAtomless

/-!
# Sufficiency Operator, Atoms, and the Strengthened Weak Betweenness Law

This module formalizes Sections 6.7–6.10 (including Figures 1 and 2) of Ivo Düntsch,
Rafał Gruszczyński, and Paula Menchón, *Betweenness algebras* (`arXiv:2309.00159v1`),
analyzing when the binary sufficiency operator $g(a, b)$ of a betweenness algebra or binary
sufficiency algebra takes the top value $\mathbf{1}$ or a nonzero value, and how this forces
atomicity, disjointness, uniqueness of partner atoms, and product-order antichains under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_00159.card_eq_two_iff_forall_eq_bot_or_top`,
  `Papers.arxiv_2309_00159.two_lt_card_iff_exists_ne_bot_ne_top`,
  `Papers.arxiv_2309_00159.four_le_card_iff_two_lt_card`,
  `Papers.arxiv_2309_00159.isAtom_top_iff_card_eq_two`: cardinal characterizations of
  two-element and at-least-four-element Boolean algebras via `Cardinal.mk`.
- `Papers.arxiv_2309_00159.th_g_1_atoms_card_or_disjoint`,
  `Papers.arxiv_2309_00159.th_g_1_atoms_isAtom`,
  `Papers.arxiv_2309_00159.th_g_1_atoms_unique_right`,
  `Papers.arxiv_2309_00159.th_g_1_atoms_unique_left`,
  `Papers.arxiv_2309_00159.fig_impossible_overlap`,
  `Papers.arxiv_2309_00159.th_g_1_atoms`: atomicity, disjointness (when `#A ≠ 2`), and
  partner uniqueness for nonzero arguments with `g(a, b) = ⊤` in a betweenness algebra,
  together with exclusion of overlapping nonzero pairs mapped to `⊤`.
- `Papers.arxiv_2309_00159.cor_g_preimage_top_of_two_lt_card`,
  `Papers.arxiv_2309_00159.flatStrongPSAlgebra`,
  `Papers.arxiv_2309_00159.isStrongBetweennessAlgebra_flatStrongPSAlgebra`,
  `Papers.arxiv_2309_00159.exists_betweennessAlgebra_two_lt_card_subsingleton_atoms`,
  `Papers.arxiv_2309_00159.erratum2_cor68_part1_counterexample`,
  `Papers.arxiv_2309_00159.cor_g_image_top_antichain`,
  `Papers.arxiv_2309_00159.cor_g_image_top_antichain_of_subset`: characterization of
  $g^{-1}[\{\mathbf{1}\}]$ when `2 < #A` and `A` has at most one atom, its joint non-vacuity
  witness on `FreeBooleanAlgebra ℕ`, the two-element counterexample on `Set Unit`, and the
  unconditional atom-square and antichain theorem for subsets mapped to `⊤`.
- `Papers.arxiv_2309_00159.ex69Seed`, `Papers.arxiv_2309_00159.ex69Rel`,
  `Papers.arxiv_2309_00159.ex69Rel_minimal`,
  `Papers.arxiv_2309_00159.ex69Rel_isStrongBetweennessRel`,
  `Papers.arxiv_2309_00159.ex_g_on_pairs_of_atoms`: the four-point betweenness frame on
  `Fin 4` whose full complex betweenness algebra maps two disjoint pairs of nonzero atoms
  `({0}, {1})` and `({2}, {3})` to `⊤`.
- `Papers.arxiv_2309_00159.thm_ABTW_plus_le`,
  `Papers.arxiv_2309_00159.thm_ABTW_plus_eq_and_isAtom`,
  `Papers.arxiv_2309_00159.thm_ABTW_plus`,
  `Papers.arxiv_2309_00159.ABTW.le_suff_of_ne_bot`,
  `Papers.arxiv_2309_00159.ABTW.suff_eq_inf_and_isAtom`,
  `Papers.arxiv_2309_00159.IsWeakBetweennessAlgebra.suff_eq_inf_and_isAtom`,
  `Papers.arxiv_2309_00159.IsBetweennessAlgebra.suff_eq_inf_and_isAtom`: consequences of
  `(ABTW)` for binary sufficiency operators and PS-algebras when $g(a, b) \neq \mathbf{0}$.

## Source correspondence

- `part_1.tex` (`arXiv:2309.00159v1`), Section 6
  (`\label{sec:BetAlg}`, lines 796–940):
  - Theorem 6.7 (`\label{th:g-1-atoms}`, lines 798–825): `th_g_1_atoms_card_or_disjoint`,
    `th_g_1_atoms_isAtom`, `th_g_1_atoms_unique_right`, `th_g_1_atoms_unique_left`,
    `th_g_1_atoms`.
  - Corollary 6.8 (lines 827–834): `cor_g_preimage_top_of_two_lt_card`,
    `cor_g_image_top_antichain`, `cor_g_image_top_antichain_of_subset`.
  - Figure 1 (`\label{fig:impossible}`, lines 836–868): `fig_impossible_overlap`.
  - Example 6.9 & Figure 2 (`\label{ex:g-on-pairs-of-atoms}`,
    lines 870–909): `ex69Seed`, `ex69Rel`, `ex69Rel_minimal`, `ex69Rel_isStrongBetweennessRel`,
    `ex69Rel_isBetweennessRel`, `ex_g_on_pairs_of_atoms`, `ex69_nonzero_suff_eq_univ_iff`.
  - Theorem 6.10 (`\label{thm:ABTW+}`, lines 912–939): `thm_ABTW_plus_le`,
    `thm_ABTW_plus_eq_and_isAtom`, `thm_ABTW_plus`, `thm_ABTW_plus_eq_bot_or_eq_inf`,
    `ABTW.le_suff_of_ne_bot`, `ABTW.suff_eq_inf_and_isAtom`,
    `IsWeakBetweennessAlgebra.suff_eq_inf_and_isAtom`,
    `IsBetweennessAlgebra.suff_eq_inf_and_isAtom`.

## Formalization Notes

- Corollary 6.8(1) (`part_1.tex:831`) states without a cardinality side-condition that if a
  betweenness algebra $\mathfrak{A}$ has at most one atom, then
  $g^{-1}[\{\mathbf{1}\}] = (\{\mathbf{0}\} \times A) \cup (A \times \{\mathbf{0}\})$. At
  $|A| = 2$, the full complex betweenness algebra `fullComplexPS (fun _ _ _ : Unit ↦ True)` on
  `Set Unit` has a single atom (`Set.univ`) yet satisfies `suff Set.univ Set.univ = Set.univ`
  (`erratum2_cor68_part1_counterexample`). Adding `2 < #A` yields the sharp repaired statement
  (`cor_g_preimage_top_of_two_lt_card`), whose hypotheses are jointly satisfied on the
  countable atomless free Boolean algebra `FreeBooleanAlgebra ℕ`
  (`exists_betweennessAlgebra_two_lt_card_subsingleton_atoms`); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_00159

open Cardinal

universe u

/-! ### Boolean algebra cardinality and atom helpers -/

private lemma le_of_inf_compl_eq_bot {A : Type*} [BooleanAlgebra A] {x y : A}
    (h : x ⊓ yᶜ = ⊥) : x ≤ y := by
  calc
    x = x ⊓ (y ⊔ yᶜ) := by simp
    _ = (x ⊓ y) ⊔ (x ⊓ yᶜ) := inf_sup_left x y yᶜ
    _ = x ⊓ y := by rw [h, sup_bot_eq]
    _ ≤ y := inf_le_right

private lemma one_lt_two_card : (1 : Cardinal.{u}) < 2 := by simp

private lemma two_lt_four_card : (2 : Cardinal.{u}) < 4 := by
  simpa using (Nat.cast_lt (α := Cardinal.{u})).mpr (by decide : 2 < 4)

private lemma not_three_le_two_card : ¬ ((3 : Cardinal.{u}) ≤ 2) := by
  simpa using (Nat.cast_le (α := Cardinal.{u})).not.mpr (by decide : ¬ (3 ≤ 2))

private lemma boolCond_injective (A : Type u) [BooleanAlgebra A] [Nontrivial A] :
    Function.Injective (fun b : ULift.{u} Bool ↦ cond b.down (⊤ : A) ⊥) := by
  rintro ⟨b₁⟩ ⟨b₂⟩ h
  cases b₁ <;> cases b₂
  · rfl
  · exact False.elim (bot_ne_top h)
  · exact False.elim (bot_ne_top h.symm)
  · rfl

private lemma two_le_card_of_nontrivial (A : Type u) [BooleanAlgebra A] [Nontrivial A] :
    2 ≤ #A := by
  have hmk : #(ULift.{u} Bool) = 2 := by simp
  exact hmk ▸ Cardinal.mk_le_of_injective (boolCond_injective A)

/-- A nontrivial Boolean algebra `A` has cardinal `2` if and only if every element of `A` is
either `⊥` or `⊤`. -/
theorem card_eq_two_iff_forall_eq_bot_or_top {A : Type u} [BooleanAlgebra A] [Nontrivial A] :
    #A = 2 ↔ ∀ x : A, x = ⊥ ∨ x = ⊤ := by
  refine ⟨fun hcard x ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hx
    push Not at hx
    obtain ⟨hx_bot, hx_top⟩ := hx
    let emb : ULift.{u} (Fin 3) → A := fun i ↦
      match i.down with | 0 => ⊥ | 1 => x | 2 => ⊤
    have hinj : Function.Injective emb := by
      rintro ⟨i⟩ ⟨j⟩ hij
      fin_cases i <;> fin_cases j <;>
        simp_all [emb, bot_ne_top, top_ne_bot, hx_bot.symm, hx_top.symm]
    have hmk : #(ULift.{u} (Fin 3)) = 3 := by simp
    have hle : (3 : Cardinal.{u}) ≤ #A := hmk ▸ Cardinal.mk_le_of_injective hinj
    exact not_three_le_two_card (hcard ▸ hle)
  · let e : ULift.{u} Bool ≃ A := Equiv.ofBijective (fun b ↦ cond b.down (⊤ : A) ⊥)
      ⟨boolCond_injective A,
       fun x ↦ (hall x).elim (fun h ↦ ⟨⟨false⟩, h.symm⟩) (fun h ↦ ⟨⟨true⟩, h.symm⟩)⟩
    rw [← Cardinal.mk_congr e]
    simp

/-- A Boolean algebra `A` satisfies `2 < #A` if and only if it contains an element distinct
from both `⊥` and `⊤`. -/
theorem two_lt_card_iff_exists_ne_bot_ne_top {A : Type u} [BooleanAlgebra A] :
    2 < #A ↔ ∃ x : A, x ≠ ⊥ ∧ x ≠ ⊤ := by
  refine ⟨fun hlt ↦ ?_, fun ⟨x, hx_bot, hx_top⟩ ↦ ?_⟩
  · have _ : Nontrivial A := Cardinal.one_lt_iff_nontrivial.mp (one_lt_two_card.trans hlt)
    have hne : #A ≠ 2 := hlt.ne'
    rw [Ne, card_eq_two_iff_forall_eq_bot_or_top] at hne
    push Not at hne
    exact hne
  · have _ : Nontrivial A := ⟨⟨x, ⊥, hx_bot⟩⟩
    refine lt_of_le_of_ne (two_le_card_of_nontrivial A) fun hcard ↦ ?_
    rcases card_eq_two_iff_forall_eq_bot_or_top.mp hcard.symm x with rfl | rfl
    · exact hx_bot rfl
    · exact hx_top rfl

/-- For any Boolean algebra `A`, `4 ≤ #A` holds if and only if `2 < #A` (no Boolean algebra has
cardinal `3`). -/
theorem four_le_card_iff_two_lt_card {A : Type u} [BooleanAlgebra A] :
    4 ≤ #A ↔ 2 < #A := by
  refine ⟨fun hle ↦ two_lt_four_card.trans_le hle, fun hlt ↦ ?_⟩
  obtain ⟨x, hx_bot, hx_top⟩ := two_lt_card_iff_exists_ne_bot_ne_top.mp hlt
  have _ : Nontrivial A := ⟨⟨x, ⊥, hx_bot⟩⟩
  have hxc_bot : xᶜ ≠ ⊥ := fun h ↦ hx_top (compl_eq_bot.mp h)
  have hxc_top : xᶜ ≠ ⊤ := fun h ↦ hx_bot (compl_eq_top.mp h)
  have hx_ne_xc : x ≠ xᶜ := fun h ↦ hx_bot <| by
    calc x = x ⊓ x := (inf_idem x).symm
      _ = x ⊓ xᶜ := by nth_rw 2 [h]
      _ = ⊥ := inf_compl_eq_bot
  let emb : ULift.{u} (Fin 4) → A := fun i ↦
    match i.down with | 0 => ⊥ | 1 => x | 2 => xᶜ | 3 => ⊤
  have hinj : Function.Injective emb := by
    rintro ⟨i⟩ ⟨j⟩ hij
    fin_cases i <;> fin_cases j <;>
      simp_all [emb, bot_ne_top, top_ne_bot, hx_bot.symm, hx_top.symm,
        hxc_bot.symm, hxc_top.symm, hx_ne_xc.symm]
  have hmk : #(ULift.{u} (Fin 4)) = 4 := by simp
  exact hmk ▸ Cardinal.mk_le_of_injective hinj

/-- In any Boolean algebra `A`, the top element `⊤` is an atom if and only if `#A = 2`. -/
theorem isAtom_top_iff_card_eq_two {A : Type u} [BooleanAlgebra A] :
    IsAtom (⊤ : A) ↔ #A = 2 := by
  refine ⟨fun hatom ↦ ?_, fun hcard ↦ ?_⟩
  · have _ : Nontrivial A := ⟨⟨⊤, ⊥, hatom.ne_bot⟩⟩
    refine card_eq_two_iff_forall_eq_bot_or_top.mpr fun x ↦ ?_
    by_cases hx : x = ⊤
    · exact Or.inr hx
    · exact Or.inl (hatom.2 x (lt_top_iff_ne_top.mpr hx))
  · have _ : Nontrivial A := Cardinal.one_lt_iff_nontrivial.mp (hcard ▸ one_lt_two_card)
    refine ⟨top_ne_bot, fun x hx ↦ ?_⟩
    exact (card_eq_two_iff_forall_eq_bot_or_top.mp hcard x).resolve_right hx.ne

/-! ### Sufficiency taking the top value and atomicity in betweenness algebras -/

/-- If `𝔄` is a betweenness algebra and `𝔄.suff a b = ⊤`, then either `#A = 2` or `a` and `b`
are disjoint (`a ⊓ b = ⊥`). -/
theorem th_g_1_atoms_card_or_disjoint {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) {a b : A} (hab : 𝔄.suff a b = ⊤) :
    #A = 2 ∨ a ⊓ b = ⊥ := by
  by_cases hinf : a ⊓ b = ⊥
  · exact Or.inr hinf
  · refine Or.inl ?_
    have _ : Nontrivial A := ⟨⟨a ⊓ b, ⊥, hinf⟩⟩
    have habtw : ∀ x : A, x ≠ ⊥ → 𝔄.suff x x ≤ x :=
      abtw_iff.mp (isWeakBetweennessAlgebra_iff.mp (prop_b_algebra_is_weak_b h𝔄)).2.2.2.2
    have hinf_top : a ⊓ b = ⊤ := top_unique <| by
      calc
        ⊤ = 𝔄.suff a b := hab.symm
        _ ≤ 𝔄.suff (a ⊓ b) (a ⊓ b) := 𝔄.suff_anti inf_le_left inf_le_right
        _ ≤ a ⊓ b := habtw (a ⊓ b) hinf
    have ha_top : a = ⊤ := top_unique (hinf_top ▸ inf_le_left)
    have hb_top : b = ⊤ := top_unique (hinf_top ▸ inf_le_right)
    have htop_top : 𝔄.suff ⊤ ⊤ = ⊤ := by subst ha_top; subst hb_top; exact hab
    refine card_eq_two_iff_forall_eq_bot_or_top.mpr fun c ↦ ?_
    by_cases hc : c = ⊥
    · exact Or.inl hc
    · refine Or.inr (top_unique ?_)
      calc
        ⊤ = 𝔄.suff ⊤ ⊤ := htop_top.symm
        _ ≤ 𝔄.suff c c := 𝔄.suff_anti le_top le_top
        _ ≤ c := habtw c hc

private lemma isAtom_right_of_suff_eq_top {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) {a b : A} (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (hab : 𝔄.suff a b = ⊤) : IsAtom b := by
  obtain ⟨_, _, _, _, h3, hw⟩ := isBetweennessAlgebra_iff.mp h𝔄
  refine ⟨hb, fun c hcb ↦ ?_⟩
  have hbc_ne : b ⊓ cᶜ ≠ ⊥ := fun hbot ↦ hcb.not_ge (le_of_inf_compl_eq_bot hbot)
  have hposs_top : 𝔄.poss a (b ⊓ cᶜ) = ⊤ := top_unique <| by
    calc
      ⊤ = 𝔄.suff a b := hab.symm
      _ ≤ 𝔄.suff a (b ⊓ cᶜ) := 𝔄.suff_anti le_rfl inf_le_left
      _ ≤ 𝔄.poss a (b ⊓ cᶜ) := wMIA_iff.mp hw a (b ⊓ cᶜ) ha hbc_ne
  have hsuff_c : 𝔄.suff a c = ⊤ := top_unique <| by
    calc
      ⊤ = 𝔄.suff a b := hab.symm
      _ ≤ 𝔄.suff a c := 𝔄.suff_anti le_rfl hcb.le
  have hle_arg : b ⊓ cᶜ ≤ 𝔄.suff a cᶜᶜ ⊓ cᶜ := by
    rw [compl_compl, hsuff_c, top_inf_eq]
    exact inf_le_right
  have hc_compl_top : cᶜ = ⊤ := top_unique <| by
    calc
      ⊤ = 𝔄.poss a (b ⊓ cᶜ) := hposs_top.symm
      _ ≤ 𝔄.poss a (𝔄.suff a cᶜᶜ ⊓ cᶜ) := 𝔄.poss_mono le_rfl hle_arg
      _ ≤ cᶜ := abt3_iff.mp h3 a cᶜ
  exact compl_eq_top.mp hc_compl_top

/-- In a betweenness algebra `𝔄`, if `a ≠ ⊥`, `b ≠ ⊥`, and `𝔄.suff a b = ⊤`, then both `a` and
`b` are atoms of `A`. -/
theorem th_g_1_atoms_isAtom {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) {a b : A} (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (hab : 𝔄.suff a b = ⊤) : IsAtom a ∧ IsAtom b := by
  have h1g : ABT1g 𝔄 := (isBetweennessAlgebra_iff.mp h𝔄).2.2.1
  have hba : 𝔄.suff b a = ⊤ := top_unique (hab ▸ abt1g_iff.mp h1g a b)
  exact ⟨isAtom_right_of_suff_eq_top h𝔄 hb ha hba, isAtom_right_of_suff_eq_top h𝔄 ha hb hab⟩

/-- Right partner uniqueness for `suff = ⊤` in a betweenness algebra: if `a, b, c` are nonzero
and `𝔄.suff a b = ⊤ = 𝔄.suff a c`, then `b = c`. -/
theorem th_g_1_atoms_unique_right {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) {a b c : A} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (hab : 𝔄.suff a b = ⊤) (hac : 𝔄.suff a c = ⊤) : b = c := by
  have hbc_ne : b ⊔ c ≠ ⊥ := fun hbot ↦ hb (sup_eq_bot_iff.mp hbot).1
  have habc : 𝔄.suff a (b ⊔ c) = ⊤ := by rw [𝔄.suff_sup_right, hab, hac, top_inf_eq]
  have hatom_bc : IsAtom (b ⊔ c) := (th_g_1_atoms_isAtom h𝔄 ha hbc_ne habc).2
  have hb_eq : b = b ⊔ c := (hatom_bc.le_iff_eq hb).mp le_sup_left
  have hc_eq : c = b ⊔ c := (hatom_bc.le_iff_eq hc).mp le_sup_right
  exact hb_eq.trans hc_eq.symm

/-- Left partner uniqueness for `suff = ⊤` in a betweenness algebra: if `a, b, c` are nonzero
and `𝔄.suff a b = ⊤ = 𝔄.suff c b`, then `a = c`. -/
theorem th_g_1_atoms_unique_left {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) {a b c : A} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (hab : 𝔄.suff a b = ⊤) (hcb : 𝔄.suff c b = ⊤) : a = c := by
  have h1g : ABT1g 𝔄 := (isBetweennessAlgebra_iff.mp h𝔄).2.2.1
  have hba : 𝔄.suff b a = ⊤ := top_unique (hab ▸ abt1g_iff.mp h1g a b)
  have hbc : 𝔄.suff b c = ⊤ := top_unique (hcb ▸ abt1g_iff.mp h1g c b)
  exact th_g_1_atoms_unique_right h𝔄 hb ha hc hba hbc

/-- Exclusion of overlapping nonzero pairs mapped by `suff` to `⊤`: if `a, b, c` are nonzero
elements of a betweenness algebra satisfying `𝔄.suff a b = ⊤` and `𝔄.suff b c = ⊤`, then
`a = c`. -/
theorem fig_impossible_overlap {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) {a b c : A} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (hab : 𝔄.suff a b = ⊤) (hbc : 𝔄.suff b c = ⊤) : a = c := by
  have h1g : ABT1g 𝔄 := (isBetweennessAlgebra_iff.mp h𝔄).2.2.1
  have hba : 𝔄.suff b a = ⊤ := top_unique (hab ▸ abt1g_iff.mp h1g a b)
  exact th_g_1_atoms_unique_right h𝔄 hb ha hc hba hbc

/-- Complete characterization of nonzero elements mapped to `⊤` by `suff` in a betweenness
algebra `𝔄`: for nonzero `a, b, c : A` with `𝔄.suff a b = ⊤`,
1. `#A = 2` or `a ⊓ b = ⊥`;
2. `a` and `b` are atoms of `A`;
3. if `𝔄.suff a c = ⊤`, then `b = c`. -/
theorem th_g_1_atoms {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) {a b c : A} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (hab : 𝔄.suff a b = ⊤) :
    (#A = 2 ∨ a ⊓ b = ⊥) ∧ (IsAtom a ∧ IsAtom b) ∧ (𝔄.suff a c = ⊤ → b = c) :=
  ⟨th_g_1_atoms_card_or_disjoint h𝔄 hab,
   th_g_1_atoms_isAtom h𝔄 ha hb hab,
   th_g_1_atoms_unique_right h𝔄 ha hb hc hab⟩

/-! ### Preimage of top under sufficiency, non-vacuity witness, and two-element counterexample -/

/-- In any betweenness algebra `𝔄` with `2 < #A` and at most one atom, the preimage of `{⊤}`
under `𝔄.suff` consists exclusively of pairs having at least one `⊥` coordinate. -/
theorem cor_g_preimage_top_of_two_lt_card {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) (hcard : 2 < #A) (hatom : {x : A | IsAtom x}.Subsingleton) :
    {p : A × A | 𝔄.suff p.1 p.2 = ⊤} = ({⊥} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {⊥}) := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
    and_true, true_and]
  refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (fun ha ↦ ha ▸ 𝔄.suff_bot_left b)
    (fun hb ↦ hb ▸ 𝔄.suff_bot_right a)⟩
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  obtain ⟨ha_atom, hb_atom⟩ := th_g_1_atoms_isAtom h𝔄 ha hb hab
  have hab_eq : a = b := hatom ha_atom hb_atom
  have hdisj : a ⊓ b = ⊥ :=
    (th_g_1_atoms_card_or_disjoint h𝔄 hab).resolve_left hcard.ne'
  rw [← hab_eq, inf_idem] at hdisj
  exact ha hdisj

section FlatStrongPSAlgebra

private noncomputable def flatPoss {B : Type*} [BooleanAlgebra B] (x y : B) : B :=
  @ite B (x = ⊥ ∨ y = ⊥) (Classical.propDecidable _) ⊥ ⊤

private noncomputable def flatSuff {B : Type*} [BooleanAlgebra B] (x y : B) : B :=
  @ite B (x = ⊥ ∨ y = ⊥) (Classical.propDecidable _) ⊤ ⊥

/-- Flat strong betweenness PS-algebra on an arbitrary Boolean algebra `B`, sending `(x, y)` to
`poss x y = ⊥` and `suff x y = ⊤` when `x = ⊥ ∨ y = ⊥`, and to `poss x y = ⊤` and `suff x y = ⊥`
when both `x` and `y` are nonzero. -/
noncomputable def flatStrongPSAlgebra (B : Type*) [BooleanAlgebra B] : PSAlgebra B where
  poss := flatPoss
  suff := flatSuff
  isPoss := by
    classical
    rw [isBinaryPossibilityOp_iff]
    refine ⟨fun y ↦ by simp [flatPoss], fun x ↦ by simp [flatPoss],
      fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
    · dsimp [flatPoss]; split_ifs <;> simp_all [sup_eq_bot_iff]
    · dsimp [flatPoss]; split_ifs <;> simp_all [sup_eq_bot_iff]
  isSuff := by
    classical
    rw [isBinarySufficiencyOp_iff]
    refine ⟨fun y ↦ by simp [flatSuff], fun x ↦ by simp [flatSuff],
      fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
    · dsimp [flatSuff]; split_ifs <;> simp_all [sup_eq_bot_iff]
    · dsimp [flatSuff]; split_ifs <;> simp_all [sup_eq_bot_iff]

/-- On nonzero arguments `x ≠ ⊥` and `y ≠ ⊥`, `(flatStrongPSAlgebra B).poss x y = ⊤`. -/
theorem flatStrongPSAlgebra_poss_of_ne_bot {B : Type*} [BooleanAlgebra B] {x y : B}
    (hx : x ≠ ⊥) (hy : y ≠ ⊥) : (flatStrongPSAlgebra B).poss x y = ⊤ := by
  change flatPoss x y = ⊤
  dsimp [flatPoss]
  split_ifs with h
  · exact h.elim (fun h₁ ↦ False.elim (hx h₁)) (fun h₂ ↦ False.elim (hy h₂))
  · rfl

/-- On nonzero arguments `x ≠ ⊥` and `y ≠ ⊥`, `(flatStrongPSAlgebra B).suff x y = ⊥`. -/
theorem flatStrongPSAlgebra_suff_of_ne_bot {B : Type*} [BooleanAlgebra B] {x y : B}
    (hx : x ≠ ⊥) (hy : y ≠ ⊥) : (flatStrongPSAlgebra B).suff x y = ⊥ := by
  change flatSuff x y = ⊥
  dsimp [flatSuff]
  split_ifs with h
  · exact h.elim (fun h₁ ↦ False.elim (hx h₁)) (fun h₂ ↦ False.elim (hy h₂))
  · rfl

/-- On a nontrivial Boolean algebra `B`, `(flatStrongPSAlgebra B).poss x y = ⊤` iff `x ≠ ⊥` and
`y ≠ ⊥`. -/
@[simp, grind =] theorem flatStrongPSAlgebra_poss_eq_top_iff {B : Type*} [BooleanAlgebra B]
    [Nontrivial B] {x y : B} :
    (flatStrongPSAlgebra B).poss x y = ⊤ ↔ x ≠ ⊥ ∧ y ≠ ⊥ := by
  refine ⟨fun h ↦ ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩,
    fun ⟨hx, hy⟩ ↦ flatStrongPSAlgebra_poss_of_ne_bot hx hy⟩
  · rw [hx, (flatStrongPSAlgebra B).poss_bot_left] at h; exact bot_ne_top h
  · rw [hy, (flatStrongPSAlgebra B).poss_bot_right] at h; exact bot_ne_top h

/-- On a nontrivial Boolean algebra `B`, `(flatStrongPSAlgebra B).suff x y = ⊤` iff `x = ⊥` or
`y = ⊥`. -/
@[simp, grind =] theorem flatStrongPSAlgebra_suff_eq_top_iff {B : Type*} [BooleanAlgebra B]
    [Nontrivial B] {x y : B} :
    (flatStrongPSAlgebra B).suff x y = ⊤ ↔ x = ⊥ ∨ y = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hx ↦ hx ▸ (flatStrongPSAlgebra B).suff_bot_left y)
    (fun hy ↦ hy ▸ (flatStrongPSAlgebra B).suff_bot_right x)⟩
  by_contra hnot
  push Not at hnot
  rw [flatStrongPSAlgebra_suff_of_ne_bot hnot.1 hnot.2] at h
  exact bot_ne_top h

/-- For every Boolean algebra `B`, `flatStrongPSAlgebra B` is a strong betweenness algebra. -/
theorem isStrongBetweennessAlgebra_flatStrongPSAlgebra (B : Type*) [BooleanAlgebra B] :
    IsStrongBetweennessAlgebra (flatStrongPSAlgebra B) := by
  rw [isStrongBetweennessAlgebra_iff, abt1f_iff, abt1g_iff, abt2s_iff, abt3_iff, wMIA_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun a b hb ↦ ?_, fun x y ↦ ?_, fun x y hx hy ↦ ?_⟩
  · change flatPoss x y ≤ flatPoss y x
    dsimp [flatPoss]; split_ifs <;> simp_all [or_comm]
  · change flatSuff x y ≤ flatSuff y x
    dsimp [flatSuff]; split_ifs <;> simp_all [or_comm]
  · by_cases ha : a = ⊥
    · subst ha; exact bot_le
    · rw [flatStrongPSAlgebra_poss_of_ne_bot ha hb]; exact le_top
  · by_cases hx : x = ⊥
    · rw [hx, (flatStrongPSAlgebra B).poss_bot_left]; exact bot_le
    · by_cases hyc : yᶜ = ⊥
      · rw [compl_eq_bot.mp hyc]; exact le_top
      · rw [flatStrongPSAlgebra_suff_of_ne_bot hx hyc, bot_inf_eq,
          (flatStrongPSAlgebra B).poss_bot_right]
        exact bot_le
  · rw [flatStrongPSAlgebra_suff_of_ne_bot hx hy]; exact bot_le

/-- For every Boolean algebra `B`, `flatStrongPSAlgebra B` is a betweenness algebra. -/
theorem isBetweennessAlgebra_flatStrongPSAlgebra (B : Type*) [BooleanAlgebra B] :
    IsBetweennessAlgebra (flatStrongPSAlgebra B) :=
  prop_strong_b_algebra_is_b_algebra (isStrongBetweennessAlgebra_flatStrongPSAlgebra B)

end FlatStrongPSAlgebra

/-- Joint satisfiability witness for `cor_g_preimage_top_of_two_lt_card`: the countable atomless
free Boolean algebra `FreeBooleanAlgebra ℕ` equipped with `flatStrongPSAlgebra` is a nontrivial
betweenness algebra satisfying `2 < #A` and `{x | IsAtom x}.Subsingleton`. -/
theorem exists_betweennessAlgebra_two_lt_card_subsingleton_atoms :
    ∃ (A : Type) (_ : BooleanAlgebra A) (_ : Nontrivial A) (𝔄 : PSAlgebra A),
      IsBetweennessAlgebra 𝔄 ∧ 2 < #A ∧ {x : A | IsAtom x}.Subsingleton := by
  refine ⟨FreeBooleanAlgebra ℕ, inferInstance, inferInstance,
    flatStrongPSAlgebra (FreeBooleanAlgebra ℕ),
    isBetweennessAlgebra_flatStrongPSAlgebra (FreeBooleanAlgebra ℕ), ?_, ?_⟩
  · exact two_lt_card_iff_exists_ne_bot_ne_top.mpr
      ⟨FreeBooleanAlgebra.of 0,
        (FreeBooleanAlgebra.isIndepFamily_of ℕ).ne_bot 0,
        (FreeBooleanAlgebra.isIndepFamily_of ℕ).ne_top 0⟩
  · rw [BooleanAlgebra.isAtomless_iff_setOf_isAtom_eq_empty.mp inferInstance]
    exact Set.subsingleton_empty

/-- The universal ternary relation on `Unit` is a strong betweenness relation. -/
theorem erratum2_unitRel_isStrongBetweennessRel :
    IsStrongBetweennessRel (fun _ _ _ : Unit ↦ True) :=
  isStrongBetweennessRel_iff.mpr
    ⟨bt0_iff.mpr fun _ ↦ trivial,
     bt1_iff.mpr fun _ _ _ _ ↦ trivial,
     bt2s_iff.mpr fun _ _ ↦ trivial,
     bt3_iff.mpr fun _ b c _ _ ↦ Subsingleton.elim b c⟩

/-- The full complex algebra `fullComplexPS (fun _ _ _ : Unit ↦ True)` on `Set Unit` is a
betweenness algebra of cardinal `2` whose set of atoms is `{Set.univ}` and whose sufficiency
operator satisfies `suff Set.univ Set.univ = Set.univ`. -/
theorem erratum2_unitComplex_properties :
    IsBetweennessAlgebra (fullComplexPS (fun _ _ _ : Unit ↦ True)) ∧
      #(Set Unit) = 2 ∧
      {X : Set Unit | IsAtom X} = {Set.univ} ∧
      (fullComplexPS (fun _ _ _ : Unit ↦ True)).suff Set.univ Set.univ = Set.univ := by
  have hB : IsBetweennessRel (fun _ _ _ : Unit ↦ True) :=
    erratum2_unitRel_isStrongBetweennessRel.isBetweennessRel
  have hall : ∀ X : Set Unit, X = ∅ ∨ X = Set.univ := fun X ↦ by
    by_cases hX : X = ∅
    · exact Or.inl hX
    · obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hX
      refine Or.inr (Set.eq_univ_of_forall fun v ↦ ?_)
      rwa [Subsingleton.elim v u]
  have hcard : #(Set Unit) = 2 := card_eq_two_iff_forall_eq_bot_or_top.mpr hall
  have hatoms : {X : Set Unit | IsAtom X} = {Set.univ} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rcases hall X with rfl | rfl
    · exact ⟨fun h ↦ False.elim (h.ne_bot rfl), fun h ↦ False.elim (Set.empty_ne_univ h)⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ isAtom_top_iff_card_eq_two.mpr hcard⟩
  refine ⟨th_full_complex_is_BTA hB, hcard, hatoms, ?_⟩
  ext u
  simp

/-- Two-element counterexample on `Set Unit` showing that without the hypothesis `2 < #A`, a
nontrivial betweenness algebra with at most one atom can have
`{p | suff p.1 p.2 = ⊤} ≠ ({⊥} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {⊥})`. -/
theorem erratum2_cor68_part1_counterexample :
    ∃ (A : Type) (_ : BooleanAlgebra A) (_ : Nontrivial A) (𝔄 : PSAlgebra A),
      IsBetweennessAlgebra 𝔄 ∧
        {x : A | IsAtom x}.Subsingleton ∧
        {p : A × A | 𝔄.suff p.1 p.2 = ⊤} ≠ ({⊥} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {⊥}) := by
  obtain ⟨hb, _, hatoms, hsuff⟩ := erratum2_unitComplex_properties
  refine ⟨Set Unit, inferInstance, inferInstance, fullComplexPS (fun _ _ _ : Unit ↦ True),
    hb, ?_, ?_⟩
  · rw [hatoms]; exact Set.subsingleton_singleton
  · intro heq
    have hmem : ((Set.univ : Set Unit), (Set.univ : Set Unit)) ∈
        {p : Set Unit × Set Unit |
          (fullComplexPS (fun _ _ _ : Unit ↦ True)).suff p.1 p.2 = ⊤} := hsuff
    rw [heq] at hmem
    rcases hmem with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Set.univ_nonempty.ne_empty h1
    · exact Set.univ_nonempty.ne_empty h2

/-- If `M ⊆ (A \ {⊥}) × (A \ {⊥})` in a betweenness algebra `𝔄` satisfies
`(fun p ↦ 𝔄.suff p.1 p.2) '' M ⊆ {⊤}`, then `M` is contained in `{a | IsAtom a} ×ˢ {a | IsAtom a}`
and `M` is an antichain in the product order on `A × A`. -/
theorem cor_g_image_top_antichain_of_subset {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) {M : Set (A × A)}
    (hM : M ⊆ {a : A | a ≠ ⊥} ×ˢ {a : A | a ≠ ⊥})
    (hgM : (fun p : A × A ↦ 𝔄.suff p.1 p.2) '' M ⊆ {⊤}) :
    M ⊆ {a : A | IsAtom a} ×ˢ {a : A | IsAtom a} ∧ IsAntichain (· ≤ ·) M := by
  have hatomM : ∀ ⦃p : A × A⦄, p ∈ M → IsAtom p.1 ∧ IsAtom p.2 := fun p hp ↦ by
    obtain ⟨hp1, hp2⟩ := hM hp
    have hsuff : 𝔄.suff p.1 p.2 = ⊤ :=
      Set.mem_singleton_iff.mp (hgM ⟨p, hp, rfl⟩)
    exact th_g_1_atoms_isAtom h𝔄 hp1 hp2 hsuff
  refine ⟨fun p hp ↦ hatomM hp, fun p hp q hq hpq hle ↦ hpq ?_⟩
  obtain ⟨hp1, hp2⟩ := hM hp
  obtain ⟨hq_atom1, hq_atom2⟩ := hatomM hq
  exact Prod.ext ((hq_atom1.le_iff_eq hp1).mp hle.1) ((hq_atom2.le_iff_eq hp2).mp hle.2)

/-- Unconditional product-order antichain property in any betweenness algebra `𝔄`: if
`M ⊆ (A \ {⊥}) × (A \ {⊥})` has image `{⊤}` under `p ↦ 𝔄.suff p.1 p.2`, then
`M ⊆ {a | IsAtom a} ×ˢ {a | IsAtom a}` and `M` is an antichain in `A × A`. -/
theorem cor_g_image_top_antichain {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) {M : Set (A × A)}
    (hM : M ⊆ {a : A | a ≠ ⊥} ×ˢ {a : A | a ≠ ⊥})
    (hgM : (fun p : A × A ↦ 𝔄.suff p.1 p.2) '' M = {⊤}) :
    M ⊆ {a : A | IsAtom a} ×ˢ {a : A | IsAtom a} ∧ IsAntichain (· ≤ ·) M :=
  cor_g_image_top_antichain_of_subset h𝔄 hM hgM.le

/-- Coordinatewise distinctness on `M ⊆ (A \ {⊥}) × (A \ {⊥})` mapped into `{⊤}` by `𝔄.suff`:
any two distinct pairs `p ≠ q` in `M` differ in both coordinates (`p.1 ≠ q.1` and `p.2 ≠ q.2`). -/
theorem cor_g_image_top_fst_ne_and_snd_ne {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) {M : Set (A × A)}
    (hM : M ⊆ {a : A | a ≠ ⊥} ×ˢ {a : A | a ≠ ⊥})
    (hgM : (fun p : A × A ↦ 𝔄.suff p.1 p.2) '' M ⊆ {⊤})
    {p q : A × A} (hp : p ∈ M) (hq : q ∈ M) (hpq : p ≠ q) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  obtain ⟨hp1, hp2⟩ := hM hp
  obtain ⟨hq1, hq2⟩ := hM hq
  have hp_suff : 𝔄.suff p.1 p.2 = ⊤ := Set.mem_singleton_iff.mp (hgM ⟨p, hp, rfl⟩)
  have hq_suff : 𝔄.suff q.1 q.2 = ⊤ := Set.mem_singleton_iff.mp (hgM ⟨q, hq, rfl⟩)
  refine ⟨fun h1 ↦ hpq (Prod.ext h1 ?_), fun h2 ↦ hpq (Prod.ext ?_ h2)⟩
  · exact th_g_1_atoms_unique_right h𝔄 hp1 hp2 hq2 hp_suff (h1 ▸ hq_suff)
  · exact th_g_1_atoms_unique_left h𝔄 hp1 hp2 hq1 hp_suff (h2 ▸ hq_suff)

/-! ### Four-point betweenness frame with two disjoint atom pairs mapped to top -/

/-- Seed ternary relation `M = {(0, y, 1) | y ∈ Fin 4} ∪ {(2, y, 3) | y ∈ Fin 4}` on `Fin 4`. -/
def ex69Seed : Fin 4 → Fin 4 → Fin 4 → Prop :=
  fun x _ z ↦ (x = 0 ∧ z = 1) ∨ (x = 2 ∧ z = 3)

lemma ex69Seed_def (x y z : Fin 4) :
    ex69Seed x y z = ((x = 0 ∧ z = 1) ∨ (x = 2 ∧ z = 3)) := Eq.refl _

@[simp, grind =] theorem ex69Seed_iff {x y z : Fin 4} :
    ex69Seed x y z ↔ (x = 0 ∧ z = 1) ∨ (x = 2 ∧ z = 3) := Iff.rfl

/-- Betweenness closure of `ex69Seed` on `Fin 4` under `(BT0)`–`(BT2)`. -/
def ex69Rel (x y z : Fin 4) : Prop :=
  x = y ∨ y = z ∨ (x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 0) ∨ (x = 2 ∧ z = 3) ∨ (x = 3 ∧ z = 2)

lemma ex69Rel_def (x y z : Fin 4) :
    ex69Rel x y z = (x = y ∨ y = z ∨ (x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 0) ∨
      (x = 2 ∧ z = 3) ∨ (x = 3 ∧ z = 2)) := Eq.refl _

@[simp, grind =] theorem ex69Rel_iff {x y z : Fin 4} :
    ex69Rel x y z ↔ x = y ∨ y = z ∨ (x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 0) ∨
      (x = 2 ∧ z = 3) ∨ (x = 3 ∧ z = 2) := Iff.rfl

/-- `ex69Rel` extends `ex69Seed`. -/
theorem ex69Seed_le_ex69Rel {x y z : Fin 4} (h : ex69Seed x y z) : ex69Rel x y z := by
  rcases h with h01 | h23
  · exact Or.inr (Or.inr (Or.inl h01))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23))))

/-- `ex69Rel` is the least ternary relation on `Fin 4` containing `ex69Seed` and closed under
`(BT1)` and `(BT2)` (and hence the least betweenness relation containing `ex69Seed`). -/
theorem ex69Rel_minimal {R : Fin 4 → Fin 4 → Fin 4 → Prop}
    (hseed : ∀ x y z : Fin 4, ex69Seed x y z → R x y z)
    (hbt1 : BT1 R) (hbt2 : BT2 R) :
    ∀ x y z : Fin 4, ex69Rel x y z → R x y z := by
  have h01 : ∀ y : Fin 4, R 0 y 1 := fun y ↦ hseed 0 y 1 (Or.inl ⟨rfl, rfl⟩)
  have h10 : ∀ y : Fin 4, R 1 y 0 := fun y ↦ bt1_iff.mp hbt1 0 y 1 (h01 y)
  have h23 : ∀ y : Fin 4, R 2 y 3 := fun y ↦ hseed 2 y 3 (Or.inr ⟨rfl, rfl⟩)
  have h32 : ∀ y : Fin 4, R 3 y 2 := fun y ↦ bt1_iff.mp hbt1 2 y 3 (h23 y)
  have hreflL : ∀ x z : Fin 4, R x x z := fun x z ↦ by
    fin_cases x
    · exact bt2_iff.mp hbt2 0 z 1 (h01 z)
    · exact bt2_iff.mp hbt2 1 z 0 (h10 z)
    · exact bt2_iff.mp hbt2 2 z 3 (h23 z)
    · exact bt2_iff.mp hbt2 3 z 2 (h32 z)
  have hreflR : ∀ x y : Fin 4, R x y y := fun x y ↦ bt1_iff.mp hbt1 y y x (hreflL y x)
  rintro x y z (rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact hreflL x z
  · exact hreflR x y
  · exact h01 y
  · exact h10 y
  · exact h23 y
  · exact h32 y

/-- `ex69Rel` is a strong betweenness relation on `Fin 4`. -/
theorem ex69Rel_isStrongBetweennessRel : IsStrongBetweennessRel ex69Rel := by
  rw [isStrongBetweennessRel_iff, bt0_iff, bt1_iff, bt2s_iff, bt3_iff]
  refine ⟨fun x ↦ Or.inl rfl, fun x y z h ↦ ?_, fun x y ↦ Or.inl rfl, fun x y z h1 h2 ↦ ?_⟩
  · rcases h with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [ex69Rel]

/-- `ex69Rel` is a betweenness relation on `Fin 4`. -/
theorem ex69Rel_isBetweennessRel : IsBetweennessRel ex69Rel :=
  ex69Rel_isStrongBetweennessRel.isBetweennessRel

/-- The full PS-complex algebra `fullComplexPS ex69Rel` on `Set (Fin 4)` is a strong betweenness
algebra. -/
theorem isStrongBetweennessAlgebra_fullComplexPS_ex69Rel :
    IsStrongBetweennessAlgebra (fullComplexPS ex69Rel) :=
  th_full_complex_is_strong_BTA ex69Rel_isStrongBetweennessRel

/-- The full PS-complex algebra `fullComplexPS ex69Rel` on `Set (Fin 4)` is a betweenness
algebra. -/
theorem isBetweennessAlgebra_fullComplexPS_ex69Rel :
    IsBetweennessAlgebra (fullComplexPS ex69Rel) :=
  th_full_complex_is_BTA ex69Rel_isBetweennessRel

/-- On `Set (Fin 4)`, `(fullComplexPS ex69Rel).suff {0} {1} = Set.univ`. -/
@[simp] theorem ex69_suff_zero_one :
    (fullComplexPS ex69Rel).suff {0} {1} = Set.univ := by
  ext u; simp

/-- On `Set (Fin 4)`, `(fullComplexPS ex69Rel).suff {2} {3} = Set.univ`. -/
@[simp] theorem ex69_suff_two_three :
    (fullComplexPS ex69Rel).suff {2} {3} = Set.univ := by
  ext u; simp

/-- Sharpness witness for partner uniqueness on `Set (Fin 4)`: `fullComplexPS ex69Rel` is a
betweenness algebra in which the four singletons `{0}, {1}, {2}, {3}` are pairwise disjoint
nonzero atoms satisfying `suff {0} {1} = Set.univ = suff {2} {3}`. -/
theorem ex_g_on_pairs_of_atoms :
    IsBetweennessAlgebra (fullComplexPS ex69Rel) ∧
      (∀ i : Fin 4, ({i} : Set (Fin 4)) ≠ ∅ ∧ IsAtom ({i} : Set (Fin 4))) ∧
      Pairwise (fun i j : Fin 4 ↦ Disjoint ({i} : Set (Fin 4)) {j}) ∧
      (fullComplexPS ex69Rel).suff {0} {1} = Set.univ ∧
      (fullComplexPS ex69Rel).suff {2} {3} = Set.univ :=
  ⟨isBetweennessAlgebra_fullComplexPS_ex69Rel,
   fun i ↦ ⟨Set.singleton_ne_empty i, Set.isAtom_singleton i⟩,
   fun _ _ hij ↦ Set.disjoint_singleton.mpr hij,
   ex69_suff_zero_one,
   ex69_suff_two_three⟩

/-- Complete classification of nonzero pairs mapped to `Set.univ` in `fullComplexPS ex69Rel`:
for nonempty `X, Y : Set (Fin 4)`, `(fullComplexPS ex69Rel).suff X Y = Set.univ` holds if and
only if `(X, Y)` is one of `({0}, {1})`, `({1}, {0})`, `({2}, {3})`, or `({3}, {2})`. -/
theorem ex69_nonzero_suff_eq_univ_iff {X Y : Set (Fin 4)} (hX : X ≠ ∅) (hY : Y ≠ ∅) :
    (fullComplexPS ex69Rel).suff X Y = Set.univ ↔
      (X = {0} ∧ Y = {1}) ∨ (X = {1} ∧ Y = {0}) ∨
        (X = {2} ∧ Y = {3}) ∨ (X = {3} ∧ Y = {2}) := by
  have hb : IsBetweennessAlgebra (fullComplexPS ex69Rel) :=
    isBetweennessAlgebra_fullComplexPS_ex69Rel
  have h1g : ABT1g (fullComplexPS ex69Rel) := (isBetweennessAlgebra_iff.mp hb).2.2.1
  have h10 : (fullComplexPS ex69Rel).suff {1} {0} = Set.univ := by
    have hle := abt1g_iff.mp h1g {0} {1}; rw [ex69_suff_zero_one] at hle
    exact Set.eq_univ_of_univ_subset hle
  have h32 : (fullComplexPS ex69Rel).suff {3} {2} = Set.univ := by
    have hle := abt1g_iff.mp h1g {2} {3}; rw [ex69_suff_two_three] at hle
    exact Set.eq_univ_of_univ_subset hle
  refine ⟨fun hXY ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hX_atom, _⟩ := th_g_1_atoms_isAtom hb hX hY hXY
    obtain ⟨i, rfl⟩ := Set.isAtom_iff.mp hX_atom
    fin_cases i
    · exact Or.inl ⟨rfl, th_g_1_atoms_unique_right hb hX hY
        (Set.singleton_ne_empty 1) hXY ex69_suff_zero_one⟩
    · exact Or.inr (Or.inl ⟨rfl, th_g_1_atoms_unique_right hb hX hY
        (Set.singleton_ne_empty 0) hXY h10⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, th_g_1_atoms_unique_right hb hX hY
        (Set.singleton_ne_empty 3) hXY ex69_suff_two_three⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, th_g_1_atoms_unique_right hb hX hY
        (Set.singleton_ne_empty 2) hXY h32⟩))
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ex69_suff_zero_one
    · exact h10
    · exact ex69_suff_two_three
    · exact h32

/-! ### Strengthened weak betweenness law for binary sufficiency operators -/

/-- If `g : A → A → A` is a binary sufficiency operator satisfying `∀ x ≠ ⊥, g x x ≤ x` and
`g a b ≠ ⊥`, then `a ⊓ b ≤ g a b`. -/
theorem thm_ABTW_plus_le {A : Type*} [BooleanAlgebra A] {g : A → A → A}
    (hg : IsBinarySufficiencyOp g) (habtw : ∀ x : A, x ≠ ⊥ → g x x ≤ x) {a b : A}
    (hne : g a b ≠ ⊥) : a ⊓ b ≤ g a b := by
  by_contra hnot
  let d : A := a ⊓ b ⊓ (g a b)ᶜ
  have hd_ne : d ≠ ⊥ := fun hbot ↦ hnot (le_of_inf_compl_eq_bot hbot)
  have hd_le_a : d ≤ a := inf_le_left.trans inf_le_left
  have hd_le_b : d ≤ b := inf_le_left.trans inf_le_right
  have hle_compl : g a b ≤ (g a b)ᶜ := by
    calc
      g a b ≤ g d d := hg.anti hd_le_a hd_le_b
      _ ≤ d := habtw d hd_ne
      _ ≤ (g a b)ᶜ := inf_le_right
  have hbot : g a b = ⊥ := le_bot_iff.mp <| by
    calc
      g a b = g a b ⊓ g a b := (inf_idem (g a b)).symm
      _ ≤ g a b ⊓ (g a b)ᶜ := inf_le_inf_left (g a b) hle_compl
      _ = ⊥ := inf_compl_eq_bot
  exact hne hbot

/-- If `g : A → A → A` is a binary sufficiency operator satisfying `∀ x ≠ ⊥, g x x ≤ x` and
both `g a b ≠ ⊥` and `a ⊓ b ≠ ⊥`, then `g a b = a ⊓ b` and `a ⊓ b` is an atom of `A`. -/
theorem thm_ABTW_plus_eq_and_isAtom {A : Type*} [BooleanAlgebra A] {g : A → A → A}
    (hg : IsBinarySufficiencyOp g) (habtw : ∀ x : A, x ≠ ⊥ → g x x ≤ x) {a b : A}
    (hne : g a b ≠ ⊥) (hab : a ⊓ b ≠ ⊥) : g a b = a ⊓ b ∧ IsAtom (a ⊓ b) := by
  have hle₁ : a ⊓ b ≤ g a b := thm_ABTW_plus_le hg habtw hne
  have hle₂ : g a b ≤ a ⊓ b :=
    (hg.anti inf_le_left inf_le_right).trans (habtw (a ⊓ b) hab)
  refine ⟨le_antisymm hle₂ hle₁, hab, fun c hc_lt ↦ ?_⟩
  by_contra hc_ne
  have hab_le_c : a ⊓ b ≤ c := by
    calc
      a ⊓ b ≤ g a b := hle₁
      _ ≤ g c c := hg.anti (hc_lt.le.trans inf_le_left) (hc_lt.le.trans inf_le_right)
      _ ≤ c := habtw c hc_ne
  exact hc_lt.not_ge hab_le_c

/-- Strengthened `(ABTW)` theorem for a binary sufficiency operator `g : A → A → A`: whenever
`g a b ≠ ⊥`, we have `a ⊓ b ≤ g a b`, and if additionally `a ⊓ b ≠ ⊥`, then `g a b = a ⊓ b`
and `a ⊓ b` is an atom of `A`. -/
theorem thm_ABTW_plus {A : Type*} [BooleanAlgebra A] {g : A → A → A}
    (hg : IsBinarySufficiencyOp g) (habtw : ∀ x : A, x ≠ ⊥ → g x x ≤ x) {a b : A}
    (hne : g a b ≠ ⊥) :
    a ⊓ b ≤ g a b ∧ (a ⊓ b ≠ ⊥ → g a b = a ⊓ b ∧ IsAtom (a ⊓ b)) :=
  ⟨thm_ABTW_plus_le hg habtw hne, thm_ABTW_plus_eq_and_isAtom hg habtw hne⟩

/-- Dichotomy for intersecting elements under `(ABTW)`: if `a ⊓ b ≠ ⊥`, then either `g a b = ⊥`
or `g a b = a ⊓ b`. -/
theorem thm_ABTW_plus_eq_bot_or_eq_inf {A : Type*} [BooleanAlgebra A] {g : A → A → A}
    (hg : IsBinarySufficiencyOp g) (habtw : ∀ x : A, x ≠ ⊥ → g x x ≤ x) {a b : A}
    (hab : a ⊓ b ≠ ⊥) : g a b = ⊥ ∨ g a b = a ⊓ b := by
  by_cases hne : g a b = ⊥
  · exact Or.inl hne
  · exact Or.inr (thm_ABTW_plus_eq_and_isAtom hg habtw hne hab).1

/-- In any PS-algebra `𝔄` satisfying `ABTW 𝔄`, `𝔄.suff a b ≠ ⊥` implies `a ⊓ b ≤ 𝔄.suff a b`. -/
theorem ABTW.le_suff_of_ne_bot {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (habtw : ABTW 𝔄) {a b : A} (hne : 𝔄.suff a b ≠ ⊥) : a ⊓ b ≤ 𝔄.suff a b :=
  thm_ABTW_plus_le 𝔄.isSuff (abtw_iff.mp habtw) hne

/-- In any PS-algebra `𝔄` satisfying `ABTW 𝔄`, if `𝔄.suff a b ≠ ⊥` and `a ⊓ b ≠ ⊥`, then
`𝔄.suff a b = a ⊓ b` and `IsAtom (a ⊓ b)`. -/
theorem ABTW.suff_eq_inf_and_isAtom {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (habtw : ABTW 𝔄) {a b : A} (hne : 𝔄.suff a b ≠ ⊥) (hab : a ⊓ b ≠ ⊥) :
    𝔄.suff a b = a ⊓ b ∧ IsAtom (a ⊓ b) :=
  thm_ABTW_plus_eq_and_isAtom 𝔄.isSuff (abtw_iff.mp habtw) hne hab

/-- In any PS-algebra `𝔄` satisfying `ABTW 𝔄` with `2 < #A`, `𝔄.suff ⊤ ⊤ = ⊥`. -/
theorem ABTW.suff_top_top_eq_bot_of_two_lt_card {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (habtw : ABTW 𝔄) (hcard : 2 < #A) : 𝔄.suff ⊤ ⊤ = ⊥ := by
  by_contra hne
  have _ : Nontrivial A :=
    Cardinal.one_lt_iff_nontrivial.mp (one_lt_two_card.trans hcard)
  have htop_inf : (⊤ : A) ⊓ ⊤ ≠ ⊥ := by simp [top_ne_bot]
  have hatom : IsAtom ((⊤ : A) ⊓ ⊤) := (habtw.suff_eq_inf_and_isAtom hne htop_inf).2
  rw [top_inf_eq, isAtom_top_iff_card_eq_two] at hatom
  exact hcard.ne' hatom

/-- In any weak betweenness algebra `𝔄`, `𝔄.suff a b ≠ ⊥` implies `a ⊓ b ≤ 𝔄.suff a b`. -/
theorem IsWeakBetweennessAlgebra.le_suff_of_ne_bot {A : Type*} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} (h𝔄 : IsWeakBetweennessAlgebra 𝔄) {a b : A} (hne : 𝔄.suff a b ≠ ⊥) :
    a ⊓ b ≤ 𝔄.suff a b :=
  (isWeakBetweennessAlgebra_iff.mp h𝔄).2.2.2.2.le_suff_of_ne_bot hne

/-- In any weak betweenness algebra `𝔄`, if `𝔄.suff a b ≠ ⊥` and `a ⊓ b ≠ ⊥`, then
`𝔄.suff a b = a ⊓ b` and `IsAtom (a ⊓ b)`. -/
theorem IsWeakBetweennessAlgebra.suff_eq_inf_and_isAtom {A : Type*} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} (h𝔄 : IsWeakBetweennessAlgebra 𝔄) {a b : A} (hne : 𝔄.suff a b ≠ ⊥)
    (hab : a ⊓ b ≠ ⊥) : 𝔄.suff a b = a ⊓ b ∧ IsAtom (a ⊓ b) :=
  (isWeakBetweennessAlgebra_iff.mp h𝔄).2.2.2.2.suff_eq_inf_and_isAtom hne hab

/-- In any betweenness algebra `𝔄`, `𝔄.suff a b ≠ ⊥` implies `a ⊓ b ≤ 𝔄.suff a b`. -/
theorem IsBetweennessAlgebra.le_suff_of_ne_bot {A : Type*} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} (h𝔄 : IsBetweennessAlgebra 𝔄) {a b : A} (hne : 𝔄.suff a b ≠ ⊥) :
    a ⊓ b ≤ 𝔄.suff a b :=
  (prop_b_algebra_is_weak_b h𝔄).le_suff_of_ne_bot hne

/-- In any betweenness algebra `𝔄`, if `𝔄.suff a b ≠ ⊥` and `a ⊓ b ≠ ⊥`, then
`𝔄.suff a b = a ⊓ b` and `IsAtom (a ⊓ b)`. -/
theorem IsBetweennessAlgebra.suff_eq_inf_and_isAtom {A : Type*} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} (h𝔄 : IsBetweennessAlgebra 𝔄) {a b : A} (hne : 𝔄.suff a b ≠ ⊥)
    (hab : a ⊓ b ≠ ⊥) : 𝔄.suff a b = a ⊓ b ∧ IsAtom (a ⊓ b) :=
  (prop_b_algebra_is_weak_b h𝔄).suff_eq_inf_and_isAtom hne hab

/-- In any betweenness algebra `𝔄` with `2 < #A`, `𝔄.suff ⊤ ⊤ = ⊥`. -/
theorem IsBetweennessAlgebra.suff_top_top_eq_bot_of_two_lt_card {A : Type u} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} (h𝔄 : IsBetweennessAlgebra 𝔄) (hcard : 2 < #A) : 𝔄.suff ⊤ ⊤ = ⊥ := by
  have habtw : ABTW 𝔄 := (isWeakBetweennessAlgebra_iff.mp (prop_b_algebra_is_weak_b h𝔄)).2.2.2.2
  exact habtw.suff_top_top_eq_bot_of_two_lt_card hcard

end Papers.arxiv_2309_00159
