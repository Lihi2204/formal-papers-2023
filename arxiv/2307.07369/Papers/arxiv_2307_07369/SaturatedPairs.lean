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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Encodable

/-!
# Saturated Pairs of Sets and Normal Ideals

This module formalizes the combinatorial core of Section 4 (*Saturated Pairs and Winning Ideals*)
of Todd Eisworth, *Galvin's Conjecture and Weakly Precipitous Ideals* (`arXiv:2307.07369`):
1. **Unordered-pair colorings**: `offDiagEquivFinsetCardTwo` bridging
   `{p : Sym2 α // ¬ p.IsDiag}` and `{s : Finset α // s.card = 2}` without `[DecidableEq α]`.
2. **Color largeness, weak saturation, and saturation**: `IsColorLarge`, `IsWeaklyColorSaturated`,
   and `IsColorSaturatedOver`, with existence for finite colorings under `∀ x, {x} ∈ J`,
   refinement monotonicity, and `J`-a.e. color largeness.
3. **Saturated pairs and families of fine normal ideals**: `IsIdealPairSaturated`,
   diagonal-intersection lifting (`IsColorSaturatedOver.isIdealPairSaturated_restrict`),
   and `IsColorSaturatedFamily`.
4. **Small open real intervals and benchmarks**: countable-completeness shrinking into `< ε` and
   `< 1 / n` open intervals (`exists_subset_notMem_Ioo_lt_of_isCountablyComplete`), sharpness of
   `∀ x, {x} ∈ J` on `ℕ`, and witnesses on `(ℵ₁ : Cardinal.{u}).ord.ToType`.

## Main declarations

- `Papers.arxiv_2307_07369.offDiagEquivFinsetCardTwo`,
  `Papers.arxiv_2307_07369.forall_finsetCardTwo_subset_iff`
- `Papers.arxiv_2307_07369.IsColorLarge`,
  `Papers.arxiv_2307_07369.IsWeaklyColorSaturated`,
  `Papers.arxiv_2307_07369.exists_isWeaklyColorSaturated`,
  `Papers.arxiv_2307_07369.not_isWeaklyColorSaturated_mono`
- `Papers.arxiv_2307_07369.IsColorSaturatedOver`,
  `Papers.arxiv_2307_07369.IsColorSaturatedOver.mono`,
  `Papers.arxiv_2307_07369.IsColorSaturatedOver.ae_left`,
  `Papers.arxiv_2307_07369.IsColorSaturatedOver.ae_right`,
  `Papers.arxiv_2307_07369.exists_subset_isColorSaturatedOver`,
  `Papers.arxiv_2307_07369.exists_isColorSaturatedOver`
- `Papers.arxiv_2307_07369.IsIdealPairSaturated`,
  `Papers.arxiv_2307_07369.IsIdealPairSaturated.mono`,
  `Papers.arxiv_2307_07369.IsColorSaturatedOver.isIdealPairSaturated_restrict`,
  `Papers.arxiv_2307_07369.IsColorSaturatedFamily`
- `Papers.arxiv_2307_07369.exists_subset_notMem_Ioo_lt_of_isCountablyComplete`,
  `Papers.arxiv_2307_07369.exists_subset_notMem_Ioo_one_div_lt_of_isCountablyComplete`,
  `Papers.arxiv_2307_07369.exists_subset_notMem_Ioo_one_div_succ_lt_of_isCountablyComplete`,
  `Papers.arxiv_2307_07369.exists_subset_notMem_Ioo_one_div_lt_of_isFineNormal_aleph_one`

## Source correspondence

- `main.tex` Section 4:
  - `\label{left}`, `\label{right}`: `IsColorLarge`, `IsWeaklyColorSaturated`,
    `IsColorSaturatedOver`.
  - `\label{basic}`: `exists_isWeaklyColorSaturated`,
    `exists_isWeaklyColorSaturated_of_isFineNormal`, `not_isWeaklyColorSaturated_mono`.
  - `\label{satlemma}`: `IsColorSaturatedOver.mono`,
    `IsColorSaturatedOver.not_isColorLarge_mem_left`,
    `IsColorSaturatedOver.not_isColorLarge_mem_right`,
    `IsColorSaturatedOver.ae_left`, `IsColorSaturatedOver.ae_right`,
    `exists_subset_isColorSaturatedOver`, `exists_isColorSaturatedOver`,
    `exists_isColorSaturatedOver_of_isFineNormal`.
  - `\label{eqn?}`: `IsIdealPairSaturated`.
  - `\label{idealsat}`, `\label{weapon}`: `IsColorSaturatedOver.isIdealPairSaturated_restrict`.
  - Saturated families: `IsColorSaturatedFamily`,
    `IsColorSaturatedFamily.exists_subset_of_mem_dualFilter`.
  - `\label{obssmall}`: `exists_subset_notMem_Ioo_lt_of_isCountablyComplete`,
    `exists_subset_notMem_Ioo_one_div_lt_of_isCountablyComplete`,
    `exists_subset_notMem_Ioo_one_div_succ_lt_of_isCountablyComplete`,
    `exists_subset_notMem_Ioo_one_div_lt_of_isFineNormal_aleph_one`.

## Formalization notes

- For general ideals `J : Order.Ideal (Set α)`, the standard fine-ideal assumption
  `∀ x, {x} ∈ J` (automatic for all fine normal ideals on `ω₁`) is stated explicitly;
  `not_isWeaklyColorSaturated_singleton_principal_empty_nat` illustrates its sharpness on `ℕ`.
- In `\label{obssmall}`, positive finite indices `0 < n < ω` are stated via `< 1 / (n : ℝ)` for
  `0 < n` and `< 1 / ((n + 1 : ℕ) : ℝ)` for `n : ℕ`.

## Formalization Notes

- None.
-/

open Cardinal Order Set

namespace Papers.arxiv_2307_07369

open Ideal

public section

section Sym2OffDiag

private lemma exists_finsetCardTwo_of_offDiag {α : Type*} (p : {p : Sym2 α // ¬ p.IsDiag}) :
    ∃ s : {s : Finset α // s.card = 2}, ∀ x : α, x ∈ s.1 ↔ x ∈ p.1 := by
  classical
  exact ⟨⟨p.1.toFinset, Sym2.card_toFinset_of_not_isDiag p.1 p.2⟩, fun _ ↦ Sym2.mem_toFinset⟩

private lemma exists_offDiag_of_card_eq_two {α : Type*} (s : {s : Finset α // s.card = 2}) :
    ∃ p : {p : Sym2 α // ¬ p.IsDiag}, ∀ x : α, x ∈ p.1 ↔ x ∈ s.1 := by
  classical
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp s.2
  refine ⟨⟨s(a, b), mt Sym2.mk_isDiag_iff.mp hab⟩, fun x ↦ ?_⟩
  rw [Sym2.mem_iff, hpair, Finset.mem_insert, Finset.mem_singleton]

/-- Canonical equivalence between off-diagonal unordered pairs `{p : Sym2 α // ¬ p.IsDiag}` and
2-element finite subsets `{s : Finset α // s.card = 2}`. -/
noncomputable def offDiagEquivFinsetCardTwo (α : Type*) :
    {p : Sym2 α // ¬ p.IsDiag} ≃ {s : Finset α // s.card = 2} where
  toFun p := (exists_finsetCardTwo_of_offDiag p).choose
  invFun s := (exists_offDiag_of_card_eq_two s).choose
  left_inv p := Subtype.ext <| Sym2.ext fun x ↦
    ((exists_offDiag_of_card_eq_two _).choose_spec x).trans
      ((exists_finsetCardTwo_of_offDiag p).choose_spec x)
  right_inv s := Subtype.ext <| Finset.ext fun x ↦
    ((exists_finsetCardTwo_of_offDiag _).choose_spec x).trans
      ((exists_offDiag_of_card_eq_two s).choose_spec x)

@[simp]
theorem mem_offDiagEquivFinsetCardTwo_iff {α : Type*} {p : {p : Sym2 α // ¬ p.IsDiag}} {x : α} :
    x ∈ ((offDiagEquivFinsetCardTwo α p) : Finset α) ↔ x ∈ p.1 :=
  (exists_finsetCardTwo_of_offDiag p).choose_spec x

@[simp]
theorem mem_offDiagEquivFinsetCardTwo_symm_iff {α : Type*} {s : {s : Finset α // s.card = 2}}
    {x : α} : x ∈ ((offDiagEquivFinsetCardTwo α).symm s).1 ↔ x ∈ s.1 :=
  (exists_offDiag_of_card_eq_two s).choose_spec x

@[simp]
theorem coe_offDiagEquivFinsetCardTwo_mk {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) :
    ((offDiagEquivFinsetCardTwo α ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩) : Finset α) = {a, b} := by
  ext x; simp only [mem_offDiagEquivFinsetCardTwo_iff, Sym2.mem_iff, Finset.mem_insert,
    Finset.mem_singleton]

@[simp]
theorem offDiagEquivFinsetCardTwo_symm_pair {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) :
    (offDiagEquivFinsetCardTwo α).symm ⟨{a, b}, Finset.card_pair h⟩ =
      ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ := by
  apply Subtype.ext; apply Sym2.ext; intro x
  simp only [mem_offDiagEquivFinsetCardTwo_symm_iff, Finset.mem_insert, Finset.mem_singleton,
    Sym2.mem_iff]

/-- Equivalence between restricting a 2-element `Finset` coloring `c` to subsets of `Y` and
evaluating the corresponding `Sym2` off-diagonal coloring on distinct pairs in `Y`. -/
theorem forall_finsetCardTwo_subset_iff {α κ : Type*}
    (c : {s : Finset α // s.card = 2} → κ) (Y : Set α) (S : Set κ) :
    (∀ s : {s : Finset α // s.card = 2}, (s.1 : Set α) ⊆ Y → c s ∈ S) ↔
      ∀ a ∈ Y, ∀ b ∈ Y, ∀ h : a ≠ b,
        c (offDiagEquivFinsetCardTwo α ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩) ∈ S := by
  classical
  refine ⟨fun hc a ha b hb h ↦ hc _ fun x hx ↦ ?_, fun hc s hs ↦ ?_⟩
  · rw [Finset.mem_coe, mem_offDiagEquivFinsetCardTwo_iff, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  · obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp s.2
    have ha : a ∈ Y := hs (hpair ▸ Finset.mem_insert_self a {b})
    have hb : b ∈ Y := hs (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have heq : offDiagEquivFinsetCardTwo α ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp hab⟩ = s :=
      Subtype.ext <| Finset.ext fun x ↦ by
        rw [mem_offDiagEquivFinsetCardTwo_iff, Sym2.mem_iff, hpair]
        simp only [Finset.mem_insert, Finset.mem_singleton]
    exact heq ▸ hc a ha b hb hab


end Sym2OffDiag

end

@[expose] public section

section ColorLargeAndWeakSaturation

variable {α κ : Type*}

/-- Given an unordered-pair coloring `c : {p : Sym2 α // ¬ p.IsDiag} → κ` and an ideal
`J : Order.Ideal (Set α)`, an element `a : α` is `i`-large in `B : Set α` with respect to `J` if
`{b ∈ B | ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i} ∉ J`. -/
def IsColorLarge (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (J : Order.Ideal (Set α)) (i : κ)
    (B : Set α) (a : α) : Prop :=
  {b ∈ B | ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i} ∉ J

theorem isColorLarge_def (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (J : Order.Ideal (Set α)) (i : κ)
    (B : Set α) (a : α) :
    IsColorLarge c J i B a =
      ({b ∈ B | ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i} ∉ J) := rfl

/-- A pair `(A, B)` of `J`-positive subsets of `α` is weakly `(i, j)`-saturated over `J` if
`{a ∈ A | IsColorLarge c J i B a} ∉ J` and `{b ∈ B | IsColorLarge c J j A b} ∉ J`. -/
def IsWeaklyColorSaturated (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (J : Order.Ideal (Set α))
    (i j : κ) (A B : Set α) : Prop :=
  A ∉ J ∧ B ∉ J ∧ {a ∈ A | IsColorLarge c J i B a} ∉ J ∧ {b ∈ B | IsColorLarge c J j A b} ∉ J

theorem isWeaklyColorSaturated_def (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (J : Order.Ideal (Set α))
    (i j : κ) (A B : Set α) :
    IsWeaklyColorSaturated c J i j A B =
      (A ∉ J ∧ B ∉ J ∧
        {a ∈ A | IsColorLarge c J i B a} ∉ J ∧ {b ∈ B | IsColorLarge c J j A b} ∉ J) := rfl

section ImplicitColoring
variable {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {J : Order.Ideal (Set α)}

@[simp, grind =]
theorem isColorLarge_iff {i : κ} {B : Set α} {a : α} :
    IsColorLarge c J i B a ↔
      {b ∈ B | ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i} ∉ J := Iff.rfl

/-- Characterization of `Order.Ideal.IsColorLarge` via `Filter.Frequently` on `J.dualFilter`. -/
theorem isColorLarge_iff_frequently_dualFilter {i : κ} {B : Set α} {a : α} :
    IsColorLarge c J i B a ↔
      ∃ᶠ b in J.dualFilter, b ∈ B ∧ ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i := by
  rw [frequently_dualFilter, isColorLarge_iff]

/-- Symmetry of unordered-pair evaluation inside `Order.Ideal.IsColorLarge`. -/
theorem isColorLarge_swap_iff {i : κ} {B : Set α} {a : α} :
    IsColorLarge c J i B a ↔
      {b ∈ B | ∃ h : b ≠ a, c ⟨s(b, a), mt Sym2.mk_isDiag_iff.mp h⟩ = i} ∉ J := by
  have hset : {b ∈ B | ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i} =
      {b ∈ B | ∃ h : b ≠ a, c ⟨s(b, a), mt Sym2.mk_isDiag_iff.mp h⟩ = i} := by
    ext b; refine and_congr_right fun _ ↦ ⟨fun ⟨h, hc⟩ ↦ ⟨h.symm, ?_⟩, fun ⟨h, hc⟩ ↦ ⟨h.symm, ?_⟩⟩
    · rwa [show (⟨s(b, a), mt Sym2.mk_isDiag_iff.mp h.symm⟩ : {p : Sym2 α // ¬ p.IsDiag}) =
        ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ from Subtype.ext Sym2.eq_swap]
    · rwa [show (⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h.symm⟩ : {p : Sym2 α // ¬ p.IsDiag}) =
        ⟨s(b, a), mt Sym2.mk_isDiag_iff.mp h⟩ from Subtype.ext Sym2.eq_swap]
  rw [isColorLarge_iff, hset]

/-- Upward monotonicity of `Order.Ideal.IsColorLarge` in `B`. -/
theorem IsColorLarge.mono_set {i : κ} {B B' : Set α} {a : α}
    (h : IsColorLarge c J i B a) (hBB' : B ⊆ B') : IsColorLarge c J i B' a :=
  fun hmem ↦ h (J.lower (by intro b hb; exact ⟨hBB' hb.1, hb.2⟩) hmem)

/-- Antitonicity of `Order.Ideal.IsColorLarge` in the ideal. -/
theorem IsColorLarge.anti_ideal {J₁ : Order.Ideal (Set α)} {i : κ} {B : Set α} {a : α}
    (h : IsColorLarge c J₁ i B a) (hJ : J ≤ J₁) : IsColorLarge c J i B a := fun hmem ↦ h (hJ hmem)

/-- Intersecting `B` with `T ∈ J.dualFilter` preserves `Order.Ideal.IsColorLarge`. -/
theorem isColorLarge_inter_iff_of_mem_dualFilter {i : κ} {B T : Set α} {a : α}
    (hT : T ∈ J.dualFilter) : IsColorLarge c J i (B ∩ T) a ↔ IsColorLarge c J i B a := by
  classical
  refine ⟨fun h ↦ h.mono_set inter_subset_left, fun h hmem ↦ h ?_⟩
  have hsub : {b ∈ B | ∃ hne : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp hne⟩ = i} ⊆
      {b ∈ B ∩ T | ∃ hne : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp hne⟩ = i} ∪ Tᶜ :=
    fun b hb ↦ if hbT : b ∈ T then Or.inl ⟨⟨hb.1, hbT⟩, hb.2⟩ else Or.inr hbT
  exact J.lower hsub (J.sup_mem hmem (mem_dualFilter_iff.mp hT))

/-- For `T ∈ J.dualFilter`, `i`-largeness in `T` coincides with `i`-largeness in `Set.univ`. -/
theorem isColorLarge_iff_univ_of_mem_dualFilter {i : κ} {T : Set α} {a : α}
    (hT : T ∈ J.dualFilter) : IsColorLarge c J i T a ↔ IsColorLarge c J i Set.univ a := by
  simpa only [univ_inter] using
    isColorLarge_inter_iff_of_mem_dualFilter (c := c) (i := i) (B := Set.univ) (a := a) hT

/-- `i`-largeness in `B` over `J.restrict S` coincides with `i`-largeness in `S ∩ B` over `J`. -/
@[grind =]
theorem isColorLarge_restrict_iff {S : Set α} {i : κ} {B : Set α} {a : α} :
    IsColorLarge c (J.restrict S) i B a ↔ IsColorLarge c J i (S ∩ B) a := by
  simp only [isColorLarge_iff, mem_restrict_iff]
  have hset : S ∩ {b ∈ B | ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i} =
      {b ∈ S ∩ B | ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i} := by
    ext b; simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [hset]

@[simp, grind =]
theorem isWeaklyColorSaturated_iff {i j : κ} {A B : Set α} :
    IsWeaklyColorSaturated c J i j A B ↔ A ∉ J ∧ B ∉ J ∧
      {a ∈ A | IsColorLarge c J i B a} ∉ J ∧ {b ∈ B | IsColorLarge c J j A b} ∉ J := Iff.rfl

/-- Symmetry of `Order.Ideal.IsWeaklyColorSaturated` under swapping `(i, j)` and `(A, B)`. -/
theorem IsWeaklyColorSaturated.symm {i j : κ} {A B : Set α}
    (h : IsWeaklyColorSaturated c J i j A B) : IsWeaklyColorSaturated c J j i B A :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Upward monotonicity of `Order.Ideal.IsWeaklyColorSaturated` in `(A, B)`. -/
theorem IsWeaklyColorSaturated.mono {i j : κ} {A B C D : Set α}
    (hCD : IsWeaklyColorSaturated c J i j C D) (hCA : C ⊆ A) (hDB : D ⊆ B) :
    IsWeaklyColorSaturated c J i j A B := by
  refine ⟨fun hA ↦ hCD.1 (J.lower hCA hA), fun hB ↦ hCD.2.1 (J.lower hDB hB),
    fun hleft ↦ hCD.2.2.1 (J.lower ?_ hleft), fun hright ↦ hCD.2.2.2 (J.lower ?_ hright)⟩
  · intro a ha; exact ⟨hCA ha.1, ha.2.mono_set hDB⟩
  · intro b hb; exact ⟨hDB hb.1, hb.2.mono_set hCA⟩

/-- Downward persistence of non-weak saturation: if `(A, B)` is not weakly `(i, j)`-saturated
over `J`, then neither is any subset pair `C ⊆ A`, `D ⊆ B`. -/
theorem not_isWeaklyColorSaturated_mono {i j : κ} {A B C D : Set α}
    (hCA : C ⊆ A) (hDB : D ⊆ B) (hnot : ¬ IsWeaklyColorSaturated c J i j A B) :
    ¬ IsWeaklyColorSaturated c J i j C D := fun hCD ↦ hnot (hCD.mono hCA hDB)
end ImplicitColoring

private lemma exists_notMem_of_subset_iUnion_finite {ι : Type*} [Finite ι]
    {J : Order.Ideal (Set α)} {S : Set α} {F : ι → Set α} (hS : S ∉ J) (hsub : S ⊆ ⋃ i, F i) :
    ∃ i : ι, F i ∉ J := by
  classical
  by_contra! hall; cases nonempty_fintype ι
  have hfin : ∀ s : Finset ι, (⋃ i ∈ s, F i) ∈ J := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]; exact J.bot_mem
    | insert i₀ s _ ih => rw [Finset.set_biUnion_insert]; exact J.sup_mem (hall i₀) ih
  have huniv : (⋃ i ∈ (Finset.univ : Finset ι), F i) = ⋃ i, F i := by
    ext x; simp only [Finset.mem_univ, iUnion_true]
  exact hS (J.lower hsub (huniv ▸ hfin Finset.univ))

/-- For a finite color type `κ`, if `{a} ∈ J` and `B ∉ J`, then `a` is `i`-large in `B` over `J`
for some `i : κ`. -/
theorem exists_isColorLarge [Finite κ] (c : {p : Sym2 α // ¬ p.IsDiag} → κ)
    {J : Order.Ideal (Set α)} {B : Set α} {a : α} (ha : ({a} : Set α) ∈ J) (hB : B ∉ J) :
    ∃ i : κ, IsColorLarge c J i B a := by
  classical
  have hunion_notMem :
      (⋃ i : κ, {b ∈ B | ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i}) ∉ J := by
    intro hmem
    have hsub : B ⊆ ({a} : Set α) ∪
        ⋃ i : κ, {b ∈ B | ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i} :=
      fun b hb ↦ if hab : b = a then Or.inl hab else
        Or.inr (mem_iUnion.mpr ⟨c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp (Ne.symm hab)⟩,
          hb, Ne.symm hab, rfl⟩)
    exact hB (J.lower hsub (J.sup_mem ha hmem))
  exact exists_notMem_of_subset_iUnion_finite hunion_notMem Subset.rfl

/-- Existence of a weakly `(i, j)`-saturated color pair for any finite coloring `c` and any ideal
`J` containing all singletons (`∀ x, {x} ∈ J`). -/
theorem exists_isWeaklyColorSaturated [Finite κ] (c : {p : Sym2 α // ¬ p.IsDiag} → κ)
    {J : Order.Ideal (Set α)} (hsingle : ∀ x : α, ({x} : Set α) ∈ J) {A B : Set α}
    (hA : A ∉ J) (hB : B ∉ J) : ∃ i j : κ, IsWeaklyColorSaturated c J i j A B := by
  have hAsub : A ⊆ ⋃ i : κ, {a ∈ A | IsColorLarge c J i B a} := fun a ha ↦
    let ⟨i, hi⟩ := exists_isColorLarge c (hsingle a) hB; mem_iUnion.mpr ⟨i, ha, hi⟩
  have hBsub : B ⊆ ⋃ j : κ, {b ∈ B | IsColorLarge c J j A b} := fun b hb ↦
    let ⟨j, hj⟩ := exists_isColorLarge c (hsingle b) hA; mem_iUnion.mpr ⟨j, hb, hj⟩
  obtain ⟨i, hi⟩ := exists_notMem_of_subset_iUnion_finite hA hAsub
  obtain ⟨j, hj⟩ := exists_notMem_of_subset_iUnion_finite hB hBsub
  exact ⟨i, j, hA, hB, hi, hj⟩
end ColorLargeAndWeakSaturation

section ColorSaturation
variable {α κ : Type*}

/-- A pair `(A, B)` of `J`-positive subsets of `α` is `(i, j)`-saturated over `J` for `c` if every
`J`-positive refinement `C ⊆ A`, `D ⊆ B` is weakly `(i, j)`-saturated over `J`. -/
def IsColorSaturatedOver (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (J : Order.Ideal (Set α))
    (i j : κ) (A B : Set α) : Prop :=
  A ∉ J ∧ B ∉ J ∧
    ∀ C D : Set α, C ⊆ A → D ⊆ B → C ∉ J → D ∉ J → IsWeaklyColorSaturated c J i j C D

theorem isColorSaturatedOver_def (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (J : Order.Ideal (Set α))
    (i j : κ) (A B : Set α) :
    IsColorSaturatedOver c J i j A B =
      (A ∉ J ∧ B ∉ J ∧
        ∀ C D : Set α, C ⊆ A → D ⊆ B → C ∉ J → D ∉ J → IsWeaklyColorSaturated c J i j C D) := rfl

section ImplicitColoring
variable {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {J : Order.Ideal (Set α)} {i j : κ} {A B : Set α}

@[simp, grind =]
theorem isColorSaturatedOver_iff :
    IsColorSaturatedOver c J i j A B ↔ A ∉ J ∧ B ∉ J ∧
      ∀ C D : Set α, C ⊆ A → D ⊆ B → C ∉ J → D ∉ J → IsWeaklyColorSaturated c J i j C D := Iff.rfl

/-- Left `J`-positivity extracted from `Order.Ideal.IsColorSaturatedOver`. -/
theorem IsColorSaturatedOver.left_notMem (h : IsColorSaturatedOver c J i j A B) : A ∉ J := h.1

/-- Right `J`-positivity extracted from `Order.Ideal.IsColorSaturatedOver`. -/
theorem IsColorSaturatedOver.right_notMem (h : IsColorSaturatedOver c J i j A B) : B ∉ J := h.2.1

/-- Every `(i, j)`-saturated pair over `J` is weakly `(i, j)`-saturated over `J`. -/
theorem IsColorSaturatedOver.isWeaklyColorSaturated (h : IsColorSaturatedOver c J i j A B) :
    IsWeaklyColorSaturated c J i j A B := h.2.2 A B Subset.rfl Subset.rfl h.1 h.2.1

/-- Symmetry of `Order.Ideal.IsColorSaturatedOver` under swapping `(i, j)` and `(A, B)`. -/
theorem IsColorSaturatedOver.symm (h : IsColorSaturatedOver c J i j A B) :
    IsColorSaturatedOver c J j i B A :=
  ⟨h.2.1, h.1, fun C D hCB hDA hC hD ↦ (h.2.2 D C hDA hCB hD hC).symm⟩

/-- Hereditary stability of `(i, j)`-saturation under `J`-positive refinements. -/
theorem IsColorSaturatedOver.mono {C D : Set α} (h : IsColorSaturatedOver c J i j A B)
    (hCA : C ⊆ A) (hDB : D ⊆ B) (hC : C ∉ J) (hD : D ∉ J) :
    IsColorSaturatedOver c J i j C D :=
  ⟨hC, hD, fun C' D' hC' hD' hC'pos hD'pos ↦
    h.2.2 C' D' (hC'.trans hCA) (hD'.trans hDB) hC'pos hD'pos⟩

/-- If `(A, B)` is `(i, j)`-saturated over `J`, `{a ∈ A | ¬ IsColorLarge c J i B a} ∈ J`. -/
theorem IsColorSaturatedOver.not_isColorLarge_mem_left (h : IsColorSaturatedOver c J i j A B) :
    {a ∈ A | ¬ IsColorLarge c J i B a} ∈ J := by
  by_contra hpos
  have hweak := h.2.2 {a ∈ A | ¬ IsColorLarge c J i B a} B (fun _ hx ↦ hx.1) Subset.rfl hpos h.2.1
  have hemp : {a ∈ {a ∈ A | ¬ IsColorLarge c J i B a} | IsColorLarge c J i B a} = ∅ := by
    ext a; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun ha hlarge ↦ ha.2 hlarge
  exact hweak.2.2.1 (hemp ▸ J.bot_mem)

/-- If `(A, B)` is `(i, j)`-saturated over `J`, `{b ∈ B | ¬ IsColorLarge c J j A b} ∈ J`. -/
theorem IsColorSaturatedOver.not_isColorLarge_mem_right (h : IsColorSaturatedOver c J i j A B) :
    {b ∈ B | ¬ IsColorLarge c J j A b} ∈ J := h.symm.not_isColorLarge_mem_left

/-- If `(A, B)` is `(i, j)`-saturated over `J`, `J`-almost every `a ∈ A` is `i`-large in `B`. -/
theorem IsColorSaturatedOver.ae_left (h : IsColorSaturatedOver c J i j A B) :
    ∀ᶠ a in J.dualFilter, a ∈ A → IsColorLarge c J i B a := by
  rw [eventually_dualFilter]
  have hset : {a : α | a ∈ A → IsColorLarge c J i B a}ᶜ = {a ∈ A | ¬ IsColorLarge c J i B a} := by
    ext a; simp only [mem_compl_iff, mem_ofPred_eq, not_imp]
  exact hset ▸ h.not_isColorLarge_mem_left

/-- If `(A, B)` is `(i, j)`-saturated over `J`, `J`-almost every `b ∈ B` is `j`-large in `A`. -/
theorem IsColorSaturatedOver.ae_right (h : IsColorSaturatedOver c J i j A B) :
    ∀ᶠ b in J.dualFilter, b ∈ B → IsColorLarge c J j A b := h.symm.ae_left

/-- Pruning `A` to those `a ∈ A` that are `i`-large in `B` preserves `(i, j)`-saturation. -/
theorem IsColorSaturatedOver.isColorLarge_set_left (h : IsColorSaturatedOver c J i j A B) :
    IsColorSaturatedOver c J i j {a ∈ A | IsColorLarge c J i B a} B :=
  h.mono (fun _ hx ↦ hx.1) Subset.rfl h.isWeaklyColorSaturated.2.2.1 h.right_notMem

/-- Intersecting `(A, B)` with sets in `J.dualFilter` preserves `(i, j)`-saturation over `J`. -/
theorem IsColorSaturatedOver.inter_of_mem_dualFilter {S T : Set α}
    (h : IsColorSaturatedOver c J i j A B) (hS : S ∈ J.dualFilter) (hT : T ∈ J.dualFilter) :
    IsColorSaturatedOver c J i j (A ∩ S) (B ∩ T) := by
  classical
  have hAS : A ∩ S ∉ J := fun hmem ↦ h.left_notMem <|
    J.lower (fun x hx ↦ if hxS : x ∈ S then Or.inl ⟨hx, hxS⟩ else Or.inr hxS)
      (J.sup_mem hmem (mem_dualFilter_iff.mp hS))
  have hBT : B ∩ T ∉ J := fun hmem ↦ h.right_notMem <|
    J.lower (fun x hx ↦ if hxT : x ∈ T then Or.inl ⟨hx, hxT⟩ else Or.inr hxT)
      (J.sup_mem hmem (mem_dualFilter_iff.mp hT))
  exact h.mono inter_subset_left inter_subset_left hAS hBT

end ImplicitColoring

/-- Existence of an `(i, j)`-saturated refinement inside any `J`-positive `(A₀, B₀)` for a finite
coloring `c` and an ideal `J` containing all singletons. -/
theorem exists_subset_isColorSaturatedOver [Finite κ] (c : {p : Sym2 α // ¬ p.IsDiag} → κ)
    {J : Order.Ideal (Set α)} (hsingle : ∀ x : α, ({x} : Set α) ∈ J) {A₀ B₀ : Set α}
    (hA₀ : A₀ ∉ J) (hB₀ : B₀ ∉ J) :
    ∃ i j : κ, ∃ A ⊆ A₀, ∃ B ⊆ B₀, IsColorSaturatedOver c J i j A B := by
  classical
  by_contra hno
  have hstep : ∀ (i j : κ) {A B : Set α}, A ⊆ A₀ → B ⊆ B₀ → A ∉ J → B ∉ J →
      ∃ C ⊆ A, ∃ D ⊆ B, C ∉ J ∧ D ∉ J ∧ ¬ IsWeaklyColorSaturated c J i j C D := by
    intro i j A B hAA₀ hBB₀ hA hB
    have hnotSat : ¬ IsColorSaturatedOver c J i j A B := fun hsat ↦
      hno ⟨i, j, A, hAA₀, B, hBB₀, hsat⟩
    rw [isColorSaturatedOver_iff] at hnotSat; push Not at hnotSat
    obtain ⟨C, D, hCA, hDB, hC, hD, hnotWeak⟩ := hnotSat hA hB
    exact ⟨C, hCA, D, hDB, hC, hD, hnotWeak⟩
  cases nonempty_fintype (κ × κ)
  have hall : ∀ s : Finset (κ × κ), ∃ A ⊆ A₀, ∃ B ⊆ B₀,
      A ∉ J ∧ B ∉ J ∧ ∀ p ∈ s, ¬ IsWeaklyColorSaturated c J p.1 p.2 A B := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨A₀, Subset.rfl, B₀, Subset.rfl, hA₀, hB₀, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
    | insert p₀ s _ ih =>
        obtain ⟨A, hAA₀, B, hBB₀, hA, hB, hs⟩ := ih
        obtain ⟨C, hCA, D, hDB, hC, hD, hp₀⟩ := hstep p₀.1 p₀.2 hAA₀ hBB₀ hA hB
        refine ⟨C, hCA.trans hAA₀, D, hDB.trans hBB₀, hC, hD, fun p hp ↦ ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact hp₀
        · exact not_isWeaklyColorSaturated_mono hCA hDB (hs p hps)
  obtain ⟨A, _, B, _, hA, hB, huniv⟩ := hall Finset.univ
  obtain ⟨i, j, hweak⟩ := exists_isWeaklyColorSaturated c hsingle hA hB
  exact huniv (i, j) (Finset.mem_univ _) hweak

/-- Existence of an `(i, j)`-saturated pair of sets over any proper ideal `J` (`Set.univ ∉ J`)
containing all singletons for a finite coloring `c`. -/
theorem exists_isColorSaturatedOver [Finite κ] (c : {p : Sym2 α // ¬ p.IsDiag} → κ)
    {J : Order.Ideal (Set α)} (hsingle : ∀ x : α, ({x} : Set α) ∈ J)
    (huniv : (Set.univ : Set α) ∉ J) :
    ∃ i j : κ, ∃ A B : Set α, IsColorSaturatedOver c J i j A B :=
  let ⟨i, j, A, _, B, _, hsat⟩ := exists_subset_isColorSaturatedOver c hsingle huniv huniv
  ⟨i, j, A, B, hsat⟩

end ColorSaturation

section IdealPairSaturation

variable {α κ : Type*}

section Preorder

variable [Preorder α]

/-- A pair `(J₀, J₁)` of fine normal ideals on a preorder `α` is `(i, j)`-saturated for `c` if for
all fine normal extensions `J₀ ≤ I₀` and `J₁ ≤ I₁`, `I₀`-almost every `a` is `i`-large in
`Set.univ` over `I₁` and `I₁`-almost every `b` is `j`-large in `Set.univ` over `I₀`. -/
def IsIdealPairSaturated (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (i j : κ)
    (J₀ J₁ : Order.Ideal (Set α)) : Prop :=
  J₀.IsFineNormal ∧ J₁.IsFineNormal ∧
    ∀ I₀ I₁ : Order.Ideal (Set α), I₀.IsFineNormal → I₁.IsFineNormal → J₀ ≤ I₀ → J₁ ≤ I₁ →
      (∀ᶠ a in I₀.dualFilter, IsColorLarge c I₁ i Set.univ a) ∧
        (∀ᶠ b in I₁.dualFilter, IsColorLarge c I₀ j Set.univ b)

theorem isIdealPairSaturated_def (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (i j : κ)
    (J₀ J₁ : Order.Ideal (Set α)) :
    IsIdealPairSaturated c i j J₀ J₁ =
      (J₀.IsFineNormal ∧ J₁.IsFineNormal ∧
        ∀ I₀ I₁ : Order.Ideal (Set α), I₀.IsFineNormal → I₁.IsFineNormal → J₀ ≤ I₀ → J₁ ≤ I₁ →
          (∀ᶠ a in I₀.dualFilter, IsColorLarge c I₁ i Set.univ a) ∧
            (∀ᶠ b in I₁.dualFilter, IsColorLarge c I₀ j Set.univ b)) := rfl

section ImplicitPair
variable {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {i j : κ} {J₀ J₁ : Order.Ideal (Set α)}

@[simp, grind =]
theorem isIdealPairSaturated_iff :
    IsIdealPairSaturated c i j J₀ J₁ ↔ J₀.IsFineNormal ∧ J₁.IsFineNormal ∧
      ∀ I₀ I₁ : Order.Ideal (Set α), I₀.IsFineNormal → I₁.IsFineNormal → J₀ ≤ I₀ → J₁ ≤ I₁ →
        (∀ᶠ a in I₀.dualFilter, IsColorLarge c I₁ i Set.univ a) ∧
          (∀ᶠ b in I₁.dualFilter, IsColorLarge c I₀ j Set.univ b) := Iff.rfl

/-- Fine normality of the left ideal in an `(i, j)`-saturated ideal pair. -/
theorem IsIdealPairSaturated.isFineNormal_left (h : IsIdealPairSaturated c i j J₀ J₁) :
    J₀.IsFineNormal := h.1

/-- Fine normality of the right ideal in an `(i, j)`-saturated ideal pair. -/
theorem IsIdealPairSaturated.isFineNormal_right (h : IsIdealPairSaturated c i j J₀ J₁) :
    J₁.IsFineNormal := h.2.1

/-- Symmetry of `Order.Ideal.IsIdealPairSaturated` under swapping `(i, j)` and `(J₀, J₁)`. -/
theorem IsIdealPairSaturated.symm (h : IsIdealPairSaturated c i j J₀ J₁) :
    IsIdealPairSaturated c j i J₁ J₀ :=
  ⟨h.2.1, h.1, fun I₁ I₀ hI₁ hI₀ h₁ h₀ ↦ (h.2.2 I₀ I₁ hI₀ hI₁ h₀ h₁).symm⟩

/-- Upward monotonicity of `Order.Ideal.IsIdealPairSaturated` along fine normal extensions. -/
theorem IsIdealPairSaturated.mono {K₀ K₁ : Order.Ideal (Set α)}
    (h : IsIdealPairSaturated c i j J₀ J₁) (hK₀ : K₀.IsFineNormal) (hK₁ : K₁.IsFineNormal)
    (h₀ : J₀ ≤ K₀) (h₁ : J₁ ≤ K₁) : IsIdealPairSaturated c i j K₀ K₁ :=
  ⟨hK₀, hK₁, fun I₀ I₁ hI₀ hI₁ hK₀I₀ hK₁I₁ ↦
    h.2.2 I₀ I₁ hI₀ hI₁ (h₀.trans hK₀I₀) (h₁.trans hK₁I₁)⟩

/-- Direct left quantifier consequence of `Order.Ideal.IsIdealPairSaturated` on `(J₀, J₁)`. -/
theorem IsIdealPairSaturated.eventually_left (h : IsIdealPairSaturated c i j J₀ J₁) :
    ∀ᶠ a in J₀.dualFilter, IsColorLarge c J₁ i Set.univ a := (h.2.2 J₀ J₁ h.1 h.2.1 le_rfl le_rfl).1

/-- Direct right quantifier consequence of `Order.Ideal.IsIdealPairSaturated` on `(J₀, J₁)`. -/
theorem IsIdealPairSaturated.eventually_right (h : IsIdealPairSaturated c i j J₀ J₁) :
    ∀ᶠ b in J₁.dualFilter, IsColorLarge c J₀ j Set.univ b := (h.2.2 J₀ J₁ h.1 h.2.1 le_rfl le_rfl).2

/-- For any `T₁ ∈ J₁.dualFilter`, `J₀`-almost every `a` is `i`-large in `T₁` over `J₁`. -/
theorem IsIdealPairSaturated.eventually_left_of_mem_dualFilter {T₁ : Set α}
    (h : IsIdealPairSaturated c i j J₀ J₁) (hT₁ : T₁ ∈ J₁.dualFilter) :
    ∀ᶠ a in J₀.dualFilter, IsColorLarge c J₁ i T₁ a :=
  h.eventually_left.mono fun _ ha ↦ (isColorLarge_iff_univ_of_mem_dualFilter hT₁).mpr ha

/-- For any `T₀ ∈ J₀.dualFilter`, `J₁`-almost every `b` is `j`-large in `T₀` over `J₀`. -/
theorem IsIdealPairSaturated.eventually_right_of_mem_dualFilter {T₀ : Set α}
    (h : IsIdealPairSaturated c i j J₀ J₁) (hT₀ : T₀ ∈ J₀.dualFilter) :
    ∀ᶠ b in J₁.dualFilter, IsColorLarge c J₀ j T₀ b := h.symm.eventually_left_of_mem_dualFilter hT₀
end ImplicitPair
end Preorder

section LinearOrderNoMax
variable [LinearOrder α] [NoMaxOrder α]

/-- On a linear order without maximum element, every pair of `J`-positive sets for a fine normal
ideal `J` is weakly `(i, j)`-saturated over `J` for some `i j : κ` when `[Finite κ]`. -/
theorem exists_isWeaklyColorSaturated_of_isFineNormal [Finite κ]
    {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal) (c : {p : Sym2 α // ¬ p.IsDiag} → κ)
    {A B : Set α} (hA : A ∉ J) (hB : B ∉ J) : ∃ i j : κ, IsWeaklyColorSaturated c J i j A B :=
  exists_isWeaklyColorSaturated c hJ.singleton_mem hA hB

/-- On a linear order without maximum element, every pair of `J`-positive sets for a fine normal
ideal `J` admits an `(i, j)`-saturated `J`-positive refinement for some `i j : κ` when
`[Finite κ]`. -/
theorem exists_subset_isColorSaturatedOver_of_isFineNormal [Finite κ]
    {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal) (c : {p : Sym2 α // ¬ p.IsDiag} → κ)
    {A₀ B₀ : Set α} (hA₀ : A₀ ∉ J) (hB₀ : B₀ ∉ J) :
    ∃ i j : κ, ∃ A ⊆ A₀, ∃ B ⊆ B₀, IsColorSaturatedOver c J i j A B :=
  exists_subset_isColorSaturatedOver c hJ.singleton_mem hA₀ hB₀

/-- On a linear order without maximum element, every fine normal ideal `J` admits an
`(i, j)`-saturated pair of sets for some `i j : κ` when `[Finite κ]`. -/
theorem exists_isColorSaturatedOver_of_isFineNormal [Finite κ]
    {J : Order.Ideal (Set α)} (hJ : J.IsFineNormal) (c : {p : Sym2 α // ¬ p.IsDiag} → κ) :
    ∃ i j : κ, ∃ A B : Set α, IsColorSaturatedOver c J i j A B :=
  exists_isColorSaturatedOver c hJ.singleton_mem hJ.univ_notMem

private lemma eventually_isColorLarge_of_restrict_le {c : {p : Sym2 α // ¬ p.IsDiag} → κ}
    {J I₀ I₁ : Order.Ideal (Set α)} {i j : κ} {A B : Set α}
    (hJ : J.IsFineNormal) (hsat : IsColorSaturatedOver c J i j A B)
    (hI₁ : I₁.IsFineNormal) (h₀ : J.restrict A ≤ I₀) (h₁ : J.restrict B ≤ I₁) :
    ∀ᶠ a in I₀.dualFilter, IsColorLarge c I₁ i Set.univ a := by
  classical
  rw [eventually_dualFilter]; by_contra hC₀
  obtain ⟨hJI₀, hAc⟩ := restrict_le_iff.mp h₀; obtain ⟨hJI₁, hBc⟩ := restrict_le_iff.mp h₁
  let C : Set α := {a : α | IsColorLarge c I₁ i Set.univ a}ᶜ ∩ A
  have hC_notI₀ : C ∉ I₀ := fun hCmem ↦ hC₀ <|
    I₀.lower (fun a ha ↦ if haA : a ∈ A then Or.inl ⟨ha, haA⟩ else Or.inr haA)
      (I₀.sup_mem hCmem hAc)
  let f : α → Set α := fun a ↦
    if a ∈ C then {b ∈ B | ∀ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ ≠ i} else Set.univ
  have hf : ∀ a : α, f a ∈ I₁.dualFilter := fun a ↦ by
    by_cases haC : a ∈ C
    · rw [mem_dualFilter_iff]
      have ha_notLarge : ¬ IsColorLarge c I₁ i Set.univ a := haC.1
      rw [isColorLarge_iff, not_not] at ha_notLarge
      have hsub : (f a)ᶜ ⊆ Bᶜ ∪
          {b ∈ (Set.univ : Set α) | ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i} :=
        fun b hb ↦ by
          simp only [f, haC, ↓reduceIte, mem_compl_iff, mem_ofPred_eq, not_and, not_forall,
            not_not] at hb
          exact if hbB : b ∈ B then Or.inr ⟨mem_univ b, hb hbB⟩ else Or.inl hbB
      exact I₁.lower hsub (I₁.sup_mem hBc ha_notLarge)
    · simp only [f, haC, ↓reduceIte, Filter.univ_mem]
  let D : Set α := Set.diagInter f ∩ B
  have hD_dual : D ∈ I₁.dualFilter :=
    Filter.inter_mem (hI₁.isNormal.diagInter_mem_dualFilter hf) (mem_dualFilter_iff.mpr hBc)
  have hD_notI₁ : D ∉ I₁ := fun hDmem ↦ hI₁.univ_notMem <|
    union_compl_self D ▸ I₁.sup_mem hDmem (mem_dualFilter_iff.mp hD_dual)
  have hweak := hsat.2.2 C D inter_subset_right inter_subset_right
    (fun hCmem ↦ hC_notI₀ (hJI₀ hCmem)) (fun hDmem ↦ hD_notI₁ (hJI₁ hDmem))
  obtain ⟨a, haC, haLarge⟩ : {a ∈ C | IsColorLarge c J i D a}.Nonempty :=
    nonempty_iff_ne_empty.mpr fun hemp ↦ hweak.2.2.1 (hemp ▸ J.bot_mem)
  obtain ⟨b, hb, hab_lt⟩ := hJ.exists_gt_mem_of_notMem haLarge a
  have hbf : b ∈ f a := mem_diagInter_iff.mp hb.1.1 a hab_lt
  simp only [f, haC, ↓reduceIte, mem_ofPred_eq] at hbf
  exact hbf.2 hb.2.choose hb.2.choose_spec

/-- Lifting saturation from sets to normal ideals: if `J` is a fine normal ideal on a linear order
without maximum element and `(A, B)` is `(i, j)`-saturated over `J`, then `(J.restrict A,
J.restrict B)` is an `(i, j)`-saturated pair of fine normal ideals. -/
theorem IsColorSaturatedOver.isIdealPairSaturated_restrict
    {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {J : Order.Ideal (Set α)} {i j : κ} {A B : Set α}
    (hJ : J.IsFineNormal) (hsat : IsColorSaturatedOver c J i j A B) :
    IsIdealPairSaturated c i j (J.restrict A) (J.restrict B) :=
  ⟨hJ.restrict hsat.left_notMem, hJ.restrict hsat.right_notMem, fun _ _ hI₀ hI₁ h₀ h₁ ↦
    ⟨eventually_isColorLarge_of_restrict_le hJ hsat hI₁ h₀ h₁,
      eventually_isColorLarge_of_restrict_le hJ hsat.symm hI₀ h₁ h₀⟩⟩
end LinearOrderNoMax
end IdealPairSaturation

section SaturatedFamilies
variable {α κ : Type*} [Preorder α]

/-- A family `𝕁 : Set (Order.Ideal (Set α))` of ideals on a preorder `α` is `(i, j)`-saturated for
`c` if every `J ∈ 𝕁` is fine normal and admits a pair `(A, B)` of `J`-positive sets that is
`(i, j)`-saturated over `J`. -/
def IsColorSaturatedFamily (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (i j : κ)
    (𝕁 : Set (Order.Ideal (Set α))) : Prop :=
  (∀ J ∈ 𝕁, J.IsFineNormal) ∧ ∀ J ∈ 𝕁, ∃ A B : Set α, IsColorSaturatedOver c J i j A B

theorem isColorSaturatedFamily_def (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (i j : κ)
    (𝕁 : Set (Order.Ideal (Set α))) :
    IsColorSaturatedFamily c i j 𝕁 = ((∀ J ∈ 𝕁, J.IsFineNormal) ∧
      ∀ J ∈ 𝕁, ∃ A B : Set α, IsColorSaturatedOver c J i j A B) := rfl

section ImplicitFamily
variable {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {i j : κ} {𝕁 : Set (Order.Ideal (Set α))}

@[simp, grind =]
theorem isColorSaturatedFamily_iff :
    IsColorSaturatedFamily c i j 𝕁 ↔ (∀ J ∈ 𝕁, J.IsFineNormal) ∧
      ∀ J ∈ 𝕁, ∃ A B : Set α, IsColorSaturatedOver c J i j A B := Iff.rfl

/-- Every ideal belonging to an `(i, j)`-saturated family is fine normal. -/
theorem IsColorSaturatedFamily.isFineNormal (h𝕁 : IsColorSaturatedFamily c i j 𝕁)
    {J : Order.Ideal (Set α)} (hJ : J ∈ 𝕁) : J.IsFineNormal := h𝕁.1 J hJ

/-- Every ideal `J` in an `(i, j)`-saturated family admits an `(i, j)`-saturated pair of sets. -/
theorem IsColorSaturatedFamily.exists_isColorSaturatedOver (h𝕁 : IsColorSaturatedFamily c i j 𝕁)
    {J : Order.Ideal (Set α)} (hJ : J ∈ 𝕁) : ∃ A B : Set α, IsColorSaturatedOver c J i j A B :=
  h𝕁.2 J hJ

/-- Symmetry of `Order.Ideal.IsColorSaturatedFamily` under swapping `i` and `j`. -/
theorem IsColorSaturatedFamily.symm (h𝕁 : IsColorSaturatedFamily c i j 𝕁) :
    IsColorSaturatedFamily c j i 𝕁 :=
  ⟨h𝕁.1, fun J hJ ↦ let ⟨A, B, hsat⟩ := h𝕁.2 J hJ; ⟨B, A, hsat.symm⟩⟩

/-- Every subfamily of an `(i, j)`-saturated family of ideals is `(i, j)`-saturated. -/
theorem IsColorSaturatedFamily.mono {𝕁' : Set (Order.Ideal (Set α))} (hsub : 𝕁' ⊆ 𝕁)
    (h𝕁 : IsColorSaturatedFamily c i j 𝕁) : IsColorSaturatedFamily c i j 𝕁' :=
  ⟨fun J hJ ↦ h𝕁.1 J (hsub hJ), fun J hJ ↦ h𝕁.2 J (hsub hJ)⟩

/-- Given `J ∈ 𝕁` in an `(i, j)`-saturated family and `S ∈ J.dualFilter`, there exist `J`-positive
subsets `A ⊆ S` and `B ⊆ S` that are `(i, j)`-saturated over `J` with every `a ∈ A` `i`-large in
`B` over `J`. -/
theorem IsColorSaturatedFamily.exists_subset_of_mem_dualFilter
    (h𝕁 : IsColorSaturatedFamily c i j 𝕁) {J : Order.Ideal (Set α)} (hJ : J ∈ 𝕁)
    {S : Set α} (hS : S ∈ J.dualFilter) :
    ∃ A ⊆ S, ∃ B ⊆ S, IsColorSaturatedOver c J i j A B ∧ ∀ a ∈ A, IsColorLarge c J i B a := by
  obtain ⟨A₀, B₀, hsat₀⟩ := h𝕁.exists_isColorSaturatedOver hJ
  have hsat₁ := (hsat₀.inter_of_mem_dualFilter hS hS).isColorLarge_set_left
  exact ⟨{a ∈ A₀ ∩ S | IsColorLarge c J i (B₀ ∩ S) a}, fun _ ha ↦ ha.1.2,
    B₀ ∩ S, inter_subset_right, hsat₁, fun _ ha ↦ ha.2⟩
end ImplicitFamily
end SaturatedFamilies

section SmallIntervals
variable {α : Type*}

/-- Countable-completeness real interval shrinking: for any countably complete ideal
`J : Order.Ideal (Set α)`, map `f : α → ℝ`, `J`-positive set `A ∉ J`, and `ε > 0`, there exist
`a b : ℝ` and `B ⊆ A` with `a < b`, `b - a < ε`, `B ∉ J`, and `∀ x ∈ B, f x ∈ Set.Ioo a b`. -/
theorem exists_subset_notMem_Ioo_lt_of_isCountablyComplete {J : Order.Ideal (Set α)}
    (hJ : J.IsCountablyComplete) (f : α → ℝ) {A : Set α} (hA : A ∉ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, ∃ B ⊆ A, a < b ∧ b - a < ε ∧ B ∉ J ∧ ∀ x ∈ B, f x ∈ Set.Ioo a b := by
  have hcover :
      A ⊆ ⋃ q : ℚ, {x ∈ A | f x ∈ Set.Ioo ((q : ℝ) - ε / 3) ((q : ℝ) + ε / 3)} := fun x hx ↦ by
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (by linarith : f x - ε / 3 < f x + ε / 3)
    exact mem_iUnion.mpr ⟨q, hx, by linarith, by linarith⟩
  obtain ⟨q, hq⟩ := hJ.exists_notMem_of_iUnion_notMem fun hmem ↦ hA (J.lower hcover hmem)
  exact ⟨(q : ℝ) - ε / 3, (q : ℝ) + ε / 3,
    {x ∈ A | f x ∈ Set.Ioo ((q : ℝ) - ε / 3) ((q : ℝ) + ε / 3)},
    fun _ hx ↦ hx.1, by linarith, by linarith, hq, fun _ hx ↦ hx.2⟩

/-- Specialization of `Order.Ideal.IsCountablyComplete.exists_subset_notMem_Ioo_lt` to open
intervals of length `< 1 / (n : ℝ)` for `0 < n`. -/
theorem exists_subset_notMem_Ioo_one_div_lt_of_isCountablyComplete {J : Order.Ideal (Set α)}
    (hJ : J.IsCountablyComplete) (f : α → ℝ) {A : Set α} (hA : A ∉ J) {n : ℕ} (hn : 0 < n) :
    ∃ a b : ℝ, ∃ B ⊆ A, a < b ∧ b - a < 1 / (n : ℝ) ∧ B ∉ J ∧ ∀ x ∈ B, f x ∈ Set.Ioo a b :=
  exists_subset_notMem_Ioo_lt_of_isCountablyComplete hJ f hA (one_div_pos.mpr (Nat.cast_pos.mpr hn))

/-- Shifted-stage specialization to open intervals of length `< 1 / ((n + 1 : ℕ) : ℝ)`. -/
theorem exists_subset_notMem_Ioo_one_div_succ_lt_of_isCountablyComplete {J : Order.Ideal (Set α)}
    (hJ : J.IsCountablyComplete) (f : α → ℝ) {A : Set α} (hA : A ∉ J) (n : ℕ) :
    ∃ a b : ℝ, ∃ B ⊆ A,
      a < b ∧ b - a < 1 / ((n + 1 : ℕ) : ℝ) ∧ B ∉ J ∧ ∀ x ∈ B, f x ∈ Set.Ioo a b :=
  exists_subset_notMem_Ioo_one_div_lt_of_isCountablyComplete hJ f hA (Nat.succ_pos n)

/-- Specialization of real interval shrinking to fine normal ideals on
`(ℵ₁ : Cardinal.{u}).ord.ToType` for `0 < n`. -/
theorem exists_subset_notMem_Ioo_one_div_lt_of_isFineNormal_aleph_one.{u}
    {J : Order.Ideal (Set (ℵ₁ : Cardinal.{u}).ord.ToType)} (hJ : J.IsFineNormal)
    (f : (ℵ₁ : Cardinal.{u}).ord.ToType → ℝ) {A : Set (ℵ₁ : Cardinal.{u}).ord.ToType}
    (hA : A ∉ J) {n : ℕ} (hn : 0 < n) :
    ∃ a b : ℝ, ∃ B ⊆ A, a < b ∧ b - a < 1 / (n : ℝ) ∧ B ∉ J ∧ ∀ x ∈ B, f x ∈ Set.Ioo a b :=
  exists_subset_notMem_Ioo_one_div_lt_of_isCountablyComplete
    (isCountablyComplete_of_isFineNormal_aleph_one hJ) f hA hn
end SmallIntervals

section Benchmarks
/-- Sharpness of `∀ x, {x} ∈ J`: for `J = Order.Ideal.principal ∅` on `ℕ` and `A = B = {0}`,
`(A, B)` is `J`-positive yet not weakly `(i, j)`-saturated over `J` for any `c` and `i, j`. -/
theorem not_isWeaklyColorSaturated_singleton_principal_empty_nat {κ : Type*}
    (c : {p : Sym2 ℕ // ¬ p.IsDiag} → κ) (i j : κ) :
    ({0} : Set ℕ) ∉ Order.Ideal.principal (∅ : Set ℕ) ∧
      ¬ IsWeaklyColorSaturated c (Order.Ideal.principal (∅ : Set ℕ)) i j {0} {0} := by
  refine ⟨fun h ↦ by simp only [mem_principal, subset_empty_iff, singleton_ne_empty] at h,
    fun hweak ↦ hweak.2.2.1 ?_⟩
  rw [mem_principal, subset_empty_iff]; ext a
  simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
  rintro rfl hlarge; rw [isColorLarge_iff, mem_principal, subset_empty_iff] at hlarge
  refine hlarge ?_; ext b
  simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and, not_exists]
  rintro rfl hne; exact (hne rfl).elim

/-- Intended-domain inhabitation on `(ℵ₁ : Cardinal.{u}).ord.ToType`: for every finite coloring `c`
into `Fin l`, `Order.nonstationaryIdeal` admits stationary sets `A, B` whose restrictions form an
`(i, j)`-saturated pair of fine normal ideals. -/
theorem exists_isIdealPairSaturated_restrict_nonstationaryIdeal_aleph_one.{u} {l : ℕ}
    (c : {p : Sym2 (ℵ₁ : Cardinal.{u}).ord.ToType // ¬ p.IsDiag} → Fin l) :
    ∃ i j : Fin l, ∃ A B : Set (ℵ₁ : Cardinal.{u}).ord.ToType,
      IsColorSaturatedOver c (Order.nonstationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType
        Order.cof_aleph_one_ord_toType_ne_aleph0) i j A B ∧
      IsIdealPairSaturated c i j
        ((Order.nonstationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType
          Order.cof_aleph_one_ord_toType_ne_aleph0).restrict A)
        ((Order.nonstationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType
          Order.cof_aleph_one_ord_toType_ne_aleph0).restrict B) := by
  have : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  have hNS := Order.isFineNormal_nonstationaryIdeal_aleph_one.{u}
  obtain ⟨i, j, A, B, hsat⟩ := exists_isColorSaturatedOver_of_isFineNormal hNS c
  exact ⟨i, j, A, B, hsat, hsat.isIdealPairSaturated_restrict hNS⟩

/-- Concrete positive witness on `(ℵ₁ : Cardinal.{u}).ord.ToType`: `{Order.nonstationaryIdeal _ _}`
is a nonempty `(0, 0)`-saturated family of fine normal ideals for the constant `0 : Fin 1`
coloring. -/
theorem isColorSaturatedFamily_singleton_nonstationaryIdeal_aleph_one.{u} :
    IsColorSaturatedFamily
      (fun _ : {p : Sym2 (ℵ₁ : Cardinal.{u}).ord.ToType // ¬ p.IsDiag} ↦ (0 : Fin 1)) 0 0
      {Order.nonstationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType
        Order.cof_aleph_one_ord_toType_ne_aleph0} := by
  have : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  have hNS := Order.isFineNormal_nonstationaryIdeal_aleph_one.{u}
  obtain ⟨i, j, A, B, hsat⟩ := exists_isColorSaturatedOver_of_isFineNormal hNS (fun _ ↦ (0 : Fin 1))
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at hsat
  exact ⟨fun J hJ ↦ hJ ▸ hNS, fun J hJ ↦ mem_singleton_iff.mp hJ ▸ ⟨A, B, hsat⟩⟩

/-- Concrete negative witness on `(ℵ₁ : Cardinal.{u}).ord.ToType`: `(Order.nonstationaryIdeal,
Order.nonstationaryIdeal)` is not `(1, 1)`-saturated for the constant `0 : Fin 2` coloring. -/
theorem not_isIdealPairSaturated_const_zero_one_nonstationaryIdeal_aleph_one.{u} :
    ¬ IsIdealPairSaturated
      (fun _ : {p : Sym2 (ℵ₁ : Cardinal.{u}).ord.ToType // ¬ p.IsDiag} ↦ (0 : Fin 2)) 1 1
      (Order.nonstationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType
        Order.cof_aleph_one_ord_toType_ne_aleph0)
      (Order.nonstationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType
        Order.cof_aleph_one_ord_toType_ne_aleph0) := by
  intro hsat
  have hev := eventually_dualFilter.mp hsat.eventually_left
  have huniv : {a : (ℵ₁ : Cardinal.{u}).ord.ToType |
      IsColorLarge (fun _ ↦ (0 : Fin 2)) (Order.nonstationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType
        Order.cof_aleph_one_ord_toType_ne_aleph0) 1 Set.univ a}ᶜ = Set.univ := by
    ext a; simp only [mem_compl_iff, mem_ofPred_eq, mem_univ, iff_true, isColorLarge_iff, not_not]
    have hemp : {b ∈ (Set.univ : Set (ℵ₁ : Cardinal.{u}).ord.ToType) |
        ∃ _ : a ≠ b, (0 : Fin 2) = 1} = ∅ := by ext b; simp
    exact hemp ▸ (Order.nonstationaryIdeal _ _).bot_mem
  exact Order.isFineNormal_nonstationaryIdeal_aleph_one.{u}.univ_notMem (huniv ▸ hev)
end Benchmarks

end

end Papers.arxiv_2307_07369
