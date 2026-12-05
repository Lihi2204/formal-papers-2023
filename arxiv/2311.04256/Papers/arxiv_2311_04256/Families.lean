module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shizhan Lu, Zeshui Xu, Zhu Fu, Longsheng
   Cheng, Tongbin Yang, "Foundational theories of hesitant fuzzy sets and families of hesitant
   fuzzy sets", arXiv:2311.04256, https://arxiv.org/abs/2311.04256. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Foundational theories of hesitant fuzzy sets and families of hesitant fuzzy sets
- Authors: Shizhan Lu, Zeshui Xu, Zhu Fu, Longsheng Cheng, Tongbin Yang
- Source: arXiv:2311.04256 (v1), https://arxiv.org/abs/2311.04256
- Copyright: Copyright © 2023–2025 Shizhan Lu, Zeshui Xu, Zhu Fu, Longsheng Cheng, Tongbin Yang
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided as-is without warranties; see Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Adaptation is not endorsed by the original authors or licensors.
-/

public import Mathlib.Data.Multiset.Bind
public import Papers.arxiv_2311_04256.Foundations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Foundations of Families of Hesitant Fuzzy Sets

This module formalizes Section 3 of `arXiv:2311.04256v1`, covering finite families of hesitant
fuzzy sets `ℋ : Finset (HesitantFuzzySet U)`, family union `⋃ {H : H ∈ ℋ}` and family
intersection `⋂ {H : H ∈ ℋ}`, their lower and upper bounds, and the inclusion theorems
comparing family intersections and unions.

## Main declarations

- `familyUnion`: union `⋃ {H : H ∈ ℋ}` of a non-empty finite family
  of hesitant fuzzy sets.
- `familyInter`: intersection `⋂ {H : H ∈ ℋ}` of a non-empty finite
  family of hesitant fuzzy sets.
- `familyUnion_lowerBound`, `familyUnion_upperBound`,
  `familyInter_lowerBound`, `familyInter_upperBound`: exact formulas for the lower and upper
  bounds of family unions and intersections.
- `thm2` (`thm2_1`–`thm2_4`): Theorem 3.1, comparing
  `⋂ {H : H ∈ ℋ}` and `⋃ {H : H ∈ ℋ}` under `⊂_p`, `⊂_a`, `⊂_m`, and `⊂_{sot}`.
- `thm2_26` (`thm2_26_1`–`thm2_26_8`): Theorem 3.2, relating inclusion of a hesitant fuzzy set
  `A` in members of `ℋ` to
  inclusion in `⋂ {H : H ∈ ℋ}` and `⋃ {H : H ∈ ℋ}` under `⊂_p`, `⊂_a`, `⊂_t`, and `⊂_n`.
- `thm3` (`thm3_1`–`thm3_8`): Theorem 3.3,
  monotonicity of family intersections and unions under classical family inclusion `ℋ₁ ⊆ ℋ₂`
  for `⊂_p`, `⊂_a`, and `⊂_{sot}`.
- `family_theorems_nonvacuous`: concrete non-vacuity witness on the two-point universe `Bool`.

## Source correspondence

- `\label{thm2}` (`A.tex:1014-1045`) → `thm2` (`thm2_1`–`thm2_4`)
- `\label{thm2.26}` (`A.tex:1047-1095`) → `thm2_26` (`thm2_26_1`–`thm2_26_8`)
- `\label{thm3}` (`A.tex:1096-1140`) → `thm3` (`thm3_1`–`thm3_8`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_04256

variable {U : Type*}

/-! ### Section 3: Family Union and Family Intersection -/

private lemma multiset_le_bind {α β : Type*} (s : Multiset α) (f : α → Multiset β) {a : α}
    (ha : a ∈ s) : f a ≤ s.bind f := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.cons_bind]
  exact Multiset.le_add_right (f a) (t.bind f)

private lemma multiset_bind_mono {α β : Type*} {s₁ s₂ : Multiset α} (f : α → Multiset β)
    (h : s₁ ≤ s₂) : s₁.bind f ≤ s₂.bind f := by
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.add_bind]
  exact Multiset.le_add_right _ _

private lemma sup_lowerBound_mem_bind_filter (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty)
    (x : U) :
    ℋ.sup' hℋ (fun H ↦ (H x).lowerBound) ∈
      (ℋ.val.bind (fun H ↦ (H x).elems)).filter
        (fun h ↦ ℋ.sup' hℋ (fun H ↦ (H x).lowerBound) ≤ h) := by
  rw [Multiset.mem_filter]
  refine ⟨?_, le_rfl⟩
  obtain ⟨H, hH, heq⟩ := Finset.exists_mem_eq_sup' hℋ (fun H ↦ (H x).lowerBound)
  rw [heq, Multiset.mem_bind]
  exact ⟨H, hH, (H x).lowerBound_mem⟩

private lemma sup_upperBound_mem_bind_filter (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty)
    (x : U) :
    ℋ.sup' hℋ (fun H ↦ (H x).upperBound) ∈
      (ℋ.val.bind (fun H ↦ (H x).elems)).filter
        (fun h ↦ ℋ.sup' hℋ (fun H ↦ (H x).lowerBound) ≤ h) := by
  rw [Multiset.mem_filter]
  refine ⟨?_, Finset.sup'_le hℋ _ (fun H hH ↦
    le_trans (H x).lowerBound_le_upperBound (Finset.le_sup' (fun H ↦ (H x).upperBound) hH))⟩
  obtain ⟨H, hH, heq⟩ := Finset.exists_mem_eq_sup' hℋ (fun H ↦ (H x).upperBound)
  rw [heq, Multiset.mem_bind]
  exact ⟨H, hH, (H x).upperBound_mem⟩

private lemma inf_upperBound_mem_bind_filter (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty)
    (x : U) :
    ℋ.inf' hℋ (fun H ↦ (H x).upperBound) ∈
      (ℋ.val.bind (fun H ↦ (H x).elems)).filter
        (fun h ↦ h ≤ ℋ.inf' hℋ (fun H ↦ (H x).upperBound)) := by
  rw [Multiset.mem_filter]
  refine ⟨?_, le_rfl⟩
  obtain ⟨H, hH, heq⟩ := Finset.exists_mem_eq_inf' hℋ (fun H ↦ (H x).upperBound)
  rw [heq, Multiset.mem_bind]
  exact ⟨H, hH, (H x).upperBound_mem⟩

private lemma inf_lowerBound_mem_bind_filter (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty)
    (x : U) :
    ℋ.inf' hℋ (fun H ↦ (H x).lowerBound) ∈
      (ℋ.val.bind (fun H ↦ (H x).elems)).filter
        (fun h ↦ h ≤ ℋ.inf' hℋ (fun H ↦ (H x).upperBound)) := by
  rw [Multiset.mem_filter]
  refine ⟨?_, Finset.le_inf' hℋ _ (fun H hH ↦
    le_trans (Finset.inf'_le (fun H ↦ (H x).lowerBound) hH) (H x).lowerBound_le_upperBound)⟩
  obtain ⟨H, hH, heq⟩ := Finset.exists_mem_eq_inf' hℋ (fun H ↦ (H x).lowerBound)
  rw [heq, Multiset.mem_bind]
  exact ⟨H, hH, (H x).lowerBound_mem⟩

/-- Family union `⋃ {H : H ∈ ℋ}` of a non-empty finite family `ℋ` of hesitant fuzzy sets on `U`:
at each `x ∈ U`, its membership multiset consists of all `h ∈ ⨆_{H ∈ ℋ} H(x)` satisfying
`sup_{H ∈ ℋ} H⁻(x) ≤ h`. -/
@[expose] noncomputable def familyUnion (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty) :
    HesitantFuzzySet U :=
  fun x ↦
    { elems :=
        (ℋ.val.bind (fun H ↦ (H x).elems)).filter
          (fun h ↦ ℋ.sup' hℋ (fun H ↦ (H x).lowerBound) ≤ h)
      nonempty := by
        intro h0
        have hmem := sup_lowerBound_mem_bind_filter ℋ hℋ x
        rw [h0] at hmem
        exact Multiset.notMem_zero _ hmem
      mem_Icc := by
        intro h hh
        obtain ⟨H, _, hHx⟩ := Multiset.mem_bind.mp (Multiset.mem_of_mem_filter hh)
        exact (H x).mem_Icc h hHx }

/-- Family intersection `⋂ {H : H ∈ ℋ}` of a non-empty finite family `ℋ` of hesitant fuzzy sets
on `U`: at each `x ∈ U`, its membership multiset consists of all `h ∈ ⨆_{H ∈ ℋ} H(x)` satisfying
`h ≤ inf_{H ∈ ℋ} H⁺(x)`. -/
@[expose] noncomputable def familyInter (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty) :
    HesitantFuzzySet U :=
  fun x ↦
    { elems :=
        (ℋ.val.bind (fun H ↦ (H x).elems)).filter
          (fun h ↦ h ≤ ℋ.inf' hℋ (fun H ↦ (H x).upperBound))
      nonempty := by
        intro h0
        have hmem := inf_upperBound_mem_bind_filter ℋ hℋ x
        rw [h0] at hmem
        exact Multiset.notMem_zero _ hmem
      mem_Icc := by
        intro h hh
        obtain ⟨H, _, hHx⟩ := Multiset.mem_bind.mp (Multiset.mem_of_mem_filter hh)
        exact (H x).mem_Icc h hHx }

@[simp] theorem familyUnion_elems (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty) (x : U) :
    (familyUnion ℋ hℋ x).elems =
      (ℋ.val.bind (fun H ↦ (H x).elems)).filter
        (fun h ↦ ℋ.sup' hℋ (fun H ↦ (H x).lowerBound) ≤ h) := by rfl

@[simp] theorem familyInter_elems (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty) (x : U) :
    (familyInter ℋ hℋ x).elems =
      (ℋ.val.bind (fun H ↦ (H x).elems)).filter
        (fun h ↦ h ≤ ℋ.inf' hℋ (fun H ↦ (H x).upperBound)) := by rfl

/-- The lower bound of `(⋃ {H : H ∈ ℋ})(x)` equals `sup_{H ∈ ℋ} H⁻(x)`. -/
@[simp] theorem familyUnion_lowerBound (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty)
    (x : U) :
    (familyUnion ℋ hℋ x).lowerBound = ℋ.sup' hℋ (fun H ↦ (H x).lowerBound) := by
  apply le_antisymm
  · exact (familyUnion ℋ hℋ x).lowerBound_le (sup_lowerBound_mem_bind_filter ℋ hℋ x)
  · rw [HesitantFuzzyElement.le_lowerBound_iff]
    exact fun _ hh ↦ (Multiset.mem_filter.mp hh).2

/-- The upper bound of `(⋃ {H : H ∈ ℋ})(x)` equals `sup_{H ∈ ℋ} H⁺(x)`. -/
@[simp] theorem familyUnion_upperBound (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty)
    (x : U) :
    (familyUnion ℋ hℋ x).upperBound = ℋ.sup' hℋ (fun H ↦ (H x).upperBound) := by
  apply le_antisymm
  · rw [HesitantFuzzyElement.upperBound_le_iff]
    intro h hh
    obtain ⟨H, hH, hHx⟩ := Multiset.mem_bind.mp (Multiset.mem_of_mem_filter hh)
    exact le_trans ((H x).le_upperBound hHx) (Finset.le_sup' (fun H ↦ (H x).upperBound) hH)
  · exact (familyUnion ℋ hℋ x).le_upperBound (sup_upperBound_mem_bind_filter ℋ hℋ x)

/-- The lower bound of `(⋂ {H : H ∈ ℋ})(x)` equals `inf_{H ∈ ℋ} H⁻(x)`. -/
@[simp] theorem familyInter_lowerBound (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty)
    (x : U) :
    (familyInter ℋ hℋ x).lowerBound = ℋ.inf' hℋ (fun H ↦ (H x).lowerBound) := by
  apply le_antisymm
  · exact (familyInter ℋ hℋ x).lowerBound_le (inf_lowerBound_mem_bind_filter ℋ hℋ x)
  · rw [HesitantFuzzyElement.le_lowerBound_iff]
    intro h hh
    obtain ⟨H, hH, hHx⟩ := Multiset.mem_bind.mp (Multiset.mem_of_mem_filter hh)
    exact le_trans (Finset.inf'_le (fun H ↦ (H x).lowerBound) hH) ((H x).lowerBound_le hHx)

/-- The upper bound of `(⋂ {H : H ∈ ℋ})(x)` equals `inf_{H ∈ ℋ} H⁺(x)`. -/
@[simp] theorem familyInter_upperBound (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty)
    (x : U) :
    (familyInter ℋ hℋ x).upperBound = ℋ.inf' hℋ (fun H ↦ (H x).upperBound) := by
  apply le_antisymm
  · rw [HesitantFuzzyElement.upperBound_le_iff]
    exact fun _ hh ↦ (Multiset.mem_filter.mp hh).2
  · exact (familyInter ℋ hℋ x).le_upperBound (inf_upperBound_mem_bind_filter ℋ hℋ x)

/-- If `H ∈ ℋ` attains `sup_{H' ∈ ℋ} (H' x)⁻`, then `(H x).elems` is a submultiset of
`(familyUnion ℋ hℋ x).elems`. -/
theorem elems_le_familyUnion_elems_of_lowerBound_eq {ℋ : Finset (HesitantFuzzySet U)}
    (hℋ : ℋ.Nonempty) {H : HesitantFuzzySet U} (hH : H ∈ ℋ) {x : U}
    (heq : (H x).lowerBound = ℋ.sup' hℋ (fun H' ↦ (H' x).lowerBound)) :
    (H x).elems ≤ (familyUnion ℋ hℋ x).elems := by
  have hfilter :
      ((H x).elems).filter (fun h ↦ ℋ.sup' hℋ (fun H' ↦ (H' x).lowerBound) ≤ h) = (H x).elems :=
    Multiset.filter_eq_self.mpr (fun h hh ↦ heq ▸ (H x).lowerBound_le hh)
  rw [familyUnion_elems, ← hfilter]
  exact Multiset.filter_le_filter _ (multiset_le_bind ℋ.val (fun H' ↦ (H' x).elems) hH)

/-- Existence of a member `H* ∈ ℋ` achieving `sup_{H ∈ ℋ} (H x)⁻`, whose elements at `x` form
a submultiset of `(familyUnion ℋ hℋ x).elems`. -/
theorem exists_mem_lowerBound_eq_and_elems_le_familyUnion (ℋ : Finset (HesitantFuzzySet U))
    (hℋ : ℋ.Nonempty) (x : U) :
    ∃ H ∈ ℋ,
      (H x).lowerBound = ℋ.sup' hℋ (fun H' ↦ (H' x).lowerBound) ∧
        (H x).elems ≤ (familyUnion ℋ hℋ x).elems := by
  obtain ⟨H, hH, heq⟩ := Finset.exists_mem_eq_sup' hℋ (fun H' ↦ (H' x).lowerBound)
  exact ⟨H, hH, heq.symm, elems_le_familyUnion_elems_of_lowerBound_eq hℋ hH heq.symm⟩

/-- If `H ∈ ℋ` attains `inf_{H' ∈ ℋ} (H' x)⁺`, then `(H x).elems` is a submultiset of
`(familyInter ℋ hℋ x).elems`. -/
theorem elems_le_familyInter_elems_of_upperBound_eq {ℋ : Finset (HesitantFuzzySet U)}
    (hℋ : ℋ.Nonempty) {H : HesitantFuzzySet U} (hH : H ∈ ℋ) {x : U}
    (heq : (H x).upperBound = ℋ.inf' hℋ (fun H' ↦ (H' x).upperBound)) :
    (H x).elems ≤ (familyInter ℋ hℋ x).elems := by
  have hfilter :
      ((H x).elems).filter (fun h ↦ h ≤ ℋ.inf' hℋ (fun H' ↦ (H' x).upperBound)) = (H x).elems :=
    Multiset.filter_eq_self.mpr (fun h hh ↦ heq ▸ (H x).le_upperBound hh)
  rw [familyInter_elems, ← hfilter]
  exact Multiset.filter_le_filter _ (multiset_le_bind ℋ.val (fun H' ↦ (H' x).elems) hH)

/-- Existence of a member `H_* ∈ ℋ` achieving `inf_{H ∈ ℋ} (H x)⁺`, whose elements at `x` form
a submultiset of `(familyInter ℋ hℋ x).elems`. -/
theorem exists_mem_upperBound_eq_and_elems_le_familyInter (ℋ : Finset (HesitantFuzzySet U))
    (hℋ : ℋ.Nonempty) (x : U) :
    ∃ H ∈ ℋ,
      (H x).upperBound = ℋ.inf' hℋ (fun H' ↦ (H' x).upperBound) ∧
        (H x).elems ≤ (familyInter ℋ hℋ x).elems := by
  obtain ⟨H, hH, heq⟩ := Finset.exists_mem_eq_inf' hℋ (fun H' ↦ (H' x).upperBound)
  exact ⟨H, hH, heq.symm, elems_le_familyInter_elems_of_upperBound_eq hℋ hH heq.symm⟩

/-! ### Helper Lemmas for Arithmetic Mean and `⊂_{sot}` on Family Operations -/

private lemma multiset_sum_le_card_mul {s : Multiset ℝ} {c : ℝ} (h : ∀ x ∈ s, x ≤ c) :
    s.sum ≤ (s.card : ℝ) * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have ha : a ≤ c := h a (Multiset.mem_cons_self a t)
    have ht : t.sum ≤ (t.card : ℝ) * c :=
      ih (fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
    linarith

private lemma card_mul_le_multiset_sum {s : Multiset ℝ} {c : ℝ} (h : ∀ x ∈ s, c ≤ x) :
    (s.card : ℝ) * c ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have ha : c ≤ a := h a (Multiset.mem_cons_self a t)
    have ht : (t.card : ℝ) * c ≤ t.sum :=
      ih (fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
    linarith

/-- Filtering a multiset by `c ≤ ·` (when the filtered multiset is non-empty) does not decrease
the arithmetic mean. -/
private lemma div_card_le_filter_ge_div_card (s : Multiset ℝ) (c : ℝ)
    (hne : s.filter (c ≤ ·) ≠ 0) :
    s.sum / (s.card : ℝ) ≤ (s.filter (c ≤ ·)).sum / ((s.filter (c ≤ ·)).card : ℝ) := by
  set A := s.filter (c ≤ ·)
  set B := s.filter (fun x ↦ ¬ (c ≤ x))
  have hsplit : A + B = s := Multiset.filter_add_not (c ≤ ·) s
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hne)
  have hBnonneg : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg B.card
  have hspos : (0 : ℝ) < (s.card : ℝ) := by
    have hcard : s.card = A.card + B.card := by rw [← hsplit, Multiset.card_add]
    rw [hcard, Nat.cast_add]
    linarith
  have hAsum : (A.card : ℝ) * c ≤ A.sum :=
    card_mul_le_multiset_sum (fun x hx ↦ (Multiset.mem_filter.mp hx).2)
  have hBsum : B.sum ≤ (B.card : ℝ) * c :=
    multiset_sum_le_card_mul (fun x hx ↦ le_of_not_ge (Multiset.mem_filter.mp hx).2)
  rw [div_le_div_iff₀ hspos hApos]
  have hsum : s.sum = A.sum + B.sum := by rw [← hsplit, Multiset.sum_add]
  have hcard : (s.card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    rw [← hsplit, Multiset.card_add, Nat.cast_add]
  rw [hsum, hcard]
  have hmul₁ : B.sum * (A.card : ℝ) ≤ ((B.card : ℝ) * c) * (A.card : ℝ) :=
    mul_le_mul_of_nonneg_right hBsum (le_of_lt hApos)
  have hmul₂ : ((A.card : ℝ) * c) * (B.card : ℝ) ≤ A.sum * (B.card : ℝ) :=
    mul_le_mul_of_nonneg_right hAsum hBnonneg
  linarith

/-- Filtering a multiset by `· ≤ c` (when the filtered multiset is non-empty) does not increase
the arithmetic mean. -/
private lemma filter_le_div_card_le_div_card (s : Multiset ℝ) (c : ℝ)
    (hne : s.filter (· ≤ c) ≠ 0) :
    (s.filter (· ≤ c)).sum / ((s.filter (· ≤ c)).card : ℝ) ≤ s.sum / (s.card : ℝ) := by
  set A := s.filter (· ≤ c)
  set B := s.filter (fun x ↦ ¬ (x ≤ c))
  have hsplit : A + B = s := Multiset.filter_add_not (· ≤ c) s
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hne)
  have hBnonneg : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg B.card
  have hspos : (0 : ℝ) < (s.card : ℝ) := by
    have hcard : s.card = A.card + B.card := by rw [← hsplit, Multiset.card_add]
    rw [hcard, Nat.cast_add]
    linarith
  have hAsum : A.sum ≤ (A.card : ℝ) * c :=
    multiset_sum_le_card_mul (fun x hx ↦ (Multiset.mem_filter.mp hx).2)
  have hBsum : (B.card : ℝ) * c ≤ B.sum :=
    card_mul_le_multiset_sum (fun x hx ↦ le_of_not_ge (Multiset.mem_filter.mp hx).2)
  rw [div_le_div_iff₀ hApos hspos]
  have hsum : s.sum = A.sum + B.sum := by rw [← hsplit, Multiset.sum_add]
  have hcard : (s.card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    rw [← hsplit, Multiset.card_add, Nat.cast_add]
  rw [hsum, hcard]
  have hmul₁ : A.sum * (B.card : ℝ) ≤ ((A.card : ℝ) * c) * (B.card : ℝ) :=
    mul_le_mul_of_nonneg_right hAsum hBnonneg
  have hmul₂ : ((B.card : ℝ) * c) * (A.card : ℝ) ≤ B.sum * (A.card : ℝ) :=
    mul_le_mul_of_nonneg_right hBsum (le_of_lt hApos)
  linarith

/-- Any hesitant fuzzy element `S` whose multiset of elements is a submultiset of
`ℋ.val.bind (fun H ↦ (H x).elems)` satisfies `S ⊂_{sot} (familyUnion ℋ hℋ x)`. -/
theorem subsetSOT_familyUnion_of_elems_le_bind {S : HesitantFuzzyElement}
    {ℋ : Finset (HesitantFuzzySet U)} (hℋ : ℋ.Nonempty) {x : U}
    (hS : S.elems ≤ ℋ.val.bind (fun H ↦ (H x).elems)) :
    S.SubsetSOT (familyUnion ℋ hℋ x) := by
  rw [HesitantFuzzyElement.subsetSOT_iff]
  intro i hi
  have hi₁ : i < S.card := lt_of_lt_of_le hi (min_le_left _ _)
  have hi₂ : i < (familyUnion ℋ hℋ x).card := lt_of_lt_of_le hi (min_le_right _ _)
  set t := S.descSeq[i]'(by simp [hi₁])
  set M_sup := ℋ.sup' hℋ (fun H ↦ (H x).lowerBound)
  rcases le_or_gt t M_sup with ht | ht
  · have hlow : M_sup ≤ (familyUnion ℋ hℋ x).descSeq[i]'(by simp [hi₂]) := by
      have hM : M_sup = (familyUnion ℋ hℋ x).lowerBound :=
        (familyUnion_lowerBound ℋ hℋ x).symm
      rw [hM]
      exact (familyUnion ℋ hℋ x).lowerBound_le
        (((familyUnion ℋ hℋ x).mem_descSeq).mp (List.getElem_mem (by simp [hi₂])))
    exact le_trans ht hlow
  · rw [(familyUnion ℋ hℋ x).le_descSeq_iff_le_card_filter i hi₂ t]
    have ht₁ : i + 1 ≤ (S.elems.filter (t ≤ ·)).card :=
      (S.le_descSeq_iff_le_card_filter i hi₁ t).mp le_rfl
    have hfilter_eq :
        ((familyUnion ℋ hℋ x).elems).filter (t ≤ ·) =
          (ℋ.val.bind (fun H ↦ (H x).elems)).filter (t ≤ ·) := by
      rw [familyUnion_elems, Multiset.filter_filter]
      congr 1
      ext a
      exact and_iff_left_of_imp (fun hta ↦ le_trans (le_of_lt ht) hta)
    rw [hfilter_eq]
    exact le_trans ht₁ (Multiset.card_le_card (Multiset.filter_le_filter _ hS))

/-! ### Theorem 3.1 -/

section Thm2

/-- Part (1) of `\label{thm2}` (Theorem 3.1(1)):
`⋂ {H : H ∈ ℋ} ⊂_p ⋃ {H : H ∈ ℋ}`. -/
theorem thm2_1 (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty) :
    (familyInter ℋ hℋ).SubsetP (familyUnion ℋ hℋ) := by
  intro x
  rw [HesitantFuzzyElement.subsetP_def, familyInter_upperBound, familyUnion_upperBound]
  obtain ⟨H, hH⟩ := hℋ
  exact le_trans (Finset.inf'_le (fun H' ↦ (H' x).upperBound) hH)
    (Finset.le_sup' (fun H' ↦ (H' x).upperBound) hH)

/-- Part (2) of `\label{thm2}` (Theorem 3.1(2)):
`⋂ {H : H ∈ ℋ} ⊂_a ⋃ {H : H ∈ ℋ}`. -/
theorem thm2_2 (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty) :
    (familyInter ℋ hℋ).SubsetA (familyUnion ℋ hℋ) := by
  intro x
  refine ⟨thm2_1 ℋ hℋ x, ?_⟩
  rw [familyInter_lowerBound, familyUnion_lowerBound]
  obtain ⟨H, hH⟩ := hℋ
  exact le_trans (Finset.inf'_le (fun H' ↦ (H' x).lowerBound) hH)
    (Finset.le_sup' (fun H' ↦ (H' x).lowerBound) hH)

/-- Part (3) of `\label{thm2}` (Theorem 3.1(3)):
`⋂ {H : H ∈ ℋ} ⊂_m ⋃ {H : H ∈ ℋ}`. -/
theorem thm2_3 (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty) :
    (familyInter ℋ hℋ).SubsetM (familyUnion ℋ hℋ) := by
  intro x
  rw [HesitantFuzzyElement.subsetM_def]
  set M_inf := ℋ.inf' hℋ (fun H ↦ (H x).upperBound)
  set M_sup := ℋ.sup' hℋ (fun H ↦ (H x).lowerBound)
  rcases le_or_gt M_inf M_sup with hle | hlt
  · calc
      (familyInter ℋ hℋ x).mean ≤ (familyInter ℋ hℋ x).upperBound :=
        (familyInter ℋ hℋ x).mean_le_upperBound
      _ = M_inf := familyInter_upperBound ℋ hℋ x
      _ ≤ M_sup := hle
      _ = (familyUnion ℋ hℋ x).lowerBound := (familyUnion_lowerBound ℋ hℋ x).symm
      _ ≤ (familyUnion ℋ hℋ x).mean := (familyUnion ℋ hℋ x).lowerBound_le_mean
  · set S := ℋ.val.bind (fun H ↦ (H x).elems)
    set I := (familyInter ℋ hℋ x).elems
    set U_el := (familyUnion ℋ hℋ x).elems
    have hfilter_eq : I.filter (M_sup ≤ ·) = U_el.filter (· ≤ M_inf) := by
      simp only [I, U_el, familyInter_elems, familyUnion_elems, Multiset.filter_filter]
      congr 1
      ext a
      exact And.comm
    have hVne : U_el.filter (· ≤ M_inf) ≠ 0 := by
      intro h0
      have hmem : M_sup ∈ U_el.filter (· ≤ M_inf) :=
        Multiset.mem_filter.mpr ⟨sup_lowerBound_mem_bind_filter ℋ hℋ x, le_of_lt hlt⟩
      rw [h0] at hmem
      exact Multiset.notMem_zero _ hmem
    have hIne : I.filter (M_sup ≤ ·) ≠ 0 := hfilter_eq.symm ▸ hVne
    have h1 : (familyInter ℋ hℋ x).mean ≤
        (I.filter (M_sup ≤ ·)).sum / ((I.filter (M_sup ≤ ·)).card : ℝ) :=
      div_card_le_filter_ge_div_card I M_sup hIne
    have h2 : (U_el.filter (· ≤ M_inf)).sum / ((U_el.filter (· ≤ M_inf)).card : ℝ) ≤
        (familyUnion ℋ hℋ x).mean :=
      filter_le_div_card_le_div_card U_el M_inf hVne
    rw [hfilter_eq] at h1
    exact le_trans h1 h2

/-- Part (4) of `\label{thm2}` (Theorem 3.1(4)):
`⋂ {H : H ∈ ℋ} ⊂_{sot} ⋃ {H : H ∈ ℋ}`. -/
theorem thm2_4 (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty) :
    (familyInter ℋ hℋ).SubsetSOT (familyUnion ℋ hℋ) :=
  fun _ ↦ subsetSOT_familyUnion_of_elems_le_bind hℋ (Multiset.filter_le _ _)

/-- Combined statement of `\label{thm2}` (Theorem 3.1 (1)–(4)). -/
theorem thm2 (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty) :
    (familyInter ℋ hℋ).SubsetP (familyUnion ℋ hℋ) ∧
      (familyInter ℋ hℋ).SubsetA (familyUnion ℋ hℋ) ∧
      (familyInter ℋ hℋ).SubsetM (familyUnion ℋ hℋ) ∧
      (familyInter ℋ hℋ).SubsetSOT (familyUnion ℋ hℋ) :=
  ⟨thm2_1 ℋ hℋ, thm2_2 ℋ hℋ, thm2_3 ℋ hℋ, thm2_4 ℋ hℋ⟩

end Thm2

/-! ### Theorem 3.2 -/

section Thm2_26

/-- Part (1) of `\label{thm2.26}` (Theorem 3.2(1)):
`A ⊂_p H` for all `H ∈ ℋ` if and only if `A ⊂_p ⋂ {H : H ∈ ℋ}`. -/
theorem thm2_26_1 (A : HesitantFuzzySet U) (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty) :
    (∀ H ∈ ℋ, A.SubsetP H) ↔ A.SubsetP (familyInter ℋ hℋ) := by
  constructor
  · intro h x
    rw [HesitantFuzzyElement.subsetP_def, familyInter_upperBound, Finset.le_inf'_iff]
    exact fun H hH ↦ h H hH x
  · intro h H hH x
    have hx := h x
    rw [HesitantFuzzyElement.subsetP_def, familyInter_upperBound, Finset.le_inf'_iff] at hx
    exact hx H hH

/-- Part (2) of `\label{thm2.26}` (Theorem 3.2(2)):
if `A ⊂_p Hα` for some `Hα ∈ ℋ`, then `A ⊂_p ⋃ {H : H ∈ ℋ}`. -/
theorem thm2_26_2 (A : HesitantFuzzySet U) (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty)
    {Hα : HesitantFuzzySet U} (hHα : Hα ∈ ℋ) (hA : A.SubsetP Hα) :
    A.SubsetP (familyUnion ℋ hℋ) := by
  intro x
  rw [HesitantFuzzyElement.subsetP_def, familyUnion_upperBound]
  exact le_trans (hA x) (Finset.le_sup' (fun H ↦ (H x).upperBound) hHα)

/-- Part (3) of `\label{thm2.26}` (Theorem 3.2(3)):
`A ⊂_a H` for all `H ∈ ℋ` if and only if `A ⊂_a ⋂ {H : H ∈ ℋ}`. -/
theorem thm2_26_3 (A : HesitantFuzzySet U) (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty) :
    (∀ H ∈ ℋ, A.SubsetA H) ↔ A.SubsetA (familyInter ℋ hℋ) := by
  constructor
  · intro h x
    refine ⟨(thm2_26_1 A ℋ hℋ).mp (fun H hH y ↦ (h H hH y).1) x, ?_⟩
    rw [familyInter_lowerBound, Finset.le_inf'_iff]
    exact fun H hH ↦ (h H hH x).2
  · intro h H hH x
    have hx := h x
    rw [HesitantFuzzyElement.subsetA_def, familyInter_upperBound, familyInter_lowerBound,
      Finset.le_inf'_iff, Finset.le_inf'_iff] at hx
    exact ⟨hx.1 H hH, hx.2 H hH⟩

/-- Part (4) of `\label{thm2.26}` (Theorem 3.2(4)):
if `A ⊂_a Hα` for some `Hα ∈ ℋ`, then `A ⊂_a ⋃ {H : H ∈ ℋ}`. -/
theorem thm2_26_4 (A : HesitantFuzzySet U) (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty)
    {Hα : HesitantFuzzySet U} (hHα : Hα ∈ ℋ) (hA : A.SubsetA Hα) :
    A.SubsetA (familyUnion ℋ hℋ) := by
  intro x
  refine ⟨thm2_26_2 A ℋ hℋ hHα (fun y ↦ (hA y).1) x, ?_⟩
  rw [familyUnion_lowerBound]
  exact le_trans (hA x).2 (Finset.le_sup' (fun H ↦ (H x).lowerBound) hHα)

/-- Part (5) of `\label{thm2.26}` (Theorem 3.2(5)):
if `A ⊂_t H` for all `H ∈ ℋ`, then `A ⊂_t ⋂ {H : H ∈ ℋ}`. -/
theorem thm2_26_5 (A : HesitantFuzzySet U) (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty)
    (hA : ∀ H ∈ ℋ, A.SubsetT H) :
    A.SubsetT (familyInter ℋ hℋ) := by
  intro x
  obtain ⟨H₀, hH₀, _, hle_elems⟩ := exists_mem_upperBound_eq_and_elems_le_familyInter ℋ hℋ x
  have hAH₀ := hA H₀ hH₀ x
  have hcard_le : (H₀ x).card ≤ (familyInter ℋ hℋ x).card := Multiset.card_le_card hle_elems
  rw [HesitantFuzzyElement.subsetT_iff] at hAH₀ ⊢
  rcases hAH₀ with ⟨hcard_lt, hdesc⟩
  refine ⟨lt_of_lt_of_le hcard_lt hcard_le, fun i hi ↦ ?_⟩
  have hiH₀ : i < (H₀ x).card := lt_trans hi hcard_lt
  exact le_trans (hdesc i hi) (multiset_sort_le_sort_of_le hle_elems i hiH₀)

/-- Part (6) of `\label{thm2.26}` (Theorem 3.2(6)):
if `A ⊂_t Hα` for some `Hα ∈ ℋ` and `|A(x)| < |H(x)|` for all `H ∈ ℋ` and `x ∈ U`, then
`A ⊂_t ⋃ {H : H ∈ ℋ}`. -/
theorem thm2_26_6 (A : HesitantFuzzySet U) (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty)
    {Hα : HesitantFuzzySet U} (hHα : Hα ∈ ℋ) (hA : A.SubsetT Hα)
    (hcard : ∀ H ∈ ℋ, ∀ x : U, (A x).card < (H x).card) :
    A.SubsetT (familyUnion ℋ hℋ) := by
  intro x
  obtain ⟨H₀, hH₀, _, hle_elems⟩ := exists_mem_lowerBound_eq_and_elems_le_familyUnion ℋ hℋ x
  have hcard_union : (A x).card < (familyUnion ℋ hℋ x).card :=
    lt_of_lt_of_le (hcard H₀ hH₀ x) (Multiset.card_le_card hle_elems)
  have hAHα := (HesitantFuzzyElement.subsetT_iff (A x) (Hα x)).mp (hA x)
  rcases hAHα with ⟨hcard_Hα, hdesc_Hα⟩
  have hSOT : (Hα x).SubsetSOT (familyUnion ℋ hℋ x) :=
    subsetSOT_familyUnion_of_elems_le_bind hℋ (multiset_le_bind ℋ.val (fun H ↦ (H x).elems) hHα)
  rw [HesitantFuzzyElement.subsetSOT_iff] at hSOT
  rw [HesitantFuzzyElement.subsetT_iff]
  refine ⟨hcard_union, fun i hi ↦ ?_⟩
  have himin : i < min (Hα x).card (familyUnion ℋ hℋ x).card :=
    lt_min (lt_trans hi hcard_Hα) (lt_trans hi hcard_union)
  exact le_trans (hdesc_Hα i hi) (hSOT i himin)

/-- Part (7) of `\label{thm2.26}` (Theorem 3.2(7)):
`A ⊂_n H` for all `H ∈ ℋ` if and only if `A ⊂_n ⋂ {H : H ∈ ℋ}`. -/
theorem thm2_26_7 (A : HesitantFuzzySet U) (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty) :
    (∀ H ∈ ℋ, A.SubsetN H) ↔ A.SubsetN (familyInter ℋ hℋ) := by
  constructor
  · intro h x
    rw [HesitantFuzzyElement.subsetN_def, familyInter_lowerBound, Finset.le_inf'_iff]
    exact fun H hH ↦ h H hH x
  · intro h H hH x
    have hx := h x
    rw [HesitantFuzzyElement.subsetN_def, familyInter_lowerBound, Finset.le_inf'_iff] at hx
    exact hx H hH

/-- Part (8) of `\label{thm2.26}` (Theorem 3.2(8)):
if `A ⊂_n Hα` for some `Hα ∈ ℋ`, then `A ⊂_n ⋃ {H : H ∈ ℋ}`. -/
theorem thm2_26_8 (A : HesitantFuzzySet U) (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty)
    {Hα : HesitantFuzzySet U} (hHα : Hα ∈ ℋ) (hA : A.SubsetN Hα) :
    A.SubsetN (familyUnion ℋ hℋ) := by
  intro x
  rw [HesitantFuzzyElement.subsetN_def, familyUnion_lowerBound]
  exact le_trans (hA x) (Finset.le_sup' (fun H ↦ (H x).lowerBound) hHα)

/-- Combined statement of `\label{thm2.26}` (Theorem 3.2 (1)–(8)). -/
theorem thm2_26 (A : HesitantFuzzySet U) (ℋ : Finset (HesitantFuzzySet U)) (hℋ : ℋ.Nonempty) :
    ((∀ H ∈ ℋ, A.SubsetP H) ↔ A.SubsetP (familyInter ℋ hℋ)) ∧
      (∀ {Hα : HesitantFuzzySet U}, Hα ∈ ℋ → A.SubsetP Hα → A.SubsetP (familyUnion ℋ hℋ)) ∧
      ((∀ H ∈ ℋ, A.SubsetA H) ↔ A.SubsetA (familyInter ℋ hℋ)) ∧
      (∀ {Hα : HesitantFuzzySet U}, Hα ∈ ℋ → A.SubsetA Hα → A.SubsetA (familyUnion ℋ hℋ)) ∧
      ((∀ H ∈ ℋ, A.SubsetT H) → A.SubsetT (familyInter ℋ hℋ)) ∧
      (∀ {Hα : HesitantFuzzySet U}, Hα ∈ ℋ → A.SubsetT Hα →
        (∀ H ∈ ℋ, ∀ x : U, (A x).card < (H x).card) → A.SubsetT (familyUnion ℋ hℋ)) ∧
      ((∀ H ∈ ℋ, A.SubsetN H) ↔ A.SubsetN (familyInter ℋ hℋ)) ∧
      (∀ {Hα : HesitantFuzzySet U}, Hα ∈ ℋ → A.SubsetN Hα → A.SubsetN (familyUnion ℋ hℋ)) :=
  ⟨thm2_26_1 A ℋ hℋ, fun hHα hA ↦ thm2_26_2 A ℋ hℋ hHα hA,
    thm2_26_3 A ℋ hℋ, fun hHα hA ↦ thm2_26_4 A ℋ hℋ hHα hA,
    thm2_26_5 A ℋ hℋ, fun hHα hA hcard ↦ thm2_26_6 A ℋ hℋ hHα hA hcard,
    thm2_26_7 A ℋ hℋ, fun hHα hA ↦ thm2_26_8 A ℋ hℋ hHα hA⟩

end Thm2_26

/-! ### Theorem 3.3 -/

section Thm3

private lemma bind_le_bind_of_subset {ℋ₁ ℋ₂ : Finset (HesitantFuzzySet U)} (hsub : ℋ₁ ⊆ ℋ₂)
    (x : U) :
    ℋ₁.val.bind (fun H ↦ (H x).elems) ≤ ℋ₂.val.bind (fun H ↦ (H x).elems) :=
  multiset_bind_mono (fun H ↦ (H x).elems) (Finset.val_le_iff.mpr hsub)

/-- Part (1) of `\label{thm3}` (Theorem 3.3(1)):
if `ℋ₁ ⊆ ℋ₂`, then `⋂ {H : H ∈ ℋ₂} ⊂_p ⋂ {H : H ∈ ℋ₁}`. -/
theorem thm3_1 {ℋ₁ ℋ₂ : Finset (HesitantFuzzySet U)} (hℋ₁ : ℋ₁.Nonempty) (hℋ₂ : ℋ₂.Nonempty)
    (hsub : ℋ₁ ⊆ ℋ₂) :
    (familyInter ℋ₂ hℋ₂).SubsetP (familyInter ℋ₁ hℋ₁) := by
  intro x
  rw [HesitantFuzzyElement.subsetP_def, familyInter_upperBound, familyInter_upperBound]
  exact Finset.le_inf' hℋ₁ _ (fun H hH ↦ Finset.inf'_le (fun H' ↦ (H' x).upperBound) (hsub hH))

/-- Part (2) of `\label{thm3}` (Theorem 3.3(2)):
if `ℋ₁ ⊆ ℋ₂`, then `⋃ {H : H ∈ ℋ₁} ⊂_p ⋃ {H : H ∈ ℋ₂}`. -/
theorem thm3_2 {ℋ₁ ℋ₂ : Finset (HesitantFuzzySet U)} (hℋ₁ : ℋ₁.Nonempty) (hℋ₂ : ℋ₂.Nonempty)
    (hsub : ℋ₁ ⊆ ℋ₂) :
    (familyUnion ℋ₁ hℋ₁).SubsetP (familyUnion ℋ₂ hℋ₂) := by
  intro x
  rw [HesitantFuzzyElement.subsetP_def, familyUnion_upperBound, familyUnion_upperBound]
  exact Finset.sup'_le hℋ₁ _ (fun H hH ↦ Finset.le_sup' (fun H' ↦ (H' x).upperBound) (hsub hH))

/-- Part (3) of `\label{thm3}` (Theorem 3.3(3)):
if `ℋ₁ ⊆ ℋ₂`, then `⋂ {H : H ∈ ℋ₁} ⊂_p ⋃ {H : H ∈ ℋ₂}`. -/
theorem thm3_3 {ℋ₁ ℋ₂ : Finset (HesitantFuzzySet U)} (hℋ₁ : ℋ₁.Nonempty) (hℋ₂ : ℋ₂.Nonempty)
    (hsub : ℋ₁ ⊆ ℋ₂) :
    (familyInter ℋ₁ hℋ₁).SubsetP (familyUnion ℋ₂ hℋ₂) :=
  fun x ↦ le_trans (thm2_1 ℋ₁ hℋ₁ x) (thm3_2 hℋ₁ hℋ₂ hsub x)

/-- Part (4) of `\label{thm3}` (Theorem 3.3(4)):
if `ℋ₁ ⊆ ℋ₂`, then `⋂ {H : H ∈ ℋ₂} ⊂_a ⋂ {H : H ∈ ℋ₁}`. -/
theorem thm3_4 {ℋ₁ ℋ₂ : Finset (HesitantFuzzySet U)} (hℋ₁ : ℋ₁.Nonempty) (hℋ₂ : ℋ₂.Nonempty)
    (hsub : ℋ₁ ⊆ ℋ₂) :
    (familyInter ℋ₂ hℋ₂).SubsetA (familyInter ℋ₁ hℋ₁) := by
  intro x
  refine ⟨thm3_1 hℋ₁ hℋ₂ hsub x, ?_⟩
  rw [familyInter_lowerBound, familyInter_lowerBound]
  exact Finset.le_inf' hℋ₁ _ (fun H hH ↦ Finset.inf'_le (fun H' ↦ (H' x).lowerBound) (hsub hH))

/-- Part (5) of `\label{thm3}` (Theorem 3.3(5)):
if `ℋ₁ ⊆ ℋ₂`, then `⋃ {H : H ∈ ℋ₁} ⊂_a ⋃ {H : H ∈ ℋ₂}`. -/
theorem thm3_5 {ℋ₁ ℋ₂ : Finset (HesitantFuzzySet U)} (hℋ₁ : ℋ₁.Nonempty) (hℋ₂ : ℋ₂.Nonempty)
    (hsub : ℋ₁ ⊆ ℋ₂) :
    (familyUnion ℋ₁ hℋ₁).SubsetA (familyUnion ℋ₂ hℋ₂) := by
  intro x
  refine ⟨thm3_2 hℋ₁ hℋ₂ hsub x, ?_⟩
  rw [familyUnion_lowerBound, familyUnion_lowerBound]
  exact Finset.sup'_le hℋ₁ _ (fun H hH ↦ Finset.le_sup' (fun H' ↦ (H' x).lowerBound) (hsub hH))

/-- Part (6) of `\label{thm3}` (Theorem 3.3(6)):
if `ℋ₁ ⊆ ℋ₂`, then `⋂ {H : H ∈ ℋ₁} ⊂_a ⋃ {H : H ∈ ℋ₂}`. -/
theorem thm3_6 {ℋ₁ ℋ₂ : Finset (HesitantFuzzySet U)} (hℋ₁ : ℋ₁.Nonempty) (hℋ₂ : ℋ₂.Nonempty)
    (hsub : ℋ₁ ⊆ ℋ₂) :
    (familyInter ℋ₁ hℋ₁).SubsetA (familyUnion ℋ₂ hℋ₂) :=
  fun x ↦ ⟨thm3_3 hℋ₁ hℋ₂ hsub x, le_trans (thm2_2 ℋ₁ hℋ₁ x).2 (thm3_5 hℋ₁ hℋ₂ hsub x).2⟩

/-- Part (7) of `\label{thm3}` (Theorem 3.3(7)):
if `ℋ₁ ⊆ ℋ₂`, then `⋃ {H : H ∈ ℋ₁} ⊂_{sot} ⋃ {H : H ∈ ℋ₂}`. -/
theorem thm3_7 {ℋ₁ ℋ₂ : Finset (HesitantFuzzySet U)} (hℋ₁ : ℋ₁.Nonempty) (hℋ₂ : ℋ₂.Nonempty)
    (hsub : ℋ₁ ⊆ ℋ₂) :
    (familyUnion ℋ₁ hℋ₁).SubsetSOT (familyUnion ℋ₂ hℋ₂) :=
  fun x ↦ subsetSOT_familyUnion_of_elems_le_bind hℋ₂
    (le_trans (Multiset.filter_le _ _) (bind_le_bind_of_subset hsub x))

/-- Part (8) of `\label{thm3}` (Theorem 3.3(8)):
if `ℋ₁ ⊆ ℋ₂`, then `⋂ {H : H ∈ ℋ₁} ⊂_{sot} ⋃ {H : H ∈ ℋ₂}`. -/
theorem thm3_8 {ℋ₁ ℋ₂ : Finset (HesitantFuzzySet U)} (hℋ₁ : ℋ₁.Nonempty) (hℋ₂ : ℋ₂.Nonempty)
    (hsub : ℋ₁ ⊆ ℋ₂) :
    (familyInter ℋ₁ hℋ₁).SubsetSOT (familyUnion ℋ₂ hℋ₂) :=
  fun x ↦ subsetSOT_familyUnion_of_elems_le_bind hℋ₂
    (le_trans (Multiset.filter_le _ _) (bind_le_bind_of_subset hsub x))

/-- Combined statement of `\label{thm3}` (Theorem 3.3 (1)–(8)). -/
theorem thm3 {ℋ₁ ℋ₂ : Finset (HesitantFuzzySet U)} (hℋ₁ : ℋ₁.Nonempty) (hℋ₂ : ℋ₂.Nonempty)
    (hsub : ℋ₁ ⊆ ℋ₂) :
    (familyInter ℋ₂ hℋ₂).SubsetP (familyInter ℋ₁ hℋ₁) ∧
      (familyUnion ℋ₁ hℋ₁).SubsetP (familyUnion ℋ₂ hℋ₂) ∧
      (familyInter ℋ₁ hℋ₁).SubsetP (familyUnion ℋ₂ hℋ₂) ∧
      (familyInter ℋ₂ hℋ₂).SubsetA (familyInter ℋ₁ hℋ₁) ∧
      (familyUnion ℋ₁ hℋ₁).SubsetA (familyUnion ℋ₂ hℋ₂) ∧
      (familyInter ℋ₁ hℋ₁).SubsetA (familyUnion ℋ₂ hℋ₂) ∧
      (familyUnion ℋ₁ hℋ₁).SubsetSOT (familyUnion ℋ₂ hℋ₂) ∧
      (familyInter ℋ₁ hℋ₁).SubsetSOT (familyUnion ℋ₂ hℋ₂) :=
  ⟨thm3_1 hℋ₁ hℋ₂ hsub, thm3_2 hℋ₁ hℋ₂ hsub, thm3_3 hℋ₁ hℋ₂ hsub,
    thm3_4 hℋ₁ hℋ₂ hsub, thm3_5 hℋ₁ hℋ₂ hsub, thm3_6 hℋ₁ hℋ₂ hsub,
    thm3_7 hℋ₁ hℋ₂ hsub, thm3_8 hℋ₁ hℋ₂ hsub⟩

end Thm3

/-! ### Non-Vacuity Witness for Theorems 3.1, 3.2, and 3.3 -/

/-- Non-constant hesitant fuzzy set on `Bool` sending `false ↦ {0.2}` and `true ↦ {0.1}`. -/
def familyExampleA : HesitantFuzzySet Bool
  | false => HesitantFuzzyElement.ofList [0.2] (by decide) (by
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      subst hh
      exact ⟨by norm_num, by norm_num⟩)
  | true => HesitantFuzzyElement.ofList [0.1] (by decide) (by
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      subst hh
      exact ⟨by norm_num, by norm_num⟩)

/-- Non-constant hesitant fuzzy set on `Bool` sending `false ↦ {0.6, 0.3}` and
`true ↦ {0.5, 0.2}`. -/
def familyExampleH1 : HesitantFuzzySet Bool
  | false => HesitantFuzzyElement.ofList [0.6, 0.3] (by decide) (by
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩)
  | true => HesitantFuzzyElement.ofList [0.5, 0.2] (by decide) (by
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩)

/-- Non-constant hesitant fuzzy set on `Bool` sending `false ↦ {0.8, 0.5}` and
`true ↦ {0.9, 0.4, 0.3}`. -/
def familyExampleH2 : HesitantFuzzySet Bool
  | false => HesitantFuzzyElement.ofList [0.8, 0.5] (by decide) (by
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩)
  | true => HesitantFuzzyElement.ofList [0.9, 0.4, 0.3] (by decide) (by
      intro h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩)

/-- Concrete non-vacuity witness for Theorems 3.1, 3.2, and 3.3:
for non-constant hesitant fuzzy sets on the two-point universe `Bool` with
`ℋ₁ = {familyExampleH1}` and `ℋ₂ = {familyExampleH1, familyExampleH2}`, `ℋ₁` and `ℋ₂` are
non-empty with strict inclusion `ℋ₁ ⊂ ℋ₂`, `familyExampleA` is non-constant,
`familyExampleA ⊂_t H`, `familyExampleA ⊂_n H`, and `|familyExampleA(x)| < |H(x)|` hold for all
`H ∈ ℋ₂` and `x ∈ Bool`, and all conclusions of Theorems 3.1, 3.2, and 3.3 are jointly
instantiated. -/
theorem family_theorems_nonvacuous :
    ∃ (A : HesitantFuzzySet Bool) (ℋ₁ ℋ₂ : Finset (HesitantFuzzySet Bool))
      (hℋ₁ : ℋ₁.Nonempty) (hℋ₂ : ℋ₂.Nonempty),
      A false ≠ A true ∧
        ℋ₁ ⊂ ℋ₂ ∧
        (∀ H ∈ ℋ₂, A.SubsetT H) ∧
        (∀ H ∈ ℋ₂, A.SubsetN H) ∧
        (∀ H ∈ ℋ₂, ∀ x : Bool, (A x).card < (H x).card) ∧
        A.SubsetT (familyInter ℋ₂ hℋ₂) ∧
        A.SubsetT (familyUnion ℋ₂ hℋ₂) ∧
        A.SubsetN (familyInter ℋ₂ hℋ₂) ∧
        A.SubsetN (familyUnion ℋ₂ hℋ₂) ∧
        (familyInter ℋ₂ hℋ₂).SubsetM (familyUnion ℋ₂ hℋ₂) ∧
        (familyInter ℋ₁ hℋ₁).SubsetSOT (familyUnion ℋ₂ hℋ₂) := by
  classical
  let ℋ₁ : Finset (HesitantFuzzySet Bool) := {familyExampleH1}
  let ℋ₂ : Finset (HesitantFuzzySet Bool) := {familyExampleH1, familyExampleH2}
  have hℋ₁ : ℋ₁.Nonempty := Finset.singleton_nonempty familyExampleH1
  have hℋ₂ : ℋ₂.Nonempty := ⟨familyExampleH1, by simp [ℋ₂]⟩
  have hAne : familyExampleA false ≠ familyExampleA true := by
    intro h
    have hmem : (0.2 : ℝ) ∈ (familyExampleA true).elems := by
      rw [← h]
      simp [familyExampleA]
    simp only [familyExampleA, HesitantFuzzyElement.elems_ofList, Multiset.mem_coe,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    norm_num at hmem
  have hHne : familyExampleH1 ≠ familyExampleH2 := by
    intro h
    have hc := congrArg (fun H : HesitantFuzzySet Bool ↦ (H true).card) h
    simp [familyExampleH1, familyExampleH2, HesitantFuzzyElement.card_def] at hc
  have hsub : ℋ₁ ⊆ ℋ₂ := by
    intro H hH
    simp only [ℋ₁, Finset.mem_singleton] at hH
    simp [ℋ₂, hH]
  have hssub : ℋ₁ ⊂ ℋ₂ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ ?_⟩
    have hmem : familyExampleH2 ∈ ℋ₁ := h ▸ (by simp [ℋ₂] : familyExampleH2 ∈ ℋ₂)
    simp only [ℋ₁, Finset.mem_singleton] at hmem
    exact hHne hmem.symm
  have hAN1 : familyExampleA.SubsetN familyExampleH1 := by
    intro x
    cases x
    · have hup : (familyExampleA false).upperBound ≤ 0.2 := by
        rw [HesitantFuzzyElement.upperBound_le_iff]
        intro h hh
        simp only [familyExampleA, HesitantFuzzyElement.elems_ofList, Multiset.mem_coe,
          List.mem_cons, List.not_mem_nil, or_false] at hh
        subst hh; norm_num
      have hlow : (0.3 : ℝ) ≤ (familyExampleH1 false).lowerBound := by
        rw [HesitantFuzzyElement.le_lowerBound_iff]
        intro h hh
        simp only [familyExampleH1, HesitantFuzzyElement.elems_ofList, Multiset.mem_coe,
          List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl <;> norm_num
      exact le_trans hup (by linarith)
    · have hup : (familyExampleA true).upperBound ≤ 0.1 := by
        rw [HesitantFuzzyElement.upperBound_le_iff]
        intro h hh
        simp only [familyExampleA, HesitantFuzzyElement.elems_ofList, Multiset.mem_coe,
          List.mem_cons, List.not_mem_nil, or_false] at hh
        subst hh; norm_num
      have hlow : (0.2 : ℝ) ≤ (familyExampleH1 true).lowerBound := by
        rw [HesitantFuzzyElement.le_lowerBound_iff]
        intro h hh
        simp only [familyExampleH1, HesitantFuzzyElement.elems_ofList, Multiset.mem_coe,
          List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl <;> norm_num
      exact le_trans hup (by linarith)
  have hAN2 : familyExampleA.SubsetN familyExampleH2 := by
    intro x
    cases x
    · have hup : (familyExampleA false).upperBound ≤ 0.2 := by
        rw [HesitantFuzzyElement.upperBound_le_iff]
        intro h hh
        simp only [familyExampleA, HesitantFuzzyElement.elems_ofList, Multiset.mem_coe,
          List.mem_cons, List.not_mem_nil, or_false] at hh
        subst hh; norm_num
      have hlow : (0.5 : ℝ) ≤ (familyExampleH2 false).lowerBound := by
        rw [HesitantFuzzyElement.le_lowerBound_iff]
        intro h hh
        simp only [familyExampleH2, HesitantFuzzyElement.elems_ofList, Multiset.mem_coe,
          List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl <;> norm_num
      exact le_trans hup (by linarith)
    · have hup : (familyExampleA true).upperBound ≤ 0.1 := by
        rw [HesitantFuzzyElement.upperBound_le_iff]
        intro h hh
        simp only [familyExampleA, HesitantFuzzyElement.elems_ofList, Multiset.mem_coe,
          List.mem_cons, List.not_mem_nil, or_false] at hh
        subst hh; norm_num
      have hlow : (0.3 : ℝ) ≤ (familyExampleH2 true).lowerBound := by
        rw [HesitantFuzzyElement.le_lowerBound_iff]
        intro h hh
        simp only [familyExampleH2, HesitantFuzzyElement.elems_ofList, Multiset.mem_coe,
          List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl <;> norm_num
      exact le_trans hup (by linarith)
  have hAT1 : familyExampleA.SubsetT familyExampleH1 := by
    intro x
    have hcard : (familyExampleA x).card < (familyExampleH1 x).card := by
      cases x <;> simp [HesitantFuzzyElement.card_def, familyExampleA, familyExampleH1]
    rcases HesitantFuzzyElement.subsetSOT_of_subsetN (hAN1 x) with ⟨hle, _⟩ | hT
    · exact absurd hcard (not_lt_of_ge hle)
    · exact hT
  have hAT2 : familyExampleA.SubsetT familyExampleH2 := by
    intro x
    have hcard : (familyExampleA x).card < (familyExampleH2 x).card := by
      cases x <;> simp [HesitantFuzzyElement.card_def, familyExampleA, familyExampleH2]
    rcases HesitantFuzzyElement.subsetSOT_of_subsetN (hAN2 x) with ⟨hle, _⟩ | hT
    · exact absurd hcard (not_lt_of_ge hle)
    · exact hT
  have hallT : ∀ H ∈ ℋ₂, familyExampleA.SubsetT H := by
    intro H hH
    simp only [ℋ₂, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl
    · exact hAT1
    · exact hAT2
  have hallN : ∀ H ∈ ℋ₂, familyExampleA.SubsetN H := by
    intro H hH
    simp only [ℋ₂, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl
    · exact hAN1
    · exact hAN2
  have hallCard : ∀ H ∈ ℋ₂, ∀ x : Bool, (familyExampleA x).card < (H x).card :=
    fun H hH x ↦ (hallT H hH x).1
  have hmem1 : familyExampleH1 ∈ ℋ₂ := by simp [ℋ₂]
  exact ⟨familyExampleA, ℋ₁, ℋ₂, hℋ₁, hℋ₂, hAne, hssub, hallT, hallN, hallCard,
    thm2_26_5 familyExampleA ℋ₂ hℋ₂ hallT,
    thm2_26_6 familyExampleA ℋ₂ hℋ₂ hmem1 hAT1 hallCard,
    (thm2_26_7 familyExampleA ℋ₂ hℋ₂).mp hallN,
    thm2_26_8 familyExampleA ℋ₂ hℋ₂ hmem1 hAN1,
    thm2_3 ℋ₂ hℋ₂,
    thm3_8 hℋ₁ hℋ₂ hsub⟩

end Papers.arxiv_2311_04256
