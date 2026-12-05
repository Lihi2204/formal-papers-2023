module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "Distance between consecutive
   elements of the multiplicative group of integers modulo $n$", arXiv:2311.06873,
   https://arxiv.org/abs/2311.06873v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06873.ExtendedChecksBase
public import Papers.arxiv_2311_06873.ExtendedChecksSimd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trie Invariants and Transition Specifications for `HTrie` and `HPlanTree`

Well-formedness invariants (`TrieWF`), slot lookup (`trieGet`), total mass (`trieMass`),
initialization (`initHTrie_spec`), scaling/merging (`HTrie.scale_spec`, `HTrie.merge_spec`),
and prime transition evaluation (`HTrie.step_buildHPlanTree_spec`) for the binary-trie dynamic
programming algorithm.

All theorems are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

public section

private theorem ite_t {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private theorem ite_f {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-! ### 1. Basic properties of `TrieWF`, `trieGet`, `trieMass`, and `initHTrie` -/

/-- Any lookup at slot `lo ≥ 2 ^ L` in a well-formed `HTrie` returns `0`. -/
theorem TrieWF.trieGet_eq_zero_of_le {L W k : ℕ} {t : HTrie} (ht : TrieWF L W k t)
    (hi lo : ℕ) (hlo : 2 ^ L ≤ lo) : trieGet W k t hi lo = 0 := by
  induction k generalizing t hi with
  | zero =>
    cases t with
    | empty => rw [trieGet_empty]
    | leaf s =>
      rw [TrieWF_zero_leaf] at ht
      rw [trieGet_zero_leaf]
      exact slotGet_of_lt ht hlo
    | node z o =>
      rw [TrieWF_zero_node] at ht
      exact False.elim ht
  | succ k ih =>
    cases t with
    | empty => rw [trieGet_empty]
    | leaf s =>
      rw [TrieWF_succ_leaf] at ht
      exact False.elim ht
    | node z o =>
      rw [TrieWF_succ_node] at ht
      rw [trieGet_succ_node]
      split_ifs
      · exact ih ht.1 (hi / 2)
      · exact ih ht.2 (hi / 2)

private theorem sum_range_two_pow_succ (k : ℕ) (f : ℕ → ℕ) :
    ∑ hi ∈ Finset.range (2 ^ (k + 1)), f hi =
      (∑ hi ∈ Finset.range (2 ^ k), f (2 * hi)) +
        ∑ hi ∈ Finset.range (2 ^ k), f (2 * hi + 1) := by
  have heq : Finset.range (2 ^ (k + 1)) =
      (Finset.range (2 ^ k)).image (fun x ↦ 2 * x) ∪
        (Finset.range (2 ^ k)).image (fun x ↦ 2 * x + 1) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      rw [Nat.pow_succ'] at hx
      rcases Nat.even_or_odd' x with ⟨q, rfl | rfl⟩
      · left; exact ⟨q, by omega, rfl⟩
      · right; exact ⟨q, by omega, rfl⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;> rw [Nat.pow_succ'] <;> omega
  have hdisj : Disjoint ((Finset.range (2 ^ k)).image (fun x ↦ 2 * x))
      ((Finset.range (2 ^ k)).image (fun x ↦ 2 * x + 1)) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_range]
    rintro x ⟨a, _, rfl⟩ ⟨b, _, hab⟩
    omega
  rw [heq, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab ↦ by omega),
    Finset.sum_image (fun a _ b _ hab ↦ by omega)]

/-- The total mass `trieMass L W k t` equals the double sum of `trieGet W k t hi lo` over
all `hi < 2 ^ k` and `lo < 2 ^ L`. -/
theorem trieMass_eq_sum {L W k : ℕ} {t : HTrie} (ht : TrieWF L W k t) :
    trieMass L W k t =
      ∑ hi ∈ Finset.range (2 ^ k), ∑ lo ∈ Finset.range (2 ^ L), trieGet W k t hi lo := by
  induction k generalizing t with
  | zero =>
    cases t with
    | empty =>
      rw [trieMass_zero_empty, Nat.pow_zero, Finset.range_one, Finset.sum_singleton]
      simp [trieGet_empty]
    | leaf s =>
      rw [trieMass_zero_leaf, Nat.pow_zero, Finset.range_one, Finset.sum_singleton]
      exact Finset.sum_congr rfl fun lo _ ↦ (trieGet_zero_leaf W s 0 lo).symm
    | node z o =>
      rw [TrieWF_zero_node] at ht
      exact False.elim ht
  | succ k ih =>
    cases t with
    | empty =>
      rw [trieMass_succ_empty]
      symm
      refine Finset.sum_eq_zero fun hi _ ↦ Finset.sum_eq_zero fun lo _ ↦ trieGet_empty _ _ _ _
    | leaf s =>
      rw [TrieWF_succ_leaf] at ht
      exact False.elim ht
    | node z o =>
      rw [TrieWF_succ_node] at ht
      rw [trieMass_succ_node, ih ht.1, ih ht.2]
      symm
      rw [sum_range_two_pow_succ]
      congr 1
      · refine Finset.sum_congr rfl fun hi _ ↦ Finset.sum_congr rfl fun lo _ ↦ ?_
        rw [trieGet_succ_node, ite_t (by simp), Nat.mul_div_right _ (by decide)]
      · refine Finset.sum_congr rfl fun hi _ ↦ Finset.sum_congr rfl fun lo _ ↦ ?_
        rw [trieGet_succ_node, ite_f (by simp only [beq_iff_eq]; omega),
          show (2 * hi + 1) / 2 = hi by omega]

/-- Scaling a well-formed `HTrie` by `m` without mass overflow preserves `TrieWF` and scales all
entries and total mass by `m`. -/
theorem HTrie.scale_spec {L W k m : ℕ} {t : HTrie} (ht : TrieWF L W k t)
    (hm : m * trieMass L W k t < 2 ^ W) :
    TrieWF L W k (t.scale m) ∧
      trieMass L W k (t.scale m) = m * trieMass L W k t ∧
      ∀ hi lo, trieGet W k (t.scale m) hi lo = m * trieGet W k t hi lo := by
  induction k generalizing t with
  | zero =>
    cases t with
    | empty =>
      rw [HTrie.scale_empty, TrieWF_zero_empty, trieMass_zero_empty]
      refine ⟨trivial, by simp, fun hi lo ↦ by simp [trieGet_empty]⟩
    | leaf s =>
      rw [TrieWF_zero_leaf] at ht
      rw [trieMass_zero_leaf] at hm
      have hslot : ∀ lo < 2 ^ L, m * slotGet W s lo < 2 ^ W := fun lo hlo ↦ by
        have hle : slotGet W s lo ≤ ∑ lo' ∈ Finset.range (2 ^ L), slotGet W s lo' :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlo)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left m hle) hm
      rcases slotGet_mul ht hslot with ⟨hms, hget⟩
      rw [HTrie.scale_leaf, TrieWF_zero_leaf, trieMass_zero_leaf, trieMass_zero_leaf]
      refine ⟨hms, ?_, fun hi lo ↦ ?_⟩
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun lo _ ↦ hget lo
      · rw [trieGet_zero_leaf, trieGet_zero_leaf, hget lo]
    | node z o =>
      rw [TrieWF_zero_node] at ht
      exact False.elim ht
  | succ k ih =>
    cases t with
    | empty =>
      rw [HTrie.scale_empty, TrieWF_succ_empty, trieMass_succ_empty]
      refine ⟨trivial, by simp, fun hi lo ↦ by simp [trieGet_empty]⟩
    | leaf s =>
      rw [TrieWF_succ_leaf] at ht
      exact False.elim ht
    | node z o =>
      rw [TrieWF_succ_node] at ht
      rw [trieMass_succ_node] at hm
      have hmz : m * trieMass L W k z < 2 ^ W :=
        lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.le_add_right _ _)) hm
      have hmo : m * trieMass L W k o < 2 ^ W :=
        lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.le_add_left _ _)) hm
      rcases ih ht.1 hmz with ⟨hz1, hz2, hz3⟩
      rcases ih ht.2 hmo with ⟨ho1, ho2, ho3⟩
      rw [HTrie.scale_node, TrieWF_succ_node, trieMass_succ_node, trieMass_succ_node,
        hz2, ho2, Nat.mul_add]
      refine ⟨⟨hz1, ho1⟩, rfl, fun hi lo ↦ ?_⟩
      rw [trieGet_succ_node, trieGet_succ_node]
      split_ifs
      · exact hz3 (hi / 2) lo
      · exact ho3 (hi / 2) lo

private theorem TrieWF.empty {L W : ℕ} : ∀ k, TrieWF L W k .empty
  | 0 => (TrieWF_zero_empty L W).mpr trivial
  | k + 1 => (TrieWF_succ_empty L W k).mpr trivial

private theorem trieMass_empty {L W : ℕ} : ∀ k, trieMass L W k .empty = 0
  | 0 => trieMass_zero_empty L W
  | k + 1 => trieMass_succ_empty L W k

/-- `HTrie.scaleCheck` preserves `TrieWF` and scales entries and mass by `m` without overflow. -/
theorem HTrie.scaleCheck_spec {L W k m : ℕ} {t : HTrie} (ht : TrieWF L W k t)
    (hm : m * trieMass L W k t < 2 ^ W) :
    TrieWF L W k (t.scaleCheck m) ∧
      trieMass L W k (t.scaleCheck m) = m * trieMass L W k t ∧
      ∀ hi lo, trieGet W k (t.scaleCheck m) hi lo = m * trieGet W k t hi lo := by
  rw [HTrie.scaleCheck_def]
  by_cases hm0 : m = 0
  · subst hm0
    rw [ite_t (by decide)]
    refine ⟨TrieWF.empty k, ?_, fun hi lo ↦ ?_⟩
    · rw [trieMass_empty, Nat.zero_mul]
    · rw [trieGet_empty, Nat.zero_mul]
  · rw [ite_f (by simp [hm0])]
    by_cases hm1 : m = 1
    · subst hm1
      rw [ite_t (by decide)]
      exact ⟨ht, (Nat.one_mul _).symm, fun hi lo ↦ (Nat.one_mul _).symm⟩
    · rw [ite_f (by simp [hm1])]
      exact HTrie.scale_spec ht hm

/-- Pointwise merge of two well-formed `HTrie`s without mass overflow preserves `TrieWF` and
adds all entries and masses pointwise. -/
theorem HTrie.merge_spec {L W k : ℕ} {t₁ t₂ : HTrie}
    (ht₁ : TrieWF L W k t₁) (ht₂ : TrieWF L W k t₂)
    (hm : trieMass L W k t₁ + trieMass L W k t₂ < 2 ^ W) :
    TrieWF L W k (t₁.merge t₂) ∧
      trieMass L W k (t₁.merge t₂) = trieMass L W k t₁ + trieMass L W k t₂ ∧
      ∀ hi lo, trieGet W k (t₁.merge t₂) hi lo = trieGet W k t₁ hi lo + trieGet W k t₂ hi lo := by
  induction k generalizing t₁ t₂ with
  | zero =>
    cases t₁ with
    | empty =>
      rw [HTrie.merge_empty_left, trieMass_zero_empty, Nat.zero_add]
      exact ⟨ht₂, rfl, fun hi lo ↦ by simp [trieGet_empty]⟩
    | leaf s₁ =>
      cases t₂ with
      | empty =>
        rw [HTrie.merge_empty_right, trieMass_zero_empty, Nat.add_zero]
        exact ⟨ht₁, rfl, fun hi lo ↦ by simp [trieGet_empty]⟩
      | leaf s₂ =>
        rw [TrieWF_zero_leaf] at ht₁ ht₂
        rw [trieMass_zero_leaf, trieMass_zero_leaf] at hm
        have hslot : ∀ lo < 2 ^ L, slotGet W s₁ lo + slotGet W s₂ lo < 2 ^ W := fun lo hlo ↦ by
          have h1 : slotGet W s₁ lo ≤ ∑ lo' ∈ Finset.range (2 ^ L), slotGet W s₁ lo' :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlo)
          have h2 : slotGet W s₂ lo ≤ ∑ lo' ∈ Finset.range (2 ^ L), slotGet W s₂ lo' :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlo)
          omega
        rcases slotGet_add ht₁ ht₂ hslot with ⟨hadd, hget⟩
        rw [HTrie.merge_leaf_leaf, TrieWF_zero_leaf, trieMass_zero_leaf, trieMass_zero_leaf,
          trieMass_zero_leaf]
        refine ⟨hadd, ?_, fun hi lo ↦ ?_⟩
        · rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun lo _ ↦ hget lo
        · rw [trieGet_zero_leaf, trieGet_zero_leaf, trieGet_zero_leaf, hget lo]
      | node z₂ o₂ =>
        rw [TrieWF_zero_node] at ht₂
        exact False.elim ht₂
    | node z₁ o₁ =>
      rw [TrieWF_zero_node] at ht₁
      exact False.elim ht₁
  | succ k ih =>
    cases t₁ with
    | empty =>
      rw [HTrie.merge_empty_left, trieMass_succ_empty, Nat.zero_add]
      exact ⟨ht₂, rfl, fun hi lo ↦ by simp [trieGet_empty]⟩
    | leaf s₁ =>
      rw [TrieWF_succ_leaf] at ht₁
      exact False.elim ht₁
    | node z₁ o₁ =>
      cases t₂ with
      | empty =>
        rw [HTrie.merge_empty_right, trieMass_succ_empty, Nat.add_zero]
        exact ⟨ht₁, rfl, fun hi lo ↦ by simp [trieGet_empty]⟩
      | leaf s₂ =>
        rw [TrieWF_succ_leaf] at ht₂
        exact False.elim ht₂
      | node z₂ o₂ =>
        rw [TrieWF_succ_node] at ht₁ ht₂
        rw [trieMass_succ_node, trieMass_succ_node] at hm
        have hmz : trieMass L W k z₁ + trieMass L W k z₂ < 2 ^ W := by omega
        have hmo : trieMass L W k o₁ + trieMass L W k o₂ < 2 ^ W := by omega
        rcases ih ht₁.1 ht₂.1 hmz with ⟨hz1, hz2, hz3⟩
        rcases ih ht₁.2 ht₂.2 hmo with ⟨ho1, ho2, ho3⟩
        rw [HTrie.merge_node_node, TrieWF_succ_node, trieMass_succ_node, trieMass_succ_node,
          trieMass_succ_node, hz2, ho2]
        refine ⟨⟨hz1, ho1⟩, by omega, fun hi lo ↦ ?_⟩
        rw [trieGet_succ_node, trieGet_succ_node, trieGet_succ_node]
        split_ifs
        · exact hz3 (hi / 2) lo
        · exact ho3 (hi / 2) lo

/-- `initHTrie K (1 <<< (W * (2 ^ L - 1)))` is well-formed of mass `1`, storing `1` at
`(hi, lo) = (2 ^ K - 1, 2 ^ L - 1)` and `0` everywhere else. -/
theorem initHTrie_spec {L W K : ℕ} (hW : 0 < W) :
    let t := initHTrie K (1 <<< (W * (2 ^ L - 1)))
    TrieWF L W K t ∧
      trieMass L W K t = 1 ∧
      ∀ hi < 2 ^ K, ∀ lo < 2 ^ L,
        trieGet W K t hi lo = if hi == 2 ^ K - 1 ∧ lo == 2 ^ L - 1 then 1 else 0 := by
  intro t
  set initVal := 1 <<< (W * (2 ^ L - 1))
  have hpowL : 0 < 2 ^ L := Nat.two_pow_pos L
  have h1lt : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have hval_eq : initVal =
      ∑ lo ∈ Finset.range (2 ^ L),
        (if lo = 2 ^ L - 1 then 1 else 0) * 2 ^ (W * lo) := by
    rw [Finset.sum_eq_single (2 ^ L - 1)]
    · simp [initVal, Nat.one_shiftLeft]
    · intro lo _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hslot_lt : ∀ lo < 2 ^ L, (if lo = 2 ^ L - 1 then 1 else 0) < 2 ^ W := by
    intro lo _
    split_ifs <;> omega
  have hval_lt : initVal < 2 ^ (W * 2 ^ L) := hval_eq ▸ sum_slot_lt hslot_lt
  have hval_slot : ∀ lo, slotGet W initVal lo =
      if lo < 2 ^ L then (if lo = 2 ^ L - 1 then 1 else 0) else 0 := by
    intro lo
    rw [hval_eq]
    exact slotGet_sum_slot hslot_lt lo
  induction K with
  | zero =>
    change TrieWF L W 0 (initHTrie 0 initVal) ∧
      trieMass L W 0 (initHTrie 0 initVal) = 1 ∧
      ∀ hi < 2 ^ 0, ∀ lo < 2 ^ L,
        trieGet W 0 (initHTrie 0 initVal) hi lo =
          if hi == 2 ^ 0 - 1 ∧ lo == 2 ^ L - 1 then 1 else 0
    rw [initHTrie_zero, TrieWF_zero_leaf, trieMass_zero_leaf]
    refine ⟨hval_lt, ?_, fun hi hhi lo hlo ↦ ?_⟩
    · rw [Finset.sum_eq_single (2 ^ L - 1)]
      · rw [hval_slot, ite_t (by omega), ite_t rfl]
      · intro lo _ hne
        rw [hval_slot]
        split_ifs <;> simp_all
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [trieGet_zero_leaf, hval_slot, ite_t hlo]
      have hhi0 : hi = 0 := by omega
      subst hhi0
      simp only [Nat.pow_zero, Nat.sub_self, beq_self_eq_true, true_and, beq_iff_eq]
  | succ K ih =>
    rcases ih with ⟨htK, hmK, hgetK⟩
    change TrieWF L W (K + 1) (initHTrie (K + 1) initVal) ∧
      trieMass L W (K + 1) (initHTrie (K + 1) initVal) = 1 ∧
      ∀ hi < 2 ^ (K + 1), ∀ lo < 2 ^ L,
        trieGet W (K + 1) (initHTrie (K + 1) initVal) hi lo =
          if hi == 2 ^ (K + 1) - 1 ∧ lo == 2 ^ L - 1 then 1 else 0
    rw [initHTrie_succ, TrieWF_succ_node, trieMass_succ_node, trieMass_empty, Nat.zero_add]
    refine ⟨⟨TrieWF.empty K, htK⟩, hmK, fun hi hhi lo hlo ↦ ?_⟩
    rw [trieGet_succ_node]
    have hpowK : 0 < 2 ^ K := Nat.two_pow_pos K
    have hsub : 2 ^ (K + 1) - 1 = 2 * (2 ^ K - 1) + 1 := by
      rw [Nat.pow_succ']
      omega
    by_cases heven : hi % 2 = 0
    · rw [ite_t (by simp [heven]), trieGet_empty]
      symm
      rw [ite_f]
      intro ⟨h1, _⟩
      simp only [beq_iff_eq] at h1
      omega
    · have hodd : hi % 2 = 1 := by omega
      rw [ite_f (by simp [hodd])]
      have hdiv : hi / 2 < 2 ^ K := by
        rw [Nat.pow_succ'] at hhi
        omega
      rw [hgetK (hi / 2) hdiv lo hlo]
      have hiff : (hi == 2 ^ (K + 1) - 1) = (hi / 2 == 2 ^ K - 1) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        omega
      rw [hiff]

/-! ### 2. Helper lemmas for `groupLoCmsAux` and `evalLeafGroups` -/

private def groupSpecInv (f : ℕ → List (ℕ × ℕ)) (acc : List (ℕ × ℕ × List (ℕ × ℕ))) : Prop :=
  (∀ x ∈ acc, x.2.2 = f x.1) ∧ (acc.map Prod.fst).Nodup

private theorem mem_map_fst_insertLoGroup (cm : ℕ) (sp : List (ℕ × ℕ))
    (acc : List (ℕ × ℕ × List (ℕ × ℕ))) (x : ℕ) :
    x ∈ (insertLoGroup cm sp acc).map Prod.fst ↔ x = cm ∨ x ∈ acc.map Prod.fst := by
  induction acc with
  | nil =>
    rw [insertLoGroup_nil]
    simp
  | cons hd tl ih =>
    rcases hd with ⟨cm', mult, sp'⟩
    rw [insertLoGroup_cons]
    by_cases h : cm = cm'
    · subst h
      rw [ite_t (by simp)]
      simp only [List.map_cons, List.mem_cons]
      tauto
    · rw [ite_f (by simp [h]), List.map_cons, List.map_cons, List.mem_cons, List.mem_cons, ih]
      tauto

private theorem insertLoGroup_spec (f : ℕ → List (ℕ × ℕ)) (g : List (ℕ × ℕ) → ℕ)
    (cm : ℕ) (acc : List (ℕ × ℕ × List (ℕ × ℕ))) (hinv : groupSpecInv f acc) :
    groupSpecInv f (insertLoGroup cm (f cm) acc) ∧
      ((insertLoGroup cm (f cm) acc).map fun x ↦ x.2.1 * g x.2.2).sum =
        (acc.map fun x ↦ x.2.1 * g x.2.2).sum + g (f cm) := by
  induction acc with
  | nil =>
    rw [insertLoGroup_nil]
    refine ⟨⟨fun x hx ↦ ?_, by simp⟩, by simp⟩
    simp only [List.mem_singleton] at hx
    subst hx
    rfl
  | cons hd tl ih =>
    rcases hd with ⟨cm', mult, sp'⟩
    rcases hinv with ⟨hmap, hnodup⟩
    have hsp' : sp' = f cm' := hmap (cm', mult, sp') (by simp)
    have htl_inv : groupSpecInv f tl :=
      ⟨fun x hx ↦ hmap x (by simp [hx]), (List.nodup_cons.mp hnodup).2⟩
    rw [insertLoGroup_cons]
    by_cases h : cm = cm'
    · subst h
      rw [ite_t (by simp)]
      refine ⟨⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hsp'
        · exact hmap x (by simp [hx])
      · simpa using hnodup
      · simp only [List.map_cons, List.sum_cons, hsp', Nat.add_mul, Nat.one_mul]
        omega
    · rw [ite_f (by simp [h])]
      rcases ih htl_inv with ⟨⟨h1, h2⟩, hsum⟩
      refine ⟨⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hsp'
        · exact h1 x hx
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, h2⟩
        rw [mem_map_fst_insertLoGroup] at hmem
        rcases hmem with rfl | hmem
        · exact h rfl
        · exact (List.nodup_cons.mp hnodup).1 hmem
      · simp only [List.map_cons, List.sum_cons, hsum]
        omega

private theorem groupLoCmsAux_sum (f : ℕ → List (ℕ × ℕ)) (g : List (ℕ × ℕ) → ℕ)
    (xs : List (ℕ × List (ℕ × ℕ))) (hxs : ∀ x ∈ xs, x.2 = f x.1)
    (acc : List (ℕ × ℕ × List (ℕ × ℕ))) (hacc : groupSpecInv f acc) :
    ((groupLoCmsAux xs acc).map fun x ↦ x.1 * g x.2).sum =
      (acc.map fun x ↦ x.2.1 * g x.2.2).sum + (xs.map fun x ↦ g x.2).sum := by
  induction xs generalizing acc with
  | nil =>
    rw [groupLoCmsAux_nil, List.map_map]
    simp [Function.comp_def]
  | cons hd tl ih =>
    rcases hd with ⟨cm, sp⟩
    have hsp : sp = f cm := hxs (cm, sp) (by simp)
    subst hsp
    rw [groupLoCmsAux_cons]
    rcases insertLoGroup_spec f g cm acc hacc with ⟨hacc', hsum'⟩
    rw [ih (fun x hx ↦ hxs x (by simp [hx])) _ hacc', hsum']
    simp [Nat.add_assoc]

private theorem evalLeafGroups_eq_sum (s : ℕ) (groups : List (ℕ × List (ℕ × ℕ))) (acc : ℕ) :
    evalLeafGroups s groups acc =
      acc + (groups.map fun x ↦ x.1 * clearSimdBits s x.2).sum := by
  induction groups generalizing acc with
  | nil =>
    rw [evalLeafGroups_nil]
    simp
  | cons hd tl ih =>
    rcases hd with ⟨mult, bitSpecs⟩
    rw [evalLeafGroups_cons]
    dsimp only
    have hscaled :
        (if mult == 1 then clearSimdBits s bitSpecs else mult * clearSimdBits s bitSpecs) =
          mult * clearSimdBits s bitSpecs := by
      by_cases hm1 : mult = 1
      · subst hm1; simp
      · rw [ite_f (by simp [hm1])]
    have hnext : (if acc == 0 then
        (if mult == 1 then clearSimdBits s bitSpecs else mult * clearSimdBits s bitSpecs)
        else acc +
          (if mult == 1 then clearSimdBits s bitSpecs else mult * clearSimdBits s bitSpecs)) =
        acc + mult * clearSimdBits s bitSpecs := by
      rw [hscaled]
      by_cases ha0 : acc = 0
      · subst ha0; simp
      · rw [ite_f (by simp [ha0])]
    rw [hnext, ih]
    simp [Nat.add_assoc]

private theorem clearSimdBits_list_sum_slot {L W s : ℕ} (hW : 0 < W)
    (hs : s < 2 ^ (W * 2 ^ L))
    (hsum : ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo < 2 ^ W)
    (base : ℕ) (xs : List ℕ) (hxs : ∀ cm ∈ xs, cm < 2 ^ L)
    (hbound : (base + xs.length) * (∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo) < 2 ^ W) :
    let res := base * s +
      (xs.map fun cm ↦ clearSimdBits s (extractBitSpecsAux (getBitSpecs L W) cm)).sum
    res < 2 ^ (W * 2 ^ L) ∧
      ∀ lo < 2 ^ L, slotGet W res lo =
        base * slotGet W s lo +
          (xs.map fun cm ↦
            ∑ lo' ∈ Finset.range (2 ^ L),
              if Nat.ldiff lo' cm == lo then slotGet W s lo' else 0).sum := by
  induction xs generalizing base with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    have hslot : ∀ lo < 2 ^ L, base * slotGet W s lo < 2 ^ W := fun lo hlo ↦ by
      have hle : slotGet W s lo ≤ ∑ lo' ∈ Finset.range (2 ^ L), slotGet W s lo' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlo)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left base hle) (by simpa using hbound)
    rcases slotGet_mul hs hslot with ⟨hmul, hget⟩
    exact ⟨hmul, fun lo _ ↦ hget lo⟩
  | cons cm tl ih =>
    simp only [List.length_cons] at hbound
    have hcm : cm < 2 ^ L := hxs cm (by simp)
    have htl : ∀ cm' ∈ tl, cm' < 2 ^ L := fun cm' hmem ↦ hxs cm' (by simp [hmem])
    have hbound_tl : (base + tl.length) * (∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo) < 2 ^ W :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hbound
    rcases ih base htl hbound_tl with ⟨htl_lt, htl_get⟩
    rcases clearSimdBits_extractBitSpecsAux hW hs hsum hcm with ⟨hclr_lt, hclr_sum, hclr_get⟩
    set w1 := base * s +
      (tl.map fun cm' ↦ clearSimdBits s (extractBitSpecsAux (getBitSpecs L W) cm')).sum
    set w2 := clearSimdBits s (extractBitSpecsAux (getBitSpecs L W) cm)
    have hsum_add : ∀ lo < 2 ^ L, slotGet W w1 lo + slotGet W w2 lo < 2 ^ W := by
      intro lo hlo
      rw [htl_get lo hlo, hclr_get lo hlo]
      have hle_s : slotGet W s lo ≤ ∑ lo' ∈ Finset.range (2 ^ L), slotGet W s lo' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hlo)
      have hle_list : ∀ l : List ℕ,
          (l.map fun c ↦ ∑ lo' ∈ Finset.range (2 ^ L),
            if Nat.ldiff lo' c == lo then slotGet W s lo' else 0).sum ≤
          l.length * (∑ lo' ∈ Finset.range (2 ^ L), slotGet W s lo') := by
        intro l
        induction l with
        | nil => simp
        | cons a l' ihl =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha : (∑ lo' ∈ Finset.range (2 ^ L),
              if Nat.ldiff lo' a == lo then slotGet W s lo' else 0) ≤
              ∑ lo' ∈ Finset.range (2 ^ L), slotGet W s lo' :=
            Finset.sum_le_sum fun lo' _ ↦ by split_ifs <;> omega
          rw [Nat.add_mul, Nat.one_mul]
          omega
      have h1 := hle_list tl
      have h2 : (∑ lo' ∈ Finset.range (2 ^ L),
          if Nat.ldiff lo' cm == lo then slotGet W s lo' else 0) ≤
          ∑ lo' ∈ Finset.range (2 ^ L), slotGet W s lo' :=
        Finset.sum_le_sum fun lo' _ ↦ by split_ifs <;> omega
      have h3 : base * slotGet W s lo ≤
          base * (∑ lo' ∈ Finset.range (2 ^ L), slotGet W s lo') :=
        Nat.mul_le_mul_left base hle_s
      rw [show base + (tl.length + 1) = base + tl.length + 1 by omega,
        Nat.add_mul, Nat.add_mul, Nat.one_mul] at hbound
      omega
    rcases slotGet_add htl_lt hclr_lt hsum_add with ⟨hadd_lt, hadd_get⟩
    have hrearr : base * s +
        ((cm :: tl).map fun c ↦ clearSimdBits s (extractBitSpecsAux (getBitSpecs L W) c)).sum =
        w1 + w2 := by
      simp only [w1, w2, List.map_cons, List.sum_cons]
      omega
    rw [hrearr]
    refine ⟨hadd_lt, fun lo hlo ↦ ?_⟩
    rw [hadd_get lo, htl_get lo hlo, hclr_get lo hlo]
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ### 3. Helper lemmas for `allZeroPairs`, `splitHLevelAux`, and `Nat.ldiff` -/

private theorem ldiff_zero_right (x : ℕ) : Nat.ldiff x 0 = x :=
  Nat.eq_of_testBit_eq fun i ↦ by
    rw [Nat.ldiff, Nat.testBit_bitwise (by decide), Nat.zero_testBit, Bool.not_false,
      Bool.and_true]

private theorem ldiff_div_two (x y : ℕ) : (Nat.ldiff x y) / 2 = Nat.ldiff (x / 2) (y / 2) :=
  Nat.eq_of_testBit_eq fun i ↦ by
    have htw (a b j : ℕ) : (Nat.ldiff a b).testBit j = (a.testBit j && !b.testBit j) := by
      rw [Nat.ldiff, Nat.testBit_bitwise (by decide)]
    rw [Nat.testBit_div_two, htw, htw, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem ldiff_mod_two (x y : ℕ) :
    (Nat.ldiff x y) % 2 = if x % 2 == 1 && y % 2 == 0 then 1 else 0 := by
  have hx : (Nat.ldiff x y).testBit 0 = (x.testBit 0 && !y.testBit 0) := by
    rw [Nat.ldiff, Nat.testBit_bitwise (by decide)]
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at hx
  rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1 <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1 <;>
    have hmod := Nat.mod_two_eq_zero_or_one (Nat.ldiff x y) <;>
    simp_all

private theorem ldiff_eq_iff_div_mod (x y z : ℕ) :
    Nat.ldiff x y = z ↔
      Nat.ldiff (x / 2) (y / 2) = z / 2 ∧
        (if x % 2 == 1 && y % 2 == 0 then 1 else 0) = z % 2 := by
  rw [← ldiff_div_two, ← ldiff_mod_two]
  omega

private theorem allZeroPairs_iff (cms : List (ℕ × ℕ)) :
    allZeroPairs cms = true ↔ ∀ p ∈ cms, p.1 = 0 ∧ p.2 = 0 := by
  induction cms with
  | nil =>
    rw [allZeroPairs_nil]
    simp
  | cons p rest ih =>
    rcases p with ⟨hi, lo⟩
    rw [allZeroPairs_cons, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ih]
    simp

private theorem splitHLevelAux_c1_le (k0 : ℕ) (c0 c1 c01 cms : List (ℕ × ℕ)) :
    c1.length ≤ (splitHLevelAux k0 c0 c1 c01 cms).c1.length := by
  induction cms generalizing k0 c0 c1 c01 with
  | nil =>
    rw [splitHLevelAux_nil]
  | cons p rest ih =>
    rcases p with ⟨hi, lo⟩
    rw [splitHLevelAux_cons]
    split_ifs
    · exact ih _ _ _ _
    · exact le_trans (by simp) (ih _ _ _ _)
    · exact ih _ _ _ _

private theorem splitHLevelAux_inv (k L : ℕ) :
    ∀ (cms : List (ℕ × ℕ)), (∀ p ∈ cms, p.1 < 2 ^ (k + 1) ∧ p.2 < 2 ^ L) →
      ∀ (k0 : ℕ) (c0 c1 c01 : List (ℕ × ℕ)),
      (∀ p ∈ c0, p.1 < 2 ^ k ∧ p.2 < 2 ^ L) →
      (∀ p ∈ c1, p.1 < 2 ^ k ∧ p.2 < 2 ^ L) →
      (∀ p ∈ c01, p.1 < 2 ^ k ∧ p.2 < 2 ^ L) →
      let res := splitHLevelAux k0 c0 c1 c01 cms
      (∀ p ∈ res.c0, p.1 < 2 ^ k ∧ p.2 < 2 ^ L) ∧
      (∀ p ∈ res.c1, p.1 < 2 ^ k ∧ p.2 < 2 ^ L) ∧
      (∀ p ∈ res.c01, p.1 < 2 ^ k ∧ p.2 < 2 ^ L) ∧
      (res.k0 + res.c0.length + res.c1.length = k0 + c0.length + c1.length + cms.length) ∧
      (res.k0 + res.c01.length = k0 + c01.length + cms.length) ∧
      (c1.isEmpty = true → c0 = c01 → res.c1.isEmpty = true → res.c0 = res.c01) := by
  intro cms
  induction cms with
  | nil =>
    intro _ k0 c0 c1 c01 hc0 hc1 hc01
    rw [splitHLevelAux_nil]
    refine ⟨hc0, hc1, hc01, by simp, by simp, fun _ h _ ↦ h⟩
  | cons p rest ih =>
    intro hcms k0 c0 c1 c01 hc0 hc1 hc01
    rcases p with ⟨hi, lo⟩
    have hp : hi < 2 ^ (k + 1) ∧ lo < 2 ^ L := hcms (hi, lo) (by simp)
    have hrest : ∀ q ∈ rest, q.1 < 2 ^ (k + 1) ∧ q.2 < 2 ^ L :=
      fun q hq ↦ hcms q (by simp [hq])
    have hdiv : hi / 2 < 2 ^ k := by
      rw [Nat.pow_succ'] at hp
      omega
    rw [splitHLevelAux_cons]
    by_cases hz : hi = 0 ∧ lo = 0
    · rw [ite_t (by simp [hz])]
      rcases ih hrest (k0 + 1) c0 c1 c01 hc0 hc1 hc01 with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2, h3, by simp [h4]; omega, by simp [h5]; omega, h6⟩
    · rw [ite_f (by simp [hz])]
      dsimp only
      by_cases hodd : hi % 2 = 1
      · rw [ite_t (by simp [hodd])]
        have hc1' : ∀ q ∈ (hi / 2, lo) :: c1, q.1 < 2 ^ k ∧ q.2 < 2 ^ L := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hdiv, hp.2⟩
          · exact hc1 q hq
        have hc01' : ∀ q ∈ (hi / 2, lo) :: c01, q.1 < 2 ^ k ∧ q.2 < 2 ^ L := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hdiv, hp.2⟩
          · exact hc01 q hq
        rcases ih hrest k0 c0 ((hi / 2, lo) :: c1) ((hi / 2, lo) :: c01) hc0 hc1' hc01' with
          ⟨h1, h2, h3, h4, h5, _⟩
        refine ⟨h1, h2, h3, by simp [h4]; omega, by simp [h5]; omega, fun _ _ hres1e ↦ ?_⟩
        have hle := splitHLevelAux_c1_le k0 c0 ((hi / 2, lo) :: c1) ((hi / 2, lo) :: c01) rest
        rw [List.isEmpty_iff.mp hres1e] at hle
        simp at hle
      · have heven : hi % 2 = 0 := by omega
        rw [ite_f (by simp [heven])]
        have hc0' : ∀ q ∈ (hi / 2, lo) :: c0, q.1 < 2 ^ k ∧ q.2 < 2 ^ L := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hdiv, hp.2⟩
          · exact hc0 q hq
        have hc01' : ∀ q ∈ (hi / 2, lo) :: c01, q.1 < 2 ^ k ∧ q.2 < 2 ^ L := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hdiv, hp.2⟩
          · exact hc01 q hq
        rcases ih hrest k0 ((hi / 2, lo) :: c0) c1 ((hi / 2, lo) :: c01) hc0' hc1 hc01' with
          ⟨h1, h2, h3, h4, h5, h6⟩
        refine ⟨h1, h2, h3, by simp [h4]; omega, by simp [h5]; omega,
          fun hc1e hc0eq hres1e ↦ h6 hc1e (by subst hc0eq; rfl) hres1e⟩

private def cmSum (k L : ℕ) (f : ℕ → ℕ → ℕ) (hi lo : ℕ) (cm : ℕ × ℕ) : ℕ :=
  ∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
    if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then f hi' lo' else 0

private theorem cmSum_zero (k L : ℕ) (f : ℕ → ℕ → ℕ) {hi lo : ℕ}
    (hhi : hi < 2 ^ k) (hlo : lo < 2 ^ L) :
    cmSum k L f hi lo (0, 0) = f hi lo := by
  simp only [cmSum, ldiff_zero_right]
  rw [Finset.sum_eq_single hi]
  · rw [Finset.sum_eq_single lo]
    · simp
    · intro lo' _ hne; simp [hne]
    · intro hn; exact absurd (Finset.mem_range.mpr hlo) hn
  · intro hi' _ hne
    exact Finset.sum_eq_zero fun lo' _ ↦ by simp [hne]
  · intro hn; exact absurd (Finset.mem_range.mpr hhi) hn

private theorem splitHLevelAux_fold_spec (f : ℕ × ℕ → ℕ) (g : ℕ × ℕ → ℕ)
    (sel : HSplitRes → ℕ)
    (h_step : ∀ k0 c0 c1 c01 hiCm loCm,
      (hiCm = 0 ∧ loCm = 0 →
        sel ⟨k0 + 1, c0, c1, c01⟩ = sel ⟨k0, c0, c1, c01⟩ + g (0, 0)) ∧
      (¬(hiCm = 0 ∧ loCm = 0) → hiCm % 2 = 1 →
        sel ⟨k0, c0, (hiCm / 2, loCm) :: c1, (hiCm / 2, loCm) :: c01⟩ =
          sel ⟨k0, c0, c1, c01⟩ + g (hiCm, loCm)) ∧
      (¬(hiCm = 0 ∧ loCm = 0) → hiCm % 2 = 0 →
        sel ⟨k0, (hiCm / 2, loCm) :: c0, c1, (hiCm / 2, loCm) :: c01⟩ =
          sel ⟨k0, c0, c1, c01⟩ + g (hiCm, loCm)))
    (h_fg : ∀ p, f p = g p) :
    ∀ (l : List (ℕ × ℕ)) (k0 : ℕ) (c0 c1 c01 : List (ℕ × ℕ)),
      sel (splitHLevelAux k0 c0 c1 c01 l) =
        sel ⟨k0, c0, c1, c01⟩ + (l.map f).sum := by
  intro l
  induction l with
  | nil =>
    intro k0 c0 c1 c01
    rw [splitHLevelAux_nil]
    simp
  | cons p rest ihl =>
    intro k0 c0 c1 c01
    rcases p with ⟨hiCm, loCm⟩
    rcases h_step k0 c0 c1 c01 hiCm loCm with ⟨h0, h1, h2⟩
    rw [splitHLevelAux_cons]
    simp only [List.map_cons, List.sum_cons, h_fg]
    by_cases hzp : hiCm = 0 ∧ loCm = 0
    · rcases hzp with ⟨rfl, rfl⟩
      rw [ite_t (by simp), ihl, h0 ⟨rfl, rfl⟩]
      ring
    · rw [ite_f (by simp [hzp])]
      by_cases hodd : hiCm % 2 = 1
      · rw [ite_t (by simp [hodd]), ihl, h1 hzp hodd]
        ring
      · have hev : hiCm % 2 = 0 := by omega
        rw [ite_f (by simp [hev]), ihl, h2 hzp hev]
        ring

private theorem splitHLevelAux_z_even_spec (k L : ℕ) (zf : ℕ → ℕ → ℕ)
    {hi lo : ℕ} (hhi : hi < 2 ^ (k + 1)) (hlo : lo < 2 ^ L) (heven : hi % 2 = 0) :
    let q := hi / 2
    ∀ (cms : List (ℕ × ℕ)),
      let res := splitHLevelAux 0 [] [] [] cms
      res.k0 * zf q lo + (res.c01.map (cmSum k L zf q lo)).sum =
        (cms.map fun cm ↦
          ∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
            if Nat.ldiff (2 * hi') cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
              zf hi' lo' else 0).sum := by
  intro q cms res
  have hq : q < 2 ^ k := by rw [Nat.pow_succ'] at hhi; omega
  have hfold := splitHLevelAux_fold_spec
    (f := fun cm ↦ ∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
      if Nat.ldiff (2 * hi') cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then zf hi' lo' else 0)
    (g := fun cm ↦ cmSum k L zf q lo (cm.1 / 2, cm.2))
    (sel := fun r ↦ r.k0 * zf q lo + (r.c01.map (cmSum k L zf q lo)).sum)
    (fun k0 c0 c1 c01 hiCm loCm ↦ ⟨
      fun _ ↦ by
        simp only [Nat.zero_div, cmSum_zero k L zf hq hlo]
        ring,
      fun _ _ ↦ by simp only [List.map_cons, List.sum_cons]; ring,
      fun _ _ ↦ by simp only [List.map_cons, List.sum_cons]; ring⟩)
    (fun ⟨hiCm, loCm⟩ ↦ by
      refine Finset.sum_congr rfl fun hi' _ ↦ Finset.sum_congr rfl fun lo' _ ↦ ?_
      have hiff : (Nat.ldiff (2 * hi') hiCm == hi) = (Nat.ldiff hi' (hiCm / 2) == q) := by
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, beq_iff_eq, ldiff_eq_iff_div_mod]
        have h1 : (2 * hi') / 2 = hi' := Nat.mul_div_right hi' (by decide)
        have h2 : (2 * hi') % 2 = 0 := Nat.mul_mod_right 2 hi'
        rw [h1, h2, heven]
        simp [q]
      rw [hiff])
    cms 0 [] [] []
  simpa using hfold

private theorem splitHLevelAux_even_spec (k L : ℕ) (zf of : ℕ → ℕ → ℕ)
    {hi lo : ℕ} (hhi : hi < 2 ^ (k + 1)) (hlo : lo < 2 ^ L) (heven : hi % 2 = 0) :
    let q := hi / 2
    ∀ (cms : List (ℕ × ℕ)),
      let res := splitHLevelAux 0 [] [] [] cms
      (res.k0 * zf q lo + (res.c01.map (cmSum k L zf q lo)).sum +
          (res.c1.map (cmSum k L of q lo)).sum) =
        (cms.map fun cm ↦
          (∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
            if Nat.ldiff (2 * hi') cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
              zf hi' lo' else 0) +
          (∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
            if Nat.ldiff (2 * hi' + 1) cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
              of hi' lo' else 0)).sum := by
  intro q cms res
  have hz := splitHLevelAux_z_even_spec k L zf hhi hlo heven cms
  have hc1_sum : (res.c1.map (cmSum k L of q lo)).sum =
      (cms.map fun cm ↦ ∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
        if Nat.ldiff (2 * hi' + 1) cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
          of hi' lo' else 0).sum := by
    have hfold := splitHLevelAux_fold_spec
      (f := fun cm ↦ ∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
        if Nat.ldiff (2 * hi' + 1) cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then of hi' lo' else 0)
      (g := fun cm ↦ if cm.1 % 2 = 1 then cmSum k L of q lo (cm.1 / 2, cm.2) else 0)
      (sel := fun r ↦ (r.c1.map (cmSum k L of q lo)).sum)
      (fun k0 c0 c1 c01 hiCm loCm ↦ ⟨
        fun _ ↦ by simp,
        fun _ hodd ↦ by simp only [hodd, ↓reduceIte, List.map_cons, List.sum_cons]; ring,
        fun _ hevCm ↦ by simp only [hevCm, show ¬((0 : ℕ) = 1) by decide, ↓reduceIte,
          Nat.add_zero]⟩)
      (fun ⟨hiCm, loCm⟩ ↦ by
        rcases Nat.mod_two_eq_zero_or_one hiCm with h0 | h1
        · rw [ite_f (by omega)]
          refine Finset.sum_eq_zero fun hi' _ ↦ Finset.sum_eq_zero fun lo' _ ↦ ?_
          split_ifs with h
          · rcases h with ⟨h1', _⟩
            rw [beq_iff_eq, ldiff_eq_iff_div_mod] at h1'
            have hmod2 : (2 * hi' + 1) % 2 = 1 := by omega
            rw [hmod2, h0, heven] at h1'
            simp at h1'
          · rfl
        · rw [ite_t h1]
          refine Finset.sum_congr rfl fun hi' _ ↦ Finset.sum_congr rfl fun lo' _ ↦ ?_
          have hiff : (Nat.ldiff (2 * hi' + 1) hiCm == hi) = (Nat.ldiff hi' (hiCm / 2) == q) := by
            apply Bool.eq_iff_iff.mpr
            rw [beq_iff_eq, beq_iff_eq, ldiff_eq_iff_div_mod]
            have hdiv2 : (2 * hi' + 1) / 2 = hi' := by omega
            have hmod2 : (2 * hi' + 1) % 2 = 1 := by omega
            rw [hdiv2, hmod2, h1, heven]
            simp [q]
          rw [hiff])
      cms 0 [] [] []
    simpa using hfold
  have hsum_add : ∀ (l : List (ℕ × ℕ)) (f₁ f₂ : ℕ × ℕ → ℕ),
      (l.map fun x ↦ f₁ x + f₂ x).sum = (l.map f₁).sum + (l.map f₂).sum := by
    intro l f₁ f₂
    induction l with
    | nil => simp
    | cons a l' ihl => simp [ihl]; ring
  rw [hz, hc1_sum, ← hsum_add]

private theorem splitHLevelAux_odd_spec (k L : ℕ) (of : ℕ → ℕ → ℕ)
    {hi lo : ℕ} (hhi : hi < 2 ^ (k + 1)) (hlo : lo < 2 ^ L) (hodd : hi % 2 = 1) :
    let q := hi / 2
    ∀ (cms : List (ℕ × ℕ)),
      let res := splitHLevelAux 0 [] [] [] cms
      res.k0 * of q lo + (res.c0.map (cmSum k L of q lo)).sum =
        (cms.map fun cm ↦
          ∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
            if Nat.ldiff (2 * hi' + 1) cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
              of hi' lo' else 0).sum := by
  intro q cms res
  have hq : q < 2 ^ k := by rw [Nat.pow_succ'] at hhi; omega
  have hfold := splitHLevelAux_fold_spec
    (f := fun cm ↦ ∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
      if Nat.ldiff (2 * hi' + 1) cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then of hi' lo' else 0)
    (g := fun cm ↦ if cm.1 % 2 = 0 then cmSum k L of q lo (cm.1 / 2, cm.2) else 0)
    (sel := fun r ↦ r.k0 * of q lo + (r.c0.map (cmSum k L of q lo)).sum)
    (fun k0 c0 c1 c01 hiCm loCm ↦ ⟨
      fun _ ↦ by
        simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, cmSum_zero k L of hq hlo]
        ring,
      fun _ hcm1 ↦ by simp only [hcm1, show ¬((1 : ℕ) = 0) by decide, ↓reduceIte, Nat.add_zero],
      fun _ hevCm ↦ by simp only [hevCm, ↓reduceIte, List.map_cons, List.sum_cons]; ring⟩)
    (fun ⟨hiCm, loCm⟩ ↦ by
      rcases Nat.mod_two_eq_zero_or_one hiCm with h0 | h1
      · rw [ite_t h0]
        refine Finset.sum_congr rfl fun hi' _ ↦ Finset.sum_congr rfl fun lo' _ ↦ ?_
        have hiff : (Nat.ldiff (2 * hi' + 1) hiCm == hi) = (Nat.ldiff hi' (hiCm / 2) == q) := by
          apply Bool.eq_iff_iff.mpr
          rw [beq_iff_eq, beq_iff_eq, ldiff_eq_iff_div_mod]
          have hdiv2 : (2 * hi' + 1) / 2 = hi' := by omega
          have hmod2 : (2 * hi' + 1) % 2 = 1 := by omega
          rw [hdiv2, hmod2, h0, hodd]
          simp [q]
        rw [hiff]
      · rw [ite_f (by omega)]
        refine Finset.sum_eq_zero fun hi' _ ↦ Finset.sum_eq_zero fun lo' _ ↦ ?_
        split_ifs with h
        · rcases h with ⟨h1', _⟩
          rw [beq_iff_eq, ldiff_eq_iff_div_mod] at h1'
          have hmod2 : (2 * hi' + 1) % 2 = 1 := by omega
          rw [hmod2, h1, hodd] at h1'
          simp at h1'
        · rfl)
    cms 0 [] [] []
  simpa using hfold

private theorem ldiff_lt_two_pow {x y n : ℕ} (hx : x < 2 ^ n) : Nat.ldiff x y < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi ↦ by
    rw [Nat.ldiff, Nat.testBit_bitwise (by decide),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi)),
      Bool.false_and]

private theorem list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map (fun _ ↦ c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

private theorem list_length_filter_add_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x ↦ !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases h : p a <;> simp [h] <;> omega

private def mkNode (z o : HTrie) : HTrie :=
  match z, o with
  | .empty, .empty => .empty
  | _, _ => .node z o

private theorem mkNode_spec {L W k : ℕ} {z o : HTrie}
    (hz : TrieWF L W k z) (ho : TrieWF L W k o) :
    TrieWF L W (k + 1) (mkNode z o) ∧
      trieMass L W (k + 1) (mkNode z o) = trieMass L W k z + trieMass L W k o ∧
      ∀ hi lo, trieGet W (k + 1) (mkNode z o) hi lo =
        if hi % 2 == 0 then trieGet W k z (hi / 2) lo else trieGet W k o (hi / 2) lo := by
  cases z <;> cases o
  · refine ⟨TrieWF.empty (k + 1), by simp [mkNode, trieMass_empty], fun hi lo ↦ ?_⟩
    simp only [mkNode, trieGet_empty]
    split_ifs <;> rfl
  all_goals
    refine ⟨(TrieWF_succ_node L W k _ _).mpr ⟨hz, ho⟩, trieMass_succ_node L W k _ _,
      fun hi lo ↦ trieGet_succ_node W k _ _ hi lo⟩

/-! ### 4. Main specification for `HTrie.step (buildHPlanTree ...)` -/

private theorem ldiff_zero_left (y : ℕ) : Nat.ldiff 0 y = 0 :=
  Nat.eq_of_testBit_eq fun i ↦ by
    rw [Nat.ldiff, Nat.testBit_bitwise (by decide), Nat.zero_testBit, Bool.false_and]

private theorem step_buildHPlanTree_zero_spec {L W : ℕ} (hW : 0 < W)
    {t : HTrie} (ht : TrieWF L W 0 t)
    (cms : List (ℕ × ℕ)) (hcms : ∀ p ∈ cms, p.1 < 2 ^ 0 ∧ p.2 < 2 ^ L)
    (baseMul : ℕ) (hbound : (baseMul + cms.length) * trieMass L W 0 t < 2 ^ W) :
    let t' := HTrie.step (buildHPlanTree (getBitSpecs L W) 0 cms) baseMul t
    TrieWF L W 0 t' ∧
      trieMass L W 0 t' = (baseMul + cms.length) * trieMass L W 0 t ∧
      ∀ hi < 2 ^ 0, ∀ lo < 2 ^ L,
        trieGet W 0 t' hi lo =
          baseMul * trieGet W 0 t hi lo +
            (cms.map fun cm ↦
              ∑ hi' ∈ Finset.range (2 ^ 0), ∑ lo' ∈ Finset.range (2 ^ L),
                if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
                  trieGet W 0 t hi' lo' else 0).sum := by
  rw [buildHPlanTree_zero]
  by_cases haz : allZeroPairs cms = true
  · rw [ite_t haz]
    have hazp := (allZeroPairs_iff cms).mp haz
    have hsc := HTrie.scaleCheck_spec (m := baseMul + cms.length) ht hbound
    cases t with
    | empty =>
      rw [HTrie.step_empty]
      refine ⟨TrieWF.empty 0, by simp [trieMass_zero_empty], fun hi _ lo _ ↦ by
        simp [trieGet_empty]⟩
    | leaf s =>
      rw [HTrie.step_done_leaf]
      refine ⟨hsc.1, hsc.2.1, fun hi hhi lo hlo ↦ ?_⟩
      rw [hsc.2.2 hi lo]
      have hsum_cms : (cms.map fun cm ↦
          ∑ hi' ∈ Finset.range (2 ^ 0), ∑ lo' ∈ Finset.range (2 ^ L),
            if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
              trieGet W 0 (.leaf s) hi' lo' else 0).sum =
          cms.length * trieGet W 0 (.leaf s) hi lo := by
        have hhi0 : hi = 0 := by omega
        subst hhi0
        have hmap : cms.map (fun cm ↦
            ∑ hi' ∈ Finset.range (2 ^ 0), ∑ lo' ∈ Finset.range (2 ^ L),
              if Nat.ldiff hi' cm.1 == 0 ∧ Nat.ldiff lo' cm.2 == lo then
                trieGet W 0 (.leaf s) hi' lo' else 0) =
            cms.map (fun _ ↦ trieGet W 0 (.leaf s) 0 lo) := by
          refine List.map_congr_left fun cm hmem ↦ ?_
          rcases hazp cm hmem with ⟨h1, h2⟩
          simp only [Nat.pow_zero, Finset.range_one, Finset.sum_singleton, h1, h2,
            ldiff_zero_right, beq_self_eq_true, true_and]
          rw [Finset.sum_eq_single lo]
          · simp
          · intro lo' _ hne; simp [hne]
          · intro hn; exact absurd (Finset.mem_range.mpr hlo) hn
        rw [hmap, list_sum_map_const]
      rw [hsum_cms, Nat.add_mul]
    | node z o =>
      rw [TrieWF_zero_node] at ht
      exact False.elim ht
  · have hazf : allZeroPairs cms = false := Bool.eq_false_iff.mpr haz
    rw [ite_f (by simp [hazf])]
    dsimp only
    cases t with
    | empty =>
      rw [HTrie.step_empty]
      refine ⟨TrieWF.empty 0, by simp [trieMass_zero_empty], fun hi _ lo _ ↦ by
        simp [trieGet_empty]⟩
    | leaf s =>
      rw [HTrie.step_leaf_leaf]
      dsimp only
      rw [TrieWF_zero_leaf] at ht
      rw [trieMass_zero_leaf] at hbound
      set zeros := (cms.filter (fun p ↦ p.2 == 0)).length
      set nonzerosList := cms.filter (fun p ↦ p.2 != 0)
      set nonzeros := nonzerosList.map (fun p ↦ (p.2, extractBitSpecsAux (getBitSpecs L W) p.2))
      have hlen_split : zeros + nonzerosList.length = cms.length := by
        have h := list_length_filter_add_not (fun p : ℕ × ℕ ↦ p.2 == 0) cms
        simpa [zeros, nonzerosList, bne] using h
      have hinit : (if baseMul + zeros == 0 then 0 else
          if baseMul + zeros == 1 then s else (baseMul + zeros) * s) =
          (baseMul + zeros) * s := by
        by_cases h0 : baseMul + zeros = 0
        · rw [ite_t (beq_iff_eq.mpr h0), h0, Nat.zero_mul]
        · rw [ite_f (by simp only [beq_iff_eq]; exact h0)]
          by_cases h1 : baseMul + zeros = 1
          · rw [ite_t (beq_iff_eq.mpr h1), h1, Nat.one_mul]
          · rw [ite_f (by simp only [beq_iff_eq]; exact h1)]
      rw [evalLeafGroups_eq_sum, hinit]
      have hgrp := groupLoCmsAux_sum (extractBitSpecsAux (getBitSpecs L W))
        (fun sp ↦ clearSimdBits s sp) nonzeros
        (fun x hx ↦ by
          simp only [nonzeros, List.mem_map] at hx
          rcases hx with ⟨p, _, rfl⟩
          rfl)
        [] ⟨fun _ hx ↦ by simp at hx, List.nodup_nil⟩
      simp only [List.map_nil, List.sum_nil, Nat.zero_add, nonzeros, List.map_map] at hgrp
      rw [hgrp]
      have hnz_eq : (nonzerosList.map ((fun x : ℕ × List (ℕ × ℕ) ↦ clearSimdBits s x.2) ∘
          fun p : ℕ × ℕ ↦ (p.2, extractBitSpecsAux (getBitSpecs L W) p.2))).sum =
          ((nonzerosList.map Prod.snd).map fun cm ↦
            clearSimdBits s (extractBitSpecsAux (getBitSpecs L W) cm)).sum := by
        rw [List.map_map]
        rfl
      rw [hnz_eq]
      have hnz_lt : ∀ cm ∈ nonzerosList.map Prod.snd, cm < 2 ^ L := by
        intro cm hcm
        simp only [List.mem_map, nonzerosList, List.mem_filter] at hcm
        rcases hcm with ⟨p, ⟨hp, _⟩, rfl⟩
        exact (hcms p hp).2
      have hbound_nz : ((baseMul + zeros) + (nonzerosList.map Prod.snd).length) *
          (∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo) < 2 ^ W := by
        rw [List.length_map, show baseMul + zeros + nonzerosList.length =
          baseMul + (zeros + nonzerosList.length) by omega, hlen_split]
        exact hbound
      have hsum_s : ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo < 2 ^ W := by
        have hcms_pos : 0 < cms.length := by
          cases cms with
          | nil => simp [allZeroPairs_nil] at hazf
          | cons _ _ => simp
        exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hbound
      rcases clearSimdBits_list_sum_slot hW ht hsum_s (baseMul + zeros)
          (nonzerosList.map Prod.snd) hnz_lt hbound_nz with ⟨hres_lt, hres_slot⟩
      set res := (baseMul + zeros) * s +
        ((nonzerosList.map Prod.snd).map fun cm ↦
          clearSimdBits s (extractBitSpecsAux (getBitSpecs L W) cm)).sum
      have hget_res : ∀ hi < 2 ^ 0, ∀ lo < 2 ^ L,
          trieGet W 0 (if res == 0 then .empty else .leaf res) hi lo =
            baseMul * trieGet W 0 (.leaf s) hi lo +
              (cms.map fun cm ↦
                ∑ hi' ∈ Finset.range (2 ^ 0), ∑ lo' ∈ Finset.range (2 ^ L),
                  if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
                    trieGet W 0 (.leaf s) hi' lo' else 0).sum := by
        intro hi hhi lo hlo
        have hhi0 : hi = 0 := by omega
        subst hhi0
        have hres_get : trieGet W 0 (if res == 0 then .empty else .leaf res) 0 lo =
            slotGet W res lo := by
          by_cases hr0 : res = 0
          · rw [ite_t (by simp [hr0]), trieGet_empty, hr0, slotGet_def, Nat.zero_shiftRight,
              Nat.zero_mod]
          · rw [ite_f (by simp [hr0]), trieGet_zero_leaf]
        rw [hres_get, hres_slot lo hlo, trieGet_zero_leaf, Nat.add_mul, Nat.add_assoc]
        congr 1
        have hsplit_sum : ∀ l : List (ℕ × ℕ),
            (l.map fun cm ↦ ∑ hi' ∈ Finset.range (2 ^ 0), ∑ lo' ∈ Finset.range (2 ^ L),
              if Nat.ldiff hi' cm.1 == 0 ∧ Nat.ldiff lo' cm.2 == lo then
                trieGet W 0 (.leaf s) hi' lo' else 0).sum =
            (l.filter fun p ↦ p.2 == 0).length * slotGet W s lo +
              (((l.filter fun p ↦ p.2 != 0).map Prod.snd).map fun cm ↦
                ∑ lo' ∈ Finset.range (2 ^ L),
                  if Nat.ldiff lo' cm == lo then slotGet W s lo' else 0).sum := by
          intro l
          induction l with
          | nil => simp
          | cons p rest ihl =>
            rcases p with ⟨hiCm, loCm⟩
            simp only [List.map_cons, List.sum_cons, Nat.pow_zero, Finset.range_one,
              Finset.sum_singleton, ldiff_zero_left, beq_self_eq_true, true_and,
              trieGet_zero_leaf]
            simp only [Nat.pow_zero, Finset.range_one, Finset.sum_singleton,
              ldiff_zero_left, beq_self_eq_true, true_and, trieGet_zero_leaf] at ihl
            by_cases h0 : loCm = 0
            · subst h0
              have hsingle : (∑ lo' ∈ Finset.range (2 ^ L),
                  if Nat.ldiff lo' 0 == lo then slotGet W s lo' else 0) =
                  slotGet W s lo := by
                simp only [ldiff_zero_right]
                rw [Finset.sum_eq_single lo]
                · simp
                · intro lo' _ hne; simp [hne]
                · intro hn; exact absurd (Finset.mem_range.mpr hlo) hn
              rw [hsingle, ihl, List.filter_cons, List.filter_cons]
              simp only [beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
                List.length_cons, Nat.add_mul, Nat.one_mul]
              omega
            · have hne0 : (loCm == 0) = false := by simp [h0]
              have hne1 : (loCm != 0) = true := by simp [h0]
              simp only [List.filter_cons, hne0, hne1, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.sum_cons]
              rw [ihl]
              omega
        rw [hsplit_sum cms]
      have hwf_res : TrieWF L W 0 (if res == 0 then .empty else .leaf res) := by
        by_cases hr0 : res = 0
        · rw [ite_t (by simp [hr0]), TrieWF_zero_empty]; trivial
        · rw [ite_f (by simp [hr0]), TrieWF_zero_leaf]; exact hres_lt
      have hmass_res : trieMass L W 0 (if res == 0 then .empty else .leaf res) =
          (baseMul + cms.length) * trieMass L W 0 (.leaf s) := by
        rw [trieMass_zero_leaf, trieMass_eq_sum hwf_res, Nat.pow_zero, Finset.range_one,
          Finset.sum_singleton]
        rw [Finset.sum_congr rfl fun lo hlo ↦ hget_res 0 (by decide) lo (Finset.mem_range.mp hlo)]
        rw [Finset.sum_add_distrib]
        have hbase : ∑ lo ∈ Finset.range (2 ^ L), baseMul * trieGet W 0 (.leaf s) 0 lo =
            baseMul * ∑ lo ∈ Finset.range (2 ^ L), slotGet W s lo := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun lo _ ↦ by rw [trieGet_zero_leaf]
        have hswap : ∀ (l : List (ℕ × ℕ)) (f : ℕ → ℕ × ℕ → ℕ),
            ∑ lo ∈ Finset.range (2 ^ L), (l.map (f lo)).sum =
              (l.map fun cm ↦ ∑ lo ∈ Finset.range (2 ^ L), f lo cm).sum := by
          intro l f
          induction l with
          | nil => simp
          | cons a tl ihl => simp [Finset.sum_add_distrib, ihl]
        rw [hbase, hswap cms (fun lo cm ↦
          ∑ hi' ∈ Finset.range (2 ^ 0), ∑ lo' ∈ Finset.range (2 ^ L),
            if Nat.ldiff hi' cm.1 == 0 ∧ Nat.ldiff lo' cm.2 == lo then
              trieGet W 0 (.leaf s) hi' lo' else 0)]
        have hmap : cms.map (fun cm ↦
            ∑ lo ∈ Finset.range (2 ^ L),
              ∑ hi' ∈ Finset.range (2 ^ 0), ∑ lo' ∈ Finset.range (2 ^ L),
                if Nat.ldiff hi' cm.1 == 0 ∧ Nat.ldiff lo' cm.2 == lo then
                  trieGet W 0 (.leaf s) hi' lo' else 0) =
            cms.map (fun _ ↦ ∑ lo' ∈ Finset.range (2 ^ L), slotGet W s lo') := by
          refine List.map_congr_left fun cm _ ↦ ?_
          simp only [Nat.pow_zero, Finset.range_one, Finset.sum_singleton,
            ldiff_zero_left, beq_self_eq_true, true_and, trieGet_zero_leaf]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun lo' hlo' ↦ ?_
          rw [Finset.sum_eq_single (Nat.ldiff lo' cm.2)]
          · simp
          · intro lo _ hne; simp [Ne.symm hne]
          · intro hn
            exact absurd (Finset.mem_range.mpr (ldiff_lt_two_pow (Finset.mem_range.mp hlo'))) hn
        rw [hmap, list_sum_map_const, Nat.add_mul]
      exact ⟨hwf_res, hmass_res, hget_res⟩
    | node z o =>
      rw [TrieWF_zero_node] at ht
      exact False.elim ht

private theorem step_buildHPlanTree_succ_node_spec {L W k : ℕ}
    (ih : ∀ {t : HTrie}, TrieWF L W k t →
      ∀ (cms : List (ℕ × ℕ)), (∀ p ∈ cms, p.1 < 2 ^ k ∧ p.2 < 2 ^ L) →
      ∀ (baseMul : ℕ), (baseMul + cms.length) * trieMass L W k t < 2 ^ W →
      let t' := HTrie.step (buildHPlanTree (getBitSpecs L W) k cms) baseMul t
      TrieWF L W k t' ∧
        trieMass L W k t' = (baseMul + cms.length) * trieMass L W k t ∧
        ∀ hi < 2 ^ k, ∀ lo < 2 ^ L,
          trieGet W k t' hi lo =
            baseMul * trieGet W k t hi lo +
              (cms.map fun cm ↦
                ∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
                  if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
                    trieGet W k t hi' lo' else 0).sum)
    {z o : HTrie} (hz : TrieWF L W k z) (ho : TrieWF L W k o)
    (cms : List (ℕ × ℕ)) (hcms : ∀ p ∈ cms, p.1 < 2 ^ (k + 1) ∧ p.2 < 2 ^ L)
    (baseMul : ℕ)
    (hbound : (baseMul + cms.length) * (trieMass L W k z + trieMass L W k o) < 2 ^ W) :
    let res := splitHLevelAux 0 [] [] [] cms
    let p0 := buildHPlanTree (getBitSpecs L W) k res.c0
    let plan := if res.c1.isEmpty then .node res.k0 false p0 p0 (.done 0)
      else .node res.k0 true p0 (buildHPlanTree (getBitSpecs L W) k res.c01)
        (buildHPlanTree (getBitSpecs L W) k res.c1)
    let t' := HTrie.step plan baseMul (.node z o)
    TrieWF L W (k + 1) t' ∧
      trieMass L W (k + 1) t' =
        (baseMul + cms.length) * trieMass L W (k + 1) (.node z o) ∧
      ∀ hi < 2 ^ (k + 1), ∀ lo < 2 ^ L,
        trieGet W (k + 1) t' hi lo =
          baseMul * trieGet W (k + 1) (.node z o) hi lo +
            (cms.map fun cm ↦
              ∑ hi' ∈ Finset.range (2 ^ (k + 1)), ∑ lo' ∈ Finset.range (2 ^ L),
                if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
                  trieGet W (k + 1) (.node z o) hi' lo' else 0).sum := by
  intro res p0 plan t'
  have hinv := splitHLevelAux_inv k L cms hcms 0 [] [] [] (by simp) (by simp) (by simp)
  change (∀ p ∈ res.c0, p.1 < 2 ^ k ∧ p.2 < 2 ^ L) ∧
    (∀ p ∈ res.c1, p.1 < 2 ^ k ∧ p.2 < 2 ^ L) ∧
    (∀ p ∈ res.c01, p.1 < 2 ^ k ∧ p.2 < 2 ^ L) ∧
    (res.k0 + res.c0.length + res.c1.length = 0 + 0 + 0 + cms.length) ∧
    (res.k0 + res.c01.length = 0 + 0 + cms.length) ∧
    (List.isEmpty ([] : List (ℕ × ℕ)) = true → ([] : List (ℕ × ℕ)) = [] →
      res.c1.isEmpty = true → res.c0 = res.c01) at hinv
  rcases hinv with ⟨hc0_lt, hc1_lt, hc01_lt, hlen01, hlen01', heq_empty⟩
  set nb := baseMul + res.k0
  set p01 := buildHPlanTree (getBitSpecs L W) k res.c01
  set p1 := buildHPlanTree (getBitSpecs L W) k res.c1
  have hle_o : nb + res.c0.length ≤ baseMul + cms.length := by omega
  have hle_z : nb + res.c01.length ≤ baseMul + cms.length := by omega
  have hle_o1 : 0 + res.c1.length ≤ baseMul + cms.length := by omega
  have hbound_o : (nb + res.c0.length) * trieMass L W k o < 2 ^ W :=
    lt_of_le_of_lt (Nat.mul_le_mul hle_o (Nat.le_add_left _ _)) hbound
  have hbound_z : (nb + res.c01.length) * trieMass L W k z < 2 ^ W :=
    lt_of_le_of_lt (Nat.mul_le_mul hle_z (Nat.le_add_right _ _)) hbound
  have hbound_o1 : (0 + res.c1.length) * trieMass L W k o < 2 ^ W :=
    lt_of_le_of_lt (Nat.mul_le_mul hle_o1 (Nat.le_add_left _ _)) hbound
  rcases ih ho res.c0 hc0_lt nb hbound_o with ⟨ho_wf, ho_mass, ho_get⟩
  rcases ih hz res.c01 hc01_lt nb hbound_z with ⟨hz0_wf, hz0_mass, hz0_get⟩
  rcases ih ho res.c1 hc1_lt 0 hbound_o1 with ⟨ho1_wf, ho1_mass, ho1_get⟩
  set oPart := HTrie.step p0 nb o
  set zPart := if res.c1.isEmpty then HTrie.step p0 nb z
    else (HTrie.step p01 nb z).merge (HTrie.step p1 0 o)
  have hstep_eq : t' = mkNode zPart oPart := by
    change HTrie.step plan baseMul (.node z o) = _
    by_cases hc1e : res.c1.isEmpty = true
    · have hplan : plan = .node res.k0 false p0 p0 (.done 0) := by
        dsimp only [plan]; rw [ite_t hc1e]
      have hzPart : zPart = HTrie.step p0 nb z := by
        dsimp only [zPart]; rw [ite_t hc1e]
      rw [hplan, HTrie.step_node_node, hzPart]
      rfl
    · have hplan : plan = .node res.k0 true p0 p01 p1 := by
        dsimp only [plan]; rw [ite_f hc1e]
      have hzPart : zPart = (HTrie.step p01 nb z).merge (HTrie.step p1 0 o) := by
        dsimp only [zPart]; rw [ite_f hc1e]
      rw [hplan, HTrie.step_node_node, hzPart]
      rfl
  rw [hstep_eq]
  have hz_spec : TrieWF L W k zPart ∧
      trieMass L W k zPart =
        (nb + res.c01.length) * trieMass L W k z + res.c1.length * trieMass L W k o ∧
      ∀ hi < 2 ^ k, ∀ lo < 2 ^ L,
        trieGet W k zPart hi lo =
          nb * trieGet W k z hi lo +
            (res.c01.map (cmSum k L (trieGet W k z) hi lo)).sum +
            (res.c1.map (cmSum k L (trieGet W k o) hi lo)).sum := by
    by_cases hc1e : res.c1.isEmpty = true
    · have hc1_nil : res.c1 = [] := List.isEmpty_iff.mp hc1e
      have hc0_eq : res.c0 = res.c01 := heq_empty rfl rfl hc1e
      have hz_eq : zPart = HTrie.step p01 nb z := by
        dsimp only [zPart, p0, p01]
        rw [ite_t hc1e, hc0_eq]
      rw [hz_eq]
      refine ⟨hz0_wf, ?_, fun hi hhi lo hlo ↦ ?_⟩
      · rw [hz0_mass, hc1_nil]
        simp
      · rw [hz0_get hi hhi lo hlo, hc1_nil]
        simp only [List.map_nil, List.sum_nil, Nat.add_zero]
        rfl
    · have hz_eq : zPart = (HTrie.step p01 nb z).merge (HTrie.step p1 0 o) := by
        dsimp only [zPart]; rw [ite_f hc1e]
      rw [hz_eq]
      have hmerge_bound : trieMass L W k (HTrie.step p01 nb z) +
          trieMass L W k (HTrie.step p1 0 o) < 2 ^ W := by
        rw [hz0_mass, ho1_mass, Nat.zero_add]
        have h1 : (nb + res.c01.length) * trieMass L W k z =
            (baseMul + cms.length) * trieMass L W k z := by
          congr 1; omega
        have h2 : res.c1.length * trieMass L W k o ≤
            (baseMul + cms.length) * trieMass L W k o :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_add] at hbound
        omega
      rcases HTrie.merge_spec hz0_wf ho1_wf hmerge_bound with ⟨hm_wf, hm_mass, hm_get⟩
      refine ⟨hm_wf, ?_, fun hi hhi lo hlo ↦ ?_⟩
      · rw [hm_mass, hz0_mass, ho1_mass, Nat.zero_add]
      · rw [hm_get hi lo, hz0_get hi hhi lo hlo, ho1_get hi hhi lo hlo, Nat.zero_mul,
          Nat.zero_add]
        rfl
  rcases hz_spec with ⟨hz_wf, hz_mass, hz_get⟩
  rcases mkNode_spec hz_wf ho_wf with ⟨ht'_wf, ht'_mass, ht'_get⟩
  refine ⟨ht'_wf, ?_, fun hi hhi lo hlo ↦ ?_⟩
  · rw [ht'_mass, hz_mass, ho_mass, trieMass_succ_node]
    have h1 : nb + res.c01.length = baseMul + cms.length := by omega
    have h2 : res.c1.length + (nb + res.c0.length) = baseMul + cms.length := by omega
    calc (nb + res.c01.length) * trieMass L W k z + res.c1.length * trieMass L W k o +
          (nb + res.c0.length) * trieMass L W k o
        = (nb + res.c01.length) * trieMass L W k z +
            (res.c1.length + (nb + res.c0.length)) * trieMass L W k o := by ring
      _ = (baseMul + cms.length) * (trieMass L W k z + trieMass L W k o) := by
          rw [h1, h2, Nat.mul_add]
  · rw [ht'_get hi lo, trieGet_succ_node]
    have hq : hi / 2 < 2 ^ k := by rw [Nat.pow_succ'] at hhi; omega
    have hsplit_cm (cm : ℕ × ℕ) :
        (∑ hi' ∈ Finset.range (2 ^ (k + 1)), ∑ lo' ∈ Finset.range (2 ^ L),
          if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
            trieGet W (k + 1) (.node z o) hi' lo' else 0) =
        (∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
          if Nat.ldiff (2 * hi') cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
            trieGet W k z hi' lo' else 0) +
        (∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
          if Nat.ldiff (2 * hi' + 1) cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
            trieGet W k o hi' lo' else 0) := by
      rw [sum_range_two_pow_succ]
      congr 1
      · refine Finset.sum_congr rfl fun hi' _ ↦ Finset.sum_congr rfl fun lo' _ ↦ ?_
        have hget_z : trieGet W (k + 1) (.node z o) (2 * hi') lo' = trieGet W k z hi' lo' := by
          rw [trieGet_succ_node, ite_t (by simp only [beq_iff_eq]; omega),
            Nat.mul_div_right _ (by decide)]
        rw [hget_z]
      · refine Finset.sum_congr rfl fun hi' _ ↦ Finset.sum_congr rfl fun lo' _ ↦ ?_
        have hget_o : trieGet W (k + 1) (.node z o) (2 * hi' + 1) lo' = trieGet W k o hi' lo' := by
          rw [trieGet_succ_node, ite_f (by simp only [beq_iff_eq]; omega),
            show (2 * hi' + 1) / 2 = hi' by omega]
        rw [hget_o]
    rcases Nat.mod_two_eq_zero_or_one hi with heven | hodd
    · rw [ite_t (by simp [heven]), ite_t (by simp [heven]), hz_get (hi / 2) hq lo hlo]
      have hspec := splitHLevelAux_even_spec k L (trieGet W k z) (trieGet W k o)
        hhi hlo heven cms
      have hmap : cms.map (fun cm ↦
          ∑ hi' ∈ Finset.range (2 ^ (k + 1)), ∑ lo' ∈ Finset.range (2 ^ L),
            if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
              trieGet W (k + 1) (.node z o) hi' lo' else 0) =
          cms.map (fun cm ↦
            (∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
              if Nat.ldiff (2 * hi') cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
                trieGet W k z hi' lo' else 0) +
            (∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
              if Nat.ldiff (2 * hi' + 1) cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
                trieGet W k o hi' lo' else 0)) :=
        List.map_congr_left fun cm _ ↦ hsplit_cm cm
      rw [hmap, ← hspec]
      dsimp only [nb]
      ring
    · rw [ite_f (by simp [hodd]), ite_f (by simp [hodd]), ho_get (hi / 2) hq lo hlo]
      have hspec := splitHLevelAux_odd_spec k L (trieGet W k o) hhi hlo hodd cms
      have hmap : cms.map (fun cm ↦
          ∑ hi' ∈ Finset.range (2 ^ (k + 1)), ∑ lo' ∈ Finset.range (2 ^ L),
            if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
              trieGet W (k + 1) (.node z o) hi' lo' else 0) =
          cms.map (fun cm ↦
            ∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
              if Nat.ldiff (2 * hi' + 1) cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
                trieGet W k o hi' lo' else 0) := by
        refine List.map_congr_left fun cm _ ↦ ?_
        rw [hsplit_cm cm]
        have hzero : (∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
            if Nat.ldiff (2 * hi') cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
              trieGet W k z hi' lo' else 0) = 0 := by
          refine Finset.sum_eq_zero fun hi' _ ↦ Finset.sum_eq_zero fun lo' _ ↦ ?_
          split_ifs with h
          · rcases h with ⟨h1', _⟩
            rw [beq_iff_eq, ldiff_eq_iff_div_mod] at h1'
            have h2 : (2 * hi') % 2 = 0 := Nat.mul_mod_right 2 hi'
            rw [h2, hodd] at h1'
            simp at h1'
          · rfl
        rw [hzero, Nat.zero_add]
      rw [hmap, ← hspec]
      change (baseMul + res.k0) * trieGet W k o (hi / 2) lo +
          (res.c0.map (cmSum k L (trieGet W k o) (hi / 2) lo)).sum =
        baseMul * trieGet W k o (hi / 2) lo +
          (res.k0 * trieGet W k o (hi / 2) lo +
            (res.c0.map (cmSum k L (trieGet W k o) (hi / 2) lo)).sum)
      ring

/-- Main specification theorem for `HTrie.step (buildHPlanTree (getBitSpecs L W) k cms) baseMul t`:
preserves `TrieWF`, updates total mass to `(baseMul + cms.length) * trieMass L W k t`, and
computes the exact cleared-mask transition sum at every `(hi, lo)` entry. -/
theorem HTrie.step_buildHPlanTree_spec {L W k : ℕ} (hW : 0 < W)
    {t : HTrie} (ht : TrieWF L W k t)
    (cms : List (ℕ × ℕ)) (hcms : ∀ p ∈ cms, p.1 < 2 ^ k ∧ p.2 < 2 ^ L)
    (baseMul : ℕ) (hbound : (baseMul + cms.length) * trieMass L W k t < 2 ^ W) :
    let t' := HTrie.step (buildHPlanTree (getBitSpecs L W) k cms) baseMul t
    TrieWF L W k t' ∧
      trieMass L W k t' = (baseMul + cms.length) * trieMass L W k t ∧
      ∀ hi < 2 ^ k, ∀ lo < 2 ^ L,
        trieGet W k t' hi lo =
          baseMul * trieGet W k t hi lo +
            (cms.map fun cm ↦
              ∑ hi' ∈ Finset.range (2 ^ k), ∑ lo' ∈ Finset.range (2 ^ L),
                if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
                  trieGet W k t hi' lo' else 0).sum := by
  induction k generalizing t cms baseMul with
  | zero => exact step_buildHPlanTree_zero_spec hW ht cms hcms baseMul hbound
  | succ k ih =>
    rw [buildHPlanTree_succ]
    by_cases haz : allZeroPairs cms = true
    · rw [ite_t haz]
      have hazp := (allZeroPairs_iff cms).mp haz
      cases t with
      | empty =>
        rw [HTrie.step_empty]
        refine ⟨TrieWF.empty (k + 1), by simp [trieMass_succ_empty], fun hi _ lo _ ↦ by
          simp [trieGet_empty]⟩
      | leaf s =>
        rw [TrieWF_succ_leaf] at ht
        exact False.elim ht
      | node z o =>
        rw [HTrie.step_done_node]
        have hsc := HTrie.scaleCheck_spec (m := baseMul + cms.length) ht hbound
        refine ⟨hsc.1, hsc.2.1, fun hi hhi lo hlo ↦ ?_⟩
        rw [hsc.2.2 hi lo]
        have hsum_cms : (cms.map fun cm ↦
            ∑ hi' ∈ Finset.range (2 ^ (k + 1)), ∑ lo' ∈ Finset.range (2 ^ L),
              if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
                trieGet W (k + 1) (.node z o) hi' lo' else 0).sum =
            cms.length * trieGet W (k + 1) (.node z o) hi lo := by
          have hmap : cms.map (fun cm ↦
              ∑ hi' ∈ Finset.range (2 ^ (k + 1)), ∑ lo' ∈ Finset.range (2 ^ L),
                if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
                  trieGet W (k + 1) (.node z o) hi' lo' else 0) =
              cms.map (fun _ ↦ trieGet W (k + 1) (.node z o) hi lo) := by
            refine List.map_congr_left fun cm hmem ↦ ?_
            rcases hazp cm hmem with ⟨h1, h2⟩
            have hcm : (∑ hi' ∈ Finset.range (2 ^ (k + 1)), ∑ lo' ∈ Finset.range (2 ^ L),
                if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
                  trieGet W (k + 1) (.node z o) hi' lo' else 0) =
                cmSum (k + 1) L (trieGet W (k + 1) (.node z o)) hi lo (0, 0) := by
              simp only [cmSum, h1, h2]
            rw [hcm, cmSum_zero (k + 1) L _ hhi hlo]
          rw [hmap, list_sum_map_const]
        rw [hsum_cms, Nat.add_mul]
    · have hazf : allZeroPairs cms = false := Bool.eq_false_iff.mpr haz
      rw [ite_f (by simp [hazf])]
      dsimp only
      cases t with
      | empty =>
        rw [HTrie.step_empty]
        refine ⟨TrieWF.empty (k + 1), by simp [trieMass_succ_empty], fun hi _ lo _ ↦ by
          simp [trieGet_empty]⟩
      | leaf s =>
        rw [TrieWF_succ_leaf] at ht
        exact False.elim ht
      | node z o =>
        rw [TrieWF_succ_node] at ht
        rw [trieMass_succ_node] at hbound
        exact step_buildHPlanTree_succ_node_spec ih ht.1 ht.2 cms hcms baseMul hbound

end

end Papers.arxiv_2311_06873
