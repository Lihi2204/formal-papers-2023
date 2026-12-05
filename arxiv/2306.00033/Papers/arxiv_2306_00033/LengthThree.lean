module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, Pengfei Guo, "Sign-Balanced
   Pattern-Avoiding Permutation Classes", arXiv:2306.00033 (v1), https://arxiv.org/abs/2306.00033.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2306_00033.Preliminaries

/-!
# Length-Three Sign-Balanced Pattern-Avoiding Permutation Classes

Complete classification of sign-balanced permutation classes avoiding patterns of length `3`,
together with the Simion–Schmidt cardinality and explicit element classification for 4-element
subsets of $S_3$, from Sections 1, 2, and 3 of Junyao Pan and Pengfei Guo, *Sign-Balanced
Pattern-Avoiding Permutation Classes* (`arXiv:2306.00033v1`), formalized in Lean with standard
axioms.

## Main declarations

- **Simion–Schmidt generators/candidates**: `permSwapFirst`, `permSwapLast`, `permRevSwapLast`,
  `simionSchmidtCandidates`, `mem_simionSchmidtCandidates_iff`.
- **Four-pattern avoidance**: `avoidsAllFinset_perm123_perm321_eq_empty_of_five_le`,
  `card_avoidsAllFinset_eq_zero_of_perm123_perm321_subset`,
  `card_avoidsAllFinset_three_of_card_four`, `avoidsAllFinset_four_perm123_perm321_perm132_perm213`,
  `avoidsAllFinset_four_perm123_perm321_perm231_perm312`,
  `card_avoidsAllFinset_four_eq_zero_of_perm123_perm321_subset`,
  `avoidsAllFinset_perm132_perm213_perm231_perm312`,
  `avoidsAllFinset_perm132_perm213_perm312_perm321`,
  `avoidsAllFinset_perm213_perm231_perm312_perm321`,
  `card_avoidsAllFinset_eq_two_of_not_perm123_perm321_subset`,
  `avoidsAllFinset_subset_simionSchmidtCandidates`, and `avoidsPermFinset` counterparts.
- **Sign-balanced pairs**: `avoidsAllFinset_succ_perm132_perm231`,
  `isSignBalanced_avoidsAllFinset_perm132_perm231`,
  `isSignBalanced_avoidsAllFinset_perm123_perm213`,
  `avoidsAllFinset_four_perm123_perm321_inter_alternating`,
  `avoidsAllFinset_four_perm123_perm321_sdiff_alternating`,
  `isSignBalanced_avoidsAllFinset_perm123_perm321`, and orbit/`avoidsPermFinset` counterparts.
- **Classifications**: `exceptionalLengthThreePerms`, `exceptionalLengthThreePatterns`,
  `not_isSignBalanced_avoidsAllFinset_exceptional_of_even`,
  `forall_isSignBalanced_avoidsAllFinset_card_four_iff`,
  `forall_isSignBalanced_avoidsPermFinset_card_four_iff`,
  `forall_isSignBalanced_avoidsPermFinset_iff`, `forall_isSignBalanced_avoidsPermFinset_list_iff`,
  `forall_isSignBalanced_avoidsPermFinset_four_iff`,
  `forall_isSignBalanced_avoidsAllFinset_length_three_iff`,
  `exists_nonempty_signBalanced_avoidsAllFinset`.

## Source correspondence (`main.tex`, `arXiv:2306.00033v1`)

- `\label{pan1-1}` (Question 1.1, lines 101–103): `exists_nonempty_signBalanced_avoidsAllFinset`,
  `exists_nonempty_lengthThree_signBalanced_avoidsPermFinset`.
- `\label{pan1-2}` (Theorem 1.2, lines 107–109, 255–259):
  `forall_isSignBalanced_avoidsPermFinset_iff`, `forall_isSignBalanced_avoidsPermFinset_list_iff`,
  `forall_isSignBalanced_avoidsAllFinset_length_three_iff`.
- `\label{pan2-666}` (Lemma 2.7, lines 182–189): `simionSchmidtCandidates`, Part (a), Part (b).
- `\label{pan3-2}` (Prop. 3.1, lines 203–213): `isSignBalanced_avoidsAllFinset_perm132_perm231`.
- `\label{pan3-4}` (Prop. 3.2, lines 216–224): `isSignBalanced_avoidsAllFinset_perm123_perm213`.
- `\label{pan3-5}` (Prop. 3.3, lines 227–232): `isSignBalanced_avoidsAllFinset_perm123_perm321`.
- `\label{pan3-6}` (Prop. 3.4, lines 238–253):
  `forall_isSignBalanced_avoidsAllFinset_card_four_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00033

open Finset
open PatternPerm (perm123 perm132 perm213 perm231 perm312 perm321
  perm2143 perm2413 perm3142 perm3412 permsOfSize ofPerm ofPerm_perm ofPerm_injective
  mem_permsOfSize card_permsOfSize eq_of_size_eq_three permsOfSize_three_eq)

/-! ### 1. Maximum-Deletion Helpers and Length-3 Bridge Lemmas -/

section Helpers

private lemma three_pos : 0 < 3 := by decide
private lemma perm_eq_one_of_le_one {n : ℕ} (hn : n ≤ 1) (π : Equiv.Perm (Fin n)) : π = 1 := by
  ext i; have := i.isLt; have := (π i).isLt; dsimp; omega
private lemma avoidsAllFinset_eq_pair_of_le_one {n : ℕ} (hn : n ≤ 1) {R : Finset PatternPerm}
    (hR : ∀ σ ∈ R, 2 ≤ σ.size) (a : Equiv.Perm (Fin n)) : avoidsAllFinset n R = {1, a} := by
  rw [avoidsAllFinset_of_lt fun σ hσ ↦ by have := hR σ hσ; omega]
  ext π; simp [perm_eq_one_of_le_one hn π, perm_eq_one_of_le_one hn a]
private lemma avoidsAllFinset_two_of_subset_three {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) : avoidsAllFinset 2 R = Finset.univ :=
  avoidsAllFinset_of_lt fun σ hσ ↦ by rw [mem_permsOfSize.mp (hR hσ)]; omega

private lemma deleteMax_avoidsPattern {n : ℕ} {μ : Equiv.Perm (Fin (n + 1))} {σ : PatternPerm}
    (hμ : μ.AvoidsPattern σ) : (Equiv.Perm.deleteMax μ).AvoidsPattern σ := by
  rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding] at hμ ⊢
  rintro ⟨e, hiso⟩; let m := μ.symm (Fin.last n)
  refine hμ ⟨e.trans (Fin.succAboveOrderEmb m), (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
  change μ (m.succAbove (e a)) < μ (m.succAbove (e b)) ↔ σ.perm a < σ.perm b
  rw [← Equiv.Perm.castSucc_deleteMax, ← Equiv.Perm.castSucc_deleteMax,
    Fin.castSucc_lt_castSucc_iff]
  exact (isOrderIsomorphic_def _ _).mp hiso a b

private lemma mem_avoidsAllFinset_of_insertMax {n : ℕ} {π : Equiv.Perm (Fin n)}
    {i : Fin (n + 1)} {R : Finset PatternPerm}
    (h : Equiv.Perm.insertMax π i ∈ avoidsAllFinset (n + 1) R) : π ∈ avoidsAllFinset n R :=
  mem_avoidsAllFinset.mpr fun σ hσ ↦ by
    simpa only [Equiv.Perm.deleteMax_insertMax] using
      deleteMax_avoidsPattern ((mem_avoidsAllFinset.mp h) σ hσ)

private lemma lift_triple_insertMax {k : ℕ} (π : Equiv.Perm (Fin k)) {i a b c : Fin (k + 1)}
    (hab : a < b) (hbc : b < c) (hai : a ≠ i) (hbi : b ≠ i) (hci : c ≠ i) :
    ∃ a' b' c' : Fin k, a' < b' ∧ b' < c' ∧
      Equiv.Perm.insertMax π i a = (π a').castSucc ∧
      Equiv.Perm.insertMax π i b = (π b').castSucc ∧
      Equiv.Perm.insertMax π i c = (π c').castSucc := by
  obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hai; obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbi
  obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hci
  exact ⟨a', b', c', Fin.succAbove_lt_succAbove_iff.mp hab,
    Fin.succAbove_lt_succAbove_iff.mp hbc, by simp, by simp, by simp⟩

private lemma not_avoids_insertMax_last_perm213 {k : ℕ} {π : Equiv.Perm (Fin k)} {u v : Fin k}
    (huv : u < v) (hvu : π v < π u) :
    ¬ (Equiv.Perm.insertMax π (Fin.last k)).AvoidsPattern perm213 := by
  rw [Equiv.Perm.avoidsPattern_perm213_iff]; push Not
  refine ⟨(Fin.last k).succAbove u, (Fin.last k).succAbove v, Fin.last k,
    Fin.succAbove_lt_succAbove_iff.mpr huv,
    by rw [Fin.succAbove_last]; exact Fin.castSucc_lt_last v, ?_⟩
  rw [Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_succAbove,
    Equiv.Perm.insertMax_apply_self]
  exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hvu, Fin.castSucc_lt_last (π u)⟩

private lemma permComplement_permReverse {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permComplement (permReverse π) = permReverse (permComplement π) := by
  rw [permComplement_def, permReverse_def, permReverse_def, permComplement_def, mul_assoc]
private lemma image_pair_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (a b : α) :
    ({a, b} : Finset α).image f = {f a, f b} := by ext y; simp
private lemma image_ofPerm_three_subset_and_card (S : Finset (Equiv.Perm (Fin 3))) :
    S.image (ofPerm three_pos) ⊆ permsOfSize 3 ∧ (S.image (ofPerm three_pos)).card = S.card :=
  ⟨fun σ hσ ↦ by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hσ; exact mem_permsOfSize.mpr rfl,
   Finset.card_image_of_injective _ (ofPerm_injective three_pos)⟩

private lemma image_ofPerm_three_surj {R : Finset PatternPerm} (hR : R ⊆ permsOfSize 3) :
    ∃ S : Finset (Equiv.Perm (Fin 3)), R = S.image (ofPerm three_pos) ∧ S.card = R.card := by
  let S : Finset (Equiv.Perm (Fin 3)) := Finset.univ.filter fun τ ↦ ofPerm three_pos τ ∈ R
  have heq : R = S.image (ofPerm three_pos) := by
    ext σ; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hσ ↦ ?_, fun ⟨τ, hτ, hστ⟩ ↦ hστ ▸ hτ⟩
    have hsz : σ.size = 3 := mem_permsOfSize.mp (hR hσ)
    let τ : Equiv.Perm (Fin 3) := PatternPerm.sizeEquiv 3 three_pos ⟨σ, hsz⟩
    have hτ : ofPerm three_pos τ = σ :=
      congrArg Subtype.val ((PatternPerm.sizeEquiv 3 three_pos).symm_apply_apply ⟨σ, hsz⟩)
    exact ⟨τ, hτ.symm ▸ hσ, hτ⟩
  exact ⟨S, heq, by rw [heq, Finset.card_image_of_injective _ (ofPerm_injective _)]⟩

private lemma patternFinsetComplement_subset_and_card {R : Finset PatternPerm} {k : ℕ}
    (hR : R ⊆ permsOfSize k) :
    patternFinsetComplement R ⊆ permsOfSize k ∧ (patternFinsetComplement R).card = R.card :=
  ⟨fun σ hσ ↦ mem_permsOfSize.mpr
      (PatternPerm.size_complement σ ▸ mem_permsOfSize.mp (hR (mem_patternFinsetComplement.mp hσ))),
   by rw [patternFinsetComplement_def, Finset.card_image_of_injective _
        (Function.Involutive.injective PatternPerm.complement_complement)]⟩

private lemma one_avoids_nonincreasing {n : ℕ} :
    (1 : Equiv.Perm (Fin n)) ∈ avoidsAllFinset n {perm132, perm213, perm231, perm312, perm321} := by
  rw [mem_avoidsAllFinset]; intro σ hσ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl
  · rw [Equiv.Perm.avoidsPattern_perm132_iff]; intro a b c _ hbc ⟨_, hcb⟩; exact lt_asymm hbc hcb
  · rw [Equiv.Perm.avoidsPattern_perm213_iff]; intro a b c hab _ ⟨hba, _⟩; exact lt_asymm hab hba
  · rw [Equiv.Perm.avoidsPattern_perm231_iff]; intro a b c hab hbc ⟨hca, _⟩
    exact lt_asymm (hab.trans hbc) hca
  · rw [Equiv.Perm.avoidsPattern_perm312_iff]; intro a b c hab hbc ⟨_, hca⟩
    exact lt_asymm (hab.trans hbc) hca
  · rw [Equiv.Perm.avoidsPattern_perm321_iff]; intro a b c hab _ ⟨_, hba⟩; exact lt_asymm hab hba

private lemma eq_zero_or_eq_last_of_avoids_perm132_perm231 {k : ℕ} {μ : Equiv.Perm (Fin (k + 1))}
    {i : Fin (k + 1)} (hi : μ i = Fin.last k) (h132 : μ.AvoidsPattern perm132)
    (h231 : μ.AvoidsPattern perm231) : i = 0 ∨ i = Fin.last k := by
  by_contra h; push Not at h; obtain ⟨hi0, hil⟩ := h
  have h0i : (0 : Fin (k + 1)) < i := Fin.pos_iff_ne_zero.mpr hi0
  have hil' : i < Fin.last k := Fin.lt_last_iff_ne_last.mpr hil
  have h0_lt : μ 0 < μ i := by
    rw [hi]
    exact lt_of_le_of_ne (Fin.le_last _) (fun heq ↦ hi0.symm (μ.injective (heq.trans hi.symm)))
  have hl_lt : μ (Fin.last k) < μ i := by
    rw [hi]
    exact lt_of_le_of_ne (Fin.le_last _) (fun heq ↦ hil.symm (μ.injective (heq.trans hi.symm)))
  rcases lt_or_gt_of_ne (μ.injective.ne (h0i.trans hil').ne) with hlt | hgt
  · exact (Equiv.Perm.avoidsPattern_perm132_iff μ).mp h132 0 i (Fin.last k) h0i hil' ⟨hlt, hl_lt⟩
  · exact (Equiv.Perm.avoidsPattern_perm231_iff μ).mp h231 0 i (Fin.last k) h0i hil' ⟨hgt, h0_lt⟩

private lemma val_ge_sub_one_of_avoids_perm312_perm321 {k : ℕ} {μ : Equiv.Perm (Fin (k + 1))}
    {i : Fin (k + 1)} (hi : μ i = Fin.last k) (h312 : μ.AvoidsPattern perm312)
    (h321 : μ.AvoidsPattern perm321) : k - 1 ≤ i.val := by
  by_contra hlt; push Not at hlt
  let b : Fin (k + 1) := ⟨i.val + 1, by omega⟩; let c : Fin (k + 1) := Fin.last k
  have hib : i < b := Fin.lt_def.mpr (by dsimp [b]; omega)
  have hbc : b < c := Fin.lt_def.mpr (by dsimp [b, c]; omega)
  have hbi : μ b < μ i := by
    rw [hi]; exact lt_of_le_of_ne (Fin.le_last _) (fun h ↦ hib.ne' (μ.injective (h.trans hi.symm)))
  have hci : μ c < μ i := by
    rw [hi]; exact lt_of_le_of_ne (Fin.le_last _)
      (fun h ↦ (hib.trans hbc).ne' (μ.injective (h.trans hi.symm)))
  rcases lt_or_gt_of_ne (μ.injective.ne hbc.ne) with hbc' | hcb'
  · exact (Equiv.Perm.avoidsPattern_perm312_iff μ).mp h312 i b c hib hbc ⟨hbc', hci⟩
  · exact (Equiv.Perm.avoidsPattern_perm321_iff μ).mp h321 i b c hib hbc ⟨hcb', hbi⟩

private lemma insertMax_one_last (k : ℕ) :
    Equiv.Perm.insertMax (1 : Equiv.Perm (Fin k)) (Fin.last k) = 1 := by
  apply Equiv.Perm.ext; intro x; refine Fin.succAboveCases (Fin.last k) ?_ (fun y ↦ ?_) x
  · rw [Equiv.Perm.insertMax_apply_self, Equiv.Perm.one_apply]
  · rw [Equiv.Perm.insertMax_apply_succAbove, Fin.succAbove_last, Equiv.Perm.one_apply,
      Equiv.Perm.one_apply]
private lemma insertMax_revPerm_zero (k : ℕ) :
    Equiv.Perm.insertMax (Fin.revPerm : Equiv.Perm (Fin k)) 0 = Fin.revPerm := by
  apply Equiv.Perm.ext; intro x; refine Fin.succAboveCases 0 ?_ (fun y ↦ ?_) x
  · rw [Equiv.Perm.insertMax_apply_self, Fin.revPerm_apply, Fin.rev_zero]
  · rw [Equiv.Perm.insertMax_apply_succAbove, Fin.zero_succAbove, Fin.revPerm_apply,
      Fin.revPerm_apply]
    exact Fin.ext (by simp)
private lemma one_ne_revPerm {n : ℕ} (hn : 2 ≤ n) :
    (1 : Equiv.Perm (Fin n)) ≠ Fin.revPerm := fun h ↦ by
  have h0 := congrArg Fin.val (DFunLike.congr_fun h ⟨0, by omega⟩)
  simp only [Equiv.Perm.one_apply, Fin.revPerm_apply, Fin.val_rev] at h0; omega
private lemma one_ne_finRotate {n : ℕ} (hn : 2 ≤ n) :
    (1 : Equiv.Perm (Fin n)) ≠ finRotate n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro h; have h0 := congrArg Fin.val (DFunLike.congr_fun h 0)
  rw [Equiv.Perm.one_apply, finRotate_apply_zero] at h0; simp at h0
private lemma isSignBalanced_pair_one_of_sign_neg_one {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hne : 1 ≠ π) (hsign : Equiv.Perm.sign π = -1) :
    IsSignBalanced ({1, π} : Finset (Equiv.Perm (Fin n))) := by
  rw [isSignBalanced_iff_sum_sign_eq_zero, Finset.sum_pair hne, map_one, hsign]; decide
end Helpers

/-! ### 2. Simion–Schmidt Four-Pattern Classification -/

section SimionSchmidtFourPatterns

/-- The permutation $2134\cdots n \in S_n$ exchanging the first two positions when `2 ≤ n`
(and equal to `1` for `n < 2`). -/
def permSwapFirst (n : ℕ) : Equiv.Perm (Fin n) :=
  if h : 2 ≤ n then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else 1
theorem permSwapFirst_def (n : ℕ) :
    permSwapFirst n =
      if h : 2 ≤ n then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else (1 : Equiv.Perm (Fin n)) := rfl
/-- Explicit transposition formula for `permSwapFirst n` when `2 ≤ n`. -/
theorem permSwapFirst_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    permSwapFirst n = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := dite_eq_left hn
/-- For `2 ≤ n`, `permSwapFirst n` is distinct from the identity permutation. -/
theorem one_ne_permSwapFirst {n : ℕ} (hn : 2 ≤ n) :
    (1 : Equiv.Perm (Fin n)) ≠ permSwapFirst n := by
  rw [permSwapFirst_of_two_le hn]; intro h
  have h0 := congrArg Fin.val (DFunLike.congr_fun h ⟨0, by omega⟩)
  rw [Equiv.Perm.one_apply, Equiv.swap_apply_left] at h0; simp at h0
/-- For `2 ≤ n`, `permSwapFirst n` is an odd permutation (`sign = -1`). -/
theorem sign_permSwapFirst {n : ℕ} (hn : 2 ≤ n) :
    Equiv.Perm.sign (permSwapFirst n) = -1 := by
  rw [permSwapFirst_of_two_le hn]
  exact Equiv.Perm.sign_swap (fun h ↦ by have := congrArg Fin.val h; simp at this)

/-- The permutation $12\cdots(n-2)n(n-1) \in S_n$ exchanging the last two positions when `2 ≤ n`
(and equal to `1` for `n < 2`). -/
def permSwapLast (n : ℕ) : Equiv.Perm (Fin n) :=
  if h : 2 ≤ n then Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ else 1
theorem permSwapLast_def (n : ℕ) :
    permSwapLast n =
      if h : 2 ≤ n then Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
      else (1 : Equiv.Perm (Fin n)) := rfl
/-- Explicit transposition formula for `permSwapLast n` when `2 ≤ n`. -/
theorem permSwapLast_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    permSwapLast n = Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ := dite_eq_left hn
/-- For `2 ≤ n`, `permSwapLast n` is distinct from the identity permutation. -/
theorem one_ne_permSwapLast {n : ℕ} (hn : 2 ≤ n) :
    (1 : Equiv.Perm (Fin n)) ≠ permSwapLast n := by
  rw [permSwapLast_of_two_le hn]; intro h
  have h0 := congrArg Fin.val (DFunLike.congr_fun h ⟨n - 2, by omega⟩)
  rw [Equiv.Perm.one_apply, Equiv.swap_apply_left] at h0; dsimp at h0; omega
/-- For `2 ≤ n`, `permSwapLast n` is an odd permutation (`sign = -1`). -/
theorem sign_permSwapLast {n : ℕ} (hn : 2 ≤ n) :
    Equiv.Perm.sign (permSwapLast n) = -1 := by
  rw [permSwapLast_of_two_le hn]
  exact Equiv.Perm.sign_swap (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)

/-- The permutation $n(n-1)\cdots 312 \in S_n$, defined as `permComplement (permSwapLast n)`.
For `2 ≤ n`, its complement is `permSwapLast n` and its reversal is `permSwapFirst n`. -/
def permRevSwapLast (n : ℕ) : Equiv.Perm (Fin n) := permComplement (permSwapLast n)
theorem permRevSwapLast_def (n : ℕ) : permRevSwapLast n = permComplement (permSwapLast n) := rfl
/-- Explicit complement-of-transposition formula for `permRevSwapLast n` when `2 ≤ n`. -/
theorem permRevSwapLast_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    permRevSwapLast n = permComplement (Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩) := by
  rw [permRevSwapLast_def, permSwapLast_of_two_le hn]
@[simp, grind =] theorem permComplement_permRevSwapLast (n : ℕ) :
    permComplement (permRevSwapLast n) = permSwapLast n :=
  permComplement_permComplement (permSwapLast n)
@[simp, grind =] theorem permReverse_permRevSwapLast (n : ℕ) :
    permReverse (permRevSwapLast n) = permSwapFirst n := by
  by_cases hn : 2 ≤ n
  · rw [permRevSwapLast_of_two_le hn, permSwapFirst_of_two_le hn]
    let a : Fin n := ⟨n - 2, by omega⟩; let b : Fin n := ⟨n - 1, by omega⟩
    let p0 : Fin n := ⟨0, by omega⟩; let p1 : Fin n := ⟨1, by omega⟩
    apply Equiv.Perm.ext; intro i; rw [permReverse_apply, permComplement_apply]
    have hp0b : p0.rev = b := Fin.ext (by simp [p0, b])
    have hp1a : p1.rev = a := Fin.ext (by simp [p1, a])
    by_cases hi0 : i = p0
    · subst hi0; rw [hp0b, Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact (congrArg Fin.rev hp1a.symm).trans (Fin.rev_rev p1)
    · by_cases hi1 : i = p1
      · subst hi1; rw [hp1a, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact (congrArg Fin.rev hp0b.symm).trans (Fin.rev_rev p0)
      · rw [Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ hi1 (Fin.rev_injective (h.trans hp1a.symm)))
            (fun h ↦ hi0 (Fin.rev_injective (h.trans hp0b.symm))),
          Fin.rev_rev, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  · exact (perm_eq_one_of_le_one (by omega) _).trans (perm_eq_one_of_le_one (by omega) _).symm

/-- The Simion–Schmidt candidate set in $S_n$: the closure of `{1, finRotate n, permRevSwapLast n}`
under the Klein 4-group generated by `permReverse` and `permComplement`. -/
def simionSchmidtCandidates (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  let base : Finset (Equiv.Perm (Fin n)) := {1, finRotate n, permRevSwapLast n}
  let revClosed := base ∪ permFinsetReverse base
  revClosed ∪ permFinsetComplement revClosed
theorem simionSchmidtCandidates_def (n : ℕ) :
    simionSchmidtCandidates n =
      (let base : Finset (Equiv.Perm (Fin n)) := {1, finRotate n, permRevSwapLast n}
       let revClosed := base ∪ permFinsetReverse base
       revClosed ∪ permFinsetComplement revClosed) := rfl

/-- Orbit characterization of `simionSchmidtCandidates n` under `{id, permReverse, permComplement,
permReverse ∘ permComplement}`. -/
theorem mem_simionSchmidtCandidates_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ simionSchmidtCandidates n ↔
      ∃ g ∈ ({1, finRotate n, permRevSwapLast n} : Finset (Equiv.Perm (Fin n))),
        π = g ∨ π = permReverse g ∨ π = permComplement g ∨
          π = permReverse (permComplement g) := by
  rw [simionSchmidtCandidates_def]
  simp only [Finset.mem_union, mem_permFinsetComplement, mem_permFinsetReverse]
  constructor
  · rintro ((h | h) | (h | h))
    · exact ⟨π, h, Or.inl rfl⟩
    · exact ⟨permReverse π, h, Or.inr (Or.inl (permReverse_permReverse π).symm)⟩
    · exact ⟨permComplement π, h, Or.inr (Or.inr (Or.inl (permComplement_permComplement π).symm))⟩
    · refine ⟨permReverse (permComplement π), h, Or.inr (Or.inr (Or.inr ?_))⟩
      rw [permComplement_permReverse, permComplement_permComplement, permReverse_permReverse]
  · rintro ⟨g, hg, h⟩; rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl hg)
    · exact Or.inl (Or.inr (by simpa using hg))
    · exact Or.inr (Or.inl (by simpa using hg))
    · refine Or.inr (Or.inr ?_)
      rw [permComplement_permReverse, permReverse_permReverse, permComplement_permComplement]
      exact hg

/-- `simionSchmidtCandidates n` is closed under reversal `permReverse`. -/
theorem permReverse_mem_simionSchmidtCandidates {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : π ∈ simionSchmidtCandidates n) : permReverse π ∈ simionSchmidtCandidates n := by
  obtain ⟨g, hg, hcase⟩ := mem_simionSchmidtCandidates_iff.mp h
  rcases hcase with rfl | rfl | rfl | rfl
  · exact mem_simionSchmidtCandidates_iff.mpr ⟨π, hg, Or.inr (Or.inl rfl)⟩
  · rw [permReverse_permReverse]; exact mem_simionSchmidtCandidates_iff.mpr ⟨g, hg, Or.inl rfl⟩
  · exact mem_simionSchmidtCandidates_iff.mpr ⟨g, hg, Or.inr (Or.inr (Or.inr rfl))⟩
  · rw [permReverse_permReverse]
    exact mem_simionSchmidtCandidates_iff.mpr ⟨g, hg, Or.inr (Or.inr (Or.inl rfl))⟩

/-- `simionSchmidtCandidates n` is closed under complement `permComplement`. -/
theorem permComplement_mem_simionSchmidtCandidates {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : π ∈ simionSchmidtCandidates n) : permComplement π ∈ simionSchmidtCandidates n := by
  obtain ⟨g, hg, hcase⟩ := mem_simionSchmidtCandidates_iff.mp h
  rcases hcase with rfl | rfl | rfl | rfl
  · exact mem_simionSchmidtCandidates_iff.mpr ⟨π, hg, Or.inr (Or.inr (Or.inl rfl))⟩
  · rw [permComplement_permReverse]
    exact mem_simionSchmidtCandidates_iff.mpr ⟨g, hg, Or.inr (Or.inr (Or.inr rfl))⟩
  · rw [permComplement_permComplement]
    exact mem_simionSchmidtCandidates_iff.mpr ⟨g, hg, Or.inl rfl⟩
  · rw [permComplement_permReverse, permComplement_permComplement]
    exact mem_simionSchmidtCandidates_iff.mpr ⟨g, hg, Or.inr (Or.inl rfl)⟩

private lemma one_mem_cand (n : ℕ) : (1 : Equiv.Perm (Fin n)) ∈ simionSchmidtCandidates n :=
  mem_simionSchmidtCandidates_iff.mpr ⟨1, by simp, Or.inl rfl⟩
private lemma revPerm_mem_cand (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)) ∈ simionSchmidtCandidates n := by
  have h : (Fin.revPerm : Equiv.Perm (Fin n)) = permComplement 1 := by
    rw [permComplement_def, mul_one]
  rw [h]; exact permComplement_mem_simionSchmidtCandidates (one_mem_cand n)
private lemma finRotate_mem_cand (n : ℕ) : finRotate n ∈ simionSchmidtCandidates n :=
  mem_simionSchmidtCandidates_iff.mpr ⟨finRotate n, by simp, Or.inl rfl⟩
private lemma permSwapLast_mem_cand (n : ℕ) : permSwapLast n ∈ simionSchmidtCandidates n :=
  mem_simionSchmidtCandidates_iff.mpr
    ⟨permRevSwapLast n, by simp, Or.inr (Or.inr (Or.inl (permComplement_permRevSwapLast n).symm))⟩
private lemma permSwapFirst_mem_cand (n : ℕ) : permSwapFirst n ∈ simionSchmidtCandidates n :=
  mem_simionSchmidtCandidates_iff.mpr
    ⟨permRevSwapLast n, by simp, Or.inr (Or.inl (permReverse_permRevSwapLast n).symm)⟩

/-- For `5 ≤ n`, no permutation in $S_n$ avoids both `123` and `321`. -/
theorem avoidsAllFinset_perm123_perm321_eq_empty_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    avoidsAllFinset n {perm123, perm321} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro π hπ
  rcases containsPattern_increasingPerm_or_decreasingPerm (m := 2) (k := 2) hn π with h | h
  · exact (mem_avoidsAllFinset.mp hπ) perm123 (by simp) h
  · exact (mem_avoidsAllFinset.mp hπ) perm321 (by simp) h

/-- If `{123, 321} ⊆ R` and `5 ≤ n`, then $S_n(R) = \emptyset$. -/
theorem avoidsAllFinset_eq_empty_of_perm123_perm321_subset {n : ℕ} {R : Finset PatternPerm}
    (hsub : {perm123, perm321} ⊆ R) (hn : 5 ≤ n) : avoidsAllFinset n R = ∅ :=
  Finset.subset_empty.mp
    (avoidsAllFinset_perm123_perm321_eq_empty_of_five_le hn ▸ avoidsAllFinset_anti hsub)

/-- If `{123, 321} ⊆ R` and `5 ≤ n`, then $|S_n(R)| = 0$. -/
theorem card_avoidsAllFinset_eq_zero_of_perm123_perm321_subset {n : ℕ} {R : Finset PatternPerm}
    (hsub : {perm123, perm321} ⊆ R) (hn : 5 ≤ n) : (avoidsAllFinset n R).card = 0 := by
  rw [avoidsAllFinset_eq_empty_of_perm123_perm321_subset hsub hn, Finset.card_empty]

/-- `Equiv.Perm (Fin 3)` version: if `{123, 321} ⊆ S` and `5 ≤ n`, then $|S_n(S)| = 0$. -/
theorem card_avoidsPermFinset_eq_zero_of_perm123_perm321_subset {n : ℕ}
    {S : Finset (Equiv.Perm (Fin 3))} (hsub : {perm123.perm, perm321.perm} ⊆ S) (hn : 5 ≤ n) :
    (avoidsPermFinset n S).card = 0 := by
  let a : Equiv.Perm (Fin 3) := perm123.perm; let b : Equiv.Perm (Fin 3) := perm321.perm
  have hsub' : ({a, b} : Finset (Equiv.Perm (Fin 3))) ⊆ S := hsub
  rw [avoidsPermFinset_eq_avoidsAllFinset three_pos]
  refine card_avoidsAllFinset_eq_zero_of_perm123_perm321_subset (fun σ hσ ↦ ?_) hn
  rcases Finset.mem_insert.mp hσ with rfl | h
  · exact Finset.mem_image.mpr ⟨a, hsub' (by simp), ofPerm_perm perm123⟩
  · rw [Finset.mem_singleton.mp h]
    exact Finset.mem_image.mpr ⟨b, hsub' (by simp), ofPerm_perm perm321⟩

/-- Omitted `n = 1` value: for any subset `R` of length-3 patterns, $|S_1(R)| = 1$. -/
theorem card_avoidsAllFinset_one_of_subset_permsOfSize_three {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) : (avoidsAllFinset 1 R).card = 1 := by
  rw [avoidsAllFinset_of_lt fun σ hσ ↦ by rw [mem_permsOfSize.mp (hR hσ)]; omega]; decide

/-- Omitted `n = 2` value: for any subset `R` of length-3 patterns, $|S_2(R)| = 2$. -/
theorem card_avoidsAllFinset_two_of_subset_permsOfSize_three {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) : (avoidsAllFinset 2 R).card = 2 := by
  rw [avoidsAllFinset_two_of_subset_three hR]; decide

/-- Omitted `n = 3` value: for any 4-element subset `R` of length-3 patterns, $|S_3(R)| = 2$. -/
theorem card_avoidsAllFinset_three_of_card_four {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (hcard : R.card = 4) : (avoidsAllFinset 3 R).card = 2 := by
  obtain ⟨S, rfl, hScard⟩ := image_ofPerm_three_surj hR
  rw [← avoidsPermFinset_eq_avoidsAllFinset three_pos, avoidsPermFinset_self three_pos,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), hScard, hcard]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by decide
  omega

/-- Exact 4-element evaluation $S_4(123, 321) = \{2143, 3412, 3142, 2413\}$. -/
theorem avoidsAllFinset_four_perm123_perm321 :
    avoidsAllFinset 4 {perm123, perm321} =
      {perm2143.perm, perm3412.perm, perm3142.perm, perm2413.perm} := by decide

/-- Omitted `n = 4` exceptional case $S_4(123, 321, 132, 213) = \{3412\}$. -/
theorem avoidsAllFinset_four_perm123_perm321_perm132_perm213 :
    avoidsAllFinset 4 {perm123, perm321, perm132, perm213} = {perm3412.perm} := by decide
/-- Cardinality $|S_4(123, 321, 132, 213)| = 1$. -/
theorem card_avoidsAllFinset_four_perm123_perm321_perm132_perm213 :
    (avoidsAllFinset 4 {perm123, perm321, perm132, perm213}).card = 1 := by decide

/-- Omitted `n = 4` exceptional case $S_4(123, 321, 231, 312) = \{2143\}$. -/
theorem avoidsAllFinset_four_perm123_perm321_perm231_perm312 :
    avoidsAllFinset 4 {perm123, perm321, perm231, perm312} = {perm2143.perm} := by decide
/-- Cardinality $|S_4(123, 321, 231, 312)| = 1$. -/
theorem card_avoidsAllFinset_four_perm123_perm321_perm231_perm312 :
    (avoidsAllFinset 4 {perm123, perm321, perm231, perm312}).card = 1 := by decide

/-- Omitted `n = 4` generic case: for any 4-element subset `R` of length-3 patterns containing
`{123, 321}` other than `{123, 321, 132, 213}` and `{123, 321, 231, 312}`, $S_4(R) = \emptyset$. -/
theorem avoidsAllFinset_four_eq_empty_of_perm123_perm321_subset {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (hcard : R.card = 4) (hsub : {perm123, perm321} ⊆ R)
    (hne1 : R ≠ {perm123, perm321, perm132, perm213})
    (hne2 : R ≠ {perm123, perm321, perm231, perm312}) : avoidsAllFinset 4 R = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro π hπ
  have heq : avoidsAllFinset 4 {perm123, perm321} =
      {(id perm2143.perm : Equiv.Perm (Fin 4)), (id perm3412.perm : Equiv.Perm (Fin 4)),
       (id perm3142.perm : Equiv.Perm (Fin 4)),
       (id perm2413.perm : Equiv.Perm (Fin 4))} :=
    by decide
  have hπ0 := heq ▸ avoidsAllFinset_anti hsub hπ; simp only [mem_insert, mem_singleton] at hπ0
  rcases hπ0 with rfl | rfl | h34
  · refine hne2 (Finset.eq_of_subset_of_card_le (fun σ hσ ↦ ?_) (by rw [hcard]; decide))
    have hav := (mem_avoidsAllFinset.mp hπ) σ hσ
    rcases eq_of_size_eq_three (mem_permsOfSize.mp (hR hσ)) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd hav (by decide)
  · refine hne1 (Finset.eq_of_subset_of_card_le (fun σ hσ ↦ ?_) (by rw [hcard]; decide))
    have hav := (mem_avoidsAllFinset.mp hπ) σ hσ
    rcases eq_of_size_eq_three (mem_permsOfSize.mp (hR hσ)) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd hav (by decide)
  · have h2 : R ⊆ {perm123, perm321} := fun σ hσ ↦ by
      have hav := (mem_avoidsAllFinset.mp hπ) σ hσ
      rcases h34 with rfl | rfl <;>
        (rcases eq_of_size_eq_three (mem_permsOfSize.mp (hR hσ)) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd hav (by decide))
    have := (Finset.card_le_card h2).trans (by decide : #{perm123, perm321} ≤ 2); omega
/-- Cardinality version of `avoidsAllFinset_four_eq_empty_of_perm123_perm321_subset`. -/
theorem card_avoidsAllFinset_four_eq_zero_of_perm123_perm321_subset {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (hcard : R.card = 4) (hsub : {perm123, perm321} ⊆ R)
    (hne1 : R ≠ {perm123, perm321, perm132, perm213})
    (hne2 : R ≠ {perm123, perm321, perm231, perm312}) : (avoidsAllFinset 4 R).card = 0 := by
  rw [avoidsAllFinset_four_eq_empty_of_perm123_perm321_subset hR hcard hsub hne1 hne2, card_empty]
private lemma avoidsAllFinset_eq_pair_one_of_step {R : Finset PatternPerm}
    (g : ∀ n, Equiv.Perm (Fin n)) (hR2 : ∀ σ ∈ R, 2 ≤ σ.size)
    (hbase : avoidsAllFinset 2 R = {1, g 2})
    (hmem1 : ∀ k, 2 ≤ k → (1 : Equiv.Perm (Fin (k + 1))) ∈ avoidsAllFinset (k + 1) R)
    (hmemg : ∀ k, 2 ≤ k → g (k + 1) ∈ avoidsAllFinset (k + 1) R)
    (hstep : ∀ k, 2 ≤ k → ∀ (π : Equiv.Perm (Fin k)) (i : Fin (k + 1)),
      (π = 1 ∨ π = g k) → Equiv.Perm.insertMax π i ∈ avoidsAllFinset (k + 1) R →
      Equiv.Perm.insertMax π i = 1 ∨ Equiv.Perm.insertMax π i = g (k + 1)) (n : ℕ) :
    avoidsAllFinset n R = {1, g n} := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · exact avoidsAllFinset_eq_pair_of_le_one (by omega) hR2 (g n)
  · refine Nat.le_induction hbase (fun k hk ih ↦ Finset.Subset.antisymm (fun μ hμ ↦ ?_) ?_) n hn2
    · let i := μ.symm (Fin.last k)
      have hins : Equiv.Perm.insertMax (Equiv.Perm.deleteMax μ) i = μ :=
        Equiv.Perm.insertMax_deleteMax μ
      have hπ := mem_avoidsAllFinset_of_insertMax (hins.symm ▸ hμ)
      rw [ih] at hπ; simp only [Finset.mem_insert, Finset.mem_singleton] at hπ ⊢
      exact hins ▸ hstep k hk _ i hπ (hins.symm ▸ hμ)
    · exact Finset.insert_subset_iff.mpr ⟨hmem1 k hk, Finset.singleton_subset_iff.mpr (hmemg k hk)⟩

/-- Orbit 1 representative: $S_n(132, 213, 231, 312) = \{1, \mathrm{revPerm}\}$. -/
theorem avoidsAllFinset_perm132_perm213_perm231_perm312 (n : ℕ) :
    avoidsAllFinset n {perm132, perm213, perm231, perm312} = {1, Fin.revPerm} := by
  let R₁ : Finset PatternPerm := {perm132, perm213, perm231, perm312}
  refine avoidsAllFinset_eq_pair_one_of_step (R := R₁) (fun _ ↦ Fin.revPerm) (by decide)
    (by decide) (fun _ _ ↦ avoidsAllFinset_anti (by decide) one_avoids_nonincreasing)
    (fun k _ ↦ ?_) (fun k _ π i hπ hμ ↦ ?_) n
  · have h1 : (1 : Equiv.Perm (Fin (k + 1))) ∈ avoidsAllFinset (k + 1) R₁ :=
      avoidsAllFinset_anti (by decide) one_avoids_nonincreasing
    have himg : permComplement (1 : Equiv.Perm (Fin (k + 1))) ∈
        avoidsAllFinset (k + 1) (patternFinsetComplement R₁) := by
      rw [avoidsAllFinset_complement]; exact Finset.mem_image_of_mem _ h1
    rwa [show patternFinsetComplement R₁ = R₁ by decide, permComplement_def, mul_one] at himg
  · have hmem := mem_avoidsAllFinset.mp hμ
    rcases eq_zero_or_eq_last_of_avoids_perm132_perm231 (Equiv.Perm.insertMax_apply_self π i)
      (hmem perm132 (by simp [R₁])) (hmem perm231 (by simp [R₁])) with rfl | rfl
    · rcases hπ with rfl | rfl
      · exfalso; have h312 := hmem perm312 (by simp [R₁])
        let b : Fin (k + 1) := (0 : Fin (k + 1)).succAbove ⟨0, by omega⟩
        let c : Fin (k + 1) := (0 : Fin (k + 1)).succAbove ⟨1, by omega⟩
        refine (Equiv.Perm.avoidsPattern_perm312_iff _).mp h312 0 b c
          (Fin.lt_def.mpr (by simp [b])) (Fin.lt_def.mpr (by simp [b, c])) ?_
        rw [Equiv.Perm.insertMax_apply_self, Equiv.Perm.insertMax_apply_succAbove,
          Equiv.Perm.insertMax_apply_succAbove]
        exact ⟨Fin.lt_def.mpr (by simp), Fin.lt_def.mpr (by simp; omega)⟩
      · exact Or.inr (insertMax_revPerm_zero k)
    · rcases hπ with rfl | rfl
      · exact Or.inl (insertMax_one_last k)
      · exact absurd (hmem perm213 (by simp [R₁]))
          (not_avoids_insertMax_last_perm213 (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩)
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by simp; omega)))

private lemma finRotate_avoids_orbit2 (n : ℕ) :
    finRotate n ∈ avoidsAllFinset n {perm132, perm213, perm312, perm321} := by
  rcases n with _ | m
  · exact mem_avoidsAllFinset.mpr fun σ _ ↦ Equiv.Perm.avoidsPattern_zero _ σ
  · rw [mem_avoidsAllFinset]
    have hlt_ab : ∀ a b c : Fin (m + 1), a < b → b < c →
        finRotate (m + 1) a < finRotate (m + 1) b := fun a b c hab hbc ↦ by
      rw [Fin.lt_def, coe_finRotate_of_ne_last (hab.trans (hbc.trans_le (Fin.le_last c))).ne,
        coe_finRotate_of_ne_last (hbc.trans_le (Fin.le_last c)).ne]
      exact Nat.add_lt_add_right hab 1
    intro σ hσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl
    · rw [Equiv.Perm.avoidsPattern_perm132_iff]; intro a b c hab hbc ⟨hac, hcb⟩
      have ha : a ≠ Fin.last m := (hab.trans (hbc.trans_le (Fin.le_last c))).ne
      have hb : b ≠ Fin.last m := (hbc.trans_le (Fin.le_last c)).ne
      by_cases hc : c = Fin.last m
      · subst hc; rw [Fin.lt_def, finRotate_last, coe_finRotate_of_ne_last ha] at hac; simp at hac
      · rw [Fin.lt_def, coe_finRotate_of_ne_last hc, coe_finRotate_of_ne_last hb] at hcb
        have hbc' : b.val < c.val := hbc; omega
    · rw [Equiv.Perm.avoidsPattern_perm213_iff]; intro a b c hab hbc ⟨hba, _⟩
      exact lt_asymm (hlt_ab a b c hab hbc) hba
    · rw [Equiv.Perm.avoidsPattern_perm312_iff]; intro a b c hab hbc ⟨hbc', hca⟩
      exact lt_asymm ((hlt_ab a b c hab hbc).trans hbc') hca
    · rw [Equiv.Perm.avoidsPattern_perm321_iff]; intro a b c hab hbc ⟨_, hba⟩
      exact lt_asymm (hlt_ab a b c hab hbc) hba

private lemma insertMax_finRotate_pred {m : ℕ} :
    Equiv.Perm.insertMax (finRotate (m + 1)) ⟨m, Nat.lt_add_of_pos_right (by decide : 0 < 2)⟩ =
      finRotate (m + 2) := by
  let j : Fin (m + 2) := ⟨m, by omega⟩
  apply Equiv.Perm.ext; intro x; refine Fin.succAboveCases j ?_ (fun y ↦ ?_) x
  · rw [Equiv.Perm.insertMax_apply_self]
    exact Fin.ext (by
      rw [Fin.val_last, coe_finRotate_of_ne_last (show j ≠ Fin.last (m + 1) from
        fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega)])
  · rw [Equiv.Perm.insertMax_apply_succAbove]
    by_cases hy : y = Fin.last m
    · subst hy
      have hjl : j.succAbove (Fin.last m) = Fin.last (m + 1) := Fin.ext (by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (le_refl m))]; simp)
      rw [hjl, finRotate_last, finRotate_last]; rfl
    · have hylt : y.val < m := Fin.val_lt_last hy
      have hjy : j.succAbove y = ⟨y.val, by omega⟩ := Fin.ext (by
        rw [Fin.succAbove_of_castSucc_lt j y (Fin.lt_def.mpr hylt)]; rfl)
      rw [hjy]
      exact Fin.ext (by
        rw [Fin.val_castSucc, coe_finRotate_of_ne_last hy,
          coe_finRotate_of_ne_last (show (⟨y.val, by omega⟩ : Fin (m + 2)) ≠ Fin.last (m + 1) from
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)])

/-- Orbit 2 representative: $S_n(132, 213, 312, 321) = \{1, \mathrm{finRotate}\;n\}$. -/
theorem avoidsAllFinset_perm132_perm213_perm312_perm321 (n : ℕ) :
    avoidsAllFinset n {perm132, perm213, perm312, perm321} = {1, finRotate n} := by
  let R₂ : Finset PatternPerm := {perm132, perm213, perm312, perm321}
  refine avoidsAllFinset_eq_pair_one_of_step (R := R₂) finRotate (by decide) (by decide)
    (fun _ _ ↦ avoidsAllFinset_anti (by decide) one_avoids_nonincreasing)
    (fun k _ ↦ finRotate_avoids_orbit2 (k + 1)) (fun k hk π i hπ hμ ↦ ?_) n
  have hmem := mem_avoidsAllFinset.mp hμ
  have hige := val_ge_sub_one_of_avoids_perm312_perm321 (Equiv.Perm.insertMax_apply_self π i)
    (hmem perm312 (by simp [R₂])) (hmem perm321 (by simp [R₂]))
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  rcases Nat.eq_or_lt_of_le (by omega : m ≤ i.val) with heq | hgt
  · have hi_pred : i = ⟨m, Nat.lt_add_of_pos_right (by decide : 0 < 2)⟩ := Fin.ext heq.symm
    rcases hπ with rfl | rfl
    · exfalso; let j : Fin (m + 2) := ⟨m, by omega⟩
      refine (Equiv.Perm.avoidsPattern_perm132_iff _).mp (hmem perm132 (by simp [R₂]))
        (j.succAbove 0) j (j.succAbove (Fin.last m))
        (by rw [Fin.lt_def, Fin.succAbove_of_castSucc_lt _ _
              (Fin.lt_def.mpr (by dsimp [j]; omega))]; dsimp [j]; omega)
        (by rw [Fin.lt_def,
              Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (le_refl m))]
            exact Nat.lt_succ_self m) ?_
      rw [hi_pred, Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_self,
        Equiv.Perm.insertMax_apply_succAbove]
      exact ⟨Fin.lt_def.mpr hm1, Fin.lt_def.mpr (Nat.lt_succ_self m)⟩
    · rw [hi_pred]; exact Or.inr insertMax_finRotate_pred
  · obtain rfl : i = Fin.last (m + 1) := Fin.ext (by have := i.isLt; simp; omega)
    rcases hπ with rfl | rfl
    · exact Or.inl (insertMax_one_last (m + 1))
    · have h0ne : (0 : Fin (m + 1)) ≠ Fin.last m := Fin.ne_of_lt (Fin.lt_def.mpr hm1)
      exact absurd (hmem perm213 (by simp [R₂]))
        (not_avoids_insertMax_last_perm213 (u := 0) (v := Fin.last m) (Fin.lt_def.mpr hm1)
          (Fin.lt_def.mpr (by rw [finRotate_last, coe_finRotate_of_ne_last h0ne]; simp)))

private lemma permSwapLast_avoids_orbit3 (n : ℕ) :
    permSwapLast n ∈ avoidsAllFinset n {perm213, perm231, perm312, perm321} := by
  by_cases hn : 2 ≤ n
  · rw [permSwapLast_of_two_le hn, mem_avoidsAllFinset]
    let u : Fin n := ⟨n - 2, by omega⟩; let v : Fin n := ⟨n - 1, by omega⟩
    let ω : Equiv.Perm (Fin n) := Equiv.swap u v
    have hmin : ∀ a x : Fin n, a.val < n - 2 → a < x → ω a < ω x := fun a x ha hax ↦ by
      rw [Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by have := congrArg Fin.val h; dsimp [u] at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp [v] at this; omega)]
      by_cases hxu : x = u
      · subst hxu; rw [Equiv.swap_apply_left]; exact Fin.lt_def.mpr (by dsimp [v]; omega)
      · by_cases hxv : x = v
        · subst hxv; rw [Equiv.swap_apply_right]; exact Fin.lt_def.mpr ha
        · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]; exact hax
    intro σ hσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl
    · rw [Equiv.Perm.avoidsPattern_perm213_iff]; intro a b c hab hbc ⟨hba, _⟩
      exact lt_asymm (hmin a b (by have := b.isLt; have := c.isLt; omega) hab) hba
    · rw [Equiv.Perm.avoidsPattern_perm231_iff]; intro a b c hab hbc ⟨hca, _⟩
      exact lt_asymm (hmin a c (by have := b.isLt; have := c.isLt; omega) (hab.trans hbc)) hca
    · rw [Equiv.Perm.avoidsPattern_perm312_iff]; intro a b c hab hbc ⟨_, hca⟩
      exact lt_asymm (hmin a c (by have := b.isLt; have := c.isLt; omega) (hab.trans hbc)) hca
    · rw [Equiv.Perm.avoidsPattern_perm321_iff]; intro a b c hab hbc ⟨_, hba⟩
      exact lt_asymm (hmin a b (by have := b.isLt; have := c.isLt; omega) hab) hba
  · rw [permSwapLast_def, dite_eq_right hn]
    exact avoidsAllFinset_anti (by decide) one_avoids_nonincreasing

private lemma insertMax_one_pred {m : ℕ} :
    Equiv.Perm.insertMax (1 : Equiv.Perm (Fin (m + 1)))
      ⟨m, Nat.lt_add_of_pos_right (by decide : 0 < 2)⟩ = permSwapLast (m + 2) := by
  rw [permSwapLast_of_two_le (by omega)]; let j : Fin (m + 2) := ⟨m, by omega⟩
  rw [show (⟨m + 2 - 2, by omega⟩ : Fin (m + 2)) = j from Fin.ext rfl,
    show (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from Fin.ext rfl]
  apply Equiv.Perm.ext; intro x; refine Fin.succAboveCases j ?_ (fun y ↦ ?_) x
  · rw [Equiv.Perm.insertMax_apply_self, Equiv.swap_apply_left]
  · rw [Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.one_apply]
    by_cases hy : y = Fin.last m
    · subst hy
      have hjl : j.succAbove (Fin.last m) = Fin.last (m + 1) := Fin.ext (by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (le_refl m))]; simp)
      rw [hjl, Equiv.swap_apply_right]; rfl
    · have hylt : y.val < m := Fin.val_lt_last hy
      rw [Fin.succAbove_of_castSucc_lt j y (Fin.lt_def.mpr hylt),
        Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_lt (Fin.lt_def.mpr hylt))
          (Fin.castSucc_ne_last y)]

/-- Orbit 3 representative: $S_n(213, 231, 312, 321) = \{1, \mathrm{permSwapLast}\;n\}$. -/
theorem avoidsAllFinset_perm213_perm231_perm312_perm321 (n : ℕ) :
    avoidsAllFinset n {perm213, perm231, perm312, perm321} = {1, permSwapLast n} := by
  let R₃ : Finset PatternPerm := {perm213, perm231, perm312, perm321}
  refine avoidsAllFinset_eq_pair_one_of_step (R := R₃) permSwapLast (by decide) (by decide)
    (fun _ _ ↦ avoidsAllFinset_anti (by decide) one_avoids_nonincreasing)
    (fun k _ ↦ permSwapLast_avoids_orbit3 (k + 1)) (fun k hk π i hπ hμ ↦ ?_) n
  have hmem := mem_avoidsAllFinset.mp hμ
  have hige := val_ge_sub_one_of_avoids_perm312_perm321 (Equiv.Perm.insertMax_apply_self π i)
    (hmem perm312 (by simp [R₃])) (hmem perm321 (by simp [R₃]))
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  rcases Nat.eq_or_lt_of_le (by omega : m ≤ i.val) with heq | hgt
  · have hi_pred : i = ⟨m, Nat.lt_add_of_pos_right (by decide : 0 < 2)⟩ := Fin.ext heq.symm
    rcases hπ with rfl | rfl
    · rw [hi_pred]; exact Or.inr insertMax_one_pred
    · exfalso; have h231 := hmem perm231 (by simp [R₃]); rw [permSwapLast_of_two_le hk] at h231
      let j : Fin (m + 2) := ⟨m, by omega⟩
      let u : Fin (m + 1) := ⟨m + 1 - 2, by omega⟩; let v : Fin (m + 1) := ⟨m + 1 - 1, by omega⟩
      refine (Equiv.Perm.avoidsPattern_perm231_iff _).mp h231
        (j.succAbove u) j (j.succAbove v)
        (by rw [Fin.lt_def, Fin.succAbove_of_castSucc_lt _ _
              (Fin.lt_def.mpr (by dsimp [u]; omega))]; dsimp [u]; omega)
        (by rw [Fin.lt_def, Fin.succAbove_of_le_castSucc _ _
              (Fin.le_iff_val_le_val.mpr (by dsimp [v]; omega))]; dsimp [v]; omega) ?_
      rw [hi_pred, Equiv.Perm.insertMax_apply_succAbove, Equiv.Perm.insertMax_apply_self,
        Equiv.Perm.insertMax_apply_succAbove, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨Fin.lt_def.mpr (by dsimp [u, v]; omega), Fin.lt_def.mpr (by dsimp [v]; omega)⟩
  · obtain rfl : i = Fin.last (m + 1) := Fin.ext (by have := i.isLt; simp; omega)
    rcases hπ with rfl | rfl
    · exact Or.inl (insertMax_one_last (m + 1))
    · have h213 := hmem perm213 (by simp [R₃]); rw [permSwapLast_of_two_le hk] at h213
      let u : Fin (m + 1) := ⟨m + 1 - 2, by omega⟩; let v : Fin (m + 1) := ⟨m + 1 - 1, by omega⟩
      exact absurd h213 (not_avoids_insertMax_last_perm213 (u := u) (v := v)
        (Fin.lt_def.mpr (by dsimp [u, v]; omega))
        (by rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
            exact Fin.lt_def.mpr (by dsimp [u, v]; omega)))

private lemma avoidsAllFinset_perm132_perm213_perm231_perm321 (n : ℕ) :
    avoidsAllFinset n {perm132, perm213, perm231, perm321} =
      {1, permReverse (permComplement (finRotate n))} := by
  have h1 : permReverse (permComplement (1 : Equiv.Perm (Fin n))) = 1 := by
    rw [permReverse_def, permComplement_def, mul_one]; ext i; simp
  rw [show ({perm132, perm213, perm231, perm321} : Finset PatternPerm) =
      patternFinsetReverse (patternFinsetComplement {perm132, perm213, perm312, perm321})
      by decide, avoidsAllFinset_reverse, avoidsAllFinset_complement,
    avoidsAllFinset_perm132_perm213_perm312_perm321, image_pair_eq, image_pair_eq, h1]

/-- Transported Orbit 3 equality (complement):
$S_n(123, 132, 213, 231) = \{\mathrm{revPerm}, \mathrm{permRevSwapLast}\;n\}$. -/
theorem avoidsAllFinset_perm123_perm132_perm213_perm231 (n : ℕ) :
    avoidsAllFinset n {perm123, perm132, perm213, perm231} = {Fin.revPerm, permRevSwapLast n} := by
  have h1 : permComplement (1 : Equiv.Perm (Fin n)) = Fin.revPerm := by
    rw [permComplement_def, mul_one]
  rw [show ({perm123, perm132, perm213, perm231} : Finset PatternPerm) =
      patternFinsetComplement {perm213, perm231, perm312, perm321} by decide,
    avoidsAllFinset_complement, avoidsAllFinset_perm213_perm231_perm312_perm321,
    image_pair_eq, h1, ← permRevSwapLast_def]

/-- Transported Orbit 3 equality (reverse-complement):
$S_n(132, 231, 312, 321) = \{1, \mathrm{permSwapFirst}\;n\}$. -/
theorem avoidsAllFinset_perm132_perm231_perm312_perm321 (n : ℕ) :
    avoidsAllFinset n {perm132, perm231, perm312, perm321} = {1, permSwapFirst n} := by
  have h1 : permReverse (Fin.revPerm : Equiv.Perm (Fin n)) = 1 := by ext i; simp
  rw [show ({perm132, perm231, perm312, perm321} : Finset PatternPerm) =
      patternFinsetReverse {perm123, perm132, perm213, perm231} by decide,
    avoidsAllFinset_reverse, avoidsAllFinset_perm123_perm132_perm213_perm231,
    image_pair_eq, h1, permReverse_permRevSwapLast]

private lemma five_cases_of_notMem_perm123 {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (hcard : R.card = 4) (h123 : perm123 ∉ R) :
    R = {perm132, perm213, perm231, perm312} ∨ R = {perm132, perm213, perm312, perm321} ∨
    R = {perm132, perm213, perm231, perm321} ∨ R = {perm213, perm231, perm312, perm321} ∨
    R = {perm132, perm231, perm312, perm321} := by
  have hUcard : (permsOfSize 3).card = 6 := by rw [card_permsOfSize]; decide
  have h123C : perm123 ∈ permsOfSize 3 \ R := Finset.mem_sdiff.mpr ⟨mem_permsOfSize.mpr rfl, h123⟩
  have hC1 : ((permsOfSize 3 \ R).erase perm123).card = 1 := by
    rw [Finset.card_erase_of_mem h123C, Finset.card_sdiff_of_subset hR, hUcard, hcard]
  obtain ⟨τ, hτeq⟩ := Finset.card_eq_one.mp hC1
  obtain ⟨hτne, hτsdiff⟩ := Finset.mem_erase.mp (hτeq ▸ Finset.mem_singleton_self τ)
  have hReq : R = permsOfSize 3 \ {perm123, τ} := by
    rw [← hτeq, Finset.insert_erase h123C, Finset.sdiff_sdiff_eq_self hR]
  rcases eq_of_size_eq_three (mem_permsOfSize.mp (Finset.mem_sdiff.mp hτsdiff).1) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hτne
  · right; right; right; left; rw [hReq, permsOfSize_three_eq]; decide
  · right; right; right; right; rw [hReq, permsOfSize_three_eq]; decide
  · right; left; rw [hReq, permsOfSize_three_eq]; decide
  · right; right; left; rw [hReq, permsOfSize_three_eq]; decide
  · left; rw [hReq, permsOfSize_three_eq]; decide

/-- If `R ⊆ permsOfSize 3` has `|R| = 4` with `123, 132 ∉ R`, then
$S_n(R) = \{1, \mathrm{permSwapLast}\;n\}$. -/
theorem avoidsAllFinset_eq_of_notMem_perm123_perm132 (n : ℕ) {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (hcard : R.card = 4) (h123 : perm123 ∉ R) (h132 : perm132 ∉ R) :
    avoidsAllFinset n R = {1, permSwapLast n} := by
  rcases five_cases_of_notMem_perm123 hR hcard h123 with rfl | rfl | rfl | rfl | rfl <;>
    first | exact avoidsAllFinset_perm213_perm231_perm312_perm321 n | exact absurd (by decide) h132

/-- If `R ⊆ permsOfSize 3` has `|R| = 4` with `123, 213 ∉ R`, then
$S_n(R) = \{1, \mathrm{permSwapFirst}\;n\}$. -/
theorem avoidsAllFinset_eq_of_notMem_perm123_perm213 (n : ℕ) {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (hcard : R.card = 4) (h123 : perm123 ∉ R) (h213 : perm213 ∉ R) :
    avoidsAllFinset n R = {1, permSwapFirst n} := by
  rcases five_cases_of_notMem_perm123 hR hcard h123 with rfl | rfl | rfl | rfl | rfl <;>
    first | exact avoidsAllFinset_perm132_perm231_perm312_perm321 n | exact absurd (by decide) h213

private lemma pair_one_cand_and_card {n : ℕ} {x : Equiv.Perm (Fin n)}
    (hx : x ∈ simionSchmidtCandidates n) (hne : 2 ≤ n → 1 ≠ x) :
    ({1, x} : Finset (Equiv.Perm (Fin n))) ⊆ simionSchmidtCandidates n ∧
      (2 ≤ n → ({1, x} : Finset (Equiv.Perm (Fin n))).card = 2) :=
  ⟨fun _ hπ ↦ (Finset.mem_insert.mp hπ).elim (· ▸ one_mem_cand n)
      (fun h ↦ Finset.mem_singleton.mp h ▸ hx),
   fun hn ↦ Finset.card_pair (hne hn)⟩

private lemma simionSchmidt_of_notMem_perm123 (n : ℕ) {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (hcard : R.card = 4) (h123 : perm123 ∉ R) :
    avoidsAllFinset n R ⊆ simionSchmidtCandidates n ∧ (2 ≤ n → (avoidsAllFinset n R).card = 2) := by
  rcases five_cases_of_notMem_perm123 hR hcard h123 with rfl | rfl | rfl | rfl | rfl
  · rw [avoidsAllFinset_perm132_perm213_perm231_perm312]
    exact pair_one_cand_and_card (revPerm_mem_cand n) one_ne_revPerm
  · rw [avoidsAllFinset_perm132_perm213_perm312_perm321]
    exact pair_one_cand_and_card (finRotate_mem_cand n) one_ne_finRotate
  · rw [avoidsAllFinset_perm132_perm213_perm231_perm321]
    refine pair_one_cand_and_card
      (permReverse_mem_simionSchmidtCandidates
        (permComplement_mem_simionSchmidtCandidates (finRotate_mem_cand n)))
      fun hn heq ↦ one_ne_finRotate hn ?_
    have h1 : permReverse (permComplement (1 : Equiv.Perm (Fin n))) = 1 := by
      rw [permReverse_def, permComplement_def, mul_one]; ext i; simp
    exact permComplement_injective n (permReverse_injective n (h1.trans heq))
  · rw [avoidsAllFinset_perm213_perm231_perm312_perm321]
    exact pair_one_cand_and_card (permSwapLast_mem_cand n) one_ne_permSwapLast
  · rw [avoidsAllFinset_perm132_perm231_perm312_perm321]
    exact pair_one_cand_and_card (permSwapFirst_mem_cand n) one_ne_permSwapFirst

private lemma simionSchmidt_part_b (n : ℕ) {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (hcard : R.card = 4) (hnot : ¬ ({perm123, perm321} ⊆ R)) :
    avoidsAllFinset n R ⊆ simionSchmidtCandidates n ∧ (2 ≤ n → (avoidsAllFinset n R).card = 2) := by
  by_cases h123 : perm123 ∈ R
  · have h321 : perm321 ∉ R := fun h321 ↦ hnot fun σ hσ ↦
      (Finset.mem_insert.mp hσ).elim (· ▸ h123) (fun h ↦ Finset.mem_singleton.mp h ▸ h321)
    obtain ⟨hR', hcard'⟩ := patternFinsetComplement_subset_and_card hR
    have h123' : perm123 ∉ patternFinsetComplement R := by
      rw [mem_patternFinsetComplement, PatternPerm.complement_perm123]; exact h321
    obtain ⟨hsub, hc2⟩ := simionSchmidt_of_notMem_perm123 n hR' (hcard'.trans hcard) h123'
    rw [← patternFinsetComplement_complement R, avoidsAllFinset_complement]
    exact ⟨fun π hπ ↦ by
        obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hπ
        exact permComplement_mem_simionSchmidtCandidates (hsub hμ),
      fun hn ↦ by rw [Finset.card_image_of_injective _ (permComplement_injective n)]; exact hc2 hn⟩
  · exact simionSchmidt_of_notMem_perm123 n hR hcard h123

/-- Every permutation in $S_n(R)$ for `R ⊆ permsOfSize 3` with `|R| = 4` and `{123, 321} ⊈ R`
belongs to `simionSchmidtCandidates n`. -/
theorem avoidsAllFinset_subset_simionSchmidtCandidates (n : ℕ) {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (hcard : R.card = 4) (hnot : ¬ ({perm123, perm321} ⊆ R)) :
    avoidsAllFinset n R ⊆ simionSchmidtCandidates n := (simionSchmidt_part_b n hR hcard hnot).1

/-- If `R ⊆ permsOfSize 3` has `|R| = 4`, `{123, 321} ⊈ R`, and `2 ≤ n`, then $|S_n(R)| = 2$. -/
theorem card_avoidsAllFinset_eq_two_of_not_perm123_perm321_subset {n : ℕ} {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (hcard : R.card = 4) (hnot : ¬ ({perm123, perm321} ⊆ R))
    (hn : 2 ≤ n) : (avoidsAllFinset n R).card = 2 := (simionSchmidt_part_b n hR hcard hnot).2 hn

/-- `Equiv.Perm (Fin 3)` counterpart: if `|S| = 4`, `{123, 321} ⊈ S`, and `2 ≤ n`, then
$|S_n(S)| = 2$ and $S_n(S) \subseteq \mathrm{simionSchmidtCandidates}\;n$. -/
theorem card_avoidsPermFinset_eq_two_of_not_perm123_perm321_subset {n : ℕ}
    {S : Finset (Equiv.Perm (Fin 3))} (hcard : S.card = 4)
    (hnot : ¬ ({perm123.perm, perm321.perm} ⊆ S)) (hn : 2 ≤ n) :
    (avoidsPermFinset n S).card = 2 ∧ avoidsPermFinset n S ⊆ simionSchmidtCandidates n := by
  let a : Equiv.Perm (Fin 3) := perm123.perm; let b : Equiv.Perm (Fin 3) := perm321.perm
  have hnot' : ¬ (({a, b} : Finset (Equiv.Perm (Fin 3))) ⊆ S) := hnot
  rw [avoidsPermFinset_eq_avoidsAllFinset three_pos]
  obtain ⟨hR, hRcard⟩ := image_ofPerm_three_subset_and_card S
  have hRnot : ¬ ({perm123, perm321} ⊆ S.image (ofPerm three_pos)) := fun hsub ↦ hnot' fun τ hτ ↦ by
    rcases Finset.mem_insert.mp hτ with rfl | h
    · obtain ⟨μ, hμ, heq⟩ := Finset.mem_image.mp
        (hsub (show perm123 ∈ {perm123, perm321} by decide))
      have hμa : μ = a := ofPerm_injective three_pos
        (heq.trans (show perm123 = ofPerm three_pos a by decide))
      exact hμa ▸ hμ
    · rw [Finset.mem_singleton.mp h]
      obtain ⟨μ, hμ, heq⟩ := Finset.mem_image.mp
        (hsub (show perm321 ∈ {perm123, perm321} by decide))
      have hμb : μ = b := ofPerm_injective three_pos
        (heq.trans (show perm321 = ofPerm three_pos b by decide))
      exact hμb ▸ hμ
  exact ⟨card_avoidsAllFinset_eq_two_of_not_perm123_perm321_subset hR (hRcard.trans hcard) hRnot hn,
    avoidsAllFinset_subset_simionSchmidtCandidates n hR (hRcard.trans hcard) hRnot⟩

/-- `Equiv.Perm (Fin 3)` omitted-`n` evaluations (`n = 1, 2, 3`). -/
theorem card_avoidsPermFinset_small_of_card_four {S : Finset (Equiv.Perm (Fin 3))}
    (hcard : S.card = 4) :
    (avoidsPermFinset 1 S).card = 1 ∧ (avoidsPermFinset 2 S).card = 2 ∧
      (avoidsPermFinset 3 S).card = 2 := by
  simp only [avoidsPermFinset_eq_avoidsAllFinset three_pos]
  obtain ⟨hR, hRcard⟩ := image_ofPerm_three_subset_and_card S
  exact ⟨card_avoidsAllFinset_one_of_subset_permsOfSize_three hR,
    card_avoidsAllFinset_two_of_subset_permsOfSize_three hR,
    card_avoidsAllFinset_three_of_card_four hR (hRcard.trans hcard)⟩
end SimionSchmidtFourPatterns

/-! ### 3. Sign-Balanced Length-Three Pairs -/

section LengthThreePairs

private lemma insertMax_avoids_perm132_perm231_iff_of_ne {k : ℕ} {i : Fin (k + 1)}
    (π : Equiv.Perm (Fin k))
    (hne : ∀ a b c : Fin (k + 1), a < b → b < c →
      Equiv.Perm.insertMax π i a < Equiv.Perm.insertMax π i b →
      Equiv.Perm.insertMax π i c < Equiv.Perm.insertMax π i b → a ≠ i ∧ b ≠ i ∧ c ≠ i) :
    Equiv.Perm.insertMax π i ∈ avoidsAllFinset (k + 1) {perm132, perm231} ↔
      π ∈ avoidsAllFinset k {perm132, perm231} := by
  refine ⟨mem_avoidsAllFinset_of_insertMax, fun hπ ↦ mem_avoidsAllFinset.mpr fun σ hσ ↦ ?_⟩
  rcases Finset.mem_insert.mp hσ with rfl | h
  · rw [Equiv.Perm.avoidsPattern_perm132_iff]; intro a b c hab hbc ⟨hac, hcb⟩
    obtain ⟨hai, hbi, hci⟩ := hne a b c hab hbc (hac.trans hcb) hcb
    obtain ⟨a', b', c', hab', hbc', ea, eb, ec⟩ := lift_triple_insertMax π hab hbc hai hbi hci
    rw [ea, ec, Fin.castSucc_lt_castSucc_iff] at hac
    rw [ec, eb, Fin.castSucc_lt_castSucc_iff] at hcb
    exact (Equiv.Perm.avoidsPattern_perm132_iff π).mp
      ((mem_avoidsAllFinset.mp hπ) perm132 (by simp)) a' b' c' hab' hbc' ⟨hac, hcb⟩
  · rw [Finset.mem_singleton.mp h, Equiv.Perm.avoidsPattern_perm231_iff]
    intro a b c hab hbc ⟨hca, hab₁⟩
    obtain ⟨hai, hbi, hci⟩ := hne a b c hab hbc hab₁ (hca.trans hab₁)
    obtain ⟨a', b', c', hab', hbc', ea, eb, ec⟩ := lift_triple_insertMax π hab hbc hai hbi hci
    rw [ec, ea, Fin.castSucc_lt_castSucc_iff] at hca
    rw [ea, eb, Fin.castSucc_lt_castSucc_iff] at hab₁
    exact (Equiv.Perm.avoidsPattern_perm231_iff π).mp
      ((mem_avoidsAllFinset.mp hπ) perm231 (by simp)) a' b' c' hab' hbc' ⟨hca, hab₁⟩

private lemma insertMax_zero_avoids_perm132_perm231_iff {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Equiv.Perm.insertMax π 0 ∈ avoidsAllFinset (k + 1) {perm132, perm231} ↔
      π ∈ avoidsAllFinset k {perm132, perm231} :=
  insertMax_avoids_perm132_perm231_iff_of_ne π fun a b c hab hbc hab' _ ↦ by
    have ha0 : a ≠ 0 := fun ha ↦ not_lt_of_ge (Fin.le_last _)
      (by rwa [ha, Equiv.Perm.insertMax_apply_self] at hab')
    have h0a := Fin.pos_iff_ne_zero.mpr ha0
    exact ⟨ha0, (h0a.trans hab).ne', ((h0a.trans hab).trans hbc).ne'⟩

private lemma insertMax_last_avoids_perm132_perm231_iff {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Equiv.Perm.insertMax π (Fin.last k) ∈ avoidsAllFinset (k + 1) {perm132, perm231} ↔
      π ∈ avoidsAllFinset k {perm132, perm231} :=
  insertMax_avoids_perm132_perm231_iff_of_ne π fun a b c hab hbc _ hcb ↦ by
    have hcl : c ≠ Fin.last k := fun hc ↦ not_lt_of_ge (Fin.le_last _)
      (by rwa [hc, Equiv.Perm.insertMax_apply_self] at hcb)
    have hclt := Fin.lt_last_iff_ne_last.mpr hcl
    exact ⟨(hab.trans (hbc.trans hclt)).ne, (hbc.trans hclt).ne, hcl⟩

/-- Recursive decomposition $S_{k+1}(132, 231) = \{1 \ominus \mu \mid \mu \in S_k(132, 231)\} \cup
\{\mu \oplus 1 \mid \mu \in S_k(132, 231)\}$ via `insertMax · 0` and `insertMax · (Fin.last k)`. -/
theorem avoidsAllFinset_succ_perm132_perm231 (k : ℕ) :
    avoidsAllFinset (k + 1) {perm132, perm231} =
      (avoidsAllFinset k {perm132, perm231}).image (fun μ ↦ Equiv.Perm.insertMax μ 0) ∪
      (avoidsAllFinset k {perm132, perm231}).image
        (fun μ ↦ Equiv.Perm.insertMax μ (Fin.last k)) := by
  rw [← fiberMaxPos_eq_image_insertMax insertMax_zero_avoids_perm132_perm231_iff,
    ← fiberMaxPos_eq_image_insertMax insertMax_last_avoids_perm132_perm231_iff]
  ext μ; simp only [Finset.mem_union, mem_fiberMaxPos]
  refine ⟨fun hμ ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  rcases eq_zero_or_eq_last_of_avoids_perm132_perm231 (μ.apply_symm_apply (Fin.last k))
    ((mem_avoidsAllFinset.mp hμ) _ (by simp)) ((mem_avoidsAllFinset.mp hμ) _ (by simp)) with h0 | hl
  · exact Or.inl ⟨hμ, (congrArg μ h0).symm.trans (μ.apply_symm_apply (Fin.last k))⟩
  · exact Or.inr ⟨hμ, (congrArg μ hl).symm.trans (μ.apply_symm_apply (Fin.last k))⟩

/-- For every `1 < n`, $S_n(132, 231)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm132_perm231 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm132, perm231}) := by
  refine Nat.le_induction ?_ (fun k hk ih ↦ ?_) n hn
  · rw [avoidsAllFinset_two_of_subset_three (by decide)]; exact isSignBalanced_univ (by decide)
  · refine isSignBalanced_of_forall_fiberMaxPos fun i ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0; rwa [fiberMaxPos_eq_image_insertMax insertMax_zero_avoids_perm132_perm231_iff,
        isSignBalanced_image_insertMax_iff]
    · by_cases hil : i = Fin.last k
      · subst hil; rwa [fiberMaxPos_eq_image_insertMax insertMax_last_avoids_perm132_perm231_iff,
          isSignBalanced_image_insertMax_iff]
      · rw [show fiberMaxPos (avoidsAllFinset (k + 1) {perm132, perm231}) i = ∅ from
            Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦
              (eq_zero_or_eq_last_of_avoids_perm132_perm231 (mem_fiberMaxPos.mp hμ).2
                ((mem_avoidsAllFinset.mp (mem_fiberMaxPos.mp hμ).1) _ (by simp))
                ((mem_avoidsAllFinset.mp (mem_fiberMaxPos.mp hμ).1) _ (by simp))).elim hi0 hil]
        exact isSignBalanced_empty _

/-- For every `1 < n`, $S_n(312, 213)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm312_perm213 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm312, perm213}) := by
  rw [show ({perm312, perm213} : Finset PatternPerm) =
    patternFinsetComplement {perm132, perm231} by decide]
  exact (isSignBalanced_avoidsAllFinset_perm132_perm231 hn).avoidsAllFinset_complement

/-- For every `1 < n`, $S_n(132, 312)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm132_perm312 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm132, perm312}) := by
  rw [show ({perm132, perm312} : Finset PatternPerm) =
    patternFinsetInv {perm132, perm231} by decide]
  exact (isSignBalanced_avoidsAllFinset_perm132_perm231 hn).avoidsAllFinset_inv

/-- For every `1 < n`, $S_n(231, 213)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm231_perm213 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm231, perm213}) := by
  rw [show ({perm231, perm213} : Finset PatternPerm) =
    patternFinsetInv {perm312, perm213} by decide]
  exact (isSignBalanced_avoidsAllFinset_perm312_perm213 hn).avoidsAllFinset_inv

/-- `Equiv.Perm (Fin 3)` form of the `{132, 231}` sign-balance orbit. -/
theorem isSignBalanced_avoidsPermFinset_orbit_132_231 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsPermFinset n {perm132.perm, perm231.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm312.perm, perm213.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm132.perm, perm312.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm231.perm, perm213.perm}) :=
  ⟨isSignBalanced_avoidsPermFinset_pair three_pos _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm132_perm231 hn),
   isSignBalanced_avoidsPermFinset_pair three_pos _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm312_perm213 hn),
   isSignBalanced_avoidsPermFinset_pair three_pos _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm132_perm312 hn),
   isSignBalanced_avoidsPermFinset_pair three_pos _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm231_perm213 hn)⟩

private lemma insertMax_avoids_perm123_perm213_iff {k : ℕ} {i : Fin (k + 1)} (hi : i.val ≤ 1)
    (π : Equiv.Perm (Fin k)) :
    Equiv.Perm.insertMax π i ∈ avoidsAllFinset (k + 1) {perm123, perm213} ↔
      π ∈ avoidsAllFinset k {perm123, perm213} := by
  refine ⟨mem_avoidsAllFinset_of_insertMax, fun hπ ↦ mem_avoidsAllFinset.mpr fun σ hσ ↦ ?_⟩
  have h123 := (mem_avoidsAllFinset.mp hπ) perm123 (by simp)
  have h213 := (mem_avoidsAllFinset.mp hπ) perm213 (by simp)
  have hneq : ∀ a b c : Fin (k + 1), a < b → b < c →
      Equiv.Perm.insertMax π i a < Equiv.Perm.insertMax π i c →
      Equiv.Perm.insertMax π i b < Equiv.Perm.insertMax π i c →
      a ≠ i ∧ b ≠ i ∧ c ≠ i := fun a b c hab hbc hac hbc' ↦
    ⟨fun ha ↦ not_lt_of_ge (Fin.le_last _) (by rwa [ha, Equiv.Perm.insertMax_apply_self] at hac),
     fun hb ↦ not_lt_of_ge (Fin.le_last _) (by rwa [hb, Equiv.Perm.insertMax_apply_self] at hbc'),
     fun hc ↦ by
       have hab' : a.val < b.val := hab; have hbc'' : b.val < c.val := hbc; rw [hc] at hbc''; omega⟩
  rcases Finset.mem_insert.mp hσ with rfl | h
  · rw [Equiv.Perm.avoidsPattern_perm123_iff]; intro a b c hab hbc ⟨hab₁, hbc₁⟩
    obtain ⟨hai, hbi, hci⟩ := hneq a b c hab hbc (hab₁.trans hbc₁) hbc₁
    obtain ⟨a', b', c', hab', hbc', ea, eb, ec⟩ := lift_triple_insertMax π hab hbc hai hbi hci
    rw [ea, eb, Fin.castSucc_lt_castSucc_iff] at hab₁
    rw [eb, ec, Fin.castSucc_lt_castSucc_iff] at hbc₁
    exact (Equiv.Perm.avoidsPattern_perm123_iff π).mp h123 a' b' c' hab' hbc' ⟨hab₁, hbc₁⟩
  · rw [Finset.mem_singleton.mp h, Equiv.Perm.avoidsPattern_perm213_iff]
    intro a b c hab hbc ⟨hba, hac⟩
    obtain ⟨hai, hbi, hci⟩ := hneq a b c hab hbc hac (hba.trans hac)
    obtain ⟨a', b', c', hab', hbc', ea, eb, ec⟩ := lift_triple_insertMax π hab hbc hai hbi hci
    rw [eb, ea, Fin.castSucc_lt_castSucc_iff] at hba
    rw [ea, ec, Fin.castSucc_lt_castSucc_iff] at hac
    exact (Equiv.Perm.avoidsPattern_perm213_iff π).mp h213 a' b' c' hab' hbc' ⟨hba, hac⟩

private lemma val_le_one_of_avoids_perm123_perm213 {k : ℕ} {μ : Equiv.Perm (Fin (k + 1))}
    {i : Fin (k + 1)} (hi : μ i = Fin.last k) (h123 : μ.AvoidsPattern perm123)
    (h213 : μ.AvoidsPattern perm213) : i.val ≤ 1 := by
  by_contra hgt; push Not at hgt; have := i.isLt
  let j0 : Fin (k + 1) := ⟨0, by omega⟩; let j1 : Fin (k + 1) := ⟨1, by omega⟩
  have h01 : j0 < j1 := Fin.lt_def.mpr (by dsimp [j0, j1]; omega)
  have h1i : j1 < i := Fin.lt_def.mpr hgt
  have h0_lt : μ j0 < μ i := by
    rw [hi]; exact lt_of_le_of_ne (Fin.le_last _)
      (fun h ↦ (h01.trans h1i).ne (μ.injective (h.trans hi.symm)))
  have h1_lt : μ j1 < μ i := by
    rw [hi]; exact lt_of_le_of_ne (Fin.le_last _) (fun h ↦ h1i.ne (μ.injective (h.trans hi.symm)))
  rcases lt_or_gt_of_ne (μ.injective.ne h01.ne) with hlt | hgt'
  · exact (Equiv.Perm.avoidsPattern_perm123_iff μ).mp h123 j0 j1 i h01 h1i ⟨hlt, h1_lt⟩
  · exact (Equiv.Perm.avoidsPattern_perm213_iff μ).mp h213 j0 j1 i h01 h1i ⟨hgt', h0_lt⟩

/-- For every `1 < n`, $S_n(123, 213)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm123_perm213 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm123, perm213}) := by
  refine Nat.le_induction ?_ (fun k hk ih ↦ ?_) n hn
  · rw [avoidsAllFinset_two_of_subset_three (by decide)]; exact isSignBalanced_univ (by decide)
  · refine isSignBalanced_of_forall_fiberMaxPos fun i ↦ ?_
    by_cases hi : i.val ≤ 1
    · rwa [fiberMaxPos_eq_image_insertMax (insertMax_avoids_perm123_perm213_iff hi),
        isSignBalanced_image_insertMax_iff]
    · rw [show fiberMaxPos (avoidsAllFinset (k + 1) {perm123, perm213}) i = ∅ from
          Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦
            hi (val_le_one_of_avoids_perm123_perm213 (mem_fiberMaxPos.mp hμ).2
              ((mem_avoidsAllFinset.mp (mem_fiberMaxPos.mp hμ).1) _ (by simp))
              ((mem_avoidsAllFinset.mp (mem_fiberMaxPos.mp hμ).1) _ (by simp)))]
      exact isSignBalanced_empty _

/-- For every `1 < n`, $S_n(321, 231)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm321_perm231 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm321, perm231}) := by
  rw [show ({perm321, perm231} : Finset PatternPerm) =
    patternFinsetComplement {perm123, perm213} by decide]
  exact (isSignBalanced_avoidsAllFinset_perm123_perm213 hn).avoidsAllFinset_complement

/-- For every `1 < n`, $S_n(321, 312)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm321_perm312 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm321, perm312}) := by
  rw [show ({perm321, perm312} : Finset PatternPerm) =
    patternFinsetInv {perm321, perm231} by decide]
  exact (isSignBalanced_avoidsAllFinset_perm321_perm231 hn).avoidsAllFinset_inv

/-- For every `1 < n`, $S_n(123, 132)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm123_perm132 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm123, perm132}) := by
  rw [show ({perm123, perm132} : Finset PatternPerm) =
    patternFinsetComplement {perm321, perm312} by decide]
  exact (isSignBalanced_avoidsAllFinset_perm321_perm312 hn).avoidsAllFinset_complement

/-- `Equiv.Perm (Fin 3)` form of the `{123, 213}` sign-balance orbit. -/
theorem isSignBalanced_avoidsPermFinset_orbit_123_213 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsPermFinset n {perm123.perm, perm213.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm321.perm, perm231.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm123.perm, perm132.perm}) ∧
    IsSignBalanced (avoidsPermFinset n {perm321.perm, perm312.perm}) :=
  ⟨isSignBalanced_avoidsPermFinset_pair three_pos _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm123_perm213 hn),
   isSignBalanced_avoidsPermFinset_pair three_pos _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm321_perm231 hn),
   isSignBalanced_avoidsPermFinset_pair three_pos _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm123_perm132 hn),
   isSignBalanced_avoidsPermFinset_pair three_pos _ _ (by decide) (by decide)
      (isSignBalanced_avoidsAllFinset_perm321_perm312 hn)⟩

/-- Explicit even subset $S_4(123, 321) \cap A_4 = \{2143, 3412\}$. -/
theorem avoidsAllFinset_four_perm123_perm321_inter_alternating :
    (avoidsAllFinset 4 {perm123, perm321} : Set (Equiv.Perm (Fin 4))) ∩
      (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) = {perm2143.perm, perm3412.perm} := by
  have hev : {π ∈ avoidsAllFinset 4 {perm123, perm321} | Equiv.Perm.sign π = 1} =
      {(id perm2143.perm : Equiv.Perm (Fin 4)), (id perm3412.perm : Equiv.Perm (Fin 4))} := by
    decide
  ext π; have h := Finset.ext_iff.mp hev π
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at h
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]; exact h

/-- Explicit odd subset $S_4(123, 321) \setminus A_4 = \{3142, 2413\}$. -/
theorem avoidsAllFinset_four_perm123_perm321_sdiff_alternating :
    (avoidsAllFinset 4 {perm123, perm321} : Set (Equiv.Perm (Fin 4))) \
      (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) = {perm3142.perm, perm2413.perm} := by
  have hod : {π ∈ avoidsAllFinset 4 {perm123, perm321} | Equiv.Perm.sign π ≠ 1} =
      {(id perm3142.perm : Equiv.Perm (Fin 4)), (id perm2413.perm : Equiv.Perm (Fin 4))} := by
    decide
  ext π; have h := Finset.ext_iff.mp hod π
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at h
  simp only [Set.mem_sdiff, SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]; exact h

/-- For every `1 < n`, $S_n(123, 321)$ is sign-balanced. -/
theorem isSignBalanced_avoidsAllFinset_perm123_perm321 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsAllFinset n {perm123, perm321}) := by
  rcases lt_or_ge n 5 with hn5 | hn5
  · have hcases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [avoidsAllFinset_two_of_subset_three (by decide)]; exact isSignBalanced_univ (by decide)
    · rw [isSignBalanced_iff_sum_sign_eq_zero]; decide
    · rw [isSignBalanced_iff_sum_sign_eq_zero]; decide
  · rw [avoidsAllFinset_perm123_perm321_eq_empty_of_five_le hn5]; exact isSignBalanced_empty n

/-- `Equiv.Perm (Fin 3)` version: for every `1 < n`, $S_n(123, 321)$ is sign-balanced. -/
theorem isSignBalanced_avoidsPermFinset_perm123_perm321 {n : ℕ} (hn : 1 < n) :
    IsSignBalanced (avoidsPermFinset n {perm123.perm, perm321.perm}) :=
  isSignBalanced_avoidsPermFinset_pair three_pos _ _ (by decide) (by decide)
    (isSignBalanced_avoidsAllFinset_perm123_perm321 hn)

end LengthThreePairs

/-! ### 4. Four-Pattern and Full Length-Three Sign-Balance Classifications -/

section LengthThreeClassification

/-- The exceptional sign-balanced length-3 subset `{132, 213, 231, 312}` in `Equiv.Perm (Fin 3)`.
-/
def exceptionalLengthThreePerms : Finset (Equiv.Perm (Fin 3)) :=
  {perm132.perm, perm213.perm, perm231.perm, perm312.perm}
theorem exceptionalLengthThreePerms_def :
    exceptionalLengthThreePerms = {perm132.perm, perm213.perm, perm231.perm, perm312.perm} := rfl

/-- The exceptional sign-balanced length-3 pattern set `{132, 213, 231, 312}` in `PatternPerm`. -/
def exceptionalLengthThreePatterns : Finset PatternPerm := {perm132, perm213, perm231, perm312}
theorem exceptionalLengthThreePatterns_def :
    exceptionalLengthThreePatterns = {perm132, perm213, perm231, perm312} := rfl

@[simp, grind =] theorem image_ofPerm_exceptionalLengthThreePerms :
    exceptionalLengthThreePerms.image (ofPerm three_pos) = exceptionalLengthThreePatterns := by
  let p1 : Equiv.Perm (Fin 3) := perm132.perm; let p2 : Equiv.Perm (Fin 3) := perm213.perm
  let p3 : Equiv.Perm (Fin 3) := perm231.perm; let p4 : Equiv.Perm (Fin 3) := perm312.perm
  change ({p1, p2, p3, p4} : Finset (Equiv.Perm (Fin 3))).image (ofPerm three_pos) =
    exceptionalLengthThreePatterns
  have h1 : ofPerm three_pos p1 = perm132 := by decide
  have h2 : ofPerm three_pos p2 = perm213 := by decide
  have h3 : ofPerm three_pos p3 = perm231 := by decide
  have h4 : ofPerm three_pos p4 = perm312 := by decide
  rw [exceptionalLengthThreePatterns_def]; ext σ; simp [Finset.mem_insert, h1, h2, h3, h4]

/-- For every `1 < n` with `Even (n.choose 2)`, $S_n(132, 213, 231, 312) = \{1, \mathrm{revPerm}\}$
is not sign-balanced. -/
theorem not_isSignBalanced_avoidsAllFinset_exceptional_of_even {n : ℕ} (hn : 1 < n)
    (heven : Even (n.choose 2)) :
    ¬ IsSignBalanced (avoidsAllFinset n exceptionalLengthThreePatterns) := by
  rw [exceptionalLengthThreePatterns_def, avoidsAllFinset_perm132_perm213_perm231_perm312,
    isSignBalanced_iff_sum_sign_eq_zero, Finset.sum_pair (one_ne_revPerm hn),
    show (Fin.revPerm : Equiv.Perm (Fin n)) = permComplement 1 by rw [permComplement_def, mul_one],
    sign_permComplement, heven.neg_one_pow, one_mul, map_one]; decide

/-- Concrete witness at `n = 4`: $S_4(132, 213, 231, 312)$ is not sign-balanced. -/
theorem not_isSignBalanced_avoidsAllFinset_four_exceptional :
    ¬ IsSignBalanced (avoidsAllFinset 4 exceptionalLengthThreePatterns) :=
  not_isSignBalanced_avoidsAllFinset_exceptional_of_even (by decide) (by decide)

private lemma ne_exceptional_and_isSignBalancedPatterns_of_forall {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (h : ∀ n, 1 < n → IsSignBalanced (avoidsAllFinset n R)) :
    R ≠ exceptionalLengthThreePatterns ∧ IsSignBalancedPatterns R := by
  refine ⟨fun heq ↦ not_isSignBalanced_avoidsAllFinset_four_exceptional (heq ▸ h 4 (by decide)), ?_⟩
  obtain ⟨S, rfl, _⟩ := image_ofPerm_three_surj hR
  rw [isSignBalancedPatterns_image_ofPerm_iff three_pos]
  have h3 := h 3 (by decide)
  rw [← avoidsPermFinset_eq_avoidsAllFinset three_pos, avoidsPermFinset_self three_pos] at h3
  rw [show S = Finset.univ \ (Finset.univ \ S) from
    (Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)).symm]
  exact IsSignBalanced.sdiff Finset.sdiff_subset (isSignBalanced_univ (by decide)) h3

private lemma isSignBalancedPatterns_complement_iff_of_subset_three {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) :
    IsSignBalancedPatterns (patternFinsetComplement R) ↔ IsSignBalancedPatterns R := by
  rw [isSignBalancedPatterns_iff_sum_sign_eq_zero, isSignBalancedPatterns_iff_sum_sign_eq_zero,
    patternFinsetComplement_def,
    Finset.sum_image (Function.Involutive.injective PatternPerm.complement_complement).injOn]
  have hneg : (∑ x ∈ R, (Equiv.Perm.sign x.complement.perm : ℤ)) =
      -(∑ x ∈ R, (Equiv.Perm.sign x.perm : ℤ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rcases eq_of_size_eq_three (mem_permsOfSize.mp (hR hσ)) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hneg, neg_eq_zero]

private lemma isSignBalanced_card_four_of_notMem_perm123_mem_perm321 {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (hcard : R.card = 4) (h123 : perm123 ∉ R) (h321 : perm321 ∈ R)
    (hbal : IsSignBalancedPatterns R) :
    ∀ n, 1 < n → IsSignBalanced (avoidsAllFinset n R) := by
  intro n hn
  rcases five_cases_of_notMem_perm123 hR hcard h123 with rfl | rfl | rfl | rfl | rfl
  · exact absurd h321 (by decide)
  · rw [isSignBalancedPatterns_iff_sum_sign_eq_zero] at hbal; exact absurd hbal (by decide)
  · rw [isSignBalancedPatterns_iff_sum_sign_eq_zero] at hbal; exact absurd hbal (by decide)
  · rw [avoidsAllFinset_perm213_perm231_perm312_perm321]
    exact isSignBalanced_pair_one_of_sign_neg_one (one_ne_permSwapLast hn) (sign_permSwapLast hn)
  · rw [avoidsAllFinset_perm132_perm231_perm312_perm321]
    exact isSignBalanced_pair_one_of_sign_neg_one (one_ne_permSwapFirst hn) (sign_permSwapFirst hn)

/-- Four-pattern length-3 classification: for `R ⊆ permsOfSize 3` with `|R| = 4`, $S_n(R)$ is
sign-balanced for every `n > 1` iff `R ≠ {132, 213, 231, 312}` and `R` is sign-balanced. -/
theorem forall_isSignBalanced_avoidsAllFinset_card_four_iff {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (hcard : R.card = 4) :
    (∀ n, 1 < n → IsSignBalanced (avoidsAllFinset n R)) ↔
      R ≠ exceptionalLengthThreePatterns ∧ IsSignBalancedPatterns R := by
  refine ⟨ne_exceptional_and_isSignBalancedPatterns_of_forall hR, fun ⟨hne, hbal⟩ ↦ ?_⟩
  by_cases h123 : perm123 ∈ R
  · by_cases h321 : perm321 ∈ R
    · intro n hn
      have hsub : {perm123, perm321} ⊆ R := fun σ hσ ↦
        (Finset.mem_insert.mp hσ).elim (· ▸ h123) (fun h ↦ Finset.mem_singleton.mp h ▸ h321)
      rcases lt_or_ge n 5 with hn5 | hn5
      · have hcases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [avoidsAllFinset_two_of_subset_three hR]; exact isSignBalanced_univ (by decide)
        · obtain ⟨S, rfl, _⟩ := image_ofPerm_three_surj hR
          rw [← avoidsPermFinset_eq_avoidsAllFinset three_pos, avoidsPermFinset_self three_pos]
          exact IsSignBalanced.sdiff (Finset.subset_univ S) (isSignBalanced_univ (by decide))
            ((isSignBalancedPatterns_image_ofPerm_iff three_pos S).mp hbal)
        · have hne1 : R ≠ {perm123, perm321, perm132, perm213} := fun h ↦ by
            rw [h, isSignBalancedPatterns_iff_sum_sign_eq_zero] at hbal
            exact absurd hbal (by decide)
          have hne2 : R ≠ {perm123, perm321, perm231, perm312} := fun h ↦ by
            rw [h, isSignBalancedPatterns_iff_sum_sign_eq_zero] at hbal
            exact absurd hbal (by decide)
          rw [avoidsAllFinset_four_eq_empty_of_perm123_perm321_subset hR hcard hsub hne1 hne2]
          exact isSignBalanced_empty 4
      · rw [avoidsAllFinset_eq_empty_of_perm123_perm321_subset hsub hn5]
        exact isSignBalanced_empty n
    · intro n hn
      obtain ⟨hR', hcard'⟩ := patternFinsetComplement_subset_and_card hR
      rw [← isSignBalanced_avoidsAllFinset_complement_iff]
      exact isSignBalanced_card_four_of_notMem_perm123_mem_perm321 hR' (hcard'.trans hcard)
        (by rw [mem_patternFinsetComplement, PatternPerm.complement_perm123]; exact h321)
        (by rw [mem_patternFinsetComplement, PatternPerm.complement_perm321]; exact h123)
        ((isSignBalancedPatterns_complement_iff_of_subset_three hR).mpr hbal) n hn
  · by_cases h321 : perm321 ∈ R
    · exact isSignBalanced_card_four_of_notMem_perm123_mem_perm321 hR hcard h123 h321 hbal
    · exfalso; refine hne (Finset.eq_of_subset_of_card_le (fun σ hσ ↦ ?_) ?_)
      · rw [exceptionalLengthThreePatterns_def]
        rcases eq_of_size_eq_three (mem_permsOfSize.mp (hR hσ)) with
          rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | decide | exact absurd hσ h123 | exact absurd hσ h321
      · rw [hcard, exceptionalLengthThreePatterns_def]; decide

/-- `Equiv.Perm (Fin 3)` 4-element subset version of the sign-balance characterization. -/
theorem forall_isSignBalanced_avoidsPermFinset_card_four_iff {S : Finset (Equiv.Perm (Fin 3))}
    (hcard : S.card = 4) :
    (∀ n, 1 < n → IsSignBalanced (avoidsPermFinset n S)) ↔
      S ≠ exceptionalLengthThreePerms ∧ IsSignBalanced S := by
  simp only [avoidsPermFinset_eq_avoidsAllFinset three_pos]
  obtain ⟨hR, hRcard⟩ := image_ofPerm_three_subset_and_card S
  rw [forall_isSignBalanced_avoidsAllFinset_card_four_iff hR (hRcard.trans hcard),
    isSignBalancedPatterns_image_ofPerm_iff three_pos, ← image_ofPerm_exceptionalLengthThreePerms]
  exact and_congr_left' (Finset.image_injective (ofPerm_injective three_pos)).ne_iff

private lemma isSignBalanced_avoidsAllFinset_card_two {R : Finset PatternPerm}
    (hR : R ⊆ permsOfSize 3) (hcard : R.card = 2) (hbal : IsSignBalancedPatterns R) :
    ∀ n, 1 < n → IsSignBalanced (avoidsAllFinset n R) := by
  have heq : #{σ ∈ R | Even (inversionCount σ.perm)} =
      #{σ ∈ R | Odd (inversionCount σ.perm)} := hbal
  have hod_eq : {σ ∈ R | Odd (inversionCount σ.perm)} = {σ ∈ R | ¬ Even (inversionCount σ.perm)} :=
    Finset.filter_congr fun _ _ ↦ Nat.not_even_iff_odd.symm
  have hsum := card_filter_add_card_filter_not (s := R) (fun σ ↦ Even (inversionCount σ.perm))
  rw [← hod_eq, hcard] at hsum
  obtain ⟨e, he_eq⟩ := card_eq_one.mp (by omega : #{σ ∈ R | Even (inversionCount σ.perm)} = 1)
  obtain ⟨o, ho_eq⟩ := card_eq_one.mp (by omega : #{σ ∈ R | Odd (inversionCount σ.perm)} = 1)
  obtain ⟨heR, he_ev⟩ := Finset.mem_filter.mp (he_eq ▸ Finset.mem_singleton_self e)
  obtain ⟨hoR, ho_od⟩ := Finset.mem_filter.mp (ho_eq ▸ Finset.mem_singleton_self o)
  rw [even_inversionCount_iff_sign_eq_one] at he_ev
  rw [odd_inversionCount_iff_sign_eq_neg_one] at ho_od
  have hR_pair : R = {e, o} := by
    ext σ; have hpart : σ ∈ R ↔ σ ∈ {τ ∈ R | Even (inversionCount τ.perm)} ∨
        σ ∈ {τ ∈ R | Odd (inversionCount τ.perm)} := by
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ (Nat.even_or_odd (inversionCount σ.perm)).imp (⟨h, ·⟩) (⟨h, ·⟩),
        fun h ↦ h.elim And.left And.left⟩
    rw [hpart, he_eq, ho_eq, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton]
  have he_cases : e = perm123 ∨ e = perm231 ∨ e = perm312 := by
    rcases eq_of_size_eq_three (mem_permsOfSize.mp (hR heR)) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd he_ev (by decide)
  have ho_cases : o = perm132 ∨ o = perm213 ∨ o = perm321 := by
    rcases eq_of_size_eq_three (mem_permsOfSize.mp (hR hoR)) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd ho_od (by decide)
  intro n hn; rw [hR_pair]
  rcases he_cases with rfl | rfl | rfl <;> rcases ho_cases with rfl | rfl | rfl
  · exact isSignBalanced_avoidsAllFinset_perm123_perm132 hn
  · exact isSignBalanced_avoidsAllFinset_perm123_perm213 hn
  · exact isSignBalanced_avoidsAllFinset_perm123_perm321 hn
  · rw [Finset.pair_comm]; exact isSignBalanced_avoidsAllFinset_perm132_perm231 hn
  · exact isSignBalanced_avoidsAllFinset_perm231_perm213 hn
  · rw [Finset.pair_comm]; exact isSignBalanced_avoidsAllFinset_perm321_perm231 hn
  · rw [Finset.pair_comm]; exact isSignBalanced_avoidsAllFinset_perm132_perm312 hn
  · exact isSignBalanced_avoidsAllFinset_perm312_perm213 hn
  · rw [Finset.pair_comm]; exact isSignBalanced_avoidsAllFinset_perm321_perm312 hn
private lemma avoidsAllFinset_permsOfSize_three_eq_empty {n : ℕ} (hn : 3 ≤ n) :
    avoidsAllFinset n (permsOfSize 3) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro π hπ
  let e : Fin 3 ↪o Fin n := OrderEmbedding.ofStrictMono (fun i : Fin 3 ↦ ⟨i.val, by omega⟩)
    fun _ _ hij ↦ hij
  let σ : PatternPerm := PatternPerm.ofTuple three_pos (fun i ↦ π (e i))
    (π.injective.comp e.injective)
  exact (mem_avoidsAllFinset.mp hπ) σ (mem_permsOfSize.mpr rfl)
    ((Equiv.Perm.containsPattern_iff_exists_ofTuple_eq π σ).mpr ⟨e, rfl⟩)

/-- Full length-3 pattern classification: for any finite set `R` of length-3 patterns, $S_n(R)$ is
sign-balanced for every `n > 1` iff `R ≠ {132, 213, 231, 312}` and `R` is sign-balanced. -/
theorem forall_isSignBalanced_avoidsAllFinset_length_three_iff {R : Finset PatternPerm}
    (hR : ∀ σ ∈ R, σ.size = 3) :
    (∀ n, 1 < n → IsSignBalanced (avoidsAllFinset n R)) ↔
      R ≠ exceptionalLengthThreePatterns ∧ IsSignBalancedPatterns R := by
  have hRsub : R ⊆ permsOfSize 3 := fun σ hσ ↦ mem_permsOfSize.mpr (hR σ hσ)
  refine ⟨ne_exceptional_and_isSignBalancedPatterns_of_forall hRsub, fun ⟨hne, hbal⟩ ↦ ?_⟩
  obtain ⟨m, hm⟩ := hbal.card_even
  have hle6 : R.card ≤ 6 := (show (permsOfSize 3).card = 6 by rw [card_permsOfSize]; decide) ▸
    Finset.card_le_card hRsub
  have hcard_cases : R.card = 0 ∨ R.card = 2 ∨ R.card = 4 ∨ R.card = 6 := by omega
  rcases hcard_cases with hc0 | hc2 | hc4 | hc6
  · rw [card_eq_zero.mp hc0]; intro n hn; rw [avoidsAllFinset_empty]
    exact isSignBalanced_univ hn
  · exact isSignBalanced_avoidsAllFinset_card_two hRsub hc2 hbal
  · exact (forall_isSignBalanced_avoidsAllFinset_card_four_iff hRsub hc4).mpr ⟨hne, hbal⟩
  · rw [Finset.eq_of_subset_of_card_le hRsub (by rw [hc6, card_permsOfSize]; decide)]
    intro n hn; rcases lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      rw [avoidsAllFinset_two_of_subset_three (Finset.Subset.refl _)]
      exact isSignBalanced_univ (by decide)
    · rw [avoidsAllFinset_permsOfSize_three_eq_empty hn3]; exact isSignBalanced_empty n

/-- Full length-3 classification on `Finset (Equiv.Perm (Fin 3))`: $S_n(S)$ is sign-balanced for
every `n > 1` iff `S ≠ {132, 213, 231, 312}` and `S` is sign-balanced. -/
theorem forall_isSignBalanced_avoidsPermFinset_iff (S : Finset (Equiv.Perm (Fin 3))) :
    (∀ n, 1 < n → IsSignBalanced (avoidsPermFinset n S)) ↔
      S ≠ exceptionalLengthThreePerms ∧ IsSignBalanced S := by
  simp only [avoidsPermFinset_eq_avoidsAllFinset three_pos]
  have hsz : ∀ σ ∈ S.image (ofPerm three_pos), σ.size = 3 := fun σ hσ ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hσ; rfl
  rw [forall_isSignBalanced_avoidsAllFinset_length_three_iff hsz,
    isSignBalancedPatterns_image_ofPerm_iff three_pos,
    ← image_ofPerm_exceptionalLengthThreePerms]
  exact and_congr_left' (Finset.image_injective (ofPerm_injective three_pos)).ne_iff
/-- List-of-patterns version of the length-3 classification for arbitrary
`l : List (Equiv.Perm (Fin 3))` (allowing repeats or `l = []`). -/
theorem forall_isSignBalanced_avoidsPermFinset_list_iff (l : List (Equiv.Perm (Fin 3))) :
    (∀ n, 1 < n → IsSignBalanced (avoidsPermFinset n l.toFinset)) ↔
      l.toFinset ≠ exceptionalLengthThreePerms ∧ IsSignBalanced l.toFinset :=
  forall_isSignBalanced_avoidsPermFinset_iff l.toFinset
/-- Unrestricted 4-pattern version of the length-3 sign-balance characterization for arbitrary
`(σ₁ σ₂ σ₃ σ₄ : Equiv.Perm (Fin 3))` (without assuming distinctness). -/
theorem forall_isSignBalanced_avoidsPermFinset_four_iff (σ₁ σ₂ σ₃ σ₄ : Equiv.Perm (Fin 3)) :
    (∀ n, 1 < n → IsSignBalanced (avoidsPermFinset n {σ₁, σ₂, σ₃, σ₄})) ↔
      ({σ₁, σ₂, σ₃, σ₄} : Finset (Equiv.Perm (Fin 3))) ≠ exceptionalLengthThreePerms ∧
        IsSignBalanced ({σ₁, σ₂, σ₃, σ₄} : Finset (Equiv.Perm (Fin 3))) :=
  forall_isSignBalanced_avoidsPermFinset_iff {σ₁, σ₂, σ₃, σ₄}

/-- Affirmative resolution of the existence problem for sign-balanced pattern-avoiding classes:
there exists a nonempty finite set of patterns `R` such that $S_n(R)$ is nonempty for all `n` and
sign-balanced for every integer `n > 1`. -/
theorem exists_nonempty_signBalanced_avoidsAllFinset :
    ∃ R : Finset PatternPerm,
      R.Nonempty ∧ (∀ n, (avoidsAllFinset n R).Nonempty) ∧
        ∀ n, 1 < n → IsSignBalanced (avoidsAllFinset n R) :=
  ⟨{perm132, perm231}, Finset.insert_nonempty _ _,
    fun _ ↦ ⟨1, avoidsAllFinset_anti (by decide) one_avoids_nonincreasing⟩,
    fun _ hn ↦ isSignBalanced_avoidsAllFinset_perm132_perm231 hn⟩
/-- Length-3 existence witness in `Equiv.Perm (Fin 3)`: there exists a nonempty proper subset
`S ⊂ S_3` such that $S_n(S)$ is sign-balanced for every integer `n > 1`. -/
theorem exists_nonempty_lengthThree_signBalanced_avoidsPermFinset :
    ∃ S : Finset (Equiv.Perm (Fin 3)),
      S.Nonempty ∧ S ⊂ Finset.univ ∧
        ∀ n, 1 < n → IsSignBalanced (avoidsPermFinset n S) := by
  let a : Equiv.Perm (Fin 3) := perm132.perm; let b : Equiv.Perm (Fin 3) := perm231.perm
  refine ⟨{a, b}, Finset.insert_nonempty _ _, ?_, fun _ hn ↦
    (isSignBalanced_avoidsPermFinset_orbit_132_231 hn).1⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩
  have h1 : (1 : Equiv.Perm (Fin 3)) ∈ ({a, b} : Finset (Equiv.Perm (Fin 3))) :=
    h ▸ Finset.mem_univ 1
  exact absurd h1 (by decide)
end LengthThreeClassification
end Papers.arxiv_2306_00033
