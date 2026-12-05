module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13767.Defs

/-!
# Insertion, Deletion, Active Sites, Direct Sums, and `2 1`-Prefix Reductions

Combinatorial insertion/deletion bijections, active-site fiber decompositions, general direct-sum
pattern containment, and `2 1 ⊕ τ` prefix reductions for Yujie Du and Philip B. Zhang,
*On enumeration of pattern-avoiding Fishburn permutations* (`arXiv:2302.13767v1`, staged in
`Fishburn.tex`):

- General position/value insertion and deletion (`insertAt`, `deleteAt`, `insertAtEquiv`) and
  pattern containment/avoidance monotonicity (`containsPattern_insertAt`,
  `avoidsPattern_deleteAt`).
- Active sites (`IsActiveSite`, `activeSites`), `Fin.last n`-deletion stability
  (`deleteAt_mem_fishburnAvoiding_of_last`), the fiber bijection `activeSitesEquiv`, and the
  active-site sum identity (`card_fishburnAvoiding_succ_eq_sum_activeSites`).
- Direct-sum pattern containment (`containsPattern_directSum_iff`), sum-indecomposable avoidance
  (`avoidsPattern_directSum_of_isSumIndecomposable`), and `2 1`-prefix reductions
  (`prependTwoOne`, `prependTwoOneEquiv`).

## Main declarations

- `insertAt`, `deleteAt`, `insertAtEquiv`, `containsPattern_insertAt`, `avoidsPattern_deleteAt`.
- `IsActiveSite`, `activeSites`, `activeSitesEquiv`, `card_filter_deleteAt_eq_card_activeSites`,
  `card_fishburnAvoiding_succ_eq_sum_activeSites`.
- `containsPattern_directSum_iff`, `avoidsPattern_directSum_of_isSumIndecomposable`,
  `headLastPerm_isFishburn`, `headLastPerm_avoidsPattern_of_perm231_le`.
- `prependTwoOne`, `prependTwoOneEquiv`, `isFishburn_prependTwoOne_iff`,
  `containsPattern_prependTwoOne_iff`, `avoidsPattern_prependTwoOne_iff_of_perm_head`,
  `avoidsPattern_prependTwoOne_directSum_one_iff`,
  `avoidsPattern_prependTwoOne_directSum_perm21_iff`.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v1`):
  - Section 1 (direct sum `σ ⊕ τ` and active-site definition, line 220):
    `IsActiveSite`, `activeSites`, `activeSitesEquiv`,
    `card_fishburnAvoiding_succ_eq_sum_activeSites`, `containsPattern_directSum_iff`.
  - Sections 2–4 (`2 1`-prefix reductions and maximum-insertion arguments):
    `insertAt`, `deleteAt`, `prependTwoOne`, `prependTwoOneEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section InsertAtAndDeleteAt

/-- Insert value `v : Fin (n + 1)` at position `j : Fin (n + 1)` into `τ : Perm (Fin n)`,
shifting positions `≥ j` and values `≥ v` up by `1` via `Fin.succAbove`. -/
@[expose] def insertAt {n : ℕ} (τ : Perm (Fin n)) (j v : Fin (n + 1)) : Perm (Fin (n + 1)) where
  toFun := j.succAboveCases v fun i ↦ v.succAbove (τ i)
  invFun := v.succAboveCases j fun y ↦ j.succAbove (τ.symm y)
  left_inv x := Fin.succAboveCases j (by simp) (fun i ↦ by simp) x
  right_inv y := Fin.succAboveCases v (by simp) (fun i ↦ by simp) y

/-- Definitional unfolding of `insertAt` on entries. -/
theorem insertAt_def {n : ℕ} (τ : Perm (Fin n)) (j v x : Fin (n + 1)) :
    insertAt τ j v x = j.succAboveCases v (fun i ↦ v.succAbove (τ i)) x := rfl

/-- Definitional unfolding of `(insertAt τ j v).symm` on values. -/
theorem insertAt_symm_def {n : ℕ} (τ : Perm (Fin n)) (j v y : Fin (n + 1)) :
    (insertAt τ j v).symm y = v.succAboveCases j (fun i ↦ j.succAbove (τ.symm i)) y := rfl

@[simp, grind =] theorem insertAt_apply_self {n : ℕ} (τ : Perm (Fin n)) (j v : Fin (n + 1)) :
    insertAt τ j v j = v := by rw [insertAt_def]; simp

@[simp, grind =] theorem insertAt_apply_succAbove {n : ℕ} (τ : Perm (Fin n)) (j v : Fin (n + 1))
    (i : Fin n) : insertAt τ j v (j.succAbove i) = v.succAbove (τ i) := by rw [insertAt_def]; simp

@[simp, grind =] theorem insertAt_symm_self {n : ℕ} (τ : Perm (Fin n)) (j v : Fin (n + 1)) :
    (insertAt τ j v).symm v = j := by rw [insertAt_symm_def]; simp

@[simp, grind =] theorem insertAt_symm_succAbove {n : ℕ} (τ : Perm (Fin n)) (j v : Fin (n + 1))
    (y : Fin n) : (insertAt τ j v).symm (v.succAbove y) = j.succAbove (τ.symm y) := by
  rw [insertAt_symm_def]; simp

/-- Remove position `j` and value `ω j` from `ω : Perm (Fin (n + 1))`, standardizing the
remaining entries onto `Perm (Fin n)`. -/
def deleteAt {n : ℕ} (ω : Perm (Fin (n + 1))) (j : Fin (n + 1)) : Perm (Fin n) :=
  let v := ω j
  have hne_v : ∀ i : Fin n, ω (j.succAbove i) ≠ v := fun i h ↦ j.succAbove_ne i (ω.injective h)
  have hne_j : ∀ y : Fin n, ω.symm (v.succAbove y) ≠ j := fun y h ↦
    v.succAbove_ne y ((ω.apply_symm_apply _).symm.trans (congrArg ω h))
  { toFun := fun i ↦ (finSuccAboveEquiv v).symm ⟨ω (j.succAbove i), hne_v i⟩
    invFun := fun y ↦ (finSuccAboveEquiv j).symm ⟨ω.symm (v.succAbove y), hne_j y⟩
    left_inv := fun i ↦ by
      apply (finSuccAboveEquiv j).injective; ext
      have hs : v.succAbove ((finSuccAboveEquiv v).symm ⟨ω (j.succAbove i), hne_v i⟩) =
          ω (j.succAbove i) :=
        congrArg Subtype.val ((finSuccAboveEquiv v).apply_symm_apply ⟨ω (j.succAbove i), hne_v i⟩)
      simp only [Equiv.apply_symm_apply, finSuccAboveEquiv_apply, hs, Equiv.symm_apply_apply]
    right_inv := fun y ↦ by
      apply (finSuccAboveEquiv v).injective; ext
      have hs : j.succAbove ((finSuccAboveEquiv j).symm ⟨ω.symm (v.succAbove y), hne_j y⟩) =
          ω.symm (v.succAbove y) :=
        congrArg Subtype.val
          ((finSuccAboveEquiv j).apply_symm_apply ⟨ω.symm (v.succAbove y), hne_j y⟩)
      simp only [Equiv.apply_symm_apply, finSuccAboveEquiv_apply, hs] }

@[simp, grind =] theorem succAbove_deleteAt {n : ℕ} (ω : Perm (Fin (n + 1))) (j : Fin (n + 1))
    (i : Fin n) : (ω j).succAbove (deleteAt ω j i) = ω (j.succAbove i) :=
  congrArg Subtype.val ((finSuccAboveEquiv (ω j)).apply_symm_apply
    ⟨ω (j.succAbove i), fun h ↦ j.succAbove_ne i (ω.injective h)⟩)

@[simp, grind =] theorem deleteAt_insertAt {n : ℕ} (τ : Perm (Fin n)) (j v : Fin (n + 1)) :
    deleteAt (insertAt τ j v) j = τ := by
  ext i
  have h := succAbove_deleteAt (insertAt τ j v) j i
  rw [insertAt_apply_self, insertAt_apply_succAbove] at h
  exact congrArg Fin.val (Fin.succAbove_right_injective h)

@[simp, grind =] theorem insertAt_deleteAt {n : ℕ} (ω : Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    insertAt (deleteAt ω j) j (ω j) = ω := by
  ext x
  refine Fin.succAboveCases j ?_ (fun i ↦ ?_) x
  · rw [insertAt_apply_self]
  · rw [insertAt_apply_succAbove, succAbove_deleteAt]

/-- Inserting `0` via `insertAt` coincides with `insertMin`. -/
theorem insertAt_zero_eq_insertMin {n : ℕ} (τ : Perm (Fin n)) (j : Fin (n + 1)) :
    insertAt τ j 0 = insertMin τ j := by
  ext x
  refine Fin.succAboveCases j ?_ (fun i ↦ ?_) x
  · simp [insertAt_apply_self, insertMin_apply_self]
  · rw [insertAt_apply_succAbove, insertMin_apply_succAbove]
    exact congrArg Fin.val (congrFun Fin.succAbove_zero (τ i))

/-- Canonical bijection `{ω : Perm (Fin (n + 1)) // ω j = v} ≃ Perm (Fin n)` obtained by
deleting position `j` and value `v`. -/
def insertAtEquiv (n : ℕ) (j v : Fin (n + 1)) :
    {ω : Perm (Fin (n + 1)) // ω j = v} ≃ Perm (Fin n) where
  toFun ω := deleteAt ω.1 j
  invFun τ := ⟨insertAt τ j v, insertAt_apply_self τ j v⟩
  left_inv ω := Subtype.ext <| by have h := insertAt_deleteAt ω.1 j; rwa [ω.2] at h
  right_inv τ := deleteAt_insertAt τ j v

@[simp, grind =] theorem insertAtEquiv_apply (n : ℕ) (j v : Fin (n + 1))
    (ω : {ω : Perm (Fin (n + 1)) // ω j = v}) : insertAtEquiv n j v ω = deleteAt ω.1 j := by rfl

@[simp, grind =] theorem coe_insertAtEquiv_symm (n : ℕ) (j v : Fin (n + 1)) (τ : Perm (Fin n)) :
    ((insertAtEquiv n j v).symm τ : Perm (Fin (n + 1))) = insertAt τ j v := by rfl

/-- Inserting any entry preserves classical pattern containment. -/
theorem containsPattern_insertAt {n : ℕ} {τ : Perm (Fin n)} {π : PatternPerm}
    (h : τ.ContainsPattern π) (j v : Fin (n + 1)) : (insertAt τ j v).ContainsPattern π := by
  rw [containsPattern_iff_exists_orderEmbedding] at h ⊢
  rcases h with ⟨e, hiso⟩
  refine ⟨e.trans (Fin.succAboveOrderEmb j), (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
  change insertAt τ j v (j.succAbove (e a)) < insertAt τ j v (j.succAbove (e b)) ↔
    π.perm a < π.perm b
  rw [insertAt_apply_succAbove, insertAt_apply_succAbove, (Fin.strictMono_succAbove v).lt_iff_lt]
  exact (isOrderIsomorphic_def _ _).mp hiso a b

/-- Deleting any position preserves classical pattern avoidance. -/
theorem avoidsPattern_deleteAt {n : ℕ} {ω : Perm (Fin (n + 1))} {π : PatternPerm}
    (h : ω.AvoidsPattern π) (j : Fin (n + 1)) : (deleteAt ω j).AvoidsPattern π := by
  rw [avoidsPattern_iff] at h ⊢; intro hc
  have h1 := containsPattern_insertAt hc j (ω j); rw [insertAt_deleteAt] at h1; exact h h1

end InsertAtAndDeleteAt

section ActiveSites

/-- Position `j : Fin (n + 1)` is an *active site* of `τ : Perm (Fin n)` with respect to `pats`
when inserting `Fin.last n` at `j` produces a permutation in `fishburnAvoiding (n + 1) pats`. -/
@[expose] def IsActiveSite {n : ℕ} (pats : List PatternPerm) (τ : Perm (Fin n))
    (j : Fin (n + 1)) : Prop :=
  insertAt τ j (Fin.last n) ∈ fishburnAvoiding (n + 1) pats

/-- Definitional unfolding of `IsActiveSite`. -/
theorem isActiveSite_def {n : ℕ} (pats : List PatternPerm) (τ : Perm (Fin n))
    (j : Fin (n + 1)) :
    IsActiveSite pats τ j ↔ insertAt τ j (Fin.last n) ∈ fishburnAvoiding (n + 1) pats := Iff.rfl

@[simp, grind =] theorem isActiveSite_iff {n : ℕ} (pats : List PatternPerm) (τ : Perm (Fin n))
    (j : Fin (n + 1)) :
    IsActiveSite pats τ j ↔ insertAt τ j (Fin.last n) ∈ fishburnAvoiding (n + 1) pats := Iff.rfl

/-- Computable `DecidablePred` instance for `IsActiveSite`. -/
instance instDecidablePredIsActiveSite {n : ℕ} (pats : List PatternPerm) (τ : Perm (Fin n)) :
    DecidablePred (IsActiveSite pats τ) :=
  fun j ↦ inferInstanceAs (Decidable (insertAt τ j (Fin.last n) ∈ fishburnAvoiding (n + 1) pats))

/-- The finset of active sites `j : Fin (n + 1)` of `τ : Perm (Fin n)` with respect to `pats`. -/
@[expose] def activeSites {n : ℕ} (pats : List PatternPerm) (τ : Perm (Fin n)) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter (IsActiveSite pats τ)

/-- Definitional unfolding of `activeSites`. -/
theorem activeSites_def {n : ℕ} (pats : List PatternPerm) (τ : Perm (Fin n)) :
    activeSites pats τ = Finset.univ.filter (IsActiveSite pats τ) := rfl

@[simp, grind =] theorem mem_activeSites {n : ℕ} {pats : List PatternPerm} {τ : Perm (Fin n)}
    {j : Fin (n + 1)} :
    j ∈ activeSites pats τ ↔ insertAt τ j (Fin.last n) ∈ fishburnAvoiding (n + 1) pats := by
  simp only [activeSites_def, Finset.mem_filter, Finset.mem_univ, true_and, isActiveSite_def]

private lemma val_succAbove_eq {n : ℕ} (j : Fin (n + 1)) (x : Fin n) :
    (j.succAbove x).val = if x.val < j.val then x.val else x.val + 1 := by
  by_cases h : x.castSucc < j
  · have h' : x.val < j.val := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc,
      ite_eq_left_iff.mpr fun hc ↦ absurd h' hc]
  · have h' : ¬ x.val < j.val := by have : j.val ≤ x.val := not_lt.mp h; omega
    rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h), Fin.val_succ,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h']

/-- Deleting the maximum entry `Fin.last n` at `j` preserves values at `j.succAbove i`. -/
theorem val_deleteAt_of_eq_last {n : ℕ} {ω : Perm (Fin (n + 1))} {j : Fin (n + 1)}
    (hj : ω j = Fin.last n) (i : Fin n) :
    (deleteAt ω j i).val = (ω (j.succAbove i)).val := by
  have h := succAbove_deleteAt ω j i; rw [hj, Fin.succAbove_last] at h; exact congrArg Fin.val h

/-- Deleting `Fin.last n` from a Fishburn permutation preserves the Fishburn property. -/
theorem isFishburn_deleteAt_of_eq_last {n : ℕ} {ω : Perm (Fin (n + 1))} {j : Fin (n + 1)}
    (hf : ω.IsFishburn) (hj : ω j = Fin.last n) : (deleteAt ω j).IsFishburn := by
  rw [isFishburn_iff_forall] at hf ⊢
  intro i k m hik hkm hmi hikv hsucc
  have hvi := val_deleteAt_of_eq_last hj i
  have hvk := val_deleteAt_of_eq_last hj k
  have hvm := val_deleteAt_of_eq_last hj m
  have hmi' : ω (j.succAbove m) < ω (j.succAbove i) :=
    Fin.lt_def.mpr (by rw [← hvm, ← hvi]; exact hmi)
  have hikv' : ω (j.succAbove i) < ω (j.succAbove k) :=
    Fin.lt_def.mpr (by rw [← hvi, ← hvk]; exact hikv)
  have hkm' : j.succAbove k < j.succAbove m := (Fin.strictMono_succAbove j) hkm
  have hsucc' : (ω (j.succAbove i)).val = (ω (j.succAbove m)).val + 1 := by omega
  by_cases hjk : j.val = i.val + 1
  · have hi_lt : i.val < j.val := by omega
    have hm_ge : ¬ m.val < j.val := by have : k.val < m.val := hkm; omega
    have h1 : j.val = (j.succAbove i).val + 1 := by
      rw [val_succAbove_eq, ite_eq_left_iff.mpr fun hc ↦ absurd hi_lt hc]; omega
    have hjm : j < j.succAbove m := Fin.lt_def.mpr <| by
      rw [val_succAbove_eq, ite_eq_right_iff.mpr fun hc ↦ absurd hc hm_ge]
      have : k.val < m.val := hkm; omega
    have hij_val : ω (j.succAbove i) < ω j := Fin.lt_def.mpr <| by
      rw [hj, Fin.val_last, ← hvi]; exact (deleteAt ω j i).isLt
    exact hf (j.succAbove i) j (j.succAbove m) h1 hjm hmi' hij_val hsucc'
  · have h1 : (j.succAbove k).val = (j.succAbove i).val + 1 := by
      rw [val_succAbove_eq, val_succAbove_eq]; split_ifs <;> omega
    exact hf (j.succAbove i) (j.succAbove k) (j.succAbove m) h1 hkm' hmi' hikv' hsucc'

/-- Deleting `Fin.last n` maps `fishburnAvoiding (n + 1) pats` into `fishburnAvoiding n pats`. -/
theorem deleteAt_mem_fishburnAvoiding_of_last {n : ℕ} {pats : List PatternPerm}
    {ω : Perm (Fin (n + 1))} (hω : ω ∈ fishburnAvoiding (n + 1) pats) :
    deleteAt ω (ω.symm (Fin.last n)) ∈ fishburnAvoiding n pats := by
  rw [mem_fishburnAvoiding] at hω ⊢
  exact ⟨isFishburn_deleteAt_of_eq_last hω.1 (ω.apply_symm_apply (Fin.last n)),
    fun σ hσ ↦ avoidsPattern_deleteAt (hω.2 σ hσ) (ω.symm (Fin.last n))⟩

/-- Bijection between permutations in `fishburnAvoiding (n + 1) pats` reducing to `τ` upon
deleting `Fin.last n` and active sites of `τ`. -/
def activeSitesEquiv {n : ℕ} (pats : List PatternPerm) (τ : Perm (Fin n)) :
    {ω : Perm (Fin (n + 1)) //
      ω ∈ fishburnAvoiding (n + 1) pats ∧ deleteAt ω (ω.symm (Fin.last n)) = τ} ≃
      {j : Fin (n + 1) // j ∈ activeSites pats τ} where
  toFun ω := ⟨ω.1.symm (Fin.last n), by
    have heq : insertAt τ (ω.1.symm (Fin.last n)) (Fin.last n) = ω.1 := by
      have h1 := insertAt_deleteAt ω.1 (ω.1.symm (Fin.last n))
      rwa [ω.2.2, ω.1.apply_symm_apply] at h1
    rw [mem_activeSites, heq]; exact ω.2.1⟩
  invFun j := ⟨insertAt τ j.1 (Fin.last n), mem_activeSites.mp j.2, by
    rw [insertAt_symm_self, deleteAt_insertAt]⟩
  left_inv ω := Subtype.ext <| by
    have h1 := insertAt_deleteAt ω.1 (ω.1.symm (Fin.last n))
    rwa [ω.2.2, ω.1.apply_symm_apply] at h1
  right_inv j := Subtype.ext (insertAt_symm_self τ j.1 (Fin.last n))

@[simp, grind =] theorem activeSitesEquiv_apply {n : ℕ} (pats : List PatternPerm)
    (τ : Perm (Fin n))
    (ω : {ω : Perm (Fin (n + 1)) //
      ω ∈ fishburnAvoiding (n + 1) pats ∧ deleteAt ω (ω.symm (Fin.last n)) = τ}) :
    (activeSitesEquiv pats τ ω).1 = ω.1.symm (Fin.last n) := by rfl

@[simp, grind =] theorem coe_activeSitesEquiv_symm {n : ℕ} (pats : List PatternPerm)
    (τ : Perm (Fin n)) (j : {j : Fin (n + 1) // j ∈ activeSites pats τ}) :
    ((activeSitesEquiv pats τ).symm j : Perm (Fin (n + 1))) = insertAt τ j.1 (Fin.last n) := by
  rfl

/-- Fiber cardinality of `Fin.last n`-deletion over `τ` equals `(activeSites pats τ).card`. -/
theorem card_filter_deleteAt_eq_card_activeSites {n : ℕ} (pats : List PatternPerm)
    (τ : Perm (Fin n)) :
    ((fishburnAvoiding (n + 1) pats).filter fun ω ↦
      deleteAt ω (ω.symm (Fin.last n)) = τ).card = (activeSites pats τ).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr
    ((Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter).trans (activeSitesEquiv pats τ))

/-- Fiber-sum decomposition of `|F_{n+1}(pats)|` over active sites of `τ ∈ F_n(pats)`. -/
theorem card_fishburnAvoiding_succ_eq_sum_activeSites (n : ℕ) (pats : List PatternPerm) :
    (fishburnAvoiding (n + 1) pats).card =
      ∑ τ ∈ fishburnAvoiding n pats, (activeSites pats τ).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun ω : Perm (Fin (n + 1)) ↦ deleteAt ω (ω.symm (Fin.last n)))
    (t := fishburnAvoiding n pats)
    (fun ω hω ↦ Finset.mem_coe.mpr (deleteAt_mem_fishburnAvoiding_of_last hω))]
  exact Finset.sum_congr rfl fun τ _ ↦ card_filter_deleteAt_eq_card_activeSites pats τ

end ActiveSites

section DirectSumAndPrependTwoOne

private lemma downward_finset_eq_lt_card {N : ℕ} {S : Finset (Fin N)}
    (hd : ∀ a b : Fin N, a < b → b ∈ S → a ∈ S) (t : Fin N) : t ∈ S ↔ t.val < S.card := by
  constructor
  · intro ht
    have hsub : Finset.Iic t ⊆ S := fun u hu ↦ by
      rcases eq_or_lt_of_le (Finset.mem_Iic.mp hu) with rfl | hut
      · exact ht
      · exact hd u t hut ht
    have hle := Finset.card_le_card hsub; rw [Fin.card_Iic] at hle; omega
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.Iio t := fun u hu ↦ Finset.mem_Iio.mpr <| by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | htu
      · exact hnot hu
      · exact hnot (hd t u htu hu)
    have hle := Finset.card_le_card hsub; rw [Fin.card_Iio] at hle; omega

/-- Direct sum `σ ⊕ τ` contains `π` iff `σ` contains `π`, `τ` contains `π`, or `π = π₁ ⊕ π₂` for
patterns `π₁, π₂` contained in `σ` and `τ` respectively. -/
theorem containsPattern_directSum_iff {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n))
    (π : PatternPerm) :
    (directSum σ τ).ContainsPattern π ↔
      σ.ContainsPattern π ∨ τ.ContainsPattern π ∨
        ∃ π₁ π₂ : PatternPerm,
          π = π₁.directSum π₂ ∧ σ.ContainsPattern π₁ ∧ τ.ContainsPattern π₂ := by
  constructor
  · intro h
    obtain ⟨e, hiso⟩ := (containsPattern_iff_exists_orderEmbedding (directSum σ τ) π).mp h
    let S : Finset (Fin π.size) := Finset.univ.filter fun t ↦ (e t).val < m
    let r : ℕ := S.card
    by_cases hr0 : r = 0
    · right; left
      have hS_empty : S = ∅ := Finset.card_eq_zero.mp hr0
      have hge : ∀ t : Fin π.size, m ≤ (e t).val := fun t ↦ by
        by_contra hlt; have ht : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩
        rw [hS_empty] at ht; exact Finset.notMem_empty t ht
      let f : Fin π.size → Fin n := fun t ↦
        ⟨(e t).val - m, by have := (e t).isLt; have := hge t; omega⟩
      have hsm : StrictMono f := fun a b hab ↦ Fin.lt_def.mpr <| by
        have h1 : (e a).val < (e b).val := e.strictMono hab; have ha := hge a; dsimp [f]; omega
      rw [containsPattern_iff_exists_orderEmbedding]
      refine ⟨OrderEmbedding.ofStrictMono f hsm, (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
      dsimp only [OrderEmbedding.coe_ofStrictMono]
      have ha : Fin.natAdd m (f a) = e a := Fin.ext (by simp [f, hge a])
      have hb : Fin.natAdd m (f b) = e b := Fin.ext (by simp [f, hge b])
      rw [← directSum_natAdd_lt_natAdd_iff σ τ (f a) (f b), ha, hb]
      exact (isOrderIsomorphic_def _ _).mp hiso a b
    · by_cases hrn : r = π.size
      · left
        have hS_univ : S = Finset.univ :=
          Finset.eq_univ_of_card S (hrn.trans (Fintype.card_fin _).symm)
        have hlt : ∀ t : Fin π.size, (e t).val < m := fun t ↦ by
          have ht : t ∈ S := hS_univ ▸ Finset.mem_univ t; exact (Finset.mem_filter.mp ht).2
        let f : Fin π.size → Fin m := fun t ↦ ⟨(e t).val, hlt t⟩
        rw [containsPattern_iff_exists_orderEmbedding]
        refine ⟨OrderEmbedding.ofStrictMono f (fun _ _ hab ↦ Fin.lt_def.mpr (e.strictMono hab)),
          (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
        change σ (f a) < σ (f b) ↔ π.perm a < π.perm b
        have ha : Fin.castAdd n (f a) = e a := Fin.ext rfl
        have hb : Fin.castAdd n (f b) = e b := Fin.ext rfl
        rw [← directSum_castAdd_lt_castAdd_iff σ τ (f a) (f b), ha, hb]
        exact (isOrderIsomorphic_def _ _).mp hiso a b
      · right; right
        have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        have hr_lt : r < π.size :=
          lt_of_le_of_ne ((Finset.card_le_univ S).trans_eq (Fintype.card_fin _)) hrn
        have hd : ∀ a b : Fin π.size, a < b → b ∈ S → a ∈ S := fun a b hab hb ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.lt_def.mp (e.strictMono hab)).trans
            (Finset.mem_filter.mp hb).2⟩
        have hS_iff : ∀ t : Fin π.size, (e t).val < m ↔ t.val < r := fun t ↦ by
          simpa [S, r] using downward_finset_eq_lt_card hd t
        have hcross : ∀ a b : Fin π.size, a.val < r → r ≤ b.val → π.perm a < π.perm b := by
          intro a b ha hb
          have ha_lt : (e a).val < m := (hS_iff a).mpr ha
          have hb_ge : m ≤ (e b).val := by have := (hS_iff b).not.mpr (not_lt.mpr hb); omega
          have hlt_ds : directSum σ τ (e a) < directSum σ τ (e b) := by
            rw [Fin.lt_def, val_directSum, val_directSum,
              dite_eq_left_of_eq_true (eq_true ha_lt),
              dite_eq_right_of_eq_false (eq_false (not_lt.mpr hb_ge))]
            have h1 := (σ ⟨(e a).val, ha_lt⟩).isLt; omega
          exact ((isOrderIsomorphic_def _ _).mp hiso a b).mp hlt_ds
        let f₁ : Fin r → Fin π.size := fun i ↦ π.perm ⟨i.val, by omega⟩
        have hf₁_inj : Function.Injective f₁ := fun i j hij ↦
          Fin.ext (by have := congrArg Fin.val (π.perm.injective hij); dsimp at this; exact this)
        let π₁ := PatternPerm.ofTuple hr_pos f₁ hf₁_inj
        let f₂ : Fin (π.size - r) → Fin π.size := fun j ↦ π.perm ⟨r + j.val, by omega⟩
        have hf₂_inj : Function.Injective f₂ := fun i j hij ↦ Fin.ext <| by
          have := congrArg Fin.val (π.perm.injective hij); dsimp at this; omega
        let π₂ := PatternPerm.ofTuple (by omega : 0 < π.size - r) f₂ hf₂_inj
        refine ⟨π₁, π₂, ?_, ?_, ?_⟩
        · have hsz : π.size = (π₁.directSum π₂).size := by
            simp only [PatternPerm.size_directSum, π₁, π₂, PatternPerm.size_ofTuple]; omega
          refine PatternPerm.eq_of_size_eq hsz fun x ↦ ?_
          let q : Perm (Fin π.size) := castPerm hsz.symm (π₁.directSum π₂).perm
          have hiso_perm : IsOrderIsomorphic π.perm q := by
            rw [isOrderIsomorphic_def]; intro a b
            have ha_lt := a.isLt; have hb_lt := b.isLt
            rw [Fin.lt_def, Fin.lt_def, castPerm_apply, castPerm_apply, Fin.val_cast,
              Fin.val_cast, PatternPerm.val_perm_directSum, PatternPerm.val_perm_directSum]
            by_cases ha : a.val < r <;> by_cases hb : b.val < r
            · have ha1 : (a.cast hsz).val < π₁.size := ha
              have hb1 : (b.cast hsz).val < π₁.size := hb
              rw [dite_eq_left_of_eq_true (eq_true ha1),
                dite_eq_left_of_eq_true (eq_true hb1), ← Fin.lt_def]
              exact ((PatternPerm.isOrderIsomorphic_ofTuple hr_pos f₁ hf₁_inj)
                ⟨a.val, ha⟩ ⟨b.val, hb⟩).symm
            · have ha1 : (a.cast hsz).val < π₁.size := ha
              have hb1 : ¬ (b.cast hsz).val < π₁.size := hb
              rw [dite_eq_left_of_eq_true (eq_true ha1),
                dite_eq_right_of_eq_false (eq_false hb1)]
              have hlt1 := (π₁.perm ⟨(a.cast hsz).val, ha1⟩).isLt
              have hsz₁ : π₁.size = r := rfl
              exact iff_of_true (hcross a b ha (not_lt.mp hb)) (by omega)
            · have ha1 : ¬ (a.cast hsz).val < π₁.size := ha
              have hb1 : (b.cast hsz).val < π₁.size := hb
              rw [dite_eq_right_of_eq_false (eq_false ha1),
                dite_eq_left_of_eq_true (eq_true hb1)]
              have hlt1 := (π₁.perm ⟨(b.cast hsz).val, hb1⟩).isLt
              have hsz₁ : π₁.size = r := rfl
              exact iff_of_false (lt_asymm (hcross b a hb (not_lt.mp ha))) (by omega)
            · have ha1 : ¬ (a.cast hsz).val < π₁.size := ha
              have hb1 : ¬ (b.cast hsz).val < π₁.size := hb
              rw [dite_eq_right_of_eq_false (eq_false ha1),
                dite_eq_right_of_eq_false (eq_false hb1), Nat.add_lt_add_iff_left]
              let iA : Fin (π.size - r) := ⟨a.val - r, by omega⟩
              let iB : Fin (π.size - r) := ⟨b.val - r, by omega⟩
              have h1 := (PatternPerm.isOrderIsomorphic_ofTuple (by omega : 0 < π.size - r)
                f₂ hf₂_inj iA iB).symm
              have hfa : f₂ iA = π.perm a := congrArg π.perm (Fin.ext (by simp [iA]; omega))
              have hfb : f₂ iB = π.perm b := congrArg π.perm (Fin.ext (by simp [iB]; omega))
              rwa [Fin.lt_def, hfa, hfb] at h1
          have hpeq := congrArg Fin.val
            (DFunLike.congr_fun (IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm hiso_perm) x)
          simpa only [q, castPerm_apply, Fin.val_cast] using hpeq
        · rw [containsPattern_iff_exists_orderEmbedding]
          let e₁ : Fin r → Fin m := fun i ↦ ⟨(e ⟨i.val, by omega⟩).val, (hS_iff _).mpr i.isLt⟩
          refine ⟨OrderEmbedding.ofStrictMono e₁
              (fun _ _ hab ↦ Fin.lt_def.mpr (e.strictMono (Fin.lt_def.mpr hab))),
            (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
          have ha_lt : a.val < r := a.isLt; have hb_lt : b.val < r := b.isLt
          change σ (e₁ a) < σ (e₁ b) ↔ (PatternPerm.ofTuple hr_pos f₁ hf₁_inj).perm a <
            (PatternPerm.ofTuple hr_pos f₁ hf₁_inj).perm b
          have ha : Fin.castAdd n (e₁ a) = e ⟨a.val, by omega⟩ := Fin.ext rfl
          have hb : Fin.castAdd n (e₁ b) = e ⟨b.val, by omega⟩ := Fin.ext rfl
          rw [← directSum_castAdd_lt_castAdd_iff σ τ (e₁ a) (e₁ b), ha, hb]
          exact ((isOrderIsomorphic_def _ _).mp hiso _ _).trans
            (PatternPerm.isOrderIsomorphic_ofTuple hr_pos f₁ hf₁_inj a b).symm
        · rw [containsPattern_iff_exists_orderEmbedding]
          have hge : ∀ j : Fin (π.size - r), m ≤ (e ⟨r + j.val, by omega⟩).val := fun j ↦ by
            have := (hS_iff ⟨r + j.val, by omega⟩).not.mpr (by dsimp; omega); omega
          let e₂ : Fin (π.size - r) → Fin n := fun j ↦
            ⟨(e ⟨r + j.val, by omega⟩).val - m,
              by have := (e ⟨r + j.val, by omega⟩).isLt; have := hge j; omega⟩
          have he₂_sm : StrictMono e₂ := fun a b hab ↦ Fin.lt_def.mpr <| by
            have h1 : (e ⟨r + a.val, by omega⟩).val < (e ⟨r + b.val, by omega⟩).val :=
              e.strictMono (Fin.lt_def.mpr (by dsimp; exact Nat.add_lt_add_left hab r))
            have ha := hge a; dsimp [e₂]; omega
          refine ⟨OrderEmbedding.ofStrictMono e₂ he₂_sm,
            (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
          have ha_lt : a.val < π.size - r := a.isLt; have hb_lt : b.val < π.size - r := b.isLt
          change τ (e₂ a) < τ (e₂ b) ↔
            (PatternPerm.ofTuple (by omega : 0 < π.size - r) f₂ hf₂_inj).perm a <
              (PatternPerm.ofTuple (by omega : 0 < π.size - r) f₂ hf₂_inj).perm b
          have ha : Fin.natAdd m (e₂ a) = e ⟨r + a.val, by omega⟩ := Fin.ext (by simp [e₂, hge a])
          have hb : Fin.natAdd m (e₂ b) = e ⟨r + b.val, by omega⟩ := Fin.ext (by simp [e₂, hge b])
          rw [← directSum_natAdd_lt_natAdd_iff σ τ (e₂ a) (e₂ b), ha, hb]
          exact ((isOrderIsomorphic_def _ _).mp hiso _ _).trans
            (PatternPerm.isOrderIsomorphic_ofTuple (by omega : 0 < π.size - r)
              f₂ hf₂_inj a b).symm
  · rintro (hσ | hτ | ⟨π₁, π₂, rfl, ⟨hm, hσ₁⟩, ⟨hn, hτ₂⟩⟩)
    · obtain ⟨e, hiso⟩ := (containsPattern_iff_exists_orderEmbedding σ π).mp hσ
      rw [containsPattern_iff_exists_orderEmbedding]
      refine ⟨e.trans (Fin.castAddOrderEmb n), (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
      change directSum σ τ (Fin.castAdd n (e a)) < directSum σ τ (Fin.castAdd n (e b)) ↔
        π.perm a < π.perm b
      rw [directSum_castAdd_lt_castAdd_iff]; exact (isOrderIsomorphic_def _ _).mp hiso a b
    · obtain ⟨e, hiso⟩ := (containsPattern_iff_exists_orderEmbedding τ π).mp hτ
      rw [containsPattern_iff_exists_orderEmbedding]
      refine ⟨e.trans (Fin.natAddOrderEmb m), (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
      change directSum σ τ (Fin.natAdd m (e a)) < directSum σ τ (Fin.natAdd m (e b)) ↔
        π.perm a < π.perm b
      rw [directSum_natAdd_lt_natAdd_iff]; exact (isOrderIsomorphic_def _ _).mp hiso a b
    · exact ⟨Nat.add_pos_left hm n, PatternPerm.directSum_mono hσ₁ hτ₂⟩

/-- Direct sum `σ ⊕ τ` avoids a sum-indecomposable pattern `π` iff both `σ` and `τ` avoid `π`. -/
theorem avoidsPattern_directSum_of_isSumIndecomposable {m n : ℕ} (σ : Perm (Fin m))
    (τ : Perm (Fin n)) {π : PatternPerm} (hπ : IsSumIndecomposable π) :
    (directSum σ τ).AvoidsPattern π ↔ σ.AvoidsPattern π ∧ τ.AvoidsPattern π := by
  rw [avoidsPattern_iff, avoidsPattern_iff, avoidsPattern_iff, containsPattern_directSum_iff]
  refine ⟨fun h ↦ ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr (Or.inl h2))⟩, ?_⟩
  rintro ⟨hσ, hτ⟩ (h1 | h2 | ⟨π₁, π₂, heq, _⟩)
  · exact hσ h1
  · exact hτ h2
  · exact not_eq_directSum_of_isSumIndecomposable hπ π₁ π₂ heq

/-- Every cyclic prefix block `headLastPerm k` is a Fishburn permutation. -/
theorem headLastPerm_isFishburn (k : ℕ) : (headLastPerm k).IsFishburn :=
  isFishburn_of_avoidsPattern_perm231 (headLastPerm_avoidsPattern_perm231 k)

/-- `headLastPerm k` avoids every pattern `π` containing `231`. -/
theorem headLastPerm_avoidsPattern_of_perm231_le (k : ℕ) {π : PatternPerm}
    (hle : PatternPerm.perm231 ≤ π) : (headLastPerm k).AvoidsPattern π :=
  (headLastPerm_avoidsPattern_perm231 k).mono_right hle

/-- Prepend the decreasing pair `(1, 0)` (in 1-indexed notation, `2 1`) before `τ : Perm (Fin n)`,
yielding `2 1 ⊕ τ : Perm (Fin (n + 2))`. -/
@[expose] def prependTwoOne {n : ℕ} (τ : Perm (Fin n)) : Perm (Fin (n + 2)) where
  toFun := Fin.cases 1 (Fin.cases 0 fun i ↦ (τ i).succ.succ)
  invFun := Fin.cases 1 (Fin.cases 0 fun v ↦ (τ.symm v).succ.succ)
  left_inv x := by
    cases x using Fin.cases with
    | zero => rfl
    | succ x' => cases x' using Fin.cases with | zero => rfl | succ i => simp
  right_inv y := by
    cases y using Fin.cases with
    | zero => rfl
    | succ y' => cases y' using Fin.cases with | zero => rfl | succ v => simp

/-- Definitional unfolding of `prependTwoOne`. -/
theorem prependTwoOne_def {n : ℕ} (τ : Perm (Fin n)) (x : Fin (n + 2)) :
    prependTwoOne τ x = Fin.cases 1 (Fin.cases 0 fun i ↦ (τ i).succ.succ) x := rfl

@[simp, grind =] theorem prependTwoOne_zero {n : ℕ} (τ : Perm (Fin n)) :
    prependTwoOne τ 0 = 1 := rfl
@[simp, grind =] theorem prependTwoOne_one {n : ℕ} (τ : Perm (Fin n)) :
    prependTwoOne τ 1 = 0 := rfl
@[simp, grind =] theorem prependTwoOne_succ_succ {n : ℕ} (τ : Perm (Fin n)) (i : Fin n) :
    prependTwoOne τ i.succ.succ = (τ i).succ.succ := rfl

/-- Prepending `2 1` is injective on `Perm (Fin n)`. -/
theorem prependTwoOne_injective {n : ℕ} : Function.Injective (@prependTwoOne n) := by
  intro τ₁ τ₂ h; ext i
  exact congrArg Fin.val (Fin.succ_injective _ (Fin.succ_injective _
    (DFunLike.congr_fun h i.succ.succ)))

@[simp, grind =] theorem prependTwoOne_inj {n : ℕ} {τ₁ τ₂ : Perm (Fin n)} :
    prependTwoOne τ₁ = prependTwoOne τ₂ ↔ τ₁ = τ₂ :=
  prependTwoOne_injective.eq_iff

/-- Casting indices from `Fin (2 + n)` to `Fin (n + 2)` sends `prependTwoOne τ` to
`directSum (headLastPerm 1) τ`. -/
theorem prependTwoOne_cast_eq_directSum {n : ℕ} (τ : Perm (Fin n)) :
    prependTwoOne τ = castPerm (Nat.add_comm 2 n) (directSum (headLastPerm 1) τ) := by
  ext x
  rw [castPerm_apply, Fin.val_cast, val_directSum]; dsimp only [Fin.val_cast]
  cases x using Fin.cases with
  | zero => rfl
  | succ x' =>
    cases x' using Fin.cases with
    | zero => rfl
    | succ i =>
      have hge : ¬ i.succ.succ.val < 2 := by simp
      rw [dite_eq_right_of_eq_false (eq_false hge), prependTwoOne_succ_succ]
      have hidx : (⟨i.succ.succ.val - 2, by simp⟩ : Fin n) = i := Fin.ext (by simp)
      rw [hidx]; simp only [Fin.val_succ]; omega

/-- Prepending `2 1` preserves and reflects the Fishburn property. -/
@[grind =] theorem isFishburn_prependTwoOne_iff {n : ℕ} (τ : Perm (Fin n)) :
    (prependTwoOne τ).IsFishburn ↔ τ.IsFishburn := by
  rw [prependTwoOne_cast_eq_directSum]
  have hcast : ∀ {a b : ℕ} (h : a = b) (σ : Perm (Fin a)),
      (castPerm h σ).IsFishburn ↔ σ.IsFishburn := fun h σ ↦ by subst h; rw [castPerm_refl]
  rw [hcast, isFishburn_directSum_iff]; exact and_iff_right (headLastPerm_isFishburn 1)

/-- Prepending `2 1` preserves and reflects `321`-avoidance. -/
theorem avoidsPattern_prependTwoOne_perm321_iff {n : ℕ} (τ : Perm (Fin n)) :
    (prependTwoOne τ).AvoidsPattern PatternPerm.perm321 ↔
      τ.AvoidsPattern PatternPerm.perm321 := by
  rw [prependTwoOne_cast_eq_directSum, avoidsPattern_castPerm_iff,
    avoidsPattern_directSum_perm321_iff]
  exact and_iff_right (headLastPerm_avoidsPattern_perm321 1)

/-- Pattern containment characterization for `prependTwoOne τ` when `3 ≤ π.size`. -/
theorem containsPattern_prependTwoOne_iff {n : ℕ} (τ : Perm (Fin n)) {π : PatternPerm}
    (hsz : 3 ≤ π.size) :
    (prependTwoOne τ).ContainsPattern π ↔
      τ.ContainsPattern π ∨
        (∃ π₂ : PatternPerm, π = PatternPerm.perm1.directSum π₂ ∧ τ.ContainsPattern π₂) ∨
        (∃ π₂ : PatternPerm, π = PatternPerm.perm21.directSum π₂ ∧ τ.ContainsPattern π₂) := by
  rw [prependTwoOne_cast_eq_directSum, containsPattern_castPerm_iff,
    containsPattern_directSum_iff]
  have hno : ¬ (headLastPerm 1).ContainsPattern π :=
    not_containsPattern_of_lt (headLastPerm 1) (by omega)
  constructor
  · rintro (h | h | ⟨π₁, π₂, rfl, h1, h2⟩)
    · exact absurd h hno
    · exact Or.inl h
    · have hp1_sz : π₁.size ≤ 2 := size_le_of_containsPattern h1
      have h1pos : 0 < π₁.size := π₁.size_pos
      rcases eq_or_lt_of_le hp1_sz with h2sz | h1lt
      · have hc := (containsPattern_iff_le_ofPerm (by omega : 0 < 2) (headLastPerm 1) π₁).mp h1
        have heq21 : PatternPerm.ofPerm (by omega : 0 < 2) (headLastPerm 1) =
            PatternPerm.perm21 := PatternPerm.eq_of_size_eq rfl fun i ↦ by fin_cases i <;> rfl
        rw [heq21] at hc
        have heq : π₁ = PatternPerm.perm21 := PatternPerm.eq_of_le_of_size_le hc (by simp [h2sz])
        subst heq; exact Or.inr (Or.inr ⟨π₂, rfl, h2⟩)
      · have heq : π₁ = PatternPerm.perm1 := PatternPerm.eq_perm1_of_size_eq_one (by omega)
        subst heq; exact Or.inr (Or.inl ⟨π₂, rfl, h2⟩)
  · rintro (h | ⟨π₂, rfl, h⟩ | ⟨π₂, rfl, h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨PatternPerm.perm1, π₂, rfl,
        containsPattern_perm1 (by decide) (headLastPerm 1), h⟩)
    · exact Or.inr (Or.inr ⟨PatternPerm.perm21, π₂, rfl, by decide, h⟩)

private lemma perm1_directSum_ne_perm21_directSum (ρ π₂ : PatternPerm) :
    PatternPerm.perm1.directSum ρ ≠ PatternPerm.perm21.directSum π₂ := by
  intro heq
  have h0L := val_perm_directSum_zero PatternPerm.perm1 ρ
  have h0R := val_perm_directSum_zero PatternPerm.perm21 π₂
  have h0eq := (PatternPerm.ext_iff.mp heq).2 ⟨0, (PatternPerm.perm1.directSum ρ).size_pos⟩
  have hcast : ((⟨0, (PatternPerm.perm1.directSum ρ).size_pos⟩ :
      Fin (PatternPerm.perm1.directSum ρ).size).cast (congrArg PatternPerm.size heq)) =
      ⟨0, (PatternPerm.perm21.directSum π₂).size_pos⟩ := rfl
  have hv1 : (PatternPerm.perm1.perm ⟨0, PatternPerm.perm1.size_pos⟩).val = 0 := rfl
  have hv21 : (PatternPerm.perm21.perm ⟨0, PatternPerm.perm21.size_pos⟩).val = 1 := by decide
  rw [hcast] at h0eq; omega

/-- Prepending `2 1` preserves and reflects avoidance of any pattern `π` of size `≥ 3` starting
neither with `1` nor with `2 1`. -/
theorem avoidsPattern_prependTwoOne_iff_of_perm_head {n : ℕ} (τ : Perm (Fin n))
    {π : PatternPerm} (hsz : 3 ≤ π.size) (h0 : (π.perm ⟨0, π.size_pos⟩).val ≠ 0)
    (h01 : ¬ ((π.perm ⟨0, π.size_pos⟩).val = 1 ∧ (π.perm ⟨1, by omega⟩).val = 0)) :
    (prependTwoOne τ).AvoidsPattern π ↔ τ.AvoidsPattern π := by
  rw [avoidsPattern_iff, avoidsPattern_iff, containsPattern_prependTwoOne_iff τ hsz]
  refine ⟨fun h hc ↦ h (Or.inl hc), ?_⟩
  rintro h (hc | ⟨π₂, heq, _⟩ | ⟨π₂, heq, _⟩)
  · exact h hc
  · subst heq; exact h0 (val_perm_directSum_zero PatternPerm.perm1 π₂)
  · subst heq
    have hval0 := PatternPerm.perm_directSum_castAdd PatternPerm.perm21 π₂ ⟨0, by decide⟩
    have hval1 := PatternPerm.perm_directSum_castAdd PatternPerm.perm21 π₂ ⟨1, by decide⟩
    have hv0 : ((PatternPerm.perm21.directSum π₂).perm
        ⟨0, (PatternPerm.perm21.directSum π₂).size_pos⟩).val = 1 := by
      change ((PatternPerm.perm21.directSum π₂).perm
        (Fin.castAdd π₂.size ⟨0, by decide⟩)).val = 1
      rw [hval0]; simp only [Fin.val_castAdd]; decide
    have hv1 : ((PatternPerm.perm21.directSum π₂).perm ⟨1, by
        simp only [PatternPerm.size_directSum, PatternPerm.size_perm21]; omega⟩).val = 0 := by
      change ((PatternPerm.perm21.directSum π₂).perm
        (Fin.castAdd π₂.size ⟨1, by decide⟩)).val = 0
      rw [hval1]; simp only [Fin.val_castAdd]; decide
    exact h01 ⟨hv0, hv1⟩

/-- Prepending `2 1` avoids `1 ⊕ ρ` (for `2 ≤ ρ.size`) iff `τ` avoids `ρ`. -/
theorem avoidsPattern_prependTwoOne_directSum_one_iff {n : ℕ} (τ : Perm (Fin n))
    {ρ : PatternPerm} (hρ : 2 ≤ ρ.size) :
    (prependTwoOne τ).AvoidsPattern (PatternPerm.perm1.directSum ρ) ↔ τ.AvoidsPattern ρ := by
  have hsz : 3 ≤ (PatternPerm.perm1.directSum ρ).size := by
    simp only [PatternPerm.size_directSum, PatternPerm.size_perm1]; omega
  rw [avoidsPattern_iff, avoidsPattern_iff, containsPattern_prependTwoOne_iff τ hsz]
  refine ⟨fun h hc ↦ h (Or.inr (Or.inl ⟨ρ, rfl, hc⟩)), ?_⟩
  rintro h (hc | ⟨π₂, heq, hc⟩ | ⟨π₂, heq, _⟩)
  · exact h (hc.of_le (PatternPerm.le_directSum_right PatternPerm.perm1 ρ))
  · rw [← directSum_cancel_left heq] at hc; exact h hc
  · exact absurd heq (perm1_directSum_ne_perm21_directSum ρ π₂)

/-- Prepending `2 1` avoids `21 ⊕ ρ` iff `τ` avoids `ρ`. -/
theorem avoidsPattern_prependTwoOne_directSum_perm21_iff {n : ℕ} (τ : Perm (Fin n))
    (ρ : PatternPerm) :
    (prependTwoOne τ).AvoidsPattern (PatternPerm.perm21.directSum ρ) ↔ τ.AvoidsPattern ρ := by
  have hsz : 3 ≤ (PatternPerm.perm21.directSum ρ).size := by
    have := ρ.size_pos; simp only [PatternPerm.size_directSum, PatternPerm.size_perm21]; omega
  rw [avoidsPattern_iff, avoidsPattern_iff, containsPattern_prependTwoOne_iff τ hsz]
  refine ⟨fun h hc ↦ h (Or.inr (Or.inr ⟨ρ, rfl, hc⟩)), ?_⟩
  rintro h (hc | ⟨π₂, heq, _⟩ | ⟨π₂, heq, hc⟩)
  · exact h (hc.of_le (PatternPerm.le_directSum_right PatternPerm.perm21 ρ))
  · exact absurd heq.symm (perm1_directSum_ne_perm21_directSum π₂ ρ)
  · rw [← directSum_cancel_left heq] at hc; exact h hc

private lemma prependTwoOneEquiv_val_ge_two {n : ℕ}
    (ω : {ω : Perm (Fin (n + 2)) // ω 0 = 1 ∧ ω 1 = 0}) (i : Fin n) :
    2 ≤ (ω.1 i.succ.succ).val := by
  have hne0 : (ω.1 i.succ.succ).val ≠ 0 := fun h ↦ by
    have := congrArg Fin.val (ω.1.injective ((Fin.ext h).trans ω.2.2.symm)); simp at this
  have hne1 : (ω.1 i.succ.succ).val ≠ 1 := fun h ↦ by
    have := congrArg Fin.val (ω.1.injective ((Fin.ext h).trans ω.2.1.symm)); simp at this
  omega

private lemma prependTwoOneEquiv_symm_val_ge_two {n : ℕ}
    (ω : {ω : Perm (Fin (n + 2)) // ω 0 = 1 ∧ ω 1 = 0}) (v : Fin n) :
    2 ≤ (ω.1.symm v.succ.succ).val := by
  have hne0 : (ω.1.symm v.succ.succ).val ≠ 0 := fun h ↦ by
    have heq := (Equiv.symm_apply_eq ω.1).mp (Fin.ext h : ω.1.symm v.succ.succ = 0)
    rw [ω.2.1] at heq; have hv := congrArg Fin.val heq; simp at hv
  have hne1 : (ω.1.symm v.succ.succ).val ≠ 1 := fun h ↦ by
    have heq := (Equiv.symm_apply_eq ω.1).mp (Fin.ext h : ω.1.symm v.succ.succ = 1)
    rw [ω.2.2] at heq; have hv := congrArg Fin.val heq; simp at hv
  omega

/-- Canonical bijection between permutations `ω : Perm (Fin (n + 2))` starting with `(1, 0)`
(`2 1` in 1-indexed notation) and `Perm (Fin n)`. -/
def prependTwoOneEquiv (n : ℕ) :
    {ω : Perm (Fin (n + 2)) // ω 0 = 1 ∧ ω 1 = 0} ≃ Perm (Fin n) where
  toFun ω :=
    { toFun := fun i ↦ ⟨(ω.1 i.succ.succ).val - 2,
        by have := prependTwoOneEquiv_val_ge_two ω i; have := (ω.1 i.succ.succ).isLt; omega⟩
      invFun := fun v ↦ ⟨(ω.1.symm v.succ.succ).val - 2,
        by have := prependTwoOneEquiv_symm_val_ge_two ω v
           have := (ω.1.symm v.succ.succ).isLt; omega⟩
      left_inv := fun i ↦ Fin.ext <| by
        have hi := prependTwoOneEquiv_val_ge_two ω i
        have hidx : (⟨(ω.1 i.succ.succ).val - 2,
            by have := (ω.1 i.succ.succ).isLt; omega⟩ : Fin n).succ.succ = ω.1 i.succ.succ :=
          Fin.ext (by simp; omega)
        dsimp only; rw [hidx, Equiv.symm_apply_apply]; simp
      right_inv := fun v ↦ Fin.ext <| by
        have hv := prependTwoOneEquiv_symm_val_ge_two ω v
        have hidx : (⟨(ω.1.symm v.succ.succ).val - 2,
            by have := (ω.1.symm v.succ.succ).isLt; omega⟩ : Fin n).succ.succ =
            ω.1.symm v.succ.succ := Fin.ext (by simp; omega)
        dsimp only; rw [hidx, Equiv.apply_symm_apply]; simp }
  invFun τ := ⟨prependTwoOne τ, prependTwoOne_zero τ, prependTwoOne_one τ⟩
  left_inv ω := Subtype.ext <| by
    ext x; cases x using Fin.cases with
    | zero => exact congrArg Fin.val ω.2.1.symm
    | succ x' =>
      cases x' using Fin.cases with
      | zero => exact congrArg Fin.val ω.2.2.symm
      | succ i =>
        rw [prependTwoOne_succ_succ]; have hi := prependTwoOneEquiv_val_ge_two ω i; dsimp; omega
  right_inv τ := by
    ext i; change (prependTwoOne τ i.succ.succ).val - 2 = (τ i).val
    rw [prependTwoOne_succ_succ]; simp only [Fin.val_succ]; omega

@[simp, grind =] theorem coe_prependTwoOneEquiv_symm (n : ℕ) (τ : Perm (Fin n)) :
    ((prependTwoOneEquiv n).symm τ : Perm (Fin (n + 2))) = prependTwoOne τ := by rfl

@[simp, grind =] theorem prependTwoOne_prependTwoOneEquiv (n : ℕ)
    (ω : {ω : Perm (Fin (n + 2)) // ω 0 = 1 ∧ ω 1 = 0}) :
    prependTwoOne (prependTwoOneEquiv n ω) = ω.1 :=
  congrArg Subtype.val ((prependTwoOneEquiv n).left_inv ω)

end DirectSumAndPrependTwoOne

section ActiveSiteWitnesses

/-- Concrete active-site and `2 1`-prepending witnesses on small Fishburn permutations. -/
theorem activeSites_and_insertion_witnesses :
    (activeSites [PatternPerm.perm321, PatternPerm.perm1243] (1 : Perm (Fin 3))).card = 3 ∧
      (activeSites [PatternPerm.perm321, PatternPerm.perm1243]
        (prependTwoOne (1 : Perm (Fin 1)))).card = 2 ∧
      prependTwoOne (1 : Perm (Fin 2)) ∈
        fishburnAvoiding 4 [PatternPerm.perm321, PatternPerm.perm2143] := by
  decide

end ActiveSiteWitnesses

end Papers.arxiv_2302_13767
