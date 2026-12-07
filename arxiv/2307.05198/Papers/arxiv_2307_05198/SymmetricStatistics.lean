module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, Alnour Altoum, and Hilal Karakus
Arslan, "An Inversion Statistic on the Hyperoctahedral Group", arXiv:2307.05198 (v2),
https://arxiv.org/abs/2307.05198. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Data.Finset.Inversions
import TauCeti.GroupTheory.Perm.Poincare

/-!
# Symmetric Group Inversion Statistics, Carlitz Insertion, and the Haglund–Remmel–Wilson Identity

This module formalizes the symmetric group ($S_n$) permutation-statistic identities cited in
Hasan Arslan, Alnour Altoum, and Hilal Karakus Arslan, *"An Inversion Statistic on the
Hyperoctahedral Group"*, `arXiv:2307.05198v2` (`main.tex`),
establishing MacMahon's equidistribution of inversions and the major index together with the
Haglund–Remmel–Wilson refined generating-function identity on `Equiv.Perm (Fin n)`.

## Main declarations

* `leftInversionsAt`, `leftInversionsAt_def`,
  `leftInversionsAt_one`, `leftInversionsAt_zero_index`,
  `leftInversionsAt_le_val`, `sum_leftInversionsAt_eq_card_inversions`:
  column left-inversion count $\mathrm{inv}_j(\sigma) = \lvert\{i < j \mid \sigma(j) <
  \sigma(i)\}\rvert$ and column partition $\sum_j \mathrm{inv}_j(\sigma) = \mathrm{inv}(\sigma)$.
* `insertMaxPerm`, `deleteMaxPerm`, `insertMaxEquiv`:
  maximum-element insertion `Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1))` placing `Fin.last m`
  at position `p : Fin (m + 1)`, together with exact evaluations of `leftInversionsAt`,
  `Finset.inversions`, and `descentSet`.
* `carlitzSameSites`, `descentCount_insertMaxPerm_of_mem_carlitzSameSites`,
  `image_majorIndex_sub_carlitzSameSites`,
  `descentCount_insertMaxPerm_of_notMem_carlitzSameSites`,
  `image_majorIndex_sub_compl_carlitzSameSites`,
  `sum_perm_succ_descentCount_majorIndex`: Carlitz's `(descentCount, majorIndex)`
  insertion decomposition partitioning `Fin (m + 1)` into `d + 1` descent-preserving sites (with
  $\Delta\mathrm{maj}$ bijecting onto $\{0, \dots, d\}$) and `m - d` descent-incrementing sites
  (with $\Delta\mathrm{maj}$ bijecting onto $\{d + 1, \dots, m\}$).
* `sum_pow_majorIndex_eq_prod_Icc`,
  `sum_pow_card_inversions_eq_sum_pow_majorIndex`: MacMahon's equidistribution theorem
  $\sum_{\sigma \in S_n} q^{\mathrm{inv}(\sigma)} = \sum_{\sigma \in S_n} q^{\mathrm{maj}(\sigma)}$
  over any commutative semiring.
* `sum_one_add_leftInversionsAt_le_card_inversions`,
  `sum_Icc_descentCount_le_majorIndex`,
  `sum_le_majorIndex_of_subset_Icc_descentCount`,
  `sum_pow_inversions_sub_eq_sum_pow_majorIndex_sub`: sharp exponent-nonnegativity
  bounds and semiring $z^r$-coefficient equidistribution.
* `haglund_remmel_wilson_of_mul_eq_one`,
  `haglund_remmel_wilson_laurent`, `haglund_remmel_wilson_identity`:
  the Haglund–Remmel–Wilson identity on $S_n$ both in formal indeterminates
  `Polynomial (LaurentPolynomial ℤ)` and over an arbitrary field `K` (`q ≠ 0`).

## Source correspondence

- `main.tex` (`arXiv:2307.05198v2`):
  - Section 2, lines 116–127: permutation inversion count `inv(σ)`, descent set `Des(σ)`, major
    index `maj(σ)`, and MacMahon's equidistribution theorem
    (`sum_pow_card_inversions_eq_sum_pow_majorIndex`).
  - Section 3, Question, lines 575–578: column left-inversion statistic
    $\mathrm{inv}_j(\sigma) = \lvert\{(i, j) \in [1, n] \times [1, n] : i < j \text{ and }
    \sigma_i > \sigma_j\}\rvert$ (`leftInversionsAt`) and the Haglund–Remmel–Wilson
    identity on $S_n$ proved by Remmel and Wilson (`haglund_remmel_wilson_laurent`,
    `haglund_remmel_wilson_identity`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_05198

open Equiv Equiv.Perm

attribute [local instance] instDecidablePredIsDescentAt

/-! ### Order-rank and powerset helpers -/

section Helpers

private lemma strictMonoOn_card_filter_lt {α : Type*} [LinearOrder α] (s : Finset α) :
    StrictMonoOn (fun p ↦ (s.filter (· < p)).card) s := fun a ha _ _ hab ↦ by
  dsimp only
  have hsub : insert a (s.filter (· < a)) ⊆ s.filter (· < _) := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_filter.mpr ⟨ha, hab⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1,
        (Finset.mem_filter.mp hx').2.trans hab⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp)] at hle
  omega

private lemma strictAntiOn_card_filter_gt {α : Type*} [LinearOrder α] (s : Finset α) :
    StrictAntiOn (fun p ↦ (s.filter (p < ·)).card) s := fun _ _ b hb hab ↦ by
  dsimp only
  have hsub : insert b (s.filter (b < ·)) ⊆ s.filter (_ < ·) := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_filter.mpr ⟨hb, hab⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1,
        hab.trans (Finset.mem_filter.mp hx').2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp)] at hle
  omega

private lemma image_card_filter_lt {α : Type*} [LinearOrder α] (s : Finset α) :
    s.image (fun p ↦ (s.filter (· < p)).card) = Finset.range s.card := by
  refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    have hsub : s.filter (· < a) ⊆ s.erase a := fun x hx ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.ne, (Finset.mem_filter.mp hx).1⟩
    exact Finset.mem_range.mpr
      ((Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem ha))
  · rw [Finset.card_range, Finset.card_image_of_injOn (strictMonoOn_card_filter_lt s).injOn]

private lemma image_card_filter_gt {α : Type*} [LinearOrder α] (s : Finset α) :
    s.image (fun p ↦ (s.filter (p < ·)).card) = Finset.range s.card := by
  refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    have hsub : s.filter (a < ·) ⊆ s.erase a := fun x hx ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.ne', (Finset.mem_filter.mp hx).1⟩
    exact Finset.mem_range.mpr
      ((Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem ha))
  · rw [Finset.card_range, Finset.card_image_of_injOn (strictAntiOn_card_filter_gt s).injOn]

private lemma sum_card_filter_lt_eq_sum_range {α M : Type*} [LinearOrder α] [AddCommMonoid M]
    (s : Finset α) (f : ℕ → M) :
    (∑ p ∈ s, f (s.filter (· < p)).card) = ∑ k ∈ Finset.range s.card, f k := by
  rw [← Finset.sum_image (f := f) (strictMonoOn_card_filter_lt s).injOn, image_card_filter_lt]

private lemma sum_card_filter_gt_eq_sum_range {α M : Type*} [LinearOrder α] [AddCommMonoid M]
    (s : Finset α) (f : ℕ → M) :
    (∑ p ∈ s, f (s.filter (p < ·)).card) = ∑ k ∈ Finset.range s.card, f k := by
  rw [← Finset.sum_image (f := f) (strictAntiOn_card_filter_gt s).injOn, image_card_filter_gt]

private lemma card_fin_filter_gt {m : ℕ} (p : Fin (m + 1)) :
    (Finset.univ.filter fun x : Fin (m + 1) ↦ p < x).card = m - (p : ℕ) := by
  have hmap : (Finset.univ.filter fun x : Fin (m + 1) ↦ p < x) =
      (Finset.univ.filter fun y : Fin (m + 1) ↦ y < p.rev).map Fin.revPerm.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Fin.revPerm_apply]
    exact ⟨fun h ↦ ⟨x.rev, Fin.rev_lt_rev.mpr h, Fin.rev_rev x⟩,
      by rintro ⟨y, hy, rfl⟩; simpa using Fin.rev_lt_rev.mpr hy⟩
  rw [hmap, Finset.card_map]
  simp only [Fin.lt_def, Fin.val_rev]
  rw [Fin.card_filter_val_lt]; omega

private lemma val_succAbove_eq {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    (p.succAbove i : ℕ) = (i : ℕ) + if (p : ℕ) ≤ (i : ℕ) then 1 else 0 := by
  rcases lt_or_ge i.castSucc p with hlt | hge
  · rw [Fin.succAbove_of_castSucc_lt p i hlt]
    simp only [Fin.lt_def, Fin.val_castSucc] at hlt ⊢
    split_ifs <;> omega
  · rw [Fin.succAbove_of_le_castSucc p i hge]
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hge ⊢
    split_ifs; omega

private lemma Icc_eq_map_range (a b : ℕ) :
    Finset.Icc a b = (Finset.range (b + 1 - a)).map ⟨fun k ↦ a + k, add_right_injective a⟩ := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨x - a, by omega, by omega⟩,
    by rintro ⟨k, hk, rfl⟩; exact ⟨by omega, by omega⟩⟩

private lemma sum_powersetCard_succ_insert {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {a : α} {s : Finset α} (ha : a ∉ s) (k : ℕ) (f : Finset α → M) :
    (∑ t ∈ (insert a s).powersetCard (k + 1), f t) =
      (∑ t ∈ s.powersetCard (k + 1), f t) +
        ∑ t ∈ s.powersetCard k, f (insert a t) := by
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    refine Finset.sum_image fun t₁ ht₁ t₂ ht₂ heq ↦ ?_
    have hn1 : a ∉ t₁ := fun h ↦ ha ((Finset.mem_powersetCard.mp ht₁).1 h)
    have hn2 : a ∉ t₂ := fun h ↦ ha ((Finset.mem_powersetCard.mp ht₂).1 h)
    simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using
      congrArg (fun u : Finset α ↦ u.erase a) heq
  · rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu2
    exact ha ((Finset.mem_powersetCard.mp hu1).1 (Finset.mem_insert_self _ _))

end Helpers

/-! ### Column left-inversions -/

section LeftInversions

variable {n : ℕ}

/-- The column left-inversion statistic
$\mathrm{inv}_j(\sigma) = \lvert\{i \in \mathrm{Fin}\ n \mid i < j \text{ and }
\sigma(j) < \sigma(i)\}\rvert$ of a permutation $\sigma \in \mathfrak{S}_n$ at column $j$. -/
def leftInversionsAt (σ : Perm (Fin n)) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ i < j ∧ σ j < σ i).card

/-- Definitional expansion of `leftInversionsAt`. -/
theorem leftInversionsAt_def (σ : Perm (Fin n)) (j : Fin n) :
    leftInversionsAt σ j = (Finset.univ.filter fun i : Fin n ↦ i < j ∧ σ j < σ i).card := rfl

/-- The identity permutation has `0` column left-inversions at every position. -/
@[simp, grind =]
theorem leftInversionsAt_one (j : Fin n) : leftInversionsAt (1 : Perm (Fin n)) j = 0 := by
  rw [leftInversionsAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ ⟨hij, hji⟩ ↦ lt_asymm hij hji

/-- No earlier index precedes `0`, so `leftInversionsAt σ 0 = 0`. -/
@[simp, grind =]
theorem leftInversionsAt_zero_index {m : ℕ} (σ : Perm (Fin (m + 1))) :
    leftInversionsAt σ 0 = 0 := by
  rw [leftInversionsAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ ⟨hi, _⟩ ↦ Fin.not_lt_zero i hi

/-- At column `j : Fin n`, a permutation has at most `(j : ℕ)` column left-inversions. -/
theorem leftInversionsAt_le_val (σ : Perm (Fin n)) (j : Fin n) :
    leftInversionsAt σ j ≤ (j : ℕ) := by
  rw [leftInversionsAt_def]
  have hsub : (Finset.univ.filter fun i : Fin n ↦ i < j ∧ σ j < σ i) ⊆
      Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (j : ℕ) :=
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
  exact (Finset.card_le_card hsub).trans (by rw [Fin.card_filter_val_lt]; omega)

/-- Summing column left-inversions across all columns recovers the total inversion count
`(Finset.univ.inversions σ).card`. -/
theorem sum_leftInversionsAt_eq_card_inversions (σ : Perm (Fin n)) :
    (∑ j : Fin n, leftInversionsAt σ j) = (Finset.univ.inversions σ).card := by
  rw [Finset.inversions_univ, Finset.card_filter, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [leftInversionsAt_def, Finset.card_filter]

end LeftInversions

/-! ### Maximum-element insertion and Carlitz's `(descentCount, majorIndex)` insertion lemma -/

section CarlitzInsertion

variable {m : ℕ}

/-- Insert the maximum value `Fin.last m` at position `p : Fin (m + 1)` into `τ : Perm (Fin m)`,
mapping `p.succAbove i` to `(τ i).castSucc`. -/
def insertMaxPerm (τ : Perm (Fin m)) (p : Fin (m + 1)) : Perm (Fin (m + 1)) where
  toFun := p.succAboveCases (Fin.last m) fun i ↦ (τ i).castSucc
  invFun := Fin.lastCases p fun v ↦ p.succAbove (τ.symm v)
  left_inv x := Fin.succAboveCases p (by simp) (fun i ↦ by simp) x
  right_inv y := Fin.lastCases (by simp) (fun v ↦ by simp) y

/-- Definitional evaluation of `insertMaxPerm` via `Fin.succAboveCases`. -/
theorem insertMaxPerm_def (τ : Perm (Fin m)) (p k : Fin (m + 1)) :
    insertMaxPerm τ p k = p.succAboveCases (Fin.last m) (fun i ↦ (τ i).castSucc) k := rfl

@[simp, grind =] theorem insertMaxPerm_apply_self (τ : Perm (Fin m)) (p : Fin (m + 1)) :
    insertMaxPerm τ p p = Fin.last m := by simp [insertMaxPerm]
@[simp, grind =] theorem insertMaxPerm_apply_succAbove (τ : Perm (Fin m)) (p : Fin (m + 1))
    (i : Fin m) : insertMaxPerm τ p (p.succAbove i) = (τ i).castSucc := by simp [insertMaxPerm]
@[simp, grind =] theorem insertMaxPerm_symm_last (τ : Perm (Fin m)) (p : Fin (m + 1)) :
    (insertMaxPerm τ p).symm (Fin.last m) = p := by simp [insertMaxPerm]
@[simp, grind =] theorem insertMaxPerm_symm_castSucc (τ : Perm (Fin m)) (p : Fin (m + 1))
    (v : Fin m) : (insertMaxPerm τ p).symm v.castSucc = p.succAbove (τ.symm v) := by
  simp [insertMaxPerm]

/-- Delete the maximum value `Fin.last m` from `σ : Perm (Fin (m + 1))`, recovering the underlying
permutation in `Perm (Fin m)`. -/
def deleteMaxPerm (σ : Perm (Fin (m + 1))) : Perm (Fin m) :=
  let p := σ.symm (Fin.last m)
  have hne_last : ∀ i : Fin m, σ (p.succAbove i) ≠ Fin.last m := fun i h ↦
    p.succAbove_ne i (σ.injective (h.trans (σ.apply_symm_apply _).symm))
  have hne_p : ∀ v : Fin m, σ.symm v.castSucc ≠ p := fun v h ↦
    Fin.castSucc_ne_last v (σ.symm.injective h)
  { toFun := fun i ↦ (σ (p.succAbove i)).castPred (hne_last i)
    invFun := fun v ↦ (finSuccAboveEquiv p).symm ⟨σ.symm v.castSucc, hne_p v⟩
    left_inv := fun i ↦ by
      apply (finSuccAboveEquiv p).injective; ext
      simp only [Equiv.apply_symm_apply, finSuccAboveEquiv_apply, Fin.castSucc_castPred,
        Equiv.symm_apply_apply]
    right_inv := fun v ↦ by
      apply Fin.castSucc_injective
      have hs : p.succAbove ((finSuccAboveEquiv p).symm ⟨σ.symm v.castSucc, hne_p v⟩) =
          σ.symm v.castSucc :=
        congrArg Subtype.val ((finSuccAboveEquiv p).apply_symm_apply ⟨σ.symm v.castSucc, hne_p v⟩)
      simp only [Fin.castSucc_castPred, hs, Equiv.apply_symm_apply] }

@[simp, grind =] theorem castSucc_deleteMaxPerm (σ : Perm (Fin (m + 1))) (i : Fin m) :
    (deleteMaxPerm σ i).castSucc = σ ((σ.symm (Fin.last m)).succAbove i) := by simp [deleteMaxPerm]

@[simp, grind =] theorem deleteMaxPerm_insertMaxPerm (τ : Perm (Fin m)) (p : Fin (m + 1)) :
    deleteMaxPerm (insertMaxPerm τ p) = τ := by
  ext i
  have h := castSucc_deleteMaxPerm (insertMaxPerm τ p) i
  rw [insertMaxPerm_symm_last, insertMaxPerm_apply_succAbove] at h
  exact congrArg Fin.val (Fin.castSucc_injective m h)

@[simp, grind =] theorem insertMaxPerm_deleteMaxPerm (σ : Perm (Fin (m + 1))) :
    insertMaxPerm (deleteMaxPerm σ) (σ.symm (Fin.last m)) = σ := by
  ext x
  refine Fin.succAboveCases (σ.symm (Fin.last m)) ?_ (fun i ↦ ?_) x
  · rw [insertMaxPerm_apply_self, Equiv.apply_symm_apply]
  · rw [insertMaxPerm_apply_succAbove, castSucc_deleteMaxPerm]

variable (m) in
/-- Canonical bijection `Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1))` inserting the maximum
value `Fin.last m` at position `p : Fin (m + 1)`. -/
def insertMaxEquiv : Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1)) where
  toFun x := insertMaxPerm x.1 x.2
  invFun σ := (deleteMaxPerm σ, σ.symm (Fin.last m))
  left_inv x := Prod.ext (deleteMaxPerm_insertMaxPerm x.1 x.2) (insertMaxPerm_symm_last x.1 x.2)
  right_inv := insertMaxPerm_deleteMaxPerm

@[simp, grind =] theorem insertMaxEquiv_apply (x : Perm (Fin m) × Fin (m + 1)) :
    insertMaxEquiv m x = insertMaxPerm x.1 x.2 := rfl
@[simp, grind =] theorem insertMaxEquiv_symm_apply (σ : Perm (Fin (m + 1))) :
    (insertMaxEquiv m).symm σ = (deleteMaxPerm σ, σ.symm (Fin.last m)) := rfl

/-- At the inserted maximum position `p`, `insertMaxPerm τ p` has `0` column left-inversions. -/
@[simp, grind =]
theorem leftInversionsAt_insertMaxPerm_self (τ : Perm (Fin m)) (p : Fin (m + 1)) :
    leftInversionsAt (insertMaxPerm τ p) p = 0 := by
  rw [leftInversionsAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨_, hlt⟩
  rw [insertMaxPerm_apply_self] at hlt
  exact not_lt_of_ge (Fin.le_last _) hlt

/-- At `p.succAbove i`, inserting `Fin.last m` at `p` preserves `leftInversionsAt τ i` when
`i < p` and increments it by `1` when `(p : ℕ) ≤ (i : ℕ)`. -/
theorem leftInversionsAt_insertMaxPerm_succAbove (τ : Perm (Fin m)) (p : Fin (m + 1))
    (i : Fin m) :
    leftInversionsAt (insertMaxPerm τ p) (p.succAbove i) =
      leftInversionsAt τ i + if (p : ℕ) ≤ (i : ℕ) then 1 else 0 := by
  rw [leftInversionsAt_def, leftInversionsAt_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_succAbove _ p]
  simp only [insertMaxPerm_apply_self, insertMaxPerm_apply_succAbove, Fin.castSucc_lt_last,
    and_true, Fin.succAbove_lt_succAbove_iff, Fin.castSucc_lt_castSucc_iff]
  have hp : (p < p.succAbove i) ↔ (p : ℕ) ≤ (i : ℕ) := by
    rw [Fin.lt_def, val_succAbove_eq]; split_ifs <;> omega
  simp only [hp, add_comm]

/-- Inserting `Fin.last m` at position `p` adds `m - (p : ℕ)` inversions to `τ`. -/
@[simp, grind =]
theorem card_inversions_insertMaxPerm (τ : Perm (Fin m)) (p : Fin (m + 1)) :
    (Finset.univ.inversions (insertMaxPerm τ p)).card =
      (Finset.univ.inversions τ).card + (m - (p : ℕ)) := by
  rw [Finset.card_univ_inversions_eq_comp_succAbove (insertMaxPerm τ p) p]
  have hcomp : Finset.univ.inversions ((insertMaxPerm τ p) ∘ p.succAbove) =
      Finset.univ.inversions τ := by ext ⟨a, b⟩; simp [insertMaxPerm_apply_succAbove]
  have hright : (Finset.univ.filter fun j : Fin (m + 1) ↦
      p < j ∧ insertMaxPerm τ p j < insertMaxPerm τ p p) =
      Finset.univ.filter fun j : Fin (m + 1) ↦ p < j := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, insertMaxPerm_apply_self]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h.ne'
    rw [← hi, insertMaxPerm_apply_succAbove]
    exact Fin.castSucc_lt_last _
  have hleft : (Finset.univ.filter fun i : Fin (m + 1) ↦
      i < p ∧ insertMaxPerm τ p p < insertMaxPerm τ p i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ ⟨_, hlt⟩
    rw [insertMaxPerm_apply_self] at hlt
    exact not_lt_of_ge (Fin.le_last _) hlt
  rw [hcomp, hright, hleft, Finset.card_empty, add_zero, card_fin_filter_gt]

/-- Position `p` belongs to `(insertMaxPerm τ p).descentSet` iff `p ≠ Fin.last m`. -/
theorem mem_descentSet_insertMaxPerm_self_iff (τ : Perm (Fin m)) (p : Fin (m + 1)) :
    p ∈ (insertMaxPerm τ p).descentSet ↔ p ≠ Fin.last m := by
  rw [mem_descentSet_iff, isDescentAt_iff]
  refine ⟨fun ⟨hp, _⟩ heq ↦ by subst heq; simp [Fin.val_last] at hp, fun hne ↦ ?_⟩
  have hlt : (p : ℕ) < m := Fin.lt_def.mp (Fin.lt_last_iff_ne_last.mpr hne)
  have hp1 : (p : ℕ) + 1 < m + 1 := by omega
  have hqp : (⟨(p : ℕ) + 1, hp1⟩ : Fin (m + 1)) ≠ p := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp only at hv; omega
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hqp
  refine ⟨hp1, ?_⟩
  rw [← hi, insertMaxPerm_apply_succAbove, insertMaxPerm_apply_self]
  exact Fin.castSucc_lt_last _

/-- Position `p.succAbove i` belongs to `(insertMaxPerm τ p).descentSet` iff `i ∈ τ.descentSet`
and `i.succ ≠ p`. -/
theorem succAbove_mem_descentSet_insertMaxPerm_iff (τ : Perm (Fin m)) (p : Fin (m + 1))
    (i : Fin m) :
    p.succAbove i ∈ (insertMaxPerm τ p).descentSet ↔ i ∈ τ.descentSet ∧ i.succ ≠ p := by
  rw [mem_descentSet_iff, isDescentAt_iff, mem_descentSet_iff, isDescentAt_iff]
  rcases lt_trichotomy ((i : ℕ) + 1) (p : ℕ) with hlt | heq | hgt
  · have hne : i.succ ≠ p := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hsa_i : p.succAbove i = i.castSucc :=
      Fin.succAbove_of_castSucc_lt p i (Fin.lt_def.mpr (by simp only [Fin.val_castSucc]; omega))
    have him : (i : ℕ) + 1 < m := by omega
    have hsa_next : p.succAbove ⟨(i : ℕ) + 1, him⟩ = ⟨(i : ℕ) + 1, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt p ⟨(i : ℕ) + 1, him⟩
        (Fin.lt_def.mpr (by simp only [Fin.val_castSucc]; exact hlt))]; rfl
    rw [and_iff_left hne]
    refine ⟨fun ⟨h1, hdesc⟩ ↦ ⟨him, ?_⟩, fun ⟨_, hdesc⟩ ↦ ⟨by simp [hsa_i], ?_⟩⟩
    · have hidx : (⟨(p.succAbove i : ℕ) + 1, h1⟩ : Fin (m + 1)) =
          p.succAbove ⟨(i : ℕ) + 1, him⟩ := by rw [hsa_next]; ext; simp [hsa_i]
      rwa [hidx, insertMaxPerm_apply_succAbove, insertMaxPerm_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff] at hdesc
    · have hidx : (⟨(p.succAbove i : ℕ) + 1, by simp [hsa_i]⟩ : Fin (m + 1)) =
          p.succAbove ⟨(i : ℕ) + 1, him⟩ := by rw [hsa_next]; ext; simp [hsa_i]
      rwa [hidx, insertMaxPerm_apply_succAbove, insertMaxPerm_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff]
  · have hsucc : i.succ = p := Fin.ext (by simp [heq])
    simp only [hsucc, ne_eq, not_true_eq_false, and_false, iff_false, not_exists]
    intro h1 hdesc
    have hsa_i : p.succAbove i = i.castSucc :=
      Fin.succAbove_of_castSucc_lt p i (Fin.lt_def.mpr (by simp only [Fin.val_castSucc]; omega))
    have hidx : (⟨(p.succAbove i : ℕ) + 1, h1⟩ : Fin (m + 1)) = p := by ext; simp [hsa_i, heq]
    rw [hidx, insertMaxPerm_apply_self] at hdesc
    exact not_lt_of_ge (Fin.le_last _) hdesc
  · have hne : i.succ ≠ p := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hsa_i : p.succAbove i = i.succ :=
      Fin.succAbove_of_le_castSucc p i (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))
    rw [and_iff_left hne]
    refine ⟨fun ⟨h1, hdesc⟩ ↦ ?_, fun ⟨him, hdesc⟩ ↦ ?_⟩
    · have him : (i : ℕ) + 1 < m := by simp only [hsa_i, Fin.val_succ] at h1; omega
      have hsa_next : p.succAbove ⟨(i : ℕ) + 1, him⟩ = ⟨(p.succAbove i : ℕ) + 1, h1⟩ := by
        rw [Fin.succAbove_of_le_castSucc p ⟨(i : ℕ) + 1, him⟩
          (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))]; ext; simp [hsa_i]
      rw [← hsa_next, insertMaxPerm_apply_succAbove, insertMaxPerm_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff] at hdesc
      exact ⟨him, hdesc⟩
    · have h1 : (p.succAbove i : ℕ) + 1 < m + 1 := by simp only [hsa_i, Fin.val_succ]; omega
      have hsa_next : p.succAbove ⟨(i : ℕ) + 1, him⟩ = ⟨(p.succAbove i : ℕ) + 1, h1⟩ := by
        rw [Fin.succAbove_of_le_castSucc p ⟨(i : ℕ) + 1, him⟩
          (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))]; ext; simp [hsa_i]
      exact ⟨h1, by rw [← hsa_next, insertMaxPerm_apply_succAbove, insertMaxPerm_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff]; exact hdesc⟩

/-- Exact decomposition of `(insertMaxPerm τ p).descentSet` into `{p}` (when `p ≠ Fin.last m`) and
the `p.succAboveEmb`-shifted descents of `τ` other than `p - 1`. -/
theorem descentSet_insertMaxPerm (τ : Perm (Fin m)) (p : Fin (m + 1)) :
    (insertMaxPerm τ p).descentSet =
      (if p = Fin.last m then ∅ else {p}) ∪
        (τ.descentSet.filter fun i ↦ i.succ ≠ p).map p.succAboveEmb := by
  ext x
  refine Fin.succAboveCases p ?_ (fun i ↦ ?_) x
  · rw [mem_descentSet_insertMaxPerm_self_iff, Finset.mem_union,
      or_iff_left (by simp [Fin.succAbove_ne])]
    split_ifs with hp <;> simp [hp]
  · rw [succAbove_mem_descentSet_insertMaxPerm_iff, Finset.mem_union,
      or_iff_right (by split_ifs <;> simp [Fin.succAbove_ne])]
    simp

private lemma succ_ne_last_of_mem_descentSet {τ : Perm (Fin m)} {i : Fin m}
    (hi : i ∈ τ.descentSet) : i.succ ≠ Fin.last m := by
  obtain ⟨hlt, _⟩ := (isDescentAt_iff τ i).mp ((mem_descentSet_iff τ i).mp hi)
  intro heq
  have hv := congrArg Fin.val heq
  simp only [Fin.val_succ, Fin.val_last] at hv
  omega

/-- The `d + 1` Carlitz insertion sites `{Fin.last m} ∪ {i.succ | i ∈ τ.descentSet}` on which
inserting `Fin.last m` into `τ` preserves the descent count `d = τ.descentCount`. -/
def carlitzSameSites (τ : Perm (Fin m)) : Finset (Fin (m + 1)) :=
  insert (Fin.last m) (τ.descentSet.map (Fin.succEmb m))

/-- Definitional expansion of `carlitzSameSites`. -/
theorem carlitzSameSites_def (τ : Perm (Fin m)) :
    carlitzSameSites τ = insert (Fin.last m) (τ.descentSet.map (Fin.succEmb m)) := rfl

@[simp, grind =]
theorem mem_carlitzSameSites_iff (τ : Perm (Fin m)) (p : Fin (m + 1)) :
    p ∈ carlitzSameSites τ ↔ p = Fin.last m ∨ ∃ i ∈ τ.descentSet, i.succ = p := by
  simp [carlitzSameSites_def]

@[simp, grind =]
theorem card_carlitzSameSites (τ : Perm (Fin m)) :
    (carlitzSameSites τ).card = τ.descentCount + 1 := by
  rw [carlitzSameSites_def, Finset.card_insert_of_notMem, Finset.card_map, ← descentCount_def,
    add_comm]
  simp only [Finset.mem_map, Fin.coe_succEmb, not_exists, not_and]
  exact fun _ hi ↦ succ_ne_last_of_mem_descentSet hi

/-- The complement `(carlitzSameSites τ)ᶜ` has cardinality `m - τ.descentCount`. -/
theorem card_compl_carlitzSameSites (τ : Perm (Fin m)) :
    (carlitzSameSites τ)ᶜ.card = m - τ.descentCount := by
  rw [Finset.card_compl, Fintype.card_fin, card_carlitzSameSites]; omega

private lemma disjoint_insertMaxPerm_descent_parts (τ : Perm (Fin m)) (p : Fin (m + 1)) :
    _root_.Disjoint (if p = Fin.last m then (∅ : Finset (Fin (m + 1))) else {p})
      ((τ.descentSet.filter fun i ↦ i.succ ≠ p).map p.succAboveEmb) := by
  rw [Finset.disjoint_left]
  intro x hx
  split_ifs at hx with hp
  · exact absurd hx (Finset.notMem_empty x)
  · rw [Finset.mem_singleton.mp hx]; simp [Fin.succAbove_ne]

private lemma majorIndex_insertMaxPerm_raw (τ : Perm (Fin m)) (p : Fin (m + 1)) :
    (insertMaxPerm τ p).majorIndex =
      (if p = Fin.last m then 0 else (p : ℕ) + 1) +
        ∑ i ∈ τ.descentSet.filter (fun i ↦ i.succ ≠ p),
          (((i : ℕ) + 1) + if (p : ℕ) ≤ (i : ℕ) then 1 else 0) := by
  rw [majorIndex_def, descentSet_insertMaxPerm,
    Finset.sum_union (disjoint_insertMaxPerm_descent_parts τ p), Finset.sum_map]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.coe_succAboveEmb, val_succAbove_eq]
    split_ifs <;> omega

/-- Inserting `Fin.last m` at any `p ∈ carlitzSameSites τ` preserves `τ.descentCount`. -/
theorem descentCount_insertMaxPerm_of_mem_carlitzSameSites {τ : Perm (Fin m)} {p : Fin (m + 1)}
    (hp : p ∈ carlitzSameSites τ) :
    (insertMaxPerm τ p).descentCount = τ.descentCount := by
  rw [descentCount_def, descentSet_insertMaxPerm,
    Finset.card_union_of_disjoint (disjoint_insertMaxPerm_descent_parts τ p), Finset.card_map]
  rcases (mem_carlitzSameSites_iff τ p).mp hp with rfl | ⟨i₀, hi₀, rfl⟩
  · have hfilt : τ.descentSet.filter (fun i ↦ i.succ ≠ Fin.last m) = τ.descentSet :=
      Finset.filter_true_of_mem fun _ hi ↦ succ_ne_last_of_mem_descentSet hi
    simp [hfilt, descentCount_def]
  · have hfilt : τ.descentSet.filter (fun i ↦ i.succ ≠ i₀.succ) = τ.descentSet.erase i₀ := by
      ext i; simp [Fin.succ_inj, and_comm]
    rw [ite_eq_right (succ_ne_last_of_mem_descentSet hi₀), Finset.card_singleton, hfilt,
      Finset.card_erase_of_mem hi₀, ← descentCount_def]
    have hpos : 0 < τ.descentCount := descentCount_def τ ▸ Finset.card_pos.mpr ⟨i₀, hi₀⟩
    omega

/-- For `p ∈ carlitzSameSites τ`, `(insertMaxPerm τ p).majorIndex` equals `τ.majorIndex` plus the
number of sites in `carlitzSameSites τ` strictly to the right of `p`. -/
theorem majorIndex_insertMaxPerm_of_mem_carlitzSameSites {τ : Perm (Fin m)} {p : Fin (m + 1)}
    (hp : p ∈ carlitzSameSites τ) :
    (insertMaxPerm τ p).majorIndex =
      τ.majorIndex + ((carlitzSameSites τ).filter (p < ·)).card := by
  rw [majorIndex_insertMaxPerm_raw]
  rcases (mem_carlitzSameSites_iff τ p).mp hp with rfl | ⟨i₀, hi₀, rfl⟩
  · have hfilt : τ.descentSet.filter (fun i ↦ i.succ ≠ Fin.last m) = τ.descentSet :=
      Finset.filter_true_of_mem fun _ hi ↦ succ_ne_last_of_mem_descentSet hi
    have hempty : (carlitzSameSites τ).filter (Fin.last m < ·) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ ↦ not_lt_of_ge (Fin.le_last x)
    rw [ite_eq_left rfl, zero_add, hfilt, hempty, Finset.card_empty, add_zero, majorIndex_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_last, not_le.mpr i.isLt]
  · have hne : i₀.succ ≠ Fin.last m := succ_ne_last_of_mem_descentSet hi₀
    have hfilt : τ.descentSet.filter (fun i ↦ i.succ ≠ i₀.succ) = τ.descentSet.erase i₀ := by
      ext i; simp [Fin.succ_inj, and_comm]
    rw [ite_eq_right hne, hfilt, Finset.sum_add_distrib]
    have herase := Finset.add_sum_erase τ.descentSet (fun i : Fin m ↦ (i : ℕ) + 1) hi₀
    rw [← majorIndex_def] at herase
    have hsum_ite : (∑ i ∈ τ.descentSet.erase i₀, if (i₀.succ : ℕ) ≤ (i : ℕ) then 1 else 0) =
        (τ.descentSet.filter (i₀ < ·)).card := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Fin.val_succ, Fin.lt_def]
      exact ⟨fun ⟨⟨_, hd⟩, hle⟩ ↦ ⟨hd, by omega⟩, fun ⟨hd, hlt⟩ ↦ ⟨⟨by omega, hd⟩, by omega⟩⟩
    have hnot_last : Fin.last m ∉ (τ.descentSet.filter (i₀ < ·)).map (Fin.succEmb m) := by
      intro hmem
      obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp hmem
      exact succ_ne_last_of_mem_descentSet (Finset.mem_filter.mp hi).1 heq
    have hlt_last : i₀.succ < Fin.last m := Fin.lt_last_iff_ne_last.mpr hne
    have hmap_f : ((τ.descentSet.map (Fin.succEmb m)).filter (i₀.succ < ·)) =
        (τ.descentSet.filter (i₀ < ·)).map (Fin.succEmb m) := by
      rw [Finset.filter_map]
      exact congrArg (Finset.map (Fin.succEmb m)) (Finset.filter_congr fun i _ ↦ by simp)
    rw [hsum_ite, carlitzSameSites_def, Finset.filter_insert, ite_eq_left hlt_last, hmap_f,
      Finset.card_insert_of_notMem hnot_last, Finset.card_map]
    simp only [Fin.val_succ]; omega

/-- Major index monotonicity on `carlitzSameSites τ`. -/
theorem majorIndex_le_insertMaxPerm_of_mem_carlitzSameSites {τ : Perm (Fin m)} {p : Fin (m + 1)}
    (hp : p ∈ carlitzSameSites τ) :
    τ.majorIndex ≤ (insertMaxPerm τ p).majorIndex := by
  rw [majorIndex_insertMaxPerm_of_mem_carlitzSameSites hp]; exact Nat.le_add_right _ _

/-- On `carlitzSameSites τ`, `(insertMaxPerm τ p).majorIndex - τ.majorIndex` is injective. -/
theorem injOn_majorIndex_sub_carlitzSameSites (τ : Perm (Fin m)) :
    Set.InjOn (fun p ↦ (insertMaxPerm τ p).majorIndex - τ.majorIndex) (carlitzSameSites τ) := by
  intro a ha b hb heq
  dsimp only at heq
  rw [majorIndex_insertMaxPerm_of_mem_carlitzSameSites ha, Nat.add_sub_cancel_left,
    majorIndex_insertMaxPerm_of_mem_carlitzSameSites hb, Nat.add_sub_cancel_left] at heq
  exact (strictAntiOn_card_filter_gt (carlitzSameSites τ)).injOn ha hb heq

/-- As `p` varies over `carlitzSameSites τ`, `(insertMaxPerm τ p).majorIndex - τ.majorIndex`
bijects onto `Finset.Iic τ.descentCount`. -/
theorem image_majorIndex_sub_carlitzSameSites (τ : Perm (Fin m)) :
    (carlitzSameSites τ).image (fun p ↦ (insertMaxPerm τ p).majorIndex - τ.majorIndex) =
      Finset.Iic τ.descentCount := by
  have hcongr : (carlitzSameSites τ).image
      (fun p ↦ (insertMaxPerm τ p).majorIndex - τ.majorIndex) =
      (carlitzSameSites τ).image (fun p ↦ ((carlitzSameSites τ).filter (p < ·)).card) :=
    Finset.image_congr fun p hp ↦ by
      rw [majorIndex_insertMaxPerm_of_mem_carlitzSameSites hp, Nat.add_sub_cancel_left]
  rw [hcongr, image_card_filter_gt, card_carlitzSameSites]
  ext k; simp

/-- Inserting `Fin.last m` at any `p ∉ carlitzSameSites τ` increments `τ.descentCount` by `1`. -/
theorem descentCount_insertMaxPerm_of_notMem_carlitzSameSites {τ : Perm (Fin m)} {p : Fin (m + 1)}
    (hp : p ∉ carlitzSameSites τ) :
    (insertMaxPerm τ p).descentCount = τ.descentCount + 1 := by
  have hdisj := disjoint_insertMaxPerm_descent_parts τ p
  rw [mem_carlitzSameSites_iff, not_or, not_exists] at hp
  obtain ⟨hne_last, hno_succ⟩ := hp
  rw [ite_eq_right hne_last] at hdisj
  have hfilt : τ.descentSet.filter (fun i ↦ i.succ ≠ p) = τ.descentSet :=
    Finset.filter_true_of_mem fun i hi h ↦ hno_succ i ⟨hi, h⟩
  rw [descentCount_def, descentSet_insertMaxPerm, ite_eq_right hne_last,
    Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_map, hfilt,
    ← descentCount_def, add_comm]

/-- For `p ∉ carlitzSameSites τ`, `(insertMaxPerm τ p).majorIndex` equals
`τ.majorIndex + τ.descentCount + 1` plus the number of sites in `(carlitzSameSites τ)ᶜ` strictly
to the left of `p`. -/
theorem majorIndex_insertMaxPerm_of_notMem_carlitzSameSites {τ : Perm (Fin m)} {p : Fin (m + 1)}
    (hp : p ∉ carlitzSameSites τ) :
    (insertMaxPerm τ p).majorIndex =
      τ.majorIndex + τ.descentCount + 1 + ((carlitzSameSites τ)ᶜ.filter (· < p)).card := by
  have hp_raw := hp
  rw [mem_carlitzSameSites_iff, not_or, not_exists] at hp_raw
  obtain ⟨hne_last, hno_succ⟩ := hp_raw
  have hfilt : τ.descentSet.filter (fun i ↦ i.succ ≠ p) = τ.descentSet :=
    Finset.filter_true_of_mem fun i hi h ↦ hno_succ i ⟨hi, h⟩
  rw [majorIndex_insertMaxPerm_raw, ite_eq_right hne_last, hfilt, Finset.sum_add_distrib,
    ← majorIndex_def]
  have hsum_ite : (∑ i ∈ τ.descentSet, if (p : ℕ) ≤ (i : ℕ) then 1 else 0) =
      (τ.descentSet.filter fun i : Fin m ↦ (p : ℕ) ≤ (i : ℕ)).card := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
  have hpart_p : ((carlitzSameSites τ).filter (· < p)).card +
      ((carlitzSameSites τ)ᶜ.filter (· < p)).card = (p : ℕ) := by
    have hu := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun x : Fin (m + 1) ↦ x < p) (p := (· ∈ carlitzSameSites τ))
    have h1 : (Finset.univ.filter fun x : Fin (m + 1) ↦ x < p).filter (· ∈ carlitzSameSites τ) =
        (carlitzSameSites τ).filter (· < p) := by ext x; simp [and_comm]
    have h2 : (Finset.univ.filter fun x : Fin (m + 1) ↦ x < p).filter (· ∉ carlitzSameSites τ) =
        (carlitzSameSites τ)ᶜ.filter (· < p) := by ext x; simp [and_comm]
    rw [h1, h2] at hu
    exact hu.trans (by simp only [Fin.lt_def]; rw [Fin.card_filter_val_lt]; omega)
  have hsame_lt : ((carlitzSameSites τ).filter (· < p)).card =
      (τ.descentSet.filter fun i : Fin m ↦ ¬ (p : ℕ) ≤ (i : ℕ)).card := by
    have hset : (carlitzSameSites τ).filter (· < p) =
        (τ.descentSet.filter fun i : Fin m ↦ ¬ (p : ℕ) ≤ (i : ℕ)).map (Fin.succEmb m) := by
      ext x
      simp only [carlitzSameSites_def, Finset.mem_filter, Finset.mem_insert, Finset.mem_map,
        Fin.coe_succEmb]
      constructor
      · rintro ⟨rfl | ⟨i, hi, rfl⟩, hlt⟩
        · exact absurd hlt (not_lt_of_ge (Fin.le_last p))
        · have hv : (i : ℕ) + 1 < (p : ℕ) := Fin.lt_def.mp hlt
          exact ⟨i, ⟨hi, by omega⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hnotle⟩, rfl⟩
        have hne_ip : i.succ ≠ p := fun h ↦ hno_succ i ⟨hi, h⟩
        have hv : (i : ℕ) + 1 ≠ (p : ℕ) := fun h ↦ hne_ip (Fin.ext (by simp [h]))
        exact ⟨Or.inr ⟨i, hi, rfl⟩, Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega)⟩
    rw [hset, Finset.card_map]
  have hpart_d := Finset.card_filter_add_card_filter_not (s := τ.descentSet)
    (p := fun i : Fin m ↦ (p : ℕ) ≤ (i : ℕ))
  rw [← descentCount_def] at hpart_d
  rw [hsum_ite]
  omega

/-- Major index lower bound on `(carlitzSameSites τ)ᶜ`. -/
theorem majorIndex_le_insertMaxPerm_of_notMem_carlitzSameSites {τ : Perm (Fin m)} {p : Fin (m + 1)}
    (hp : p ∉ carlitzSameSites τ) :
    τ.majorIndex + τ.descentCount + 1 ≤ (insertMaxPerm τ p).majorIndex := by
  rw [majorIndex_insertMaxPerm_of_notMem_carlitzSameSites hp]; exact Nat.le_add_right _ _

/-- On `(carlitzSameSites τ)ᶜ`, `(insertMaxPerm τ p).majorIndex - τ.majorIndex` is injective. -/
theorem injOn_majorIndex_sub_compl_carlitzSameSites (τ : Perm (Fin m)) :
    Set.InjOn (fun p ↦ (insertMaxPerm τ p).majorIndex - τ.majorIndex) (carlitzSameSites τ)ᶜ := by
  intro a ha b hb heq
  have ha' : a ∉ carlitzSameSites τ := by simpa using ha
  have hb' : b ∉ carlitzSameSites τ := by simpa using hb
  dsimp only at heq
  rw [majorIndex_insertMaxPerm_of_notMem_carlitzSameSites ha',
    majorIndex_insertMaxPerm_of_notMem_carlitzSameSites hb'] at heq
  exact (strictMonoOn_card_filter_lt (carlitzSameSites τ)ᶜ).injOn
    (Finset.mem_coe.mpr (Finset.mem_compl.mpr ha'))
    (Finset.mem_coe.mpr (Finset.mem_compl.mpr hb')) (by omega)

/-- As `p` varies over `(carlitzSameSites τ)ᶜ`, `(insertMaxPerm τ p).majorIndex - τ.majorIndex`
bijects onto `Finset.Icc (τ.descentCount + 1) m`. -/
theorem image_majorIndex_sub_compl_carlitzSameSites (τ : Perm (Fin m)) :
    (carlitzSameSites τ)ᶜ.image (fun p ↦ (insertMaxPerm τ p).majorIndex - τ.majorIndex) =
      Finset.Icc (τ.descentCount + 1) m := by
  have hcongr : (carlitzSameSites τ)ᶜ.image
      (fun p ↦ (insertMaxPerm τ p).majorIndex - τ.majorIndex) =
      ((carlitzSameSites τ)ᶜ.image
        (fun p ↦ ((carlitzSameSites τ)ᶜ.filter (· < p)).card)).image
        (fun k ↦ τ.descentCount + 1 + k) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun p hp ↦ ?_
    simp only [Function.comp_apply]
    have hp' : p ∉ carlitzSameSites τ := by simpa using hp
    rw [majorIndex_insertMaxPerm_of_notMem_carlitzSameSites hp']; omega
  rw [hcongr, image_card_filter_lt, card_compl_carlitzSameSites]
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  exact ⟨by rintro ⟨k, hk, rfl⟩; exact ⟨by omega, by omega⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨x - (τ.descentCount + 1), by omega, by omega⟩⟩

/-- Carlitz's step summation formula for any additive-monoid-valued function of `(descentCount,
majorIndex)` over `Perm (Fin (m + 1))`. -/
theorem sum_perm_succ_descentCount_majorIndex {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : ℕ → ℕ → M) :
    (∑ σ : Perm (Fin (m + 1)), f σ.descentCount σ.majorIndex) =
      ∑ τ : Perm (Fin m),
        ((∑ k ∈ Finset.Iic τ.descentCount, f τ.descentCount (τ.majorIndex + k)) +
          ∑ k ∈ Finset.Icc (τ.descentCount + 1) m, f (τ.descentCount + 1) (τ.majorIndex + k)) := by
  rw [← (insertMaxEquiv m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [insertMaxEquiv_apply]
  rw [← Finset.sum_add_sum_compl (carlitzSameSites τ)]
  congr 1
  · have h1 : ∑ p ∈ carlitzSameSites τ,
        f (insertMaxPerm τ p).descentCount (insertMaxPerm τ p).majorIndex =
        ∑ p ∈ carlitzSameSites τ,
          f τ.descentCount (τ.majorIndex + ((carlitzSameSites τ).filter (p < ·)).card) :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [descentCount_insertMaxPerm_of_mem_carlitzSameSites hp,
          majorIndex_insertMaxPerm_of_mem_carlitzSameSites hp]
    rw [h1, sum_card_filter_gt_eq_sum_range (carlitzSameSites τ)
      (fun k ↦ f τ.descentCount (τ.majorIndex + k)), card_carlitzSameSites]
    have hrange : Finset.range (τ.descentCount + 1) = Finset.Iic τ.descentCount := by ext k; simp
    rw [hrange]
  · have h2 : ∑ p ∈ (carlitzSameSites τ)ᶜ,
        f (insertMaxPerm τ p).descentCount (insertMaxPerm τ p).majorIndex =
        ∑ p ∈ (carlitzSameSites τ)ᶜ,
          f (τ.descentCount + 1)
            (τ.majorIndex + (τ.descentCount + 1 + ((carlitzSameSites τ)ᶜ.filter (· < p)).card)) :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hp' := Finset.mem_compl.mp hp
        rw [descentCount_insertMaxPerm_of_notMem_carlitzSameSites hp',
          majorIndex_insertMaxPerm_of_notMem_carlitzSameSites hp']
        exact congrArg (f (τ.descentCount + 1)) (by omega)
    have hsub : m + 1 - (τ.descentCount + 1) = m - τ.descentCount := Nat.succ_sub_succ m _
    rw [h2, sum_card_filter_lt_eq_sum_range (carlitzSameSites τ)ᶜ
      (fun k ↦ f (τ.descentCount + 1) (τ.majorIndex + (τ.descentCount + 1 + k))),
      card_compl_carlitzSameSites, Icc_eq_map_range (τ.descentCount + 1) m, hsub, Finset.sum_map]
    rfl

end CarlitzInsertion

/-! ### MacMahon's equidistribution theorem -/

section MacMahon

/-- The major-index generating function over `Perm (Fin n)` factors into the $q$-factorial
$\prod_{d=1}^n \sum_{j=0}^{d-1} q^j$ over any commutative semiring. -/
theorem sum_pow_majorIndex_eq_prod_Icc {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ σ.majorIndex) =
      ∏ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range d, q ^ j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_perm_succ_descentCount_majorIndex m (fun _ maj ↦ q ^ maj)]
    have hinner : ∀ τ : Perm (Fin m),
        (∑ k ∈ Finset.Iic τ.descentCount, q ^ (τ.majorIndex + k)) +
          (∑ k ∈ Finset.Icc (τ.descentCount + 1) m, q ^ (τ.majorIndex + k)) =
        q ^ τ.majorIndex * ∑ j ∈ Finset.range (m + 1), q ^ j := fun τ ↦ by
      have hdisj : _root_.Disjoint (Finset.Iic τ.descentCount)
          (Finset.Icc (τ.descentCount + 1) m) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          rw [Finset.mem_Iic] at hk1; rw [Finset.mem_Icc] at hk2; omega
      have hunion : Finset.Iic τ.descentCount ∪ Finset.Icc (τ.descentCount + 1) m =
          Finset.range (m + 1) := by
        have hd : τ.descentCount ≤ m := (descentCount_le_pred τ).trans (Nat.sub_le m 1)
        ext k; simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Icc, Finset.mem_range]; omega
      rw [← Finset.sum_union hdisj, hunion]
      simp only [pow_add, ← Finset.mul_sum]
    simp_rw [hinner, ← Finset.sum_mul, ih, Finset.prod_Icc_succ_top (Nat.le_add_left 1 m)]

/-- MacMahon's equidistribution theorem: the inversion count `(Finset.univ.inversions σ).card` and
the major index `σ.majorIndex` have identical generating functions over `Perm (Fin n)` in any
commutative semiring. -/
theorem sum_pow_card_inversions_eq_sum_pow_majorIndex {R : Type*} [CommSemiring R]
    (q : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ (Finset.univ.inversions σ).card) =
      ∑ σ : Perm (Fin n), q ^ σ.majorIndex := by
  have hlen : ∀ σ : Perm (Fin n),
      (Finset.univ.inversions σ).card = (TauCeti.permCoxeterSystem n).length σ := fun σ ↦ by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion, Finset.inversions_univ]
  simp_rw [hlen]
  rw [TauCeti.sum_pow_permCoxeterSystem_length, sum_pow_majorIndex_eq_prod_Icc]

end MacMahon

/-! ### Exponent bounds and the Haglund–Remmel–Wilson identity -/

section HaglundRemmelWilson

/-- For any permutation `σ : Perm (Fin n)` and any subset `B ⊆ σ.descentSet`, the sum of
`1 + leftInversionsAt σ i` over `i ∈ B` is at most the total inversion count
`(Finset.univ.inversions σ).card`. -/
theorem sum_one_add_leftInversionsAt_le_card_inversions {n : ℕ} (σ : Perm (Fin n))
    {B : Finset (Fin n)} (hB : B ⊆ σ.descentSet) :
    (∑ i ∈ B, (1 + leftInversionsAt σ i)) ≤ (Finset.univ.inversions σ).card := by
  let shift : Fin n → Fin n := fun i ↦ if h : (i : ℕ) + 1 < n then ⟨(i : ℕ) + 1, h⟩ else i
  have hle_pt : ∀ i ∈ B, 1 + leftInversionsAt σ i ≤ leftInversionsAt σ (shift i) := fun i hiB ↦ by
    obtain ⟨hi, hgt⟩ := (isDescentAt_iff σ i).mp ((mem_descentSet_iff σ i).mp (hB hiB))
    have hsh : shift i = ⟨(i : ℕ) + 1, hi⟩ := dite_eq_left hi
    rw [hsh, leftInversionsAt_def, leftInversionsAt_def]
    have hsub : insert i (Finset.univ.filter fun k : Fin n ↦ k < i ∧ σ i < σ k) ⊆
        Finset.univ.filter fun k : Fin n ↦ k < ⟨(i : ℕ) + 1, hi⟩ ∧ σ ⟨(i : ℕ) + 1, hi⟩ < σ k := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Nat.lt_succ_self _), hgt⟩
      · obtain ⟨_, hki, hσik⟩ := Finset.mem_filter.mp hk'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hki.trans (Fin.lt_def.mpr (Nat.lt_succ_self _)), hgt.trans hσik⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp), add_comm] at hle
    exact hle
  have hinj : Set.InjOn shift B := fun a ha b hb hab ↦ by
    obtain ⟨ha1, _⟩ := (isDescentAt_iff σ a).mp ((mem_descentSet_iff σ a).mp (hB ha))
    obtain ⟨hb1, _⟩ := (isDescentAt_iff σ b).mp ((mem_descentSet_iff σ b).mp (hB hb))
    have hval := congrArg Fin.val hab
    simp only [shift, dite_eq_left ha1, dite_eq_left hb1] at hval
    exact Fin.ext (by omega)
  calc
    ∑ i ∈ B, (1 + leftInversionsAt σ i)
      ≤ ∑ i ∈ B, leftInversionsAt σ (shift i) := Finset.sum_le_sum hle_pt
    _ = ∑ j ∈ B.image shift, leftInversionsAt σ j := (Finset.sum_image hinj).symm
    _ ≤ ∑ j : Fin n, leftInversionsAt σ j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = (Finset.univ.inversions σ).card := sum_leftInversionsAt_eq_card_inversions σ

private lemma sum_Icc_one_card_le_of_pos (D : Finset ℕ) (hpos : ∀ x ∈ D, 1 ≤ x) :
    (∑ j ∈ Finset.Icc 1 D.card, j) ≤ ∑ x ∈ D, x := by
  induction hk : D.card generalizing D with
  | zero => simp
  | succ k ih =>
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    let M := D.max' hne
    have hM_mem : M ∈ D := Finset.max'_mem D hne
    have hsub : D ⊆ Finset.Icc 1 M := fun x hx ↦
      Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' D x hx⟩
    have hle_M : k + 1 ≤ M := by
      have hc := Finset.card_le_card hsub; rw [hk, Nat.card_Icc] at hc; omega
    have hih := ih (D.erase M) (fun x hx ↦ hpos x (Finset.mem_of_mem_erase hx))
      (by rw [Finset.card_erase_of_mem hM_mem, hk]; omega)
    have herase := Finset.add_sum_erase D id hM_mem
    simp only [id_eq] at herase
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ← herase]; omega

/-- The triangular sum `∑ j ∈ Finset.Icc 1 σ.descentCount, j` is at most `σ.majorIndex`. -/
theorem sum_Icc_descentCount_le_majorIndex {n : ℕ} (σ : Perm (Fin n)) :
    (∑ j ∈ Finset.Icc 1 σ.descentCount, j) ≤ σ.majorIndex := by
  let emb : Fin n ↪ ℕ := ⟨fun i ↦ (i : ℕ) + 1, fun a b h ↦ Fin.ext (by dsimp only at h; omega)⟩
  have hcard : (σ.descentSet.map emb).card = σ.descentCount := by
    rw [Finset.card_map, descentCount_def]
  have hsum : (∑ x ∈ σ.descentSet.map emb, x) = σ.majorIndex := by
    rw [Finset.sum_map, majorIndex_def]; rfl
  rw [← hcard, ← hsum]
  refine sum_Icc_one_card_le_of_pos _ fun x hx ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  exact Nat.le_add_left 1 (i : ℕ)

/-- For any subset `S ⊆ Finset.Icc 1 σ.descentCount`, `∑ j ∈ S, j ≤ σ.majorIndex`. -/
theorem sum_le_majorIndex_of_subset_Icc_descentCount {n : ℕ} (σ : Perm (Fin n))
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 σ.descentCount) :
    (∑ j ∈ S, j) ≤ σ.majorIndex :=
  (Finset.sum_le_sum_of_subset hS).trans (sum_Icc_descentCount_le_majorIndex σ)

private def geomSum {R : Type*} [Semiring R] (q : R) (k : ℕ) : R :=
  ∑ j ∈ Finset.range k, q ^ j

private lemma geomSum_zero {R : Type*} [Semiring R] (q : R) : geomSum q 0 = 0 := by simp [geomSum]

private lemma geomSum_add {R : Type*} [Semiring R] (q : R) (a b : ℕ) :
    geomSum q (a + b) = geomSum q a + q ^ a * geomSum q b := by
  simp only [geomSum, Finset.sum_range_add, pow_add, Finset.mul_sum]

private def elemInvSum {R : Type*} [CommSemiring R] (v : R) (d r : ℕ) : R :=
  ∑ S ∈ (Finset.Icc 1 d).powersetCard r, ∏ j ∈ S, v ^ j

private lemma elemInvSum_zero_right {R : Type*} [CommSemiring R] (v : R) (d : ℕ) :
    elemInvSum v d 0 = 1 := by simp [elemInvSum]

private lemma elemInvSum_eq_zero_of_lt {R : Type*} [CommSemiring R] (v : R) {d r : ℕ}
    (h : d < r) : elemInvSum v d r = 0 := by
  rw [elemInvSum, Finset.powersetCard_eq_empty.mpr (by rw [Nat.card_Icc]; omega), Finset.sum_empty]

private lemma elemInvSum_succ_succ {R : Type*} [CommSemiring R] (v : R) (d r : ℕ) :
    elemInvSum v (d + 1) (r + 1) = elemInvSum v d (r + 1) + v ^ (d + 1) * elemInvSum v d r := by
  have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : d + 1 ∉ Finset.Icc 1 d := by simp
  rw [elemInvSum, hIcc, sum_powersetCard_succ_insert hnot, elemInvSum, elemInvSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  exact Finset.prod_insert fun hd ↦ hnot ((Finset.mem_powersetCard.mp hS).1 hd)

private lemma elemInvSum_q_binom_rel {R : Type*} [CommSemiring R] {q v : R} (hqv : q * v = 1)
    (d r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d + 1) :
    q ^ (d + 1 - r) * geomSum q r * elemInvSum v d r =
      geomSum q (d + 1 - r) * elemInvSum v d (r - 1) := by
  have hpow_cancel : ∀ k : ℕ, q ^ k * v ^ k = 1 := fun k ↦ by rw [← mul_pow, hqv, one_pow]
  induction d generalizing r with
  | zero =>
    obtain rfl : r = 1 := by omega
    simp [elemInvSum_eq_zero_of_lt, geomSum_zero]
  | succ d ih =>
    rcases eq_or_lt_of_le hrd with rfl | hlt
    · simp [elemInvSum_eq_zero_of_lt, geomSum_zero]
    · rcases r with _ | s
      · omega
      · rcases s with _ | t
        · have h1 := ih 1 le_rfl (by omega)
          simp only [Nat.zero_add, Nat.add_sub_cancel, Nat.sub_self, elemInvSum_zero_right, mul_one,
            geomSum, Finset.range_one, Finset.sum_singleton, pow_zero] at h1 ⊢
          rw [elemInvSum_succ_succ, elemInvSum_zero_right, mul_one]
          calc
            q ^ (d + 1) * (elemInvSum v d 1 + v ^ (d + 1))
              = q * (q ^ d * elemInvSum v d 1) + q ^ (d + 1) * v ^ (d + 1) := by ring
            _ = q * (∑ j ∈ Finset.range d, q ^ j) + 1 := by rw [h1, hpow_cancel]
            _ = ∑ j ∈ Finset.range (d + 1), q ^ j := by
                rw [Finset.sum_range_succ', pow_zero]; simp [Finset.mul_sum, pow_succ']
        · have ih_hi := ih (t + 2) (by omega) (by omega)
          have ih_lo := ih (t + 1) (by omega) (by omega)
          have hsub2 : t + 2 - 1 = t + 1 := rfl
          have hsub1 : t + 1 - 1 = t := rfl
          rw [hsub2] at ih_hi ⊢
          rw [hsub1] at ih_lo
          set k := d + 1 - (t + 2)
          have hk1 : d + 2 - (t + 2) = k + 1 := by omega
          have hk2 : d + 1 - (t + 1) = k + 1 := by omega
          have hk_sum : (k + 1) + (t + 1) = d + 1 := by omega
          have hgeom_r : geomSum q (t + 2) = geomSum q (t + 1) + q ^ (t + 1) := by
            simpa [geomSum, Finset.range_one] using geomSum_add q (t + 1) 1
          have hgeom_d : geomSum q (k + 1) = 1 + q * geomSum q k := by
            rw [show k + 1 = 1 + k from Nat.add_comm k 1, geomSum_add]; simp [geomSum]
          rw [hk1]
          rw [hk2] at ih_lo
          rw [elemInvSum_succ_succ v d (t + 1), elemInvSum_succ_succ v d t]
          calc
            q ^ (k + 1) * geomSum q (t + 2) *
                (elemInvSum v d (t + 2) + v ^ (d + 1) * elemInvSum v d (t + 1))
              = q * (q ^ k * geomSum q (t + 2) * elemInvSum v d (t + 2)) +
                  v ^ (d + 1) * (q ^ (k + 1) * geomSum q (t + 1) * elemInvSum v d (t + 1)) +
                  (q ^ ((k + 1) + (t + 1)) * v ^ (d + 1)) * elemInvSum v d (t + 1) := by
                rw [hgeom_r, pow_add q k 1, pow_add q (k + 1) (t + 1), pow_one]; ring
            _ = (1 + q * geomSum q k) * elemInvSum v d (t + 1) +
                  geomSum q (k + 1) * (v ^ (d + 1) * elemInvSum v d t) := by
                rw [ih_hi, ih_lo, hk_sum, hpow_cancel]; ring
            _ = geomSum q (k + 1) *
                  (elemInvSum v d (t + 1) + v ^ (d + 1) * elemInvSum v d t) := by
                rw [← hgeom_d]; ring

private lemma elemInvSum_carlitz_step {R : Type*} [CommSemiring R] {q v : R} (hqv : q * v = 1)
    {m d : ℕ} (hdm : d + 1 ≤ m) (s : ℕ) :
    geomSum q (d + 1) * elemInvSum v d (s + 1) +
        q ^ (d + 1) * geomSum q (m - d) * elemInvSum v (d + 1) (s + 1) =
      geomSum q (m - s) * (elemInvSum v d (s + 1) + elemInvSum v d s) := by
  have hpow_d : q ^ (d + 1) * v ^ (d + 1) = 1 := by rw [← mul_pow, hqv, one_pow]
  have hm_split : geomSum q (d + 1) + q ^ (d + 1) * geomSum q (m - d) = geomSum q (m + 1) := by
    rw [← geomSum_add, show d + 1 + (m - d) = m + 1 by omega]
  have hcombine : geomSum q (d + 1) * elemInvSum v d (s + 1) +
      q ^ (d + 1) * geomSum q (m - d) * elemInvSum v (d + 1) (s + 1) =
      geomSum q (m + 1) * elemInvSum v d (s + 1) + geomSum q (m - d) * elemInvSum v d s := by
    rw [elemInvSum_succ_succ]
    calc
      geomSum q (d + 1) * elemInvSum v d (s + 1) +
          q ^ (d + 1) * geomSum q (m - d) *
            (elemInvSum v d (s + 1) + v ^ (d + 1) * elemInvSum v d s)
        = (geomSum q (d + 1) + q ^ (d + 1) * geomSum q (m - d)) * elemInvSum v d (s + 1) +
            (q ^ (d + 1) * v ^ (d + 1)) * geomSum q (m - d) * elemInvSum v d s := by ring
      _ = geomSum q (m + 1) * elemInvSum v d (s + 1) + geomSum q (m - d) * elemInvSum v d s := by
          rw [hm_split, hpow_d, one_mul]
  rw [hcombine]
  rcases lt_trichotomy (s + 1) (d + 1) with hlt | heq | hgt
  · have hm1 : m + 1 = (m - s) + (s + 1) := by omega
    have hm2 : m - s = (m - d) + (d + 1 - (s + 1)) := by omega
    have hbinom := elemInvSum_q_binom_rel hqv d (s + 1) (by omega) hlt.le
    simp only [Nat.add_sub_cancel] at hbinom
    have hg1 : geomSum q (m + 1) = geomSum q (m - s) + q ^ (m - s) * geomSum q (s + 1) := by
      conv_lhs => rw [hm1]; exact geomSum_add q (m - s) (s + 1)
    have hg2 : geomSum q (m - s) =
        geomSum q (m - d) + q ^ (m - d) * geomSum q (d + 1 - (s + 1)) := by
      conv_lhs => rw [hm2]; exact geomSum_add q (m - d) (d + 1 - (s + 1))
    rw [hg1, show q ^ (m - s) = q ^ (m - d) * q ^ (d + 1 - (s + 1)) by rw [← pow_add, ← hm2]]
    calc
      (geomSum q (m - s) + q ^ (m - d) * q ^ (d + 1 - (s + 1)) * geomSum q (s + 1)) *
          elemInvSum v d (s + 1) + geomSum q (m - d) * elemInvSum v d s
        = geomSum q (m - s) * elemInvSum v d (s + 1) +
            q ^ (m - d) * (q ^ (d + 1 - (s + 1)) * geomSum q (s + 1) * elemInvSum v d (s + 1)) +
            geomSum q (m - d) * elemInvSum v d s := by ring
      _ = geomSum q (m - s) * (elemInvSum v d (s + 1) + elemInvSum v d s) := by
          rw [hbinom, hg2]; ring
  · rw [show s = d by omega, elemInvSum_eq_zero_of_lt v (Nat.lt_succ_self d)]; ring
  · rw [elemInvSum_eq_zero_of_lt v (by omega : d < s + 1),
      elemInvSum_eq_zero_of_lt v (by omega : d < s)]; simp

private def hrwInvCoeff {R : Type*} [CommSemiring R] (q v : R) (n r : ℕ) : R :=
  ∑ σ : Perm (Fin n), q ^ (Finset.univ.inversions σ).card *
    ∑ B ∈ σ.descentSet.powersetCard r, ∏ j ∈ B, v ^ (1 + leftInversionsAt σ j)

private def hrwMajCoeff {R : Type*} [CommSemiring R] (q v : R) (n r : ℕ) : R :=
  ∑ σ : Perm (Fin n), q ^ σ.majorIndex * elemInvSum v σ.descentCount r

private lemma hrwMajCoeff_succ_succ {R : Type*} [CommSemiring R] {q v : R} (hqv : q * v = 1)
    (m s : ℕ) :
    hrwMajCoeff q v (m + 1) (s + 1) =
      geomSum q (m - s) * (hrwMajCoeff q v m (s + 1) + hrwMajCoeff q v m s) := by
  rcases m with _ | m'
  · simp only [hrwMajCoeff, Nat.zero_sub, geomSum_zero, zero_mul]
    exact Finset.sum_eq_zero fun σ _ ↦ by
      rw [descentCount_one, elemInvSum_eq_zero_of_lt v (Nat.succ_pos s), mul_zero]
  · rw [hrwMajCoeff,
      sum_perm_succ_descentCount_majorIndex (m' + 1) (fun d maj ↦ q ^ maj * elemInvSum v d (s + 1))]
    have hterm : ∀ τ : Perm (Fin (m' + 1)),
        (∑ k ∈ Finset.Iic τ.descentCount,
            q ^ (τ.majorIndex + k) * elemInvSum v τ.descentCount (s + 1)) +
          (∑ k ∈ Finset.Icc (τ.descentCount + 1) (m' + 1),
            q ^ (τ.majorIndex + k) * elemInvSum v (τ.descentCount + 1) (s + 1)) =
        geomSum q (m' + 1 - s) *
          (q ^ τ.majorIndex * elemInvSum v τ.descentCount (s + 1) +
            q ^ τ.majorIndex * elemInvSum v τ.descentCount s) := fun τ ↦ by
      have hd : τ.descentCount + 1 ≤ m' + 1 := by have := descentCount_le_pred τ; omega
      have hIic : (∑ k ∈ Finset.Iic τ.descentCount, q ^ (τ.majorIndex + k)) =
          q ^ τ.majorIndex * geomSum q (τ.descentCount + 1) := by
        have hr : Finset.Iic τ.descentCount = Finset.range (τ.descentCount + 1) := by ext k; simp
        rw [hr, geomSum]; simp [pow_add, Finset.mul_sum]
      have hIcc : (∑ k ∈ Finset.Icc (τ.descentCount + 1) (m' + 1), q ^ (τ.majorIndex + k)) =
          q ^ τ.majorIndex * (q ^ (τ.descentCount + 1) *
            geomSum q (m' + 1 - τ.descentCount)) := by
        have hsub : m' + 1 + 1 - (τ.descentCount + 1) = m' + 1 - τ.descentCount :=
          Nat.succ_sub_succ _ _
        rw [Icc_eq_map_range (τ.descentCount + 1) (m' + 1), hsub, Finset.sum_map, geomSum,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change q ^ (τ.majorIndex + (τ.descentCount + 1 + k)) = _
        simp only [pow_add]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hIic, hIcc]
      calc
        q ^ τ.majorIndex * geomSum q (τ.descentCount + 1) * elemInvSum v τ.descentCount (s + 1) +
            q ^ τ.majorIndex * (q ^ (τ.descentCount + 1) *
              geomSum q (m' + 1 - τ.descentCount)) * elemInvSum v (τ.descentCount + 1) (s + 1)
          = q ^ τ.majorIndex *
              (geomSum q (τ.descentCount + 1) * elemInvSum v τ.descentCount (s + 1) +
                q ^ (τ.descentCount + 1) * geomSum q (m' + 1 - τ.descentCount) *
                  elemInvSum v (τ.descentCount + 1) (s + 1)) := by ring
        _ = geomSum q (m' + 1 - s) *
              (q ^ τ.majorIndex * elemInvSum v τ.descentCount (s + 1) +
                q ^ τ.majorIndex * elemInvSum v τ.descentCount s) := by
            rw [elemInvSum_carlitz_step hqv hd s]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]; rfl

private lemma q_pow_sub_cancel {R : Type*} [CommSemiring R] {q v : R} (hqv : q * v = 1)
    {a b : ℕ} (hba : b ≤ a) : q ^ a * v ^ b = q ^ (a - b) := by
  conv_lhs => rw [show a = (a - b) + b from (Nat.sub_add_cancel hba).symm]
  rw [pow_add, mul_assoc, ← mul_pow, hqv, one_pow, mul_one]

private def countGe {m : ℕ} (B : Finset (Fin m)) (p : Fin (m + 1)) : ℕ :=
  (B.filter fun i : Fin m ↦ (p : ℕ) ≤ (i : ℕ)).card

private lemma prod_v_insertMaxPerm_succAbove {R : Type*} [CommSemiring R] {m : ℕ} (v : R)
    (τ : Perm (Fin m)) (p : Fin (m + 1)) (B₀ : Finset (Fin m)) :
    (∏ j ∈ B₀.map p.succAboveEmb, v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j)) =
      (∏ i ∈ B₀, v ^ (1 + leftInversionsAt τ i)) * v ^ countGe B₀ p := by
  rw [Finset.prod_map]
  have h1 : ∀ i ∈ B₀,
      v ^ (1 + leftInversionsAt (insertMaxPerm τ p) (p.succAboveEmb i)) =
        v ^ (1 + leftInversionsAt τ i) * (if (p : ℕ) ≤ (i : ℕ) then v else 1) := fun i _ ↦ by
    simp only [Fin.coe_succAboveEmb, leftInversionsAt_insertMaxPerm_succAbove]
    split_ifs <;> ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
    mul_one, Finset.prod_const, countGe]

private lemma card_filter_gt_add_compl {m : ℕ} (T : Finset (Fin (m + 1))) (p : Fin (m + 1)) :
    (T.filter (p < ·)).card + (Tᶜ.filter (p < ·)).card = m - (p : ℕ) := by
  have hu := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun x : Fin (m + 1) ↦ p < x) (p := (· ∈ T))
  have h1 : (Finset.univ.filter fun x : Fin (m + 1) ↦ p < x).filter (· ∈ T) =
      T.filter (p < ·) := by ext x; simp [and_comm]
  have h2 : (Finset.univ.filter fun x : Fin (m + 1) ↦ p < x).filter (· ∉ T) =
      Tᶜ.filter (p < ·) := by ext x; simp [and_comm]
  rw [h1, h2, card_fin_filter_gt] at hu
  exact hu

private lemma card_map_succEmb_filter_gt {m : ℕ} (B₀ : Finset (Fin m)) (p : Fin (m + 1)) :
    ((B₀.map (Fin.succEmb m)).filter (p < ·)).card = countGe B₀ p := by
  rw [Finset.filter_map, Finset.card_map, countGe]
  exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
    simp only [Function.comp_apply, Fin.coe_succEmb, Fin.lt_def, Fin.val_succ]; omega)

private lemma inv_sum_avoid_succ {R : Type*} [CommSemiring R] {q v : R} (hqv : q * v = 1)
    {m k : ℕ} (τ : Perm (Fin m)) {B₀ : Finset (Fin m)}
    (hB₀ : B₀ ∈ τ.descentSet.powersetCard k) :
    (∑ p ∈ (B₀.map (Fin.succEmb m))ᶜ,
        q ^ (m - (p : ℕ)) *
          ∏ j ∈ B₀.map p.succAboveEmb, v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j)) =
      geomSum q (m + 1 - k) * ∏ i ∈ B₀, v ^ (1 + leftInversionsAt τ i) := by
  set S₁ : Finset (Fin (m + 1)) := (B₀.map (Fin.succEmb m))ᶜ
  have hcard_S₁ : S₁.card = m + 1 - k := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, (Finset.mem_powersetCard.mp hB₀).2]
  have hterm : ∀ p ∈ S₁,
      q ^ (m - (p : ℕ)) *
          (∏ j ∈ B₀.map p.succAboveEmb, v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j)) =
        q ^ (S₁.filter (p < ·)).card * ∏ i ∈ B₀, v ^ (1 + leftInversionsAt τ i) := fun p _ ↦ by
    rw [prod_v_insertMaxPerm_succAbove, ← mul_assoc, mul_right_comm _ (∏ i ∈ B₀, _)]
    have hcount := card_filter_gt_add_compl (B₀.map (Fin.succEmb m)) p
    rw [card_map_succEmb_filter_gt] at hcount
    change countGe B₀ p + (S₁.filter (p < ·)).card = m - (p : ℕ) at hcount
    rw [q_pow_sub_cancel hqv (by omega),
      show m - (p : ℕ) - countGe B₀ p = (S₁.filter (p < ·)).card by omega]
  change (∑ p ∈ S₁, _) = _
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_card_filter_gt_eq_sum_range, hcard_S₁,
    geomSum]

private lemma inv_sum_avoid_last_and_succ {R : Type*} [CommSemiring R] {q v : R} (hqv : q * v = 1)
    {m s : ℕ} (τ : Perm (Fin m)) {B₀ : Finset (Fin m)}
    (hB₀ : B₀ ∈ τ.descentSet.powersetCard s) :
    (∑ p ∈ (insert (Fin.last m) (B₀.map (Fin.succEmb m)))ᶜ,
        q ^ (m - (p : ℕ)) *
          ∏ j ∈ insert p (B₀.map p.succAboveEmb),
            v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j)) =
      geomSum q (m - s) * ∏ i ∈ B₀, v ^ (1 + leftInversionsAt τ i) := by
  obtain ⟨hB₀_sub, hB₀_card⟩ := Finset.mem_powersetCard.mp hB₀
  have hlast_not : Fin.last m ∉ B₀.map (Fin.succEmb m) := by
    simp only [Finset.mem_map, Fin.coe_succEmb, not_exists, not_and]
    exact fun _ hi ↦ succ_ne_last_of_mem_descentSet (hB₀_sub hi)
  set S₂ : Finset (Fin (m + 1)) := (insert (Fin.last m) (B₀.map (Fin.succEmb m)))ᶜ
  have hcard_S₂ : S₂.card = m - s := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hlast_not,
      Finset.card_map, hB₀_card]; omega
  have hterm : ∀ p ∈ S₂,
      q ^ (m - (p : ℕ)) *
          (∏ j ∈ insert p (B₀.map p.succAboveEmb),
            v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j)) =
        q ^ (S₂.filter (p < ·)).card * ∏ i ∈ B₀, v ^ (1 + leftInversionsAt τ i) := fun p hp ↦ by
    have hp_not : p ∉ B₀.map p.succAboveEmb := by simp [Fin.succAbove_ne]
    rw [Finset.prod_insert hp_not, leftInversionsAt_insertMaxPerm_self, add_zero, pow_one,
      prod_v_insertMaxPerm_succAbove]
    have hp_lt_last : p < Fin.last m := Fin.lt_last_iff_ne_last.mpr fun h ↦
      (Finset.mem_compl.mp hp) (h ▸ Finset.mem_insert_self _ _)
    have hcount := card_filter_gt_add_compl (insert (Fin.last m) (B₀.map (Fin.succEmb m))) p
    have hnot' : Fin.last m ∉ (B₀.map (Fin.succEmb m)).filter (p < ·) := fun hmem ↦
      hlast_not (Finset.filter_subset _ _ hmem)
    rw [Finset.filter_insert, ite_eq_left hp_lt_last, Finset.card_insert_of_notMem hnot',
      card_map_succEmb_filter_gt, add_comm _ 1] at hcount
    change (1 + countGe B₀ p) + (S₂.filter (p < ·)).card = m - (p : ℕ) at hcount
    have hrearr : q ^ (m - (p : ℕ)) * (v * ((∏ i ∈ B₀, v ^ (1 + leftInversionsAt τ i)) *
        v ^ countGe B₀ p)) =
        (q ^ (m - (p : ℕ)) * v ^ (1 + countGe B₀ p)) *
          ∏ i ∈ B₀, v ^ (1 + leftInversionsAt τ i) := by
      rw [pow_add, pow_one]; ring
    rw [hrearr, q_pow_sub_cancel hqv (by omega),
      show m - (p : ℕ) - (1 + countGe B₀ p) = (S₂.filter (p < ·)).card by omega]
  change (∑ p ∈ S₂, _) = _
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_card_filter_gt_eq_sum_range, hcard_S₂,
    geomSum]

private lemma hrwInvCoeff_succ_succ {R : Type*} [CommSemiring R] {q v : R} (hqv : q * v = 1)
    (m s : ℕ) :
    hrwInvCoeff q v (m + 1) (s + 1) =
      geomSum q (m - s) * (hrwInvCoeff q v m (s + 1) + hrwInvCoeff q v m s) := by
  rw [hrwInvCoeff, ← (insertMaxEquiv m).sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ τ : Perm (Fin m),
      (∑ p : Fin (m + 1),
          q ^ (Finset.univ.inversions (insertMaxPerm τ p)).card *
            ∑ B ∈ (insertMaxPerm τ p).descentSet.powersetCard (s + 1),
              ∏ j ∈ B, v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j)) =
        geomSum q (m - s) *
          (q ^ (Finset.univ.inversions τ).card *
              (∑ B₀ ∈ τ.descentSet.powersetCard (s + 1),
                ∏ i ∈ B₀, v ^ (1 + leftInversionsAt τ i)) +
            q ^ (Finset.univ.inversions τ).card *
              (∑ B₀ ∈ τ.descentSet.powersetCard s,
                ∏ i ∈ B₀, v ^ (1 + leftInversionsAt τ i))) := fun τ ↦ by
    let D' : Fin (m + 1) → Finset (Fin (m + 1)) := fun p ↦
      (τ.descentSet.filter fun i ↦ i.succ ≠ p).map p.succAboveEmb
    have hsplit_p : ∀ p : Fin (m + 1),
        (∑ B ∈ (insertMaxPerm τ p).descentSet.powersetCard (s + 1),
            ∏ j ∈ B, v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j)) =
          (∑ B ∈ (D' p).powersetCard (s + 1),
              ∏ j ∈ B, v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j)) +
            if p = Fin.last m then 0
            else ∑ B ∈ (D' p).powersetCard s,
              ∏ j ∈ insert p B, v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j) := fun p ↦ by
      rw [descentSet_insertMaxPerm]
      split_ifs with hp
      · rw [Finset.empty_union, add_zero]
      · rw [Finset.singleton_union]
        exact sum_powersetCard_succ_insert (by simp [Fin.succAbove_ne]) s _
    have hpow_inv : ∀ p : Fin (m + 1),
        q ^ (Finset.univ.inversions (insertMaxPerm τ p)).card =
          q ^ (Finset.univ.inversions τ).card * q ^ (m - (p : ℕ)) := fun p ↦ by
      rw [card_inversions_insertMaxPerm, pow_add]
    simp_rw [hpow_inv, hsplit_p, mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hmem_filt : ∀ (p : Fin (m + 1)) (k : ℕ) (B₀ : Finset (Fin m)),
        B₀ ∈ (τ.descentSet.filter fun i ↦ i.succ ≠ p).powersetCard k ↔
          B₀ ∈ τ.descentSet.powersetCard k ∧ p ∉ B₀.map (Fin.succEmb m) := by
      intro p k B₀
      simp only [Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_filter, Finset.mem_map,
        Fin.coe_succEmb, not_exists, not_and]
      exact ⟨fun ⟨hsub, hc⟩ ↦ ⟨⟨fun x hx ↦ (hsub hx).1, hc⟩, fun x hx ↦ (hsub hx).2⟩,
        fun ⟨⟨hsub, hc⟩, hne⟩ ↦ ⟨fun x hx ↦ ⟨hsub hx, hne x hx⟩, hc⟩⟩
    have hpart1 : (∑ p : Fin (m + 1), q ^ (m - (p : ℕ)) *
        ∑ B ∈ (D' p).powersetCard (s + 1),
          ∏ j ∈ B, v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j)) =
        geomSum q (m - s) * ∑ B₀ ∈ τ.descentSet.powersetCard (s + 1),
          ∏ i ∈ B₀, v ^ (1 + leftInversionsAt τ i) := by
      have hmap1 : ∀ p : Fin (m + 1),
          (∑ B ∈ (D' p).powersetCard (s + 1),
              ∏ j ∈ B, v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j)) =
            ∑ B₀ ∈ τ.descentSet.powersetCard (s + 1),
              if p ∈ (B₀.map (Fin.succEmb m))ᶜ then
                ∏ j ∈ B₀.map p.succAboveEmb, v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j)
              else 0 := fun p ↦ by
        rw [Finset.powersetCard_map, Finset.sum_map, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext B₀; simp [hmem_filt]) fun _ _ ↦ rfl
      simp_rw [hmap1, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      refine Finset.sum_congr rfl fun B₀ hB₀ ↦ ?_
      simpa [show m + 1 - (s + 1) = m - s by omega] using inv_sum_avoid_succ hqv τ hB₀
    have hpart2 : (∑ p : Fin (m + 1), q ^ (m - (p : ℕ)) *
        (if p = Fin.last m then 0
          else ∑ B ∈ (D' p).powersetCard s,
            ∏ j ∈ insert p B, v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j))) =
        geomSum q (m - s) * ∑ B₀ ∈ τ.descentSet.powersetCard s,
          ∏ i ∈ B₀, v ^ (1 + leftInversionsAt τ i) := by
      have hmap2 : ∀ p : Fin (m + 1),
          (if p = Fin.last m then 0
            else ∑ B ∈ (D' p).powersetCard s,
              ∏ j ∈ insert p B, v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j)) =
            ∑ B₀ ∈ τ.descentSet.powersetCard s,
              if p ∈ (insert (Fin.last m) (B₀.map (Fin.succEmb m)))ᶜ then
                ∏ j ∈ insert p (B₀.map p.succAboveEmb),
                  v ^ (1 + leftInversionsAt (insertMaxPerm τ p) j)
              else 0 := fun p ↦ by
        split_ifs with hp
        · symm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hp]
        · rw [Finset.powersetCard_map, Finset.sum_map, ← Finset.sum_filter]
          refine Finset.sum_congr (by ext B₀; simp [hmem_filt, hp]) fun _ _ ↦ rfl
      simp_rw [hmap2, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      exact Finset.sum_congr rfl fun B₀ hB₀ ↦ inv_sum_avoid_last_and_succ hqv τ hB₀
    rw [hpart1, hpart2]; ring
  simp_rw [insertMaxEquiv_apply]
  rw [Finset.sum_congr rfl (fun τ _ ↦ hinner τ), ← Finset.mul_sum, Finset.sum_add_distrib]; rfl

private lemma hrwInvCoeff_eq_hrwMajCoeff {R : Type*} [CommSemiring R] {q v : R} (hqv : q * v = 1)
    (n r : ℕ) : hrwInvCoeff q v n r = hrwMajCoeff q v n r := by
  induction n generalizing r with
  | zero =>
    rcases r with _ | s
    · simp [hrwInvCoeff, hrwMajCoeff, elemInvSum_zero_right]
    · simp [hrwInvCoeff, hrwMajCoeff, Finset.powersetCard_eq_empty.mpr (by simp :
        (∅ : Finset (Fin 0)).card < s + 1), elemInvSum_eq_zero_of_lt v (Nat.succ_pos s)]
  | succ m ih =>
    rcases r with _ | s
    · simp only [hrwInvCoeff, hrwMajCoeff, Finset.powersetCard_zero, Finset.sum_singleton,
        Finset.prod_empty, mul_one, elemInvSum_zero_right]
      exact sum_pow_card_inversions_eq_sum_pow_majorIndex q (m + 1)
    · rw [hrwInvCoeff_succ_succ hqv m s, hrwMajCoeff_succ_succ hqv m s, ih (s + 1), ih s]

private lemma prod_one_add_mul_eq_sum_powersetCard {R α : Type*} [CommSemiring R]
    (s : Finset α) (z : R) (g : α → R) {N : ℕ} (hs : s.card ≤ N) :
    (∏ x ∈ s, (1 + z * g x)) =
      ∑ r ∈ Finset.range (N + 1), z ^ r * ∑ t ∈ s.powersetCard r, ∏ x ∈ t, g x := by
  classical
  rw [Finset.prod_one_add, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (N + 1)) fun t ht ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_le_card (Finset.mem_powerset.mp ht)).trans hs))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hf : s.powerset.filter (fun t ↦ t.card = r) = s.powersetCard r := by
    ext t; simp [Finset.mem_powersetCard]
  rw [hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t ht ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]

/-- Coefficient-of-$z^r$ equidistribution of the Haglund–Remmel–Wilson statistics in nonnegative
polynomial form over any commutative semiring. -/
theorem sum_pow_inversions_sub_eq_sum_pow_majorIndex_sub {R : Type*} [CommSemiring R]
    (q : R) (n r : ℕ) :
    (∑ σ : Perm (Fin n), ∑ B ∈ σ.descentSet.powersetCard r,
        q ^ ((Finset.univ.inversions σ).card - ∑ i ∈ B, (1 + leftInversionsAt σ i))) =
      ∑ σ : Perm (Fin n), ∑ S ∈ (Finset.Icc 1 σ.descentCount).powersetCard r,
        q ^ (σ.majorIndex - ∑ j ∈ S, j) := by
  have hT : (LaurentPolynomial.T 1 : LaurentPolynomial ℕ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hL := hrwInvCoeff_eq_hrwMajCoeff hT n r
  have hpoly :
      (∑ σ : Perm (Fin n), ∑ B ∈ σ.descentSet.powersetCard r,
          (Polynomial.X : Polynomial ℕ) ^
            ((Finset.univ.inversions σ).card - ∑ i ∈ B, (1 + leftInversionsAt σ i))) =
        ∑ σ : Perm (Fin n), ∑ S ∈ (Finset.Icc 1 σ.descentCount).powersetCard r,
          (Polynomial.X : Polynomial ℕ) ^ (σ.majorIndex - ∑ j ∈ S, j) := by
    apply Polynomial.toLaurent_injective
    simp only [map_sum, Polynomial.toLaurent_X_pow]
    have hlhs :
        (∑ σ : Perm (Fin n), ∑ B ∈ σ.descentSet.powersetCard r,
            (LaurentPolynomial.T
              ↑((Finset.univ.inversions σ).card - ∑ i ∈ B, (1 + leftInversionsAt σ i)) :
              LaurentPolynomial ℕ)) =
          hrwInvCoeff (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)) n r := by
      rw [hrwInvCoeff]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hle := sum_one_add_leftInversionsAt_le_card_inversions σ
        (Finset.mem_powersetCard.mp hB).1
      rw [Finset.prod_pow_eq_pow_sum, q_pow_sub_cancel hT hle, LaurentPolynomial.T_pow, mul_one]
    have hrhs :
        (∑ σ : Perm (Fin n), ∑ S ∈ (Finset.Icc 1 σ.descentCount).powersetCard r,
            (LaurentPolynomial.T ↑(σ.majorIndex - ∑ j ∈ S, j) : LaurentPolynomial ℕ)) =
          hrwMajCoeff (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)) n r := by
      rw [hrwMajCoeff]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [elemInvSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hle := sum_le_majorIndex_of_subset_Icc_descentCount σ
        (Finset.mem_powersetCard.mp hS).1
      rw [Finset.prod_pow_eq_pow_sum, q_pow_sub_cancel hT hle, LaurentPolynomial.T_pow, mul_one]
    rw [hlhs, hrhs, hL]
  have heval := congrArg (Polynomial.aeval (R := ℕ) q) hpoly
  simpa only [map_sum, map_pow, Polynomial.aeval_X] using heval

/-- Commutative-semiring form of the Haglund–Remmel–Wilson identity on `Perm (Fin n)` for any
invertible parameter pair `(q, v)` satisfying `q * v = 1` and any `z : R`. -/
theorem haglund_remmel_wilson_of_mul_eq_one {R : Type*} [CommSemiring R] {q v : R}
    (hqv : q * v = 1) (n : ℕ) (z : R) :
    (∑ σ : Perm (Fin n),
        q ^ (Finset.univ.inversions σ).card *
          ∏ j ∈ σ.descentSet, (1 + z * v ^ (1 + leftInversionsAt σ j))) =
      ∑ σ : Perm (Fin n),
        q ^ σ.majorIndex * ∏ j ∈ Finset.Icc 1 σ.descentCount, (1 + z * v ^ j) := by
  have hlhs : ∀ σ : Perm (Fin n),
      q ^ (Finset.univ.inversions σ).card *
          (∏ j ∈ σ.descentSet, (1 + z * v ^ (1 + leftInversionsAt σ j))) =
        ∑ r ∈ Finset.range (n + 1), z ^ r *
          (q ^ (Finset.univ.inversions σ).card *
            ∑ B ∈ σ.descentSet.powersetCard r, ∏ j ∈ B, v ^ (1 + leftInversionsAt σ j)) := by
    intro σ
    have hcard : σ.descentSet.card ≤ n := by
      rw [← descentCount_def]; exact (descentCount_le_pred σ).trans (Nat.sub_le n 1)
    rw [prod_one_add_mul_eq_sum_powersetCard σ.descentSet z
      (fun j ↦ v ^ (1 + leftInversionsAt σ j)) hcard, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : ∀ σ : Perm (Fin n),
      q ^ σ.majorIndex * (∏ j ∈ Finset.Icc 1 σ.descentCount, (1 + z * v ^ j)) =
        ∑ r ∈ Finset.range (n + 1), z ^ r *
          (q ^ σ.majorIndex *
            ∑ S ∈ (Finset.Icc 1 σ.descentCount).powersetCard r, ∏ j ∈ S, v ^ j) := by
    intro σ
    have hcard : (Finset.Icc 1 σ.descentCount).card ≤ n := by
      rw [Nat.card_Icc]; have := (descentCount_le_pred σ).trans (Nat.sub_le n 1); omega
    rw [prod_one_add_mul_eq_sum_powersetCard (Finset.Icc 1 σ.descentCount) z
      (fun j ↦ v ^ j) hcard, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hlhs, hrhs]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact congrArg (z ^ r * ·) (hrwInvCoeff_eq_hrwMajCoeff hqv n r)

/-- Formal-indeterminate Haglund–Remmel–Wilson identity on `Perm (Fin n)` in
`Polynomial (LaurentPolynomial ℤ)` with $q = T^1$, $q^{-1} = T^{-1}$, and $z = X$. -/
theorem haglund_remmel_wilson_laurent (n : ℕ) :
    (∑ σ : Perm (Fin n),
        (Polynomial.C (LaurentPolynomial.T (1 : ℤ)) :
            Polynomial (LaurentPolynomial ℤ)) ^ (Finset.univ.inversions σ).card *
          ∏ j ∈ σ.descentSet,
            (1 + Polynomial.X *
              (Polynomial.C (LaurentPolynomial.T (-1 : ℤ))) ^
                (1 + leftInversionsAt σ j))) =
      ∑ σ : Perm (Fin n),
        (Polynomial.C (LaurentPolynomial.T (1 : ℤ)) :
            Polynomial (LaurentPolynomial ℤ)) ^ σ.majorIndex *
          ∏ j ∈ Finset.Icc 1 σ.descentCount,
            (1 + Polynomial.X * (Polynomial.C (LaurentPolynomial.T (-1 : ℤ))) ^ j) := by
  refine haglund_remmel_wilson_of_mul_eq_one ?_ n Polynomial.X
  rw [← Polynomial.C_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
    Polynomial.C_1]

/-- Haglund–Remmel–Wilson identity on $S_n$: for every field `K`, every nonzero `q : K`, and every
`z : K`,
$$\sum_{\sigma \in S_n} q^{\mathrm{inv}(\sigma)} \prod_{j \in \mathrm{Des}(\sigma)}
\left(1 + \frac{z}{q^{1 + \mathrm{inv}_j(\sigma)}}\right)
= \sum_{\sigma \in S_n} q^{\mathrm{maj}(\sigma)} \prod_{j=1}^{\mathrm{des}(\sigma)}
\left(1 + \frac{z}{q^j}\right).$$ -/
theorem haglund_remmel_wilson_identity {K : Type*} [Field K] (n : ℕ) {q : K} (hq : q ≠ 0)
    (z : K) :
    (∑ σ : Perm (Fin n),
        q ^ (Finset.univ.inversions σ).card *
          ∏ j ∈ σ.descentSet, (1 + z / q ^ (1 + leftInversionsAt σ j))) =
      ∑ σ : Perm (Fin n),
        q ^ σ.majorIndex * ∏ j ∈ Finset.Icc 1 σ.descentCount, (1 + z / q ^ j) := by
  have hdiv : ∀ k : ℕ, z / q ^ k = z * (q⁻¹) ^ k := fun k ↦ by rw [div_eq_mul_inv, inv_pow]
  simp_rw [hdiv]
  exact haglund_remmel_wilson_of_mul_eq_one (mul_inv_cancel₀ hq) n z

end HaglundRemmelWilson

/-! ### Non-vacuity and concrete sanity checks on `Fin 3` -/

section Witnesses

/-- Non-triviality benchmark on `Perm (Fin 3)` (`S_3`): `leftInversionsAt` takes distinct values
across columns, `Equiv.swap 1 2` witnesses that the Haglund–Remmel–Wilson summands are not
termwise equal (`6 ≠ 12` at `(q, z) = (2, 4)` in `ℚ`), and the full sums over `Perm (Fin 3)` both
evaluate to `85`. -/
theorem leftInversionsAt_and_hrw_witness_fin3 :
    leftInversionsAt (Fin.revPerm : Perm (Fin 3)) 0 = 0 ∧
      leftInversionsAt (Fin.revPerm : Perm (Fin 3)) 1 = 1 ∧
      leftInversionsAt (Fin.revPerm : Perm (Fin 3)) 2 = 2 ∧
      (2 : ℚ) ^ (Finset.univ.inversions (Equiv.swap (1 : Fin 3) 2)).card *
        (∏ j ∈ (Equiv.swap (1 : Fin 3) 2).descentSet,
          (1 + (4 : ℚ) / (2 : ℚ) ^ (1 + leftInversionsAt (Equiv.swap (1 : Fin 3) 2) j))) ≠
        (2 : ℚ) ^ (Equiv.swap (1 : Fin 3) 2).majorIndex *
          (∏ j ∈ Finset.Icc 1 (Equiv.swap (1 : Fin 3) 2).descentCount,
            (1 + (4 : ℚ) / (2 : ℚ) ^ j)) ∧
      (∑ σ : Perm (Fin 3),
        (2 : ℚ) ^ (Finset.univ.inversions σ).card *
          ∏ j ∈ σ.descentSet, (1 + (4 : ℚ) / (2 : ℚ) ^ (1 + leftInversionsAt σ j))) = 85 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · have hinv : (Finset.univ.inversions (Equiv.swap (1 : Fin 3) 2)).card = 1 := by
      rw [← sum_leftInversionsAt_eq_card_inversions]; decide
    have hdes : (Equiv.swap (1 : Fin 3) 2).descentSet = {1} := by decide
    have hli : leftInversionsAt (Equiv.swap (1 : Fin 3) 2) 1 = 0 := by decide
    have hmaj : (Equiv.swap (1 : Fin 3) 2).majorIndex = 2 := by decide
    have hcnt : (Equiv.swap (1 : Fin 3) 2).descentCount = 1 := by decide
    rw [hinv, hdes, Finset.prod_singleton, hli, hmaj, hcnt]
    norm_num
  · rw [haglund_remmel_wilson_identity 3 (by norm_num : (2 : ℚ) ≠ 0) 4]
    let f3 : ℕ → ℕ → ℚ := fun d maj ↦
      (2 : ℚ) ^ maj * ∏ j ∈ Finset.Icc 1 d, (1 + (4 : ℚ) / (2 : ℚ) ^ j)
    let f2 : ℕ → ℕ → ℚ := fun d maj ↦
      (∑ k ∈ Finset.Iic d, f3 d (maj + k)) + ∑ k ∈ Finset.Icc (d + 1) 2, f3 (d + 1) (maj + k)
    let f1 : ℕ → ℕ → ℚ := fun d maj ↦
      (∑ k ∈ Finset.Iic d, f2 d (maj + k)) + ∑ k ∈ Finset.Icc (d + 1) 1, f2 (d + 1) (maj + k)
    change (∑ σ : Perm (Fin 3), f3 σ.descentCount σ.majorIndex) = 85
    rw [sum_perm_succ_descentCount_majorIndex 2 f3]
    change (∑ σ : Perm (Fin 2), f2 σ.descentCount σ.majorIndex) = 85
    rw [sum_perm_succ_descentCount_majorIndex 1 f2]
    change (∑ σ : Perm (Fin 1), f1 σ.descentCount σ.majorIndex) = 85
    rw [sum_perm_succ_descentCount_majorIndex 0 f1]
    have h0 : ∀ σ : Perm (Fin 0), σ.descentCount = 0 ∧ σ.majorIndex = 0 := fun σ ↦
      ⟨by simp, by simp⟩
    have hu0 : (Finset.univ : Finset (Perm (Fin 0))).card = 1 := by simp
    rw [Finset.sum_congr rfl fun σ _ ↦ by rw [(h0 σ).1, (h0 σ).2], Finset.sum_const, hu0, one_smul]
    dsimp only [f1, f2, f3]
    have hIic0 : Finset.Iic 0 = {0} := rfl
    have hIic1 : Finset.Iic 1 = {0, 1} := by decide
    norm_num [hIic0, hIic1, Finset.sum_Icc_succ_top, Finset.prod_Icc_succ_top]

end Witnesses

end Papers.arxiv_2307_05198
