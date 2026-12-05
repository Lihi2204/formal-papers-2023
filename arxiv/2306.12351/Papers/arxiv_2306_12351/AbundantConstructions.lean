module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Progress on the union-closed
   conjecture and offsprings in winter 2022-2023", arXiv:2306.12351v1,
   https://arxiv.org/abs/2306.12351. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.CuiHu
public import PaperLib.Combinatorics.SetFamily.UnionClosed
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Constructions with Few Abundant Elements and the Cui-Hu Conjecture

This module formalizes Section 6 of Stijn Cambie, *"Progress on the
union-closed conjecture and offsprings in winter 2022-2023"* (`arXiv:2306.12351v1`,
`NAW.tex`, lines 312–356):

1. **Conjecture 7 (`\label{conj:CuiHu}`, `NAW.tex:317-321`)**: The Cui-Hu conjecture
   (`Finset.CuiHuConjecture`), its equivalence with the paper's two-element strict-abundance
   formulation (`cuiHuConjecture_iff_paper`, `cuiHuConjectureFor_iff_exists_two`), and its
   implication of Frankl's union-closed sets conjecture
   (`cuiHuConjecture_implies_franklUnionClosedConjecture`).
2. **The Kabela–Polák–Teska Construction $\mathcal{P}^{12}_4$ (`NAW.tex:322-329`)**: The family
   `kptFamily12_4` of subsets of `Fin 12` of cardinality at least `4` containing `{0, 1}`, or
   contained in `evenFin12 = {0, 2, 4, 6, 8, 10}` and containing `0`, or contained in
   `oddFin12 = {1, 3, 5, 7, 9, 11}` and containing `1`. We prove union-closure
   (`kptFamily12_4_isUnionClosed`), `#kptFamily12_4 = 1045` (`card_kptFamily12_4`), exact member
   frequencies `1029` for `0, 1` and `522` for every `2 ≤ i ≤ 11`
   (`memberFreq_kptFamily12_4_zero`, `memberFreq_kptFamily12_4_one`,
   `memberFreq_kptFamily12_4_of_two_le`), and that `{0, 1}` are the sole abundant and strictly
   abundant elements (`strictAbundantElements_kptFamily12_4`, `abundantElements_kptFamily12_4`).
3. **Poonen Blocks (`NAW.tex:330`)**: Definition of `poonenBlock ℱ x` as the maximal equivalence
   class of elements belonging to the exact same members of `ℱ`, its equivalence-relation properties
   (`mem_poonenBlock_self`, `poonenBlock_comm`, `poonenBlock_eq_iff`,
   `memberFreq_eq_of_mem_poonenBlock`), and the proof that every Poonen block of `kptFamily12_4` is
   a singleton (`poonenBlock_kptFamily12_4`).
4. **The General Family $\mathcal{P}^n_k$ (`NAW.tex:331-343`)**: Definition of
   `kptGeneralFamily n k` on `Fin n` via `evenIndexSet n` and `oddIndexSet n`, union-closure
   (`kptGeneralFamily_isUnionClosed`), specialization `kptGeneralFamily 12 4 = kptFamily12_4`,
   exact binomial-sum formulas for `#(kptGeneralFamily (2 * m) k)` and member frequencies, strict
   abundance of `0` and `1`, singleton Poonen blocks, the exact binomial non-abundance criterion
   $$\binom{2m - 3}{k - 3} < 2 \sum_{j = k - 1}^{m - 2} \binom{m - 2}{j}$$
   for all elements $i \ge 2$ (`not_abundant_kptGeneralFamily_iff`,
   `abundantElements_kptGeneralFamily_eq_pair`), the elementary proof that this criterion holds
   for all $k \ge 3$ and $m \ge 5k$ (`kptGeneralFamily_criterion_of_five_mul_le`), and the
   resulting unconditional Section 6 main theorems (`kptGeneralFamily_main_of_five_mul_le`,
   `exists_unionClosed_minCard_singletonBlocks_two_abundant`).
-/

public section

open Finset PaperLib.Finset

namespace Papers.arxiv_2306_12351

/-! ## Section 1: Conjecture 7 (Cui-Hu Conjecture) and Implication of Frankl's Conjecture -/

/-- **Conjecture 7 (`\label{conj:CuiHu}`, `NAW.tex:318-321`)**: The global Cui-Hu conjecture
`PaperLib.Finset.CuiHuConjecture` states that for every finite nonempty union-closed family `ℱ` on
`Fin n` whose members all have cardinality at least `2`, at least two elements belong to strictly
more than half of the sets of `ℱ`. -/
theorem cuiHuConjecture_iff_paper :
    PaperLib.Finset.CuiHuConjecture ↔
      ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        IsUnionClosed ℱ → ℱ.Nonempty → (∀ A ∈ ℱ, 2 ≤ #A) →
          2 ≤ #(strictAbundantElements ℱ) :=
  PaperLib.Finset.cuiHuConjecture_iff

/-- Two-element existential formulation of Conjecture 7 (`\label{conj:CuiHu}`, `NAW.tex:318-321`)
for an individual family `ℱ`: `CuiHuConjectureFor ℱ` holds if and only if whenever `ℱ` is
union-closed, nonempty, and has all member sizes at least `2`, there exist two distinct elements in
the union support each appearing in strictly more than half of the sets of `ℱ`. -/
theorem cuiHuConjectureFor_iff_exists_two {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) :
    CuiHuConjectureFor ℱ ↔
      (IsUnionClosed ℱ → ℱ.Nonempty → (∀ A ∈ ℱ, 2 ≤ #A) →
        ∃ x ∈ ℱ.biUnion id, ∃ y ∈ ℱ.biUnion id,
          x ≠ y ∧ #ℱ < 2 * memberFreq ℱ x ∧ #ℱ < 2 * memberFreq ℱ y) := by
  rw [PaperLib.Finset.cuiHuConjectureFor_iff]
  refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [← Nat.lt_iff_add_one_le, Finset.one_lt_card_iff]
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    rw [PaperLib.Finset.mem_strictAbundantElements] at hx hy
    exact ⟨x, hx.1, y, hy.1, hxy, hx.2, hy.2⟩
  · rintro ⟨x, hxU, y, hyU, hxy, hxF, hyF⟩
    exact ⟨x, y, PaperLib.Finset.mem_strictAbundantElements.mpr ⟨hxU, hxF⟩,
      PaperLib.Finset.mem_strictAbundantElements.mpr ⟨hyU, hyF⟩, hxy⟩

/-- **Cui-Hu Implies Frankl (`NAW.tex:317`)**: Conjecture 7 (`PaperLib.Finset.CuiHuConjecture`)
implies Conjecture 1 (`PaperLib.Finset.FranklUnionClosedConjecture`). -/
theorem cuiHuConjecture_implies_franklUnionClosedConjecture :
    PaperLib.Finset.CuiHuConjecture → PaperLib.Finset.FranklUnionClosedConjecture :=
  PaperLib.Finset.CuiHuConjecture.franklUnionClosedConjecture

/-! ## Section 2: General Parity Sets and the Family $\mathcal{P}^n_k$ (`NAW.tex:331-339`) -/

/-- The subset of even indices `{i ∈ Fin n | i.1 % 2 = 0}` (containing `0`, corresponding to the
parity class of element `1` in `NAW.tex:333`). -/
def evenIndexSet (n : ℕ) : Finset (Fin n) :=
  univ.filter (fun i : Fin n ↦ i.1 % 2 = 0)

theorem evenIndexSet_def (n : ℕ) :
    evenIndexSet n = univ.filter (fun i : Fin n ↦ i.1 % 2 = 0) := by
  rfl

@[simp]
theorem mem_evenIndexSet {n : ℕ} {i : Fin n} :
    i ∈ evenIndexSet n ↔ i.1 % 2 = 0 := by
  simp [evenIndexSet_def]

/-- The subset of odd indices `{i ∈ Fin n | i.1 % 2 = 1}` (containing `1`, corresponding to the
parity class of element `2` in `NAW.tex:333`). -/
def oddIndexSet (n : ℕ) : Finset (Fin n) :=
  univ.filter (fun i : Fin n ↦ i.1 % 2 = 1)

theorem oddIndexSet_def (n : ℕ) :
    oddIndexSet n = univ.filter (fun i : Fin n ↦ i.1 % 2 = 1) := by
  rfl

@[simp]
theorem mem_oddIndexSet {n : ℕ} {i : Fin n} :
    i ∈ oddIndexSet n ↔ i.1 % 2 = 1 := by
  simp [oddIndexSet_def]

/-- The even and odd index sets of `Fin n` are disjoint. -/
theorem disjoint_evenIndexSet_oddIndexSet (n : ℕ) :
    Disjoint (evenIndexSet n) (oddIndexSet n) := by
  rw [Finset.disjoint_left]
  intro i heven hodd
  rw [mem_evenIndexSet] at heven
  rw [mem_oddIndexSet] at hodd
  omega

/-- Every index in `Fin n` belongs either to `evenIndexSet n` or to `oddIndexSet n`. -/
theorem mem_evenIndexSet_or_mem_oddIndexSet {n : ℕ} (i : Fin n) :
    i ∈ evenIndexSet n ∨ i ∈ oddIndexSet n := by
  rw [mem_evenIndexSet, mem_oddIndexSet]
  omega

/-- The Kabela–Polák–Teska general family $\mathcal{P}^n_k$ (`NAW.tex:334-339`), 0-indexed on
`Fin n`: all subsets `S ⊆ Fin n` of cardinality at least `k` that either contain both `0` and `1`,
or contain `0` and lie in `evenIndexSet n`, or contain `1` and lie in `oddIndexSet n`. -/
def kptGeneralFamily (n k : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter (fun S : Finset (Fin n) ↦
    k ≤ #S ∧
      ((∀ h0 : 0 < n, ∀ h1 : 1 < n,
          (⟨0, h0⟩ : Fin n) ∈ S ∧ (⟨1, h1⟩ : Fin n) ∈ S) ∨
        ((∃ h0 : 0 < n, (⟨0, h0⟩ : Fin n) ∈ S) ∧ S ⊆ evenIndexSet n) ∨
        ((∃ h1 : 1 < n, (⟨1, h1⟩ : Fin n) ∈ S) ∧ S ⊆ oddIndexSet n)))

theorem kptGeneralFamily_def (n k : ℕ) :
    kptGeneralFamily n k =
      univ.filter (fun S : Finset (Fin n) ↦
        k ≤ #S ∧
          ((∀ h0 : 0 < n, ∀ h1 : 1 < n,
              (⟨0, h0⟩ : Fin n) ∈ S ∧ (⟨1, h1⟩ : Fin n) ∈ S) ∨
            ((∃ h0 : 0 < n, (⟨0, h0⟩ : Fin n) ∈ S) ∧ S ⊆ evenIndexSet n) ∨
            ((∃ h1 : 1 < n, (⟨1, h1⟩ : Fin n) ∈ S) ∧ S ⊆ oddIndexSet n))) := by
  rfl

@[simp]
theorem mem_kptGeneralFamily {n k : ℕ} {S : Finset (Fin n)} :
    S ∈ kptGeneralFamily n k ↔
      k ≤ #S ∧
        ((∀ h0 : 0 < n, ∀ h1 : 1 < n,
            (⟨0, h0⟩ : Fin n) ∈ S ∧ (⟨1, h1⟩ : Fin n) ∈ S) ∨
          ((∃ h0 : 0 < n, (⟨0, h0⟩ : Fin n) ∈ S) ∧ S ⊆ evenIndexSet n) ∨
          ((∃ h1 : 1 < n, (⟨1, h1⟩ : Fin n) ∈ S) ∧ S ⊆ oddIndexSet n)) := by
  simp [kptGeneralFamily_def]

/-- Every member of `kptGeneralFamily n k` has cardinality at least `k`. -/
theorem card_ge_of_mem_kptGeneralFamily {n k : ℕ} {S : Finset (Fin n)}
    (hS : S ∈ kptGeneralFamily n k) : k ≤ #S :=
  (mem_kptGeneralFamily.mp hS).1

/-- The family `kptGeneralFamily n k` ($\mathcal{P}^n_k$) is union-closed for all `n, k : ℕ`. -/
theorem kptGeneralFamily_isUnionClosed (n k : ℕ) :
    IsUnionClosed (kptGeneralFamily n k) := by
  rw [PaperLib.Finset.isUnionClosed_iff]
  intro S hS T hT
  rw [mem_kptGeneralFamily] at hS hT ⊢
  refine ⟨le_trans hS.1 (card_le_card subset_union_left), ?_⟩
  rcases hS.2 with hSboth | ⟨⟨h0, h0S⟩, hSeven⟩ | ⟨⟨h1, h1S⟩, hSodd⟩
  · exact Or.inl fun h0 h1 ↦ ⟨mem_union_left T (hSboth h0 h1).1,
      mem_union_left T (hSboth h0 h1).2⟩
  · rcases hT.2 with hTboth | ⟨_, hTeven⟩ | ⟨⟨h1, h1T⟩, _⟩
    · exact Or.inl fun h0' h1' ↦ ⟨mem_union_right S (hTboth h0' h1').1,
        mem_union_right S (hTboth h0' h1').2⟩
    · exact Or.inr (Or.inl ⟨⟨h0, mem_union_left T h0S⟩, union_subset hSeven hTeven⟩)
    · exact Or.inl fun _ _ ↦ ⟨mem_union_left T h0S, mem_union_right S h1T⟩
  · rcases hT.2 with hTboth | ⟨⟨h0, h0T⟩, _⟩ | ⟨_, hTodd⟩
    · exact Or.inl fun h0' h1' ↦ ⟨mem_union_right S (hTboth h0' h1').1,
        mem_union_right S (hTboth h0' h1').2⟩
    · exact Or.inl fun _ _ ↦ ⟨mem_union_right S h0T, mem_union_left T h1S⟩
    · exact Or.inr (Or.inr ⟨⟨h1, mem_union_left T h1S⟩, union_subset hSodd hTodd⟩)

/-! ## Section 3: Exact Binomial Counting for $\mathcal{P}^{2m}_k$ (`NAW.tex:340-343`) -/

/-- The cardinality of the family of subsets `T ⊆ W` of size at least `r` equals
`∑ j ∈ Icc r #W, (#W).choose j`. -/
private lemma card_powerset_filter_card_ge {α : Type*}
    (W : Finset α) (r : ℕ) :
    #(W.powerset.filter (fun T ↦ r ≤ #T)) = ∑ j ∈ Icc r #W, (#W).choose j := by
  classical
  have hbi : W.powerset.filter (fun T ↦ r ≤ #T) =
      (Icc r #W).biUnion (fun j ↦ W.powersetCard j) := by
    ext T
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
    constructor
    · rintro ⟨hTW, hr⟩
      exact ⟨#T, ⟨hr, card_le_card hTW⟩, hTW, rfl⟩
    · rintro ⟨j, ⟨hr, _⟩, hTW, rfl⟩
      exact ⟨hTW, hr⟩
  rw [hbi, card_biUnion]
  · refine sum_congr rfl fun j _ ↦ card_powersetCard j W
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro T hT₁ hT₂
    rw [mem_powersetCard] at hT₁ hT₂
    exact hne (hT₁.2.symm.trans hT₂.2)

/-- For `A ⊆ U` in a finite type `α`, the number of subsets `S ⊆ U` containing `A` with `k ≤ #S`
equals `∑ j ∈ Icc (k - #A) (#U - #A), (#U - #A).choose j`. -/
private lemma card_filter_card_ge_and_subset {α : Type*} [Fintype α] [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) (k : ℕ) :
    #(univ.filter (fun S : Finset α ↦ k ≤ #S ∧ A ⊆ S ∧ S ⊆ U)) =
      ∑ j ∈ Icc (k - #A) (#U - #A), (#U - #A).choose j := by
  have hbij : univ.filter (fun S : Finset α ↦ k ≤ #S ∧ A ⊆ S ∧ S ⊆ U) =
      ((U \ A).powerset.filter (fun T ↦ k - #A ≤ #T)).image (fun T ↦ A ∪ T) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · rintro ⟨hk, hAS, hSU⟩
      refine ⟨S \ A, ⟨sdiff_subset_sdiff hSU Subset.rfl, ?_⟩, union_sdiff_of_subset hAS⟩
      rw [card_sdiff_of_subset hAS]
      omega
    · rintro ⟨T, ⟨hTU, hTcard⟩, rfl⟩
      have hdisj : Disjoint A T := disjoint_of_subset_right hTU disjoint_sdiff
      rw [card_union_of_disjoint hdisj]
      refine ⟨by omega, subset_union_left, union_subset hAU (hTU.trans sdiff_subset)⟩
  have hinj : Set.InjOn (fun T : Finset α ↦ A ∪ T)
      ((U \ A).powerset.filter (fun T ↦ k - #A ≤ #T)) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    rw [mem_coe, mem_filter, mem_powerset] at hT₁ hT₂
    have hd₁ : Disjoint A T₁ := disjoint_of_subset_right hT₁.1 disjoint_sdiff
    have hd₂ : Disjoint A T₂ := disjoint_of_subset_right hT₂.1 disjoint_sdiff
    simpa [union_sdiff_cancel_left hd₁, union_sdiff_cancel_left hd₂] using
      congrArg (· \ A) hEq
  rw [hbij, card_image_of_injOn hinj, card_powerset_filter_card_ge, card_sdiff_of_subset hAU]

/-- Even index `0` in `Fin (2 * m)` for `1 ≤ m`. -/
def zeroFin (m : ℕ) (hm : 1 ≤ m) : Fin (2 * m) := ⟨0, by omega⟩

theorem zeroFin_def (m : ℕ) (hm : 1 ≤ m) : zeroFin m hm = ⟨0, by omega⟩ := by
  rfl

/-- Odd index `1` in `Fin (2 * m)` for `1 ≤ m`. -/
def oneFin (m : ℕ) (hm : 1 ≤ m) : Fin (2 * m) := ⟨1, by omega⟩

theorem oneFin_def (m : ℕ) (hm : 1 ≤ m) : oneFin m hm = ⟨1, by omega⟩ := by
  rfl

@[simp]
theorem zeroFin_ne_oneFin (m : ℕ) (hm : 1 ≤ m) : zeroFin m hm ≠ oneFin m hm := by
  intro h
  have hval := congrArg Fin.val h
  simp [zeroFin_def, oneFin_def] at hval

/-- `zeroFin m hm` belongs to `evenIndexSet (2 * m)`. -/
theorem zeroFin_mem_evenIndexSet (m : ℕ) (hm : 1 ≤ m) :
    zeroFin m hm ∈ evenIndexSet (2 * m) := by
  simp [zeroFin_def]

/-- `zeroFin m hm` does not belong to `oddIndexSet (2 * m)`. -/
theorem zeroFin_notMem_oddIndexSet (m : ℕ) (hm : 1 ≤ m) :
    zeroFin m hm ∉ oddIndexSet (2 * m) := by
  simp [zeroFin_def]

/-- `oneFin m hm` belongs to `oddIndexSet (2 * m)`. -/
theorem oneFin_mem_oddIndexSet (m : ℕ) (hm : 1 ≤ m) :
    oneFin m hm ∈ oddIndexSet (2 * m) := by
  simp [oneFin_def]

/-- `oneFin m hm` does not belong to `evenIndexSet (2 * m)`. -/
theorem oneFin_notMem_evenIndexSet (m : ℕ) (hm : 1 ≤ m) :
    oneFin m hm ∉ evenIndexSet (2 * m) := by
  simp [oneFin_def]

/-- The cardinality of `evenIndexSet (2 * m)` is `m`. -/
theorem card_evenIndexSet_two_mul (m : ℕ) : #(evenIndexSet (2 * m)) = m := by
  let e : Fin m ↪ Fin (2 * m) :=
    ⟨fun j ↦ ⟨2 * j.1, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (by
      have hv : 2 * j₁.1 = 2 * j₂.1 := congrArg Fin.val h
      omega)⟩
  have hmap : evenIndexSet (2 * m) = (univ : Finset (Fin m)).map e := by
    ext i
    simp only [mem_evenIndexSet, mem_map, mem_univ, true_and, e]
    constructor
    · intro hi
      exact ⟨⟨i.1 / 2, by omega⟩, Fin.ext (by change 2 * (i.1 / 2) = i.1; omega)⟩
    · rintro ⟨j, rfl⟩
      change (2 * j.1) % 2 = 0
      omega
  rw [hmap, card_map, card_univ, Fintype.card_fin]

/-- The cardinality of `oddIndexSet (2 * m)` is `m`. -/
theorem card_oddIndexSet_two_mul (m : ℕ) : #(oddIndexSet (2 * m)) = m := by
  let e : Fin m ↪ Fin (2 * m) :=
    ⟨fun j ↦ ⟨2 * j.1 + 1, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (by
      have hv : 2 * j₁.1 + 1 = 2 * j₂.1 + 1 := congrArg Fin.val h
      omega)⟩
  have hmap : oddIndexSet (2 * m) = (univ : Finset (Fin m)).map e := by
    ext i
    simp only [mem_oddIndexSet, mem_map, mem_univ, true_and, e]
    constructor
    · intro hi
      exact ⟨⟨i.1 / 2, by omega⟩, Fin.ext (by change 2 * (i.1 / 2) + 1 = i.1; omega)⟩
    · rintro ⟨j, rfl⟩
      change (2 * j.1 + 1) % 2 = 1
      omega
  rw [hmap, card_map, card_univ, Fintype.card_fin]

/-- The `{0, 1} ⊆ S` branch of `kptGeneralFamily (2 * m) k`. -/
def kptBothBranch (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : Finset (Finset (Fin (2 * m))) :=
  univ.filter (fun S : Finset (Fin (2 * m)) ↦
    k ≤ #S ∧ ({zeroFin m hm, oneFin m hm} : Finset (Fin (2 * m))) ⊆ S ∧ S ⊆ univ)

theorem kptBothBranch_def (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    kptBothBranch m hm k =
      univ.filter (fun S : Finset (Fin (2 * m)) ↦
        k ≤ #S ∧ ({zeroFin m hm, oneFin m hm} : Finset (Fin (2 * m))) ⊆ S ∧ S ⊆ univ) := by
  rfl

@[simp]
theorem mem_kptBothBranch {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {S : Finset (Fin (2 * m))} :
    S ∈ kptBothBranch m hm k ↔
      k ≤ #S ∧ ({zeroFin m hm, oneFin m hm} : Finset (Fin (2 * m))) ⊆ S := by
  simp [kptBothBranch_def]

/-- The even-only branch (`0 ∈ S ∧ S ⊆ evenIndexSet (2 * m)`) of `kptGeneralFamily (2 * m) k`. -/
def kptEvenBranch (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : Finset (Finset (Fin (2 * m))) :=
  univ.filter (fun S : Finset (Fin (2 * m)) ↦
    k ≤ #S ∧ ({zeroFin m hm} : Finset (Fin (2 * m))) ⊆ S ∧ S ⊆ evenIndexSet (2 * m))

theorem kptEvenBranch_def (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    kptEvenBranch m hm k =
      univ.filter (fun S : Finset (Fin (2 * m)) ↦
        k ≤ #S ∧ ({zeroFin m hm} : Finset (Fin (2 * m))) ⊆ S ∧ S ⊆ evenIndexSet (2 * m)) := by
  rfl

@[simp]
theorem mem_kptEvenBranch {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {S : Finset (Fin (2 * m))} :
    S ∈ kptEvenBranch m hm k ↔
      k ≤ #S ∧ ({zeroFin m hm} : Finset (Fin (2 * m))) ⊆ S ∧ S ⊆ evenIndexSet (2 * m) := by
  simp [kptEvenBranch_def]

/-- The odd-only branch (`1 ∈ S ∧ S ⊆ oddIndexSet (2 * m)`) of `kptGeneralFamily (2 * m) k`. -/
def kptOddBranch (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : Finset (Finset (Fin (2 * m))) :=
  univ.filter (fun S : Finset (Fin (2 * m)) ↦
    k ≤ #S ∧ ({oneFin m hm} : Finset (Fin (2 * m))) ⊆ S ∧ S ⊆ oddIndexSet (2 * m))

theorem kptOddBranch_def (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    kptOddBranch m hm k =
      univ.filter (fun S : Finset (Fin (2 * m)) ↦
        k ≤ #S ∧ ({oneFin m hm} : Finset (Fin (2 * m))) ⊆ S ∧ S ⊆ oddIndexSet (2 * m)) := by
  rfl

@[simp]
theorem mem_kptOddBranch {m : ℕ} {hm : 1 ≤ m} {k : ℕ} {S : Finset (Fin (2 * m))} :
    S ∈ kptOddBranch m hm k ↔
      k ≤ #S ∧ ({oneFin m hm} : Finset (Fin (2 * m))) ⊆ S ∧ S ⊆ oddIndexSet (2 * m) := by
  simp [kptOddBranch_def]

private lemma disjoint_kptBothBranch_kptEvenBranch (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    Disjoint (kptBothBranch m hm k) (kptEvenBranch m hm k) := by
  rw [Finset.disjoint_left]
  intro S hB hE
  rw [mem_kptBothBranch] at hB
  rw [mem_kptEvenBranch] at hE
  have h1S : oneFin m hm ∈ S := hB.2 (mem_insert_of_mem (mem_singleton_self _))
  exact oneFin_notMem_evenIndexSet m hm (hE.2.2 h1S)

private lemma disjoint_kptBothBranch_kptOddBranch (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    Disjoint (kptBothBranch m hm k) (kptOddBranch m hm k) := by
  rw [Finset.disjoint_left]
  intro S hB hO
  rw [mem_kptBothBranch] at hB
  rw [mem_kptOddBranch] at hO
  have h0S : zeroFin m hm ∈ S := hB.2 (mem_insert_self _ _)
  exact zeroFin_notMem_oddIndexSet m hm (hO.2.2 h0S)

private lemma disjoint_kptEvenBranch_kptOddBranch (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    Disjoint (kptEvenBranch m hm k) (kptOddBranch m hm k) := by
  rw [Finset.disjoint_left]
  intro S hE hO
  rw [mem_kptEvenBranch] at hE
  rw [mem_kptOddBranch] at hO
  have h0S : zeroFin m hm ∈ S := hE.2.1 (mem_singleton_self _)
  exact zeroFin_notMem_oddIndexSet m hm (hO.2.2 h0S)

/-- Decomposition of `kptGeneralFamily (2 * m) k` into its three pairwise disjoint branches. -/
theorem kptGeneralFamily_two_mul_eq_union (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    kptGeneralFamily (2 * m) k =
      kptBothBranch m hm k ∪ (kptEvenBranch m hm k ∪ kptOddBranch m hm k) := by
  have h0 : 0 < 2 * m := by omega
  have h1 : 1 < 2 * m := by omega
  ext S
  simp only [mem_kptGeneralFamily, mem_union, mem_kptBothBranch, mem_kptEvenBranch,
    mem_kptOddBranch, insert_subset_iff, singleton_subset_iff]
  constructor
  · rintro ⟨hk, hB | ⟨⟨_, h0S⟩, hE⟩ | ⟨⟨_, h1S⟩, hO⟩⟩
    · exact Or.inl ⟨hk, hB h0 h1⟩
    · exact Or.inr (Or.inl ⟨hk, h0S, hE⟩)
    · exact Or.inr (Or.inr ⟨hk, h1S, hO⟩)
  · rintro (⟨hk, h0S, h1S⟩ | ⟨hk, h0S, hE⟩ | ⟨hk, h1S, hO⟩)
    · exact ⟨hk, Or.inl fun _ _ ↦ ⟨h0S, h1S⟩⟩
    · exact ⟨hk, Or.inr (Or.inl ⟨⟨h0, h0S⟩, hE⟩)⟩
    · exact ⟨hk, Or.inr (Or.inr ⟨⟨h1, h1S⟩, hO⟩)⟩

/-- Exact cardinality of the `{0, 1} ⊆ S` branch of `kptGeneralFamily (2 * m) k`. -/
theorem card_kptBothBranch (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    #(kptBothBranch m hm k) = ∑ j ∈ Icc (k - 2) (2 * m - 2), (2 * m - 2).choose j := by
  rw [kptBothBranch_def, card_filter_card_ge_and_subset univ {zeroFin m hm, oneFin m hm}
    (subset_univ _) k]
  have hA : #({zeroFin m hm, oneFin m hm} : Finset (Fin (2 * m))) = 2 :=
    card_pair (zeroFin_ne_oneFin m hm)
  rw [hA, card_univ, Fintype.card_fin]

/-- Exact cardinality of the even-only branch of `kptGeneralFamily (2 * m) k`. -/
theorem card_kptEvenBranch (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    #(kptEvenBranch m hm k) = ∑ j ∈ Icc (k - 1) (m - 1), (m - 1).choose j := by
  have hsub : ({zeroFin m hm} : Finset (Fin (2 * m))) ⊆ evenIndexSet (2 * m) :=
    singleton_subset_iff.mpr (zeroFin_mem_evenIndexSet m hm)
  rw [kptEvenBranch_def, card_filter_card_ge_and_subset (evenIndexSet (2 * m))
    {zeroFin m hm} hsub k, card_singleton, card_evenIndexSet_two_mul]

/-- Exact cardinality of the odd-only branch of `kptGeneralFamily (2 * m) k`. -/
theorem card_kptOddBranch (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    #(kptOddBranch m hm k) = ∑ j ∈ Icc (k - 1) (m - 1), (m - 1).choose j := by
  have hsub : ({oneFin m hm} : Finset (Fin (2 * m))) ⊆ oddIndexSet (2 * m) :=
    singleton_subset_iff.mpr (oneFin_mem_oddIndexSet m hm)
  rw [kptOddBranch_def, card_filter_card_ge_and_subset (oddIndexSet (2 * m))
    {oneFin m hm} hsub k, card_singleton, card_oddIndexSet_two_mul]

/-- Exact cardinality of `kptGeneralFamily (2 * m) k` (`NAW.tex:329, 341`). -/
theorem card_kptGeneralFamily_two_mul (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    #(kptGeneralFamily (2 * m) k) =
      (∑ j ∈ Icc (k - 2) (2 * m - 2), (2 * m - 2).choose j) +
        2 * (∑ j ∈ Icc (k - 1) (m - 1), (m - 1).choose j) := by
  rw [kptGeneralFamily_two_mul_eq_union m hm k,
    card_union_of_disjoint (disjoint_union_right.mpr
      ⟨disjoint_kptBothBranch_kptEvenBranch m hm k,
        disjoint_kptBothBranch_kptOddBranch m hm k⟩),
    card_union_of_disjoint (disjoint_kptEvenBranch_kptOddBranch m hm k),
    card_kptBothBranch, card_kptEvenBranch, card_kptOddBranch, ← two_mul]

/-- Exact member frequency of element `0` (`zeroFin m hm`) in `kptGeneralFamily (2 * m) k`. -/
theorem memberFreq_kptGeneralFamily_zeroFin (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    memberFreq (kptGeneralFamily (2 * m) k) (zeroFin m hm) =
      (∑ j ∈ Icc (k - 2) (2 * m - 2), (2 * m - 2).choose j) +
        (∑ j ∈ Icc (k - 1) (m - 1), (m - 1).choose j) := by
  have hfilter : (kptGeneralFamily (2 * m) k).filter (zeroFin m hm ∈ ·) =
      kptBothBranch m hm k ∪ kptEvenBranch m hm k := by
    ext S
    rw [mem_filter, kptGeneralFamily_two_mul_eq_union m hm k]
    simp only [mem_union, mem_kptBothBranch, mem_kptEvenBranch, mem_kptOddBranch,
      insert_subset_iff, singleton_subset_iff]
    constructor
    · rintro ⟨hB | hE | hO, h0S⟩
      · exact Or.inl hB
      · exact Or.inr hE
      · exact False.elim (zeroFin_notMem_oddIndexSet m hm (hO.2.2 h0S))
    · rintro (hB | hE)
      · exact ⟨Or.inl hB, hB.2.1⟩
      · exact ⟨Or.inr (Or.inl hE), hE.2.1⟩
  rw [PaperLib.Finset.memberFreq_def, hfilter,
    card_union_of_disjoint (disjoint_kptBothBranch_kptEvenBranch m hm k),
    card_kptBothBranch, card_kptEvenBranch]

/-- Exact member frequency of element `1` (`oneFin m hm`) in `kptGeneralFamily (2 * m) k`. -/
theorem memberFreq_kptGeneralFamily_oneFin (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    memberFreq (kptGeneralFamily (2 * m) k) (oneFin m hm) =
      (∑ j ∈ Icc (k - 2) (2 * m - 2), (2 * m - 2).choose j) +
        (∑ j ∈ Icc (k - 1) (m - 1), (m - 1).choose j) := by
  have hfilter : (kptGeneralFamily (2 * m) k).filter (oneFin m hm ∈ ·) =
      kptBothBranch m hm k ∪ kptOddBranch m hm k := by
    ext S
    rw [mem_filter, kptGeneralFamily_two_mul_eq_union m hm k]
    simp only [mem_union, mem_kptBothBranch, mem_kptEvenBranch, mem_kptOddBranch,
      insert_subset_iff, singleton_subset_iff]
    constructor
    · rintro ⟨hB | hE | hO, h1S⟩
      · exact Or.inl hB
      · exact False.elim (oneFin_notMem_evenIndexSet m hm (hE.2.2 h1S))
      · exact Or.inr hO
    · rintro (hB | hO)
      · exact ⟨Or.inl hB, hB.2.2⟩
      · exact ⟨Or.inr (Or.inr hO), hO.2.1⟩
  rw [PaperLib.Finset.memberFreq_def, hfilter,
    card_union_of_disjoint (disjoint_kptBothBranch_kptOddBranch m hm k),
    card_kptBothBranch, card_kptOddBranch]

/-- For every index `i : Fin (2 * m)` with `2 ≤ i.1`, the member frequency of `i` in
`kptGeneralFamily (2 * m) k` is given by the symmetric binomial-sum formula (`NAW.tex:341`):
`∑ j ∈ Icc (k - 3) (2 * m - 3), (2 * m - 3).choose j` plus
`∑ j ∈ Icc (k - 2) (m - 2), (m - 2).choose j`.
In particular, all elements `i ≥ 2` appear equally often. -/
theorem memberFreq_kptGeneralFamily_of_two_le (m : ℕ) (hm : 1 ≤ m) (k : ℕ)
    {i : Fin (2 * m)} (hi : 2 ≤ i.1) :
    memberFreq (kptGeneralFamily (2 * m) k) i =
      (∑ j ∈ Icc (k - 3) (2 * m - 3), (2 * m - 3).choose j) +
        (∑ j ∈ Icc (k - 2) (m - 2), (m - 2).choose j) := by
  have hi0 : i ≠ zeroFin m hm := fun h ↦ by
    have hv := congrArg Fin.val h; simp [zeroFin_def] at hv; omega
  have hi1 : i ≠ oneFin m hm := fun h ↦ by
    have hv := congrArg Fin.val h; simp [oneFin_def] at hv; omega
  have hfilter_union : (kptGeneralFamily (2 * m) k).filter (i ∈ ·) =
      (kptBothBranch m hm k).filter (i ∈ ·) ∪
        ((kptEvenBranch m hm k).filter (i ∈ ·) ∪ (kptOddBranch m hm k).filter (i ∈ ·)) := by
    rw [kptGeneralFamily_two_mul_eq_union m hm k, filter_union, filter_union]
  have hcardB : #((kptBothBranch m hm k).filter (i ∈ ·)) =
      ∑ j ∈ Icc (k - 3) (2 * m - 3), (2 * m - 3).choose j := by
    have hB_eq : (kptBothBranch m hm k).filter (i ∈ ·) =
        univ.filter (fun S : Finset (Fin (2 * m)) ↦
          k ≤ #S ∧ ({i, zeroFin m hm, oneFin m hm} : Finset (Fin (2 * m))) ⊆ S ∧ S ⊆ univ) := by
      ext S
      simp only [mem_filter, mem_kptBothBranch, mem_univ, subset_univ, and_true, true_and,
        insert_subset_iff, singleton_subset_iff]
      tauto
    have hcard3 : #({i, zeroFin m hm, oneFin m hm} : Finset (Fin (2 * m))) = 3 := by
      rw [card_insert_of_notMem, card_pair (zeroFin_ne_oneFin m hm)]
      simp [hi0, hi1]
    rw [hB_eq, card_filter_card_ge_and_subset univ {i, zeroFin m hm, oneFin m hm}
      (subset_univ _) k, hcard3, card_univ, Fintype.card_fin]
  have hdisj_BE : Disjoint ((kptBothBranch m hm k).filter (i ∈ ·))
      ((kptEvenBranch m hm k).filter (i ∈ ·)) :=
    disjoint_filter_filter (disjoint_kptBothBranch_kptEvenBranch m hm k)
  have hdisj_BO : Disjoint ((kptBothBranch m hm k).filter (i ∈ ·))
      ((kptOddBranch m hm k).filter (i ∈ ·)) :=
    disjoint_filter_filter (disjoint_kptBothBranch_kptOddBranch m hm k)
  have hdisj_EO : Disjoint ((kptEvenBranch m hm k).filter (i ∈ ·))
      ((kptOddBranch m hm k).filter (i ∈ ·)) :=
    disjoint_filter_filter (disjoint_kptEvenBranch_kptOddBranch m hm k)
  rw [PaperLib.Finset.memberFreq_def, hfilter_union,
    card_union_of_disjoint (disjoint_union_right.mpr ⟨hdisj_BE, hdisj_BO⟩),
    card_union_of_disjoint hdisj_EO, hcardB]
  rcases mem_evenIndexSet_or_mem_oddIndexSet i with hieven | hiodd
  · have hO_empty : (kptOddBranch m hm k).filter (i ∈ ·) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S hS hiS
      rw [mem_kptOddBranch] at hS
      exact Finset.disjoint_left.mp (disjoint_evenIndexSet_oddIndexSet (2 * m))
        hieven (hS.2.2 hiS)
    have hE_eq : (kptEvenBranch m hm k).filter (i ∈ ·) =
        univ.filter (fun S : Finset (Fin (2 * m)) ↦
          k ≤ #S ∧ ({i, zeroFin m hm} : Finset (Fin (2 * m))) ⊆ S ∧
            S ⊆ evenIndexSet (2 * m)) := by
      ext S
      simp only [mem_filter, mem_kptEvenBranch, mem_univ, true_and, insert_subset_iff,
        singleton_subset_iff]
      tauto
    have hsubE : ({i, zeroFin m hm} : Finset (Fin (2 * m))) ⊆ evenIndexSet (2 * m) := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨hieven, zeroFin_mem_evenIndexSet m hm⟩
    rw [hO_empty, card_empty, add_zero, hE_eq,
      card_filter_card_ge_and_subset (evenIndexSet (2 * m)) {i, zeroFin m hm} hsubE k,
      card_pair hi0, card_evenIndexSet_two_mul]
  · have hE_empty : (kptEvenBranch m hm k).filter (i ∈ ·) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S hS hiS
      rw [mem_kptEvenBranch] at hS
      exact Finset.disjoint_left.mp (disjoint_evenIndexSet_oddIndexSet (2 * m))
        (hS.2.2 hiS) hiodd
    have hO_eq : (kptOddBranch m hm k).filter (i ∈ ·) =
        univ.filter (fun S : Finset (Fin (2 * m)) ↦
          k ≤ #S ∧ ({i, oneFin m hm} : Finset (Fin (2 * m))) ⊆ S ∧
            S ⊆ oddIndexSet (2 * m)) := by
      ext S
      simp only [mem_filter, mem_kptOddBranch, mem_univ, true_and, insert_subset_iff,
        singleton_subset_iff]
      tauto
    have hsubO : ({i, oneFin m hm} : Finset (Fin (2 * m))) ⊆ oddIndexSet (2 * m) := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨hiodd, oneFin_mem_oddIndexSet m hm⟩
    rw [hE_empty, card_empty, zero_add, hO_eq,
      card_filter_card_ge_and_subset (oddIndexSet (2 * m)) {i, oneFin m hm} hsubO k,
      card_pair hi1, card_oddIndexSet_two_mul]

/-- Pascal tail-sum identity: for any `a, M : ℕ`,
`∑ j ∈ Icc (a + 1) (M + 1), (M + 1).choose j` equals
`∑ j ∈ Icc a M, M.choose j + ∑ j ∈ Icc (a + 1) M, M.choose j`. -/
private lemma sum_Icc_choose_succ (a M : ℕ) :
    ∑ j ∈ Icc (a + 1) (M + 1), (M + 1).choose j =
      (∑ j ∈ Icc a M, M.choose j) + (∑ j ∈ Icc (a + 1) M, M.choose j) := by
  have hshift : ∀ f : ℕ → ℕ, ∑ j ∈ Icc (a + 1) (M + 1), f j = ∑ l ∈ Icc a M, f (l + 1) := by
    intro f
    have hmap : (Icc a M).map (addRightEmbedding 1) = Icc (a + 1) (M + 1) := by
      ext j
      simp only [mem_map, mem_Icc, addRightEmbedding_apply]
      constructor
      · rintro ⟨l, ⟨hal, hlM⟩, rfl⟩; omega
      · intro ⟨haj, hjM⟩; exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
    rw [← hmap, sum_map]; rfl
  rw [hshift (fun j ↦ (M + 1).choose j)]
  simp_rw [Nat.choose_succ_succ M]
  rw [sum_add_distrib, ← hshift (fun j ↦ M.choose j)]
  congr 1
  by_cases ha : a ≤ M
  · have hins : Icc (a + 1) (M + 1) = insert (M + 1) (Icc (a + 1) M) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hnotMem : M + 1 ∉ Icc (a + 1) M := by simp
    rw [hins, sum_insert hnotMem, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self M), zero_add]
  · have h1 : Icc (a + 1) (M + 1) = ∅ := Icc_eq_empty (by omega)
    have h2 : Icc (a + 1) M = ∅ := Icc_eq_empty (by omega)
    rw [h1, h2, sum_empty]

/-- **Exact Binomial Balance Identity for $\mathcal{P}^{2m}_k$ (`NAW.tex:341-342`)**: for `2 ≤ m`,
`3 ≤ k ≤ 2 * m`, and any element `i : Fin (2 * m)` with `2 ≤ i.1`,
`#(kptGeneralFamily (2 * m) k) + (2 * m - 3).choose (k - 3)` equals
`2 * (kptGeneralFamily (2 * m) k).memberFreq i` plus
`2 * ∑ j ∈ Icc (k - 1) (m - 2), (m - 2).choose j`. -/
theorem card_add_choose_eq_two_mul_memberFreq_add (m : ℕ) (hm : 2 ≤ m) {k : ℕ}
    (hk3 : 3 ≤ k) (hk : k ≤ 2 * m) {i : Fin (2 * m)} (hi : 2 ≤ i.1) :
    #(kptGeneralFamily (2 * m) k) + (2 * m - 3).choose (k - 3) =
      2 * memberFreq (kptGeneralFamily (2 * m) k) i +
        2 * (∑ j ∈ Icc (k - 1) (m - 2), (m - 2).choose j) := by
  have hm1 : 1 ≤ m := by omega
  rw [card_kptGeneralFamily_two_mul m hm1 k, memberFreq_kptGeneralFamily_of_two_le m hm1 k hi]
  have hB_pascal : ∑ j ∈ Icc (k - 2) (2 * m - 2), (2 * m - 2).choose j =
      (∑ j ∈ Icc (k - 3) (2 * m - 3), (2 * m - 3).choose j) +
        (∑ j ∈ Icc (k - 2) (2 * m - 3), (2 * m - 3).choose j) := by
    have h := sum_Icc_choose_succ (k - 3) (2 * m - 3)
    have hk2 : k - 3 + 1 = k - 2 := by omega
    have hm2 : 2 * m - 3 + 1 = 2 * m - 2 := by omega
    rwa [hk2, hm2] at h
  have hB_split : ∑ j ∈ Icc (k - 3) (2 * m - 3), (2 * m - 3).choose j =
      (2 * m - 3).choose (k - 3) +
        ∑ j ∈ Icc (k - 2) (2 * m - 3), (2 * m - 3).choose j := by
    have hins : Icc (k - 3) (2 * m - 3) = insert (k - 3) (Icc (k - 2) (2 * m - 3)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hnotMem : k - 3 ∉ Icc (k - 2) (2 * m - 3) := by simp; omega
    rw [hins, sum_insert hnotMem]
  have hE_pascal : ∑ j ∈ Icc (k - 1) (m - 1), (m - 1).choose j =
      (∑ j ∈ Icc (k - 2) (m - 2), (m - 2).choose j) +
        (∑ j ∈ Icc (k - 1) (m - 2), (m - 2).choose j) := by
    have h := sum_Icc_choose_succ (k - 2) (m - 2)
    have hk1 : k - 2 + 1 = k - 1 := by omega
    have hm1' : m - 2 + 1 = m - 1 := by omega
    rwa [hk1, hm1'] at h
  omega

/-- **Exact Non-Abundance Criterion for $\mathcal{P}^{2m}_k$ (`NAW.tex:341-343`)**: for `2 ≤ m`,
`3 ≤ k ≤ 2 * m`, and any element `i : Fin (2 * m)` with `2 ≤ i.1`, `i` is not abundant in
`kptGeneralFamily (2 * m) k` (`2 * memberFreq i < #kptGeneralFamily (2 * m) k`) if and only if
$$\binom{2m - 3}{k - 3} < 2 \sum_{j = k - 1}^{m - 2} \binom{m - 2}{j}.$$ -/
theorem not_abundant_kptGeneralFamily_iff (m : ℕ) (hm : 2 ≤ m) {k : ℕ}
    (hk3 : 3 ≤ k) (hk : k ≤ 2 * m) {i : Fin (2 * m)} (hi : 2 ≤ i.1) :
    2 * memberFreq (kptGeneralFamily (2 * m) k) i < #(kptGeneralFamily (2 * m) k) ↔
      (2 * m - 3).choose (k - 3) <
        2 * (∑ j ∈ Icc (k - 1) (m - 2), (m - 2).choose j) := by
  have hbal := card_add_choose_eq_two_mul_memberFreq_add m hm hk3 hk hi
  omega

/-- Elements `0` (`zeroFin m hm`) and `1` (`oneFin m hm`) are strictly abundant in
`kptGeneralFamily (2 * m) k` whenever `1 ≤ m` and `k ≤ 2 * m` (`NAW.tex:340`). -/
theorem zeroFin_mem_strictAbundantElements_kptGeneralFamily (m : ℕ) (hm : 1 ≤ m) {k : ℕ}
    (hk : k ≤ 2 * m) :
    zeroFin m hm ∈ strictAbundantElements (kptGeneralFamily (2 * m) k) := by
  rw [PaperLib.Finset.mem_strictAbundantElements]
  have hU : univ ∈ kptGeneralFamily (2 * m) k := by
    rw [mem_kptGeneralFamily]
    exact ⟨by simpa using hk, Or.inl fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩⟩
  refine ⟨mem_biUnion.mpr ⟨univ, hU, mem_univ _⟩, ?_⟩
  rw [card_kptGeneralFamily_two_mul m hm k, memberFreq_kptGeneralFamily_zeroFin m hm k]
  have hpos : 0 < ∑ j ∈ Icc (k - 2) (2 * m - 2), (2 * m - 2).choose j := by
    have hmem : 2 * m - 2 ∈ Icc (k - 2) (2 * m - 2) := by
      rw [mem_Icc]; omega
    have h1 : 1 ≤ (2 * m - 2).choose (2 * m - 2) := by simp
    exact lt_of_lt_of_le (by omega) (single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
  omega

/-- Element `1` (`oneFin m hm`) is strictly abundant in `kptGeneralFamily (2 * m) k` whenever
`1 ≤ m` and `k ≤ 2 * m` (`NAW.tex:340`). -/
theorem oneFin_mem_strictAbundantElements_kptGeneralFamily (m : ℕ) (hm : 1 ≤ m) {k : ℕ}
    (hk : k ≤ 2 * m) :
    oneFin m hm ∈ strictAbundantElements (kptGeneralFamily (2 * m) k) := by
  rw [PaperLib.Finset.mem_strictAbundantElements]
  have hU : univ ∈ kptGeneralFamily (2 * m) k := by
    rw [mem_kptGeneralFamily]
    exact ⟨by simpa using hk, Or.inl fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩⟩
  refine ⟨mem_biUnion.mpr ⟨univ, hU, mem_univ _⟩, ?_⟩
  rw [card_kptGeneralFamily_two_mul m hm k, memberFreq_kptGeneralFamily_oneFin m hm k]
  have hpos : 0 < ∑ j ∈ Icc (k - 2) (2 * m - 2), (2 * m - 2).choose j := by
    have hmem : 2 * m - 2 ∈ Icc (k - 2) (2 * m - 2) := by
      rw [mem_Icc]; omega
    have h1 : 1 ≤ (2 * m - 2).choose (2 * m - 2) := by simp
    exact lt_of_lt_of_le (by omega) (single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
  omega

/-- Whenever the binomial inequality
`(2 * m - 3).choose (k - 3) < 2 * ∑ j ∈ Icc (k - 1) (m - 2), (m - 2).choose j` holds (with
`2 ≤ m` and `3 ≤ k ≤ 2 * m`), `{0, 1}` are the ONLY abundant elements (and the only strictly
abundant elements) of `kptGeneralFamily (2 * m) k` (`NAW.tex:340-343`). -/
theorem strictAbundantElements_kptGeneralFamily_eq_pair (m : ℕ) (hm : 2 ≤ m) {k : ℕ}
    (hk3 : 3 ≤ k) (hk : k ≤ 2 * m)
    (hcrit : (2 * m - 3).choose (k - 3) <
      2 * (∑ j ∈ Icc (k - 1) (m - 2), (m - 2).choose j)) :
    strictAbundantElements (kptGeneralFamily (2 * m) k) =
      {zeroFin m (by omega), oneFin m (by omega)} := by
  have hm1 : 1 ≤ m := by omega
  ext i
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hi
    by_cases h2 : 2 ≤ i.1
    · obtain ⟨_, hlt⟩ := PaperLib.Finset.mem_strictAbundantElements.mp hi
      have hnot := (not_abundant_kptGeneralFamily_iff m hm hk3 hk h2).mpr hcrit
      omega
    · rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
  · rintro (rfl | rfl)
    · exact zeroFin_mem_strictAbundantElements_kptGeneralFamily m hm1 hk
    · exact oneFin_mem_strictAbundantElements_kptGeneralFamily m hm1 hk

/-- Under the same binomial criterion as `strictAbundantElements_kptGeneralFamily_eq_pair`, the
set of abundant elements (`#ℱ ≤ 2 * memberFreq ℱ i`) of `kptGeneralFamily (2 * m) k` is precisely
`{0, 1}` (`NAW.tex:340-343`). -/
theorem abundantElements_kptGeneralFamily_eq_pair (m : ℕ) (hm : 2 ≤ m) {k : ℕ}
    (hk3 : 3 ≤ k) (hk : k ≤ 2 * m)
    (hcrit : (2 * m - 3).choose (k - 3) <
      2 * (∑ j ∈ Icc (k - 1) (m - 2), (m - 2).choose j)) :
    univ.filter (fun i : Fin (2 * m) ↦
        #(kptGeneralFamily (2 * m) k) ≤ 2 * memberFreq (kptGeneralFamily (2 * m) k) i) =
      {zeroFin m (by omega), oneFin m (by omega)} := by
  have hm1 : 1 ≤ m := by omega
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hi
    by_cases h2 : 2 ≤ i.1
    · have hnot := (not_abundant_kptGeneralFamily_iff m hm hk3 hk h2).mpr hcrit
      omega
    · rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
  · rintro (rfl | rfl)
    · have h0 := PaperLib.Finset.mem_strictAbundantElements.mp
        (zeroFin_mem_strictAbundantElements_kptGeneralFamily m hm1 hk)
      exact le_of_lt h0.2
    · have h1 := PaperLib.Finset.mem_strictAbundantElements.mp
        (oneFin_mem_strictAbundantElements_kptGeneralFamily m hm1 hk)
      exact le_of_lt h1.2

/-- **Asymptotic Binomial Criterion for $\mathcal{P}^{2m}_k$ (`NAW.tex:332, 342-343`)**: whenever
`3 ≤ k` and `5 * k ≤ m` (equivalently, even `n = 2 * m ≥ 10 * k`), the non-abundance inequality
`(2 * m - 3).choose (k - 3) < 2 * ∑ j ∈ Icc (k - 1) (m - 2), (m - 2).choose j` holds. -/
theorem kptGeneralFamily_criterion_of_five_mul_le {m k : ℕ} (hk : 3 ≤ k) (hm : 5 * k ≤ m) :
    (2 * m - 3).choose (k - 3) < 2 * ∑ j ∈ Icc (k - 1) (m - 2), (m - 2).choose j := by
  set N := m - 2 with hN_def
  have hRHS : 2 ^ N ≤ 2 * ∑ j ∈ Icc (k - 1) N, N.choose j := by
    have hsplit : range (N + 1) = range (k - 1) ∪ Icc (k - 1) N := by
      ext j
      simp only [mem_range, mem_union, mem_Icc]
      omega
    have hdisj : Disjoint (range (k - 1)) (Icc (k - 1) N) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [mem_range] at hj1
      rw [mem_Icc] at hj2
      omega
    have hsum : 2 ^ N =
        (∑ j ∈ range (k - 1), N.choose j) + ∑ j ∈ Icc (k - 1) N, N.choose j := by
      rw [← Nat.sum_range_choose N, hsplit, sum_union hdisj]
    have hinj : Set.InjOn (fun j ↦ N - j) (range (k - 1)) := by
      intro a ha b hb hab
      dsimp only at hab
      rw [mem_coe, mem_range] at ha hb
      omega
    have hsub : (range (k - 1)).image (fun j ↦ N - j) ⊆ Icc (k - 1) N := by
      intro x hx
      rcases mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [mem_range] at hj
      rw [mem_Icc]
      omega
    have hle : ∑ j ∈ range (k - 1), N.choose j ≤ ∑ j ∈ Icc (k - 1) N, N.choose j := by
      calc ∑ j ∈ range (k - 1), N.choose j
          = ∑ j ∈ range (k - 1), N.choose (N - j) := by
            refine sum_congr rfl fun j hj ↦ ?_
            rw [mem_range] at hj
            exact (Nat.choose_symm (by omega)).symm
        _ = ∑ x ∈ (range (k - 1)).image (fun j ↦ N - j), N.choose x :=
            (sum_image fun a ha b hb hab ↦ hinj ha hb hab).symm
        _ ≤ ∑ x ∈ Icc (k - 1) N, N.choose x :=
            sum_le_sum_of_subset hsub
    omega
  have hLHS : (2 * m - 3).choose (k - 3) < 2 ^ N := by
    set r := k - 3 with hr_def
    set d := m - (5 * r + 15) with hd_def
    have hn_eq : 2 * m - 3 = 10 * r + 27 + 2 * d := by omega
    have hr_le : r ≤ 2 * m - 3 := by omega
    have hbinom : 8 ^ (2 * m - 3 - r) * (2 * m - 3).choose r ≤ 9 ^ (2 * m - 3) := by
      have hterm :
          1 ^ r * 8 ^ (2 * m - 3 - r) * (2 * m - 3).choose r ≤
            ∑ j ∈ range (2 * m - 3 + 1),
              1 ^ j * 8 ^ (2 * m - 3 - j) * (2 * m - 3).choose j :=
        single_le_sum (f := fun j ↦ 1 ^ j * 8 ^ (2 * m - 3 - j) * (2 * m - 3).choose j)
          (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega : r < 2 * m - 3 + 1))
      have hpow : (1 + 8 : ℕ) ^ (2 * m - 3) =
          ∑ j ∈ range (2 * m - 3 + 1),
            1 ^ j * 8 ^ (2 * m - 3 - j) * (2 * m - 3).choose j :=
        add_pow 1 8 (2 * m - 3)
      rw [← hpow] at hterm
      simpa using hterm
    have hmul : 8 ^ (2 * m - 3) * (2 * m - 3).choose r ≤ 8 ^ r * 9 ^ (2 * m - 3) := by
      calc 8 ^ (2 * m - 3) * (2 * m - 3).choose r
          = 8 ^ (r + (2 * m - 3 - r)) * (2 * m - 3).choose r := by
            rw [Nat.add_sub_of_le hr_le]
        _ = 8 ^ r * (8 ^ (2 * m - 3 - r) * (2 * m - 3).choose r) := by
            rw [pow_add, mul_assoc]
        _ ≤ 8 ^ r * 9 ^ (2 * m - 3) := Nat.mul_le_mul_left (8 ^ r) hbinom
    have hbase_r : 8 * 9 ^ 10 ≤ 2 ^ 35 := by
      have h5 : 9 ^ 5 ≤ 2 ^ 16 := by decide
      calc 8 * 9 ^ 10 = 2 ^ 3 * (9 ^ 5) ^ 2 := by rw [← pow_mul]; rfl
        _ ≤ 2 ^ 3 * (2 ^ 16) ^ 2 :=
            Nat.mul_le_mul_left (2 ^ 3) (Nat.pow_le_pow_left h5 2)
        _ = 2 ^ 35 := by rw [← pow_mul, ← pow_add]
    have hbase_c : 9 ^ 27 < 2 ^ 94 := by
      have h3 : 9 ^ 3 < 2 ^ 10 := by decide
      have h9 : (9 ^ 3) ^ 9 < (2 ^ 10) ^ 9 := Nat.pow_lt_pow_left h3 (by decide)
      have h90 : 2 ^ 90 ≤ 2 ^ 94 := Nat.pow_le_pow_right (by decide) (by decide)
      calc 9 ^ 27 = (9 ^ 3) ^ 9 := by rw [← pow_mul]
        _ < (2 ^ 10) ^ 9 := h9
        _ = 2 ^ 90 := by rw [← pow_mul]
        _ ≤ 2 ^ 94 := h90
    have hbase_d : 9 ^ 2 ≤ 2 ^ 7 := by decide
    have hcmp : 8 ^ r * 9 ^ (2 * m - 3) < 8 ^ (2 * m - 3) * 2 ^ N := by
      have hL : 8 ^ r * 9 ^ (2 * m - 3) = (8 * 9 ^ 10) ^ r * 9 ^ 27 * (9 ^ 2) ^ d := by
        rw [hn_eq, pow_add, pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow]
      have hR : 8 ^ (2 * m - 3) * 2 ^ N = (2 ^ 35) ^ r * 2 ^ 94 * (2 ^ 7) ^ d := by
        have h8 : (8 : ℕ) = 2 ^ 3 := rfl
        have hexp : 3 * (2 * m - 3) + N = 35 * r + 94 + 7 * d := by omega
        calc 8 ^ (2 * m - 3) * 2 ^ N
            = (2 ^ 3) ^ (2 * m - 3) * 2 ^ N := by rw [h8]
          _ = 2 ^ (3 * (2 * m - 3) + N) := by rw [← pow_mul, ← pow_add]
          _ = 2 ^ (35 * r + 94 + 7 * d) := by rw [hexp]
          _ = (2 ^ 35) ^ r * 2 ^ 94 * (2 ^ 7) ^ d := by
              rw [pow_add, pow_add, pow_mul, pow_mul]
      rw [hL, hR]
      have h1 : (8 * 9 ^ 10) ^ r ≤ (2 ^ 35) ^ r := Nat.pow_le_pow_left hbase_r r
      have h2 : (9 ^ 2) ^ d ≤ (2 ^ 7) ^ d := Nat.pow_le_pow_left hbase_d d
      have hpos_r : 0 < (2 ^ 35) ^ r := Nat.pow_pos (by decide)
      have hpos_d : 0 < (2 ^ 7) ^ d := Nat.pow_pos (by decide)
      calc (8 * 9 ^ 10) ^ r * 9 ^ 27 * (9 ^ 2) ^ d
          ≤ (2 ^ 35) ^ r * 9 ^ 27 * (2 ^ 7) ^ d :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
        _ < (2 ^ 35) ^ r * 2 ^ 94 * (2 ^ 7) ^ d :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hbase_c hpos_r) hpos_d
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul hcmp)
  exact lt_of_lt_of_le hLHS hRHS

/-! ## Section 4: The Concrete Construction $\mathcal{P}^{12}_4$ (`NAW.tex:322-329`) -/

/-- The subset of even elements `{0, 2, 4, 6, 8, 10}` of `Fin 12` (`NAW.tex:327`). -/
def evenFin12 : Finset (Fin 12) :=
  univ.filter (fun i : Fin 12 ↦ i.1 % 2 = 0)

theorem evenFin12_def :
    evenFin12 = univ.filter (fun i : Fin 12 ↦ i.1 % 2 = 0) := by
  rfl

@[simp]
theorem mem_evenFin12 {i : Fin 12} : i ∈ evenFin12 ↔ i.1 % 2 = 0 := by
  simp [evenFin12_def]

theorem evenFin12_eq_evenIndexSet : evenFin12 = evenIndexSet 12 := by
  rfl

/-- The subset of odd elements `{1, 3, 5, 7, 9, 11}` of `Fin 12` (`NAW.tex:328`). -/
def oddFin12 : Finset (Fin 12) :=
  univ.filter (fun i : Fin 12 ↦ i.1 % 2 = 1)

theorem oddFin12_def :
    oddFin12 = univ.filter (fun i : Fin 12 ↦ i.1 % 2 = 1) := by
  rfl

@[simp]
theorem mem_oddFin12 {i : Fin 12} : i ∈ oddFin12 ↔ i.1 % 2 = 1 := by
  simp [oddFin12_def]

theorem oddFin12_eq_oddIndexSet : oddFin12 = oddIndexSet 12 := by
  rfl

/-- The Kabela–Polák–Teska family $\mathcal{P}^{12}_4$ (`NAW.tex:324-328`): all subsets `S` of
`Fin 12` of cardinality at least `4` such that either `{0, 1} ⊆ S`, or `0 ∈ S` and
`S ⊆ evenFin12`, or `1 ∈ S` and `S ⊆ oddFin12`. -/
def kptFamily12_4 : Finset (Finset (Fin 12)) :=
  univ.filter (fun S : Finset (Fin 12) ↦
    4 ≤ #S ∧ (({0, 1} : Finset (Fin 12)) ⊆ S ∨
      (0 ∈ S ∧ S ⊆ evenFin12) ∨ (1 ∈ S ∧ S ⊆ oddFin12)))

theorem kptFamily12_4_def :
    kptFamily12_4 =
      univ.filter (fun S : Finset (Fin 12) ↦
        4 ≤ #S ∧ (({0, 1} : Finset (Fin 12)) ⊆ S ∨
          (0 ∈ S ∧ S ⊆ evenFin12) ∨ (1 ∈ S ∧ S ⊆ oddFin12))) := by
  rfl

@[simp]
theorem mem_kptFamily12_4 {S : Finset (Fin 12)} :
    S ∈ kptFamily12_4 ↔
      4 ≤ #S ∧ (({0, 1} : Finset (Fin 12)) ⊆ S ∨
        (0 ∈ S ∧ S ⊆ evenFin12) ∨ (1 ∈ S ∧ S ⊆ oddFin12)) := by
  simp [kptFamily12_4_def]

/-- `kptFamily12_4` coincides with `kptGeneralFamily 12 4`. -/
theorem kptFamily12_4_eq_kptGeneralFamily :
    kptFamily12_4 = kptGeneralFamily 12 4 := by
  have h0 : 0 < 12 := by decide
  have h1 : 1 < 12 := by decide
  ext S
  simp only [mem_kptFamily12_4, mem_kptGeneralFamily, insert_subset_iff, singleton_subset_iff,
    evenFin12_eq_evenIndexSet, oddFin12_eq_oddIndexSet]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro (⟨h0S, h1S⟩ | ⟨h0S, hE⟩ | ⟨h1S, hO⟩)
    · exact Or.inl fun _ _ ↦ ⟨h0S, h1S⟩
    · exact Or.inr (Or.inl ⟨⟨h0, h0S⟩, hE⟩)
    · exact Or.inr (Or.inr ⟨⟨h1, h1S⟩, hO⟩)
  · rintro (hB | ⟨⟨_, h0S⟩, hE⟩ | ⟨⟨_, h1S⟩, hO⟩)
    · exact Or.inl (hB h0 h1)
    · exact Or.inr (Or.inl ⟨h0S, hE⟩)
    · exact Or.inr (Or.inr ⟨h1S, hO⟩)

/-- Every member of `kptFamily12_4` has cardinality at least `4` (`NAW.tex:325`). -/
theorem card_ge_four_of_mem_kptFamily12_4 {S : Finset (Fin 12)} (hS : S ∈ kptFamily12_4) :
    4 ≤ #S :=
  (mem_kptFamily12_4.mp hS).1

/-- `kptFamily12_4` ($\mathcal{P}^{12}_4$) is union-closed (`NAW.tex:323-328`). -/
theorem kptFamily12_4_isUnionClosed : IsUnionClosed kptFamily12_4 := by
  rw [kptFamily12_4_eq_kptGeneralFamily]
  exact kptGeneralFamily_isUnionClosed 12 4

/-- $|\mathcal{P}^{12}_4| = (2^{10} - 11) + 2 \cdot 16 = 1045$ (`NAW.tex:329`). -/
theorem card_kptFamily12_4 : #kptFamily12_4 = 1045 := by
  rw [kptFamily12_4_eq_kptGeneralFamily]
  have h := card_kptGeneralFamily_two_mul 6 (by decide) 4
  exact h.trans (by decide)

/-- Element `0` appears in `1029 = (2^{10} - 11) + 16` sets of `kptFamily12_4`. -/
theorem memberFreq_kptFamily12_4_zero : memberFreq kptFamily12_4 0 = 1029 := by
  rw [kptFamily12_4_eq_kptGeneralFamily]
  have h := memberFreq_kptGeneralFamily_zeroFin 6 (by decide) 4
  exact h.trans (by decide)

/-- Element `1` appears in `1029 = (2^{10} - 11) + 16` sets of `kptFamily12_4`. -/
theorem memberFreq_kptFamily12_4_one : memberFreq kptFamily12_4 1 = 1029 := by
  rw [kptFamily12_4_eq_kptGeneralFamily]
  have h := memberFreq_kptGeneralFamily_oneFin 6 (by decide) 4
  exact h.trans (by decide)

/-- Every element `2 ≤ i ≤ 11` appears in exactly `522 = 2^9 - 1 + 11` sets of `kptFamily12_4`
(`NAW.tex:329`). -/
theorem memberFreq_kptFamily12_4_of_two_le {i : Fin 12} (hi : 2 ≤ i.1) :
    memberFreq kptFamily12_4 i = 522 := by
  rw [kptFamily12_4_eq_kptGeneralFamily]
  have h := memberFreq_kptGeneralFamily_of_two_le 6 (by decide) 4 (i := i) hi
  exact h.trans (by decide)

/-- The strictly abundant elements of `kptFamily12_4` are `{0, 1}` (`NAW.tex:323-329`). -/
theorem strictAbundantElements_kptFamily12_4 :
    strictAbundantElements kptFamily12_4 = {0, 1} := by
  rw [kptFamily12_4_eq_kptGeneralFamily]
  exact strictAbundantElements_kptGeneralFamily_eq_pair 6 (by decide) (by decide) (by decide)
    (by decide)

/-- `kptFamily12_4` has exactly `2` strictly abundant elements (`NAW.tex:323`). -/
theorem card_strictAbundantElements_kptFamily12_4 :
    #(strictAbundantElements kptFamily12_4) = 2 := by
  rw [strictAbundantElements_kptFamily12_4]
  decide

/-- The abundant elements (`#kptFamily12_4 ≤ 2 * memberFreq i`) of `kptFamily12_4` are `{0, 1}`
(`NAW.tex:323, 329`), since `2 * 522 = 1044 < 1045 < 2058 = 2 * 1029`. -/
theorem abundantElements_kptFamily12_4 :
    univ.filter (fun i : Fin 12 ↦ #kptFamily12_4 ≤ 2 * memberFreq kptFamily12_4 i) =
      {0, 1} := by
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, card_kptFamily12_4]
  by_cases h2 : 2 ≤ i.1
  · rw [memberFreq_kptFamily12_4_of_two_le h2]
    have hi0 : i ≠ 0 := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    have hi1 : i ≠ 1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [hi0, hi1]
  · rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
    · have hi : i = 0 := Fin.ext h0
      subst hi
      rw [memberFreq_kptFamily12_4_zero]
      decide
    · have hi : i = 1 := Fin.ext h1
      subst hi
      rw [memberFreq_kptFamily12_4_one]
      decide

/-! ## Section 5: Poonen Blocks (`NAW.tex:330-331`) -/

section PoonenBlocks

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The **Poonen block** (`NAW.tex:330`, Poonen 1992) of an element `x : α` with respect to a set
family `ℱ : Finset (Finset α)`: the maximal set of elements `y : α` that belong to the exact same
sets of `ℱ` as `x`. -/
def poonenBlock (ℱ : Finset (Finset α)) (x : α) : Finset α :=
  univ.filter (fun y : α ↦ ∀ A ∈ ℱ, x ∈ A ↔ y ∈ A)

theorem poonenBlock_def (ℱ : Finset (Finset α)) (x : α) :
    poonenBlock ℱ x = univ.filter (fun y : α ↦ ∀ A ∈ ℱ, x ∈ A ↔ y ∈ A) := by
  rfl

@[simp]
theorem mem_poonenBlock {ℱ : Finset (Finset α)} {x y : α} :
    y ∈ poonenBlock ℱ x ↔ ∀ A ∈ ℱ, x ∈ A ↔ y ∈ A := by
  simp [poonenBlock_def]

/-- Every element belongs to its own Poonen block. -/
theorem mem_poonenBlock_self (ℱ : Finset (Finset α)) (x : α) : x ∈ poonenBlock ℱ x := by
  simp

/-- Symmetry of Poonen block membership. -/
theorem poonenBlock_comm (ℱ : Finset (Finset α)) (x y : α) :
    y ∈ poonenBlock ℱ x ↔ x ∈ poonenBlock ℱ y := by
  simp only [mem_poonenBlock]
  exact ⟨fun h A hA ↦ (h A hA).symm, fun h A hA ↦ (h A hA).symm⟩

/-- Two elements have the same Poonen block if and only if one belongs to the other's block. -/
theorem poonenBlock_eq_iff (ℱ : Finset (Finset α)) (x y : α) :
    poonenBlock ℱ x = poonenBlock ℱ y ↔ y ∈ poonenBlock ℱ x := by
  constructor
  · intro h
    rw [h]
    exact mem_poonenBlock_self ℱ y
  · intro hxy
    ext z
    simp only [mem_poonenBlock] at hxy ⊢
    exact ⟨fun hxz A hA ↦ (hxy A hA).symm.trans (hxz A hA),
      fun hyz A hA ↦ (hxy A hA).trans (hyz A hA)⟩

/-- Any two elements in the same Poonen block have equal member frequency in `ℱ`. -/
theorem memberFreq_eq_of_mem_poonenBlock
    {ℱ : Finset (Finset α)} {x y : α} (hxy : y ∈ poonenBlock ℱ x) :
    memberFreq ℱ x = memberFreq ℱ y := by
  rw [PaperLib.Finset.memberFreq_def, PaperLib.Finset.memberFreq_def]
  congr 1
  ext A
  simp only [mem_filter, and_congr_right_iff]
  exact mem_poonenBlock.mp hxy A

end PoonenBlocks

/-- In `kptGeneralFamily (2 * m) k` with `2 ≤ m` and `k ≤ m` (so `k + 1 ≤ 2 * m`), every Poonen
block is a singleton (`NAW.tex:330-331`; see `Papers/arxiv_2306_12351/README.md` under
`## Formalization Notes` for the clarification that `NAW.tex:330` writes "no block is a
singleton" where Poonen's reduction restricts to families whose blocks are all singletons, i.e., no
block has cardinality at least `2`). -/
theorem poonenBlock_kptGeneralFamily_two_mul (m : ℕ) (hm : 2 ≤ m) {k : ℕ} (hk : k ≤ m)
    (x : Fin (2 * m)) :
    poonenBlock (kptGeneralFamily (2 * m) k) x = {x} := by
  have hm1 : 1 ≤ m := by omega
  have h_erase_mem : ∀ z : Fin (2 * m), 2 ≤ z.1 →
      univ.erase z ∈ kptGeneralFamily (2 * m) k := by
    intro z hz
    rw [mem_kptGeneralFamily]
    have hcard : #(univ.erase z) = 2 * m - 1 := by
      rw [card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
    refine ⟨by omega, Or.inl fun h0 h1 ↦ ⟨mem_erase.mpr ⟨?_, mem_univ _⟩,
      mem_erase.mpr ⟨?_, mem_univ _⟩⟩⟩
    · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  have h_even_mem : evenIndexSet (2 * m) ∈ kptGeneralFamily (2 * m) k := by
    rw [mem_kptGeneralFamily, card_evenIndexSet_two_mul]
    exact ⟨hk, Or.inr (Or.inl ⟨⟨by omega, zeroFin_mem_evenIndexSet m hm1⟩, Subset.rfl⟩)⟩
  ext y
  simp only [mem_poonenBlock, mem_singleton]
  constructor
  · intro hxy
    by_cases hx2 : 2 ≤ x.1
    · have hA := hxy (univ.erase x) (h_erase_mem x hx2)
      have hxA : x ∉ univ.erase x := notMem_erase x univ
      have hyA : y ∉ univ.erase x := fun hy ↦ hxA (hA.mpr hy)
      simpa [mem_erase] using hyA
    · by_cases hy2 : 2 ≤ y.1
      · have hA := hxy (univ.erase y) (h_erase_mem y hy2)
        have hyA : y ∉ univ.erase y := notMem_erase y univ
        have hxA : x ∉ univ.erase y := fun hx ↦ hyA (hA.mp hx)
        exact ((by simpa [mem_erase] using hxA) : x = y).symm
      · have hE := hxy (evenIndexSet (2 * m)) h_even_mem
        rw [mem_evenIndexSet, mem_evenIndexSet] at hE
        ext
        omega
  · rintro rfl _ _
    rfl

/-- Every Poonen block of `kptFamily12_4` ($\mathcal{P}^{12}_4$) is a singleton
(`NAW.tex:330-331`; see `Papers/arxiv_2306_12351/README.md` under `## Formalization Notes` for
the clarification on `NAW.tex:330`). -/
theorem poonenBlock_kptFamily12_4 (x : Fin 12) :
    poonenBlock kptFamily12_4 x = {x} := by
  rw [kptFamily12_4_eq_kptGeneralFamily]
  exact poonenBlock_kptGeneralFamily_two_mul 6 (by decide) (by decide) x

/-! ## Section 6: Unconditional Main Theorems for $\mathcal{P}^{2m}_k$ (`NAW.tex:323, 331-343`) -/

/-- **Unconditional Section 6 Theorem for $\mathcal{P}^{2m}_k$ (`NAW.tex:323, 331-343`)**: for
every `k ≥ 3` and `m ≥ 5 * k` (i.e., even `n = 2 * m ≥ 10 * k`), `kptGeneralFamily (2 * m) k` is a
nonempty union-closed family of subsets of `Fin (2 * m)` whose sets all have size at least `k`,
whose Poonen blocks are all singletons, and whose abundant and strictly abundant elements are both
precisely `{0, 1}` (of cardinality `2`). -/
theorem kptGeneralFamily_main_of_five_mul_le {m k : ℕ} (hk : 3 ≤ k) (hm : 5 * k ≤ m) :
    (kptGeneralFamily (2 * m) k).Nonempty ∧
    IsUnionClosed (kptGeneralFamily (2 * m) k) ∧
    (∀ S ∈ kptGeneralFamily (2 * m) k, k ≤ #S) ∧
    (∀ x : Fin (2 * m), poonenBlock (kptGeneralFamily (2 * m) k) x = {x}) ∧
    strictAbundantElements (kptGeneralFamily (2 * m) k) =
      {zeroFin m (by omega), oneFin m (by omega)} ∧
    univ.filter (fun i : Fin (2 * m) ↦
        #(kptGeneralFamily (2 * m) k) ≤ 2 * memberFreq (kptGeneralFamily (2 * m) k) i) =
      {zeroFin m (by omega), oneFin m (by omega)} ∧
    #(univ.filter (fun i : Fin (2 * m) ↦
        #(kptGeneralFamily (2 * m) k) ≤ 2 * memberFreq (kptGeneralFamily (2 * m) k) i)) = 2 := by
  have hm2 : 2 ≤ m := by omega
  have hkm : k ≤ m := by omega
  have hk2m : k ≤ 2 * m := by omega
  have hcrit := kptGeneralFamily_criterion_of_five_mul_le hk hm
  have hnonempty : (kptGeneralFamily (2 * m) k).Nonempty := by
    refine ⟨univ, ?_⟩
    rw [mem_kptGeneralFamily]
    exact ⟨by simpa using hk2m, Or.inl fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩⟩
  have habund := abundantElements_kptGeneralFamily_eq_pair m hm2 hk hk2m hcrit
  refine ⟨hnonempty, kptGeneralFamily_isUnionClosed (2 * m) k,
    fun _ hS ↦ card_ge_of_mem_kptGeneralFamily hS,
    poonenBlock_kptGeneralFamily_two_mul m hm2 hkm,
    strictAbundantElements_kptGeneralFamily_eq_pair m hm2 hk hk2m hcrit, habund, ?_⟩
  rw [habund, card_pair (zeroFin_ne_oneFin m (by omega))]

/-- **Existence of Union-Closed Families with Minimum Set Size $k$, Singleton Poonen Blocks, and
Only Two Abundant Elements (`NAW.tex:323, 331-343`)**: for every `k ≥ 3`, there exists a finite
nonempty union-closed family `ℱ` on `Fin n` (specifically `n = 10 * k` and
`ℱ = kptGeneralFamily (10 * k) k`) all of whose members have cardinality at least `k`, every
Poonen block of which is a singleton, and which has exactly `2` abundant elements and `2` strictly
abundant elements. -/
theorem exists_unionClosed_minCard_singletonBlocks_two_abundant {k : ℕ} (hk : 3 ≤ k) :
    ∃ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
      ℱ.Nonempty ∧
      IsUnionClosed ℱ ∧
      (∀ S ∈ ℱ, k ≤ #S) ∧
      (∀ x : Fin n, poonenBlock ℱ x = {x}) ∧
      #(univ.filter (fun i : Fin n ↦ #ℱ ≤ 2 * memberFreq ℱ i)) = 2 ∧
      #(strictAbundantElements ℱ) = 2 := by
  obtain ⟨hne, huc, hcard, hblocks, hstrict, _, habund_card⟩ :=
    kptGeneralFamily_main_of_five_mul_le (m := 5 * k) hk (le_refl (5 * k))
  refine ⟨2 * (5 * k), kptGeneralFamily (2 * (5 * k)) k, hne, huc, hcard, hblocks,
    habund_card, ?_⟩
  rw [hstrict, card_pair (zeroFin_ne_oneFin (5 * k) (by omega))]

end Papers.arxiv_2306_12351
