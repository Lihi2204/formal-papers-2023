module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Simple proofs for lattice
   coverings and sparse tensors", arXiv:2311.03344, https://arxiv.org/abs/2311.03344v1, DOI:
   https://doi.org/10.1016/j.ejc.2024.103975. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SliceRank.Covering

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_03344.LowerOrderBounds

/-!
# Recursive Tree Construction for Same-Covering Restrictions

This module formalizes the recursive tree construction of coordinate restrictions preserving the
$M$-covering number from Section 4.3 of `arXiv:2311.03344`, producing explicit coordinate subsets
bounded by `treeSizeBound d l M.card`.

## Main declarations

- `Papers.arxiv_2311_03344.treeSizeBound`: explicit recursive bound on coordinate-subset
  cardinalities along the descending-subspaces restriction tree, with equation lemmas
  `treeSizeBound_zero`, `treeSizeBound_one`, and `treeSizeBound_add_two`.
- `Papers.arxiv_2311_03344.exists_boxRestrict_same_coveringNumber_treeSizeBound`: for every
  $d, l \ge 1$, every $A$ with $\mathrm{Mc}(A) \ge l$ admits coordinate subsets $X_i$ of size at
  most `treeSizeBound d l |M|` satisfying $\mathrm{Mc}(A(X)) \ge l$.

## Source correspondence

Section 4.3 (inductive tree construction and soundness) of
`main.tex` (`arXiv:2311.03344v1`):

-  (tree construction):
  `Papers.arxiv_2311_03344.treeSizeBound`,
  `Papers.arxiv_2311_03344.exists_boxRestrict_same_coveringNumber_treeSizeBound`.

## Formalization Notes

None in the tree construction itself (the $d = 1, M = \{\emptyset\}$ boundary witness for the
final $O(\max(|M|, d)^{d l})$ bound is isolated in `SameCovering.lean`).
-/

public section

namespace Papers.arxiv_2311_03344

open PaperLib.Combinatorics

/-! ### Recursive Tree Size Bound and Construction -/

section TreeRestriction

/-- Recursive size bound $J(d, l, m)$ on coordinate subsets produced by the descending-subspaces
restriction tree. -/
@[expose] def treeSizeBound : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, l, _ => l
  | d + 2, l, m => (l + 1) * m ^ l * treeSizeBound (d + 1) (l + 1) (d + 2) + m ^ l * l ^ (d + 2)

@[simp]
lemma treeSizeBound_zero (l m : ℕ) : treeSizeBound 0 l m = 0 := rfl

@[simp]
lemma treeSizeBound_one (l m : ℕ) : treeSizeBound 1 l m = l := rfl

/-- Recursive unfolding of `treeSizeBound` at `d + 2`. -/
lemma treeSizeBound_add_two (d l m : ℕ) :
    treeSizeBound (d + 2) l m =
      (l + 1) * m ^ l * treeSizeBound (d + 1) (l + 1) (d + 2) + m ^ l * l ^ (d + 2) := rfl

private abbrev BoxRestrictBoundIH (d' : ℕ) : Prop :=
  ∀ (d₁ : ℕ), 1 ≤ d₁ → d₁ < d' →
    ∀ (l₁ : ℕ), 1 ≤ l₁ → ∀ (n₁ : Fin d₁ → ℕ), (∀ i, 0 < n₁ i) →
      ∀ (M₁ : Finset (Finset (Fin d₁))), M₁.Nonempty →
      ∀ (A₁ : Finset (∀ i : Fin d₁, Fin (n₁ i))), l₁ ≤ coveringNumber M₁ A₁ →
        ∃ X₁ : ∀ i : Fin d₁, Finset (Fin (n₁ i)),
          (∀ i, (X₁ i).card ≤ treeSizeBound d₁ l₁ M₁.card) ∧
          l₁ ≤ coveringNumber M₁ (boxRestrict A₁ X₁)

private lemma one_le_treeSizeBound : ∀ (d l m : ℕ), 1 ≤ d → 1 ≤ l → 1 ≤ m →
    1 ≤ treeSizeBound d l m
  | 0, _, _, hd, _, _ => by omega
  | 1, l, _, _, hl, _ => hl
  | d + 2, l, m, _, hl, hm => by
    rw [treeSizeBound_add_two]
    have hpow : 1 ≤ m ^ l * l ^ (d + 2) :=
      Nat.mul_pos (Nat.one_le_pow l m hm) (Nat.one_le_pow (d + 2) l hl)
    omega

private lemma treeSizeBound_mono_left : ∀ (d l₁ l₂ m : ℕ), 1 ≤ m → l₁ ≤ l₂ →
    treeSizeBound d l₁ m ≤ treeSizeBound d l₂ m
  | 0, _, _, _, _, _ => le_rfl
  | 1, _, _, _, _, hl => hl
  | d + 2, l₁, l₂, m, hm, hl => by
    rw [treeSizeBound_add_two, treeSizeBound_add_two]
    have h1 : (l₁ + 1) * m ^ l₁ * treeSizeBound (d + 1) (l₁ + 1) (d + 2) ≤
        (l₂ + 1) * m ^ l₂ * treeSizeBound (d + 1) (l₂ + 1) (d + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hm hl))
        (treeSizeBound_mono_left (d + 1) (l₁ + 1) (l₂ + 1) (d + 2) (by omega) (by omega))
    have h2 : m ^ l₁ * l₁ ^ (d + 2) ≤ m ^ l₂ * l₂ ^ (d + 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hm hl) (Nat.pow_le_pow_left hl (d + 2))
    exact Nat.add_le_add h1 h2

private lemma treeSizeBound_mono_right : ∀ (d l m₁ m₂ : ℕ), m₁ ≤ m₂ →
    treeSizeBound d l m₁ ≤ treeSizeBound d l m₂
  | 0, _, _, _, _ => le_rfl
  | 1, _, _, _, _ => le_rfl
  | d + 2, l, m₁, m₂, hm => by
    rw [treeSizeBound_add_two, treeSizeBound_add_two]
    exact Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm l)))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm l))

private lemma treeSizeBound_mono_dim (l : ℕ) :
    ∀ (a b : ℕ), 1 ≤ a → a ≤ b →
      treeSizeBound a (l + 1) (a + 1) ≤ treeSizeBound b (l + 1) (b + 1)
  | _, _, _, .refl => le_rfl
  | a, b + 1, ha, .step hab => by
    have hble : 1 ≤ b := le_trans ha hab
    refine (treeSizeBound_mono_dim l a b ha hab).trans ?_
    rcases b with _ | b'
    · omega
    · rw [treeSizeBound_add_two]
      have hpos : 1 ≤ (l + 2) * (b' + 3) ^ (l + 1) :=
        Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
      have hrec : treeSizeBound (b' + 1) (l + 1) (b' + 2) ≤
          treeSizeBound (b' + 1) (l + 2) (b' + 2) :=
        treeSizeBound_mono_left (b' + 1) (l + 1) (l + 2) (b' + 2) (by omega) (by omega)
      exact (hrec.trans (Nat.le_mul_of_pos_left _ hpos)).trans (Nat.le_add_right _ _)

private lemma coveringNumber_lowerOrderUniv_le {d : ℕ} {α : Fin d → Type*}
    [∀ i : Fin d, Finite (α i)] [∀ i : Fin d, Nonempty (α i)]
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty) (huniv : Finset.univ ∉ M)
    (E : Finset (∀ i : Fin d, α i)) :
    coveringNumber (lowerOrderFamily (Finset.univ : Finset (Fin d))) E ≤ coveringNumber M E := by
  classical
  obtain ⟨S, hS, hcov⟩ := (hasCoveringNumberLe_iff M E _).mp
    (hasCoveringNumberLe_coveringNumber hM E)
  choose B hBM hBS using fun r ↦ (isFamilySubspace_iff M (S r)).mp (hS r)
  choose c hc using fun r ↦ isBoxSubspace_iff_exists_eq_boxSubspace.mp (hBS r)
  have hex_j : ∀ r, ∃ j : Fin d, B r ⊆ (Finset.univ : Finset (Fin d)).erase j := by
    intro r
    have hne : B r ≠ Finset.univ := fun hEq ↦ huniv (hEq ▸ hBM r)
    obtain ⟨j, hj⟩ : ∃ j, j ∉ B r := by
      by_contra h; push Not at h; exact hne (Finset.eq_univ_iff_forall.mpr h)
    exact ⟨j, fun i hi ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hj (hEq ▸ hi), Finset.mem_univ i⟩⟩
  choose j hj using hex_j
  rw [coveringNumber_def]
  refine Nat.sInf_le ((hasCoveringNumberLe_iff _ E _).mpr
    ⟨fun r ↦ boxSubspace ((Finset.univ : Finset (Fin d)).erase (j r)) (c r),
      fun r ↦ isFamilySubspace_boxSubspace
        (mem_lowerOrderFamily_iff.mpr ⟨j r, Finset.mem_univ (j r), rfl⟩) (c r),
      fun x hx ↦ ?_⟩)
  obtain ⟨r, hr⟩ := hcov x hx
  exact ⟨r, boxSubspace_subset_of_subset (hj r) (self_mem_boxSubspace _ (c r)) (hc r ▸ hr)⟩

private def treeDepthBound (d' l m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (l ^ d') (treeSizeBound (d' - 1) (l + 1) d' + m * treeDepthBound d' l m k)

private lemma treeDepthBound_le (d' l m : ℕ) (hd' : 2 ≤ d') (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ∀ k : ℕ, treeDepthBound d' l m k ≤
      k * m ^ k * treeSizeBound (d' - 1) (l + 1) d' + m ^ k * l ^ d'
  | 0 => by simp [treeDepthBound]
  | k + 1 => by
    simp only [treeDepthBound]
    set U := treeSizeBound (d' - 1) (l + 1) d'
    have hU : 1 ≤ U := one_le_treeSizeBound (d' - 1) (l + 1) d' (by omega) (by omega) (by omega)
    have hpowm : 1 ≤ m ^ (k + 1) := Nat.one_le_pow (k + 1) m hm
    refine max_le ?_ ?_
    · exact ((Nat.one_mul _).symm.trans_le (Nat.mul_le_mul_right _ hpowm)).trans
        (Nat.le_add_left _ _)
    · calc
        U + m * treeDepthBound d' l m k
          ≤ U + m * (k * m ^ k * U + m ^ k * l ^ d') :=
            Nat.add_le_add_left (Nat.mul_le_mul_left m (treeDepthBound_le d' l m hd' hl hm k)) U
        _ = (1 + k * m ^ (k + 1)) * U + m ^ (k + 1) * l ^ d' := by rw [pow_succ' m k]; ring
        _ ≤ ((k + 1) * m ^ (k + 1)) * U + m ^ (k + 1) * l ^ d' :=
            Nat.add_le_add_right (Nat.mul_le_mul_right U (by nlinarith)) _

private lemma treeDepthBound_l_le_treeSizeBound {d l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    treeDepthBound (d + 2) l m l ≤ treeSizeBound (d + 2) l m := by
  have h1 := treeDepthBound_le (d + 2) l m (by omega) hl hm l
  rw [show d + 2 - 1 = d + 1 by omega] at h1
  rw [treeSizeBound_add_two]
  exact h1.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ l))) _)

private def liftCoord {d' : ℕ} {n : Fin d' → ℕ} {C : Finset (Fin d')}
    (σ : Fin C.card ≃ {i // i ∈ C}) (Y : ∀ j : Fin C.card, Finset (Fin (n (σ j).1)))
    (c : ∀ i : Fin d', Fin (n i)) (i : Fin d') : Finset (Fin (n i)) :=
  if hi : i ∈ C then
    (Y (σ.symm ⟨i, hi⟩)).map
      ⟨Fin.cast (by congr 1; exact congr_arg Subtype.val (σ.apply_symm_apply ⟨i, hi⟩)),
        Fin.cast_injective _⟩
  else {c i}

private lemma mem_liftCoord_apply {d' : ℕ} {n : Fin d' → ℕ} {C : Finset (Fin d')}
    (σ : Fin C.card ≃ {i // i ∈ C}) (Y : ∀ j : Fin C.card, Finset (Fin (n (σ j).1)))
    (c : ∀ i : Fin d', Fin (n i)) (x : ∀ i : Fin d', Fin (n i)) (j : Fin C.card) :
    x (σ j).1 ∈ liftCoord σ Y c (σ j).1 ↔ x (σ j).1 ∈ Y j := by
  simp only [liftCoord, (σ j).2, ↓reduceDIte, Finset.mem_map, Function.Embedding.coeFn_mk]
  have hj : σ.symm ⟨(σ j).1, (σ j).2⟩ = j := σ.symm_apply_apply j
  constructor
  · rintro ⟨z, hz, hcast⟩
    have hval : z.1 = (x (σ j).1).1 := congr_arg Fin.val hcast
    have hj_mem : ∀ k : Fin C.card, k = j →
        ∀ w : Fin (n (σ k).1), w ∈ Y k → w.1 = (x (σ j).1).1 → x (σ j).1 ∈ Y j := by
      rintro k rfl w hw hwval
      rwa [show x (σ k).1 = w from Fin.ext hwval.symm]
    exact hj_mem _ hj z hz hval
  · intro hx
    have hcast : ∀ (k : Fin C.card) (hk : (σ k).1 = (σ j).1), k = j →
        ∃ z : Fin (n (σ k).1), z ∈ Y k ∧ Fin.cast (congr_arg n hk) z = x (σ j).1 := by
      rintro k hk rfl
      exact ⟨x (σ k).1, hx, Fin.ext rfl⟩
    exact hcast _ (congr_arg Subtype.val (σ.apply_symm_apply ⟨(σ j).1, (σ j).2⟩)) hj

private lemma exists_lift_of_case1 {d' l : ℕ} (hd' : 2 ≤ d') (hl : 1 ≤ l)
    (ih : BoxRestrictBoundIH d')
    {n : Fin d' → ℕ} (hn : ∀ i, 0 < n i)
    {M : Finset (Finset (Fin d'))} (hM : M.Nonempty) (huniv : Finset.univ ∉ M)
    {Acur : Finset (∀ i : Fin d', Fin (n i))} (hAcur_le : coveringNumber M Acur ≤ l)
    {C : Finset (Fin d')} (hC : C.Nonempty) {S : Finset (∀ i : Fin d', Fin (n i))}
    (hCS : IsBoxSubspace C S) (hlow : l + 1 ≤ coveringNumber (lowerOrderFamily C) (Acur ∩ S)) :
    ∃ Xnode : ∀ i : Fin d', Finset (Fin (n i)),
      (∀ i, (Xnode i).card ≤ treeSizeBound (d' - 1) (l + 1) d') ∧
      l + 1 ≤ coveringNumber (lowerOrderFamily C) (boxRestrict (Acur ∩ S) Xnode) := by
  classical
  have : ∀ i : Fin d', Nonempty (Fin (n i)) := fun i ↦ ⟨⟨0, hn i⟩⟩
  have hCne : C ≠ Finset.univ := by
    intro hEq; subst hEq
    have h1 := coveringNumber_lowerOrderUniv_le hM huniv (Acur ∩ S)
    have h2 : coveringNumber M (Acur ∩ S) ≤ coveringNumber M Acur :=
      coveringNumber_mono hM Finset.inter_subset_left
    omega
  have hCpos : 1 ≤ C.card := Finset.card_pos.mpr hC
  have hClt : C.card < d' := by
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, hCne⟩)
    simpa using hlt
  obtain ⟨c, hc⟩ := hCS.nonempty
  have hSeq : S = boxSubspace C c := hCS.eq_boxSubspace_of_mem hc
  let σ : Fin C.card ≃ {i // i ∈ C} := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let M' : Finset (Finset (Fin C.card)) :=
    (lowerOrderFamily C).image fun B ↦
      @Finset.filter (Fin C.card) (fun j ↦ (σ j).1 ∈ B) (Classical.decPred _) Finset.univ
  let E' : Finset (∀ j : Fin C.card, Fin (n (σ j).1)) :=
    (Acur ∩ S).image fun x j ↦ x (σ j).1
  have hM' : M'.Nonempty := (lowerOrderFamily_nonempty hC).image _
  have hcovE' : l + 1 ≤ coveringNumber M' E' := by
    have heq := coveringNumber_subset_boxSubspace_reindex (E := Acur ∩ S)
      (Finset.inter_subset_right.trans (le_of_eq hSeq)) σ (lowerOrderFamily_nonempty hC)
      (fun _ hB ↦ subset_of_mem_lowerOrderFamily hB)
    exact heq ▸ hlow
  obtain ⟨Y, hYcard, hYcov⟩ := ih C.card hCpos hClt (l + 1) (by omega)
    (fun j ↦ n (σ j).1) (fun j ↦ hn (σ j).1) M' hM' E' hcovE'
  have hM'card : M'.card ≤ C.card + 1 :=
    Finset.card_image_le.trans ((card_lowerOrderFamily C).le.trans (Nat.le_succ _))
  let Xnode := liftCoord σ Y c
  refine ⟨Xnode, fun i ↦ ?_, ?_⟩
  · dsimp only [Xnode, liftCoord]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceDIte, Finset.card_map]
      refine (hYcard _).trans ((treeSizeBound_mono_right _ _ _ _ hM'card).trans ?_)
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ d')] using
        treeSizeBound_mono_dim l C.card (d' - 1) hCpos (by omega)
    · simp only [hi, ↓reduceDIte, Finset.card_singleton]
      exact one_le_treeSizeBound (d' - 1) (l + 1) d' (by omega) (by omega) (by omega)
  · have hsub_box : boxRestrict (Acur ∩ S) Xnode ⊆ boxSubspace C c := by
      rw [← hSeq]; exact (boxRestrict_subset _ _).trans Finset.inter_subset_right
    have himg_eq : (boxRestrict (Acur ∩ S) Xnode).image (fun x j ↦ x (σ j).1) =
        boxRestrict E' Y := by
      ext y
      simp only [Finset.mem_image, mem_boxRestrict_iff, E', Xnode]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨⟨hxAS, hxXC⟩, rfl⟩⟩
        exact ⟨⟨x, hxAS, rfl⟩, fun j ↦ (mem_liftCoord_apply σ Y c x j).mp (hxXC (σ j).1)⟩
      · rintro ⟨⟨x, hxAS, rfl⟩, hyY⟩
        refine ⟨x, ⟨hxAS, fun i ↦ ?_⟩, rfl⟩
        by_cases hi : i ∈ C
        · have hσeq : (σ (σ.symm ⟨i, hi⟩)).1 = i :=
            congr_arg Subtype.val (σ.apply_symm_apply ⟨i, hi⟩)
          have hmem := (mem_liftCoord_apply σ Y c x (σ.symm ⟨i, hi⟩)).mpr (hyY _)
          revert hmem
          generalize (σ (σ.symm ⟨i, hi⟩)).1 = i' at hσeq ⊢
          subst hσeq
          exact id
        · simp only [liftCoord, hi, ↓reduceDIte, Finset.mem_singleton]
          exact mem_boxSubspace_iff.mp (hSeq ▸ (Finset.mem_inter.mp hxAS).2) i hi
    have heq_cov : coveringNumber M' ((boxRestrict (Acur ∩ S) Xnode).image fun x j ↦ x (σ j).1) =
        coveringNumber (lowerOrderFamily C) (boxRestrict (Acur ∩ S) Xnode) := by
      convert coveringNumber_subset_boxSubspace_reindex hsub_box σ
        (lowerOrderFamily_nonempty hC) (fun _ hB ↦ subset_of_mem_lowerOrderFamily hB)
    rw [himg_eq] at heq_cov
    exact heq_cov ▸ hYcov

private noncomputable def treeNodeStep (d' l : ℕ)
    (n : Fin d' → ℕ) (Acur : Finset (∀ i : Fin d', Fin (n i))) :
    Option (Σ (_C : Finset (Fin d')),
      Finset (∀ i : Fin d', Fin (n i)) × (∀ i : Fin d', Finset (Fin (n i)))) := by
  classical
  exact if hcase1 : ∃ (C : Finset (Fin d')) (S : Finset (∀ i : Fin d', Fin (n i)))
      (Xnode : ∀ i : Fin d', Finset (Fin (n i))),
      C.Nonempty ∧ IsBoxSubspace C S ∧
      (∀ i, (Xnode i).card ≤ treeSizeBound (d' - 1) (l + 1) d') ∧
      l + 1 ≤ coveringNumber (lowerOrderFamily C) (boxRestrict (Acur ∩ S) Xnode) then
    some ⟨hcase1.choose, hcase1.choose_spec.choose, hcase1.choose_spec.choose_spec.choose⟩
  else none

private noncomputable def buildTreeRestriction (d' l : ℕ)
    (n : Fin d' → ℕ) (M : Finset (Finset (Fin d'))) :
    ℕ → Finset (∀ i : Fin d', Fin (n i)) → ∀ i : Fin d', Finset (Fin (n i))
  | 0, _ => fun _ ↦ ∅
  | k + 1, Acur => by
    classical
    exact match treeNodeStep d' l n Acur with
    | some ⟨_, S, Xnode⟩ => fun i ↦ Xnode i ∪
        M.biUnion fun B ↦
          if hc : S.Nonempty then
            buildTreeRestriction d' l n M k (Acur \ boxSubspace B hc.choose) i
          else ∅
    | none => fun i ↦ Acur.image fun x ↦ x i

private lemma treeNodeStep_some_spec {d' l : ℕ}
    {n : Fin d' → ℕ} {Acur : Finset (∀ i : Fin d', Fin (n i))}
    {C : Finset (Fin d')} {S : Finset (∀ i : Fin d', Fin (n i))}
    {Xnode : ∀ i : Fin d', Finset (Fin (n i))}
    (hstep : treeNodeStep d' l n Acur = some ⟨C, S, Xnode⟩) :
    C.Nonempty ∧ IsBoxSubspace C S ∧
      (∀ i, (Xnode i).card ≤ treeSizeBound (d' - 1) (l + 1) d') ∧
      l + 1 ≤ coveringNumber (lowerOrderFamily C) (boxRestrict (Acur ∩ S) Xnode) := by
  classical
  simp only [treeNodeStep] at hstep
  split_ifs at hstep with hcase1
  cases hstep
  exact hcase1.choose_spec.choose_spec.choose_spec

private lemma treeNodeStep_none_spec {d' l : ℕ} (hd' : 2 ≤ d') (hl : 1 ≤ l)
    (ih : BoxRestrictBoundIH d')
    {n : Fin d' → ℕ} (hn : ∀ i, 0 < n i)
    {M : Finset (Finset (Fin d'))} (hM : M.Nonempty) (huniv : Finset.univ ∉ M)
    {Acur : Finset (∀ i : Fin d', Fin (n i))} (hAcur_le : coveringNumber M Acur ≤ l)
    (hstep : treeNodeStep d' l n Acur = none) :
    ∀ B ∈ M, ∀ C : Finset (Fin d'), C.Nonempty → C ⊆ B →
      ∀ S, IsBoxSubspace C S → coveringNumber (lowerOrderFamily C) (Acur ∩ S) ≤ l := by
  classical
  simp only [treeNodeStep] at hstep
  split_ifs at hstep with hcase1
  intro B _ C hC _ S hCS
  by_contra hgt
  obtain ⟨Xnode, hXnode⟩ := exists_lift_of_case1 hd' hl ih hn hM huniv hAcur_le hC hCS (by omega)
  exact hcase1 ⟨C, S, Xnode, hC, hCS, hXnode⟩

private lemma card_buildTreeRestriction_le {d' l : ℕ} (hd' : 2 ≤ d') (hl : 1 ≤ l)
    (ih : BoxRestrictBoundIH d')
    {n : Fin d' → ℕ} (hn : ∀ i, 0 < n i)
    {M : Finset (Finset (Fin d'))} (hM : M.Nonempty) (huniv : Finset.univ ∉ M) :
    ∀ (k : ℕ) (Acur : Finset (∀ i : Fin d', Fin (n i))),
      coveringNumber M Acur ≤ l →
      ∀ i : Fin d', (buildTreeRestriction d' l n M k Acur i).card ≤
        treeDepthBound d' l M.card k
  | 0, _, _, _ => by simp [buildTreeRestriction, treeDepthBound]
  | k + 1, Acur, hAcur_le, i => by
    classical
    have : ∀ j : Fin d', Nonempty (Fin (n j)) := fun j ↦ ⟨⟨0, hn j⟩⟩
    simp only [buildTreeRestriction, treeDepthBound]
    rcases hstep : treeNodeStep d' l n Acur with _ | ⟨C, S, Xnode⟩
    · have hsub_l := treeNodeStep_none_spec hd' hl ih hn hM huniv hAcur_le hstep
      have hAcard := card_le_pow_of_univ_notMem_and_subspace_bound
        (by omega) hl hM huniv hAcur_le hsub_l
      exact Finset.card_image_le.trans (hAcard.trans (le_max_left _ _))
    · obtain ⟨_, _, hXnode_le, _⟩ := treeNodeStep_some_spec hstep
      have hchildren_le : (M.biUnion fun B ↦
          if hc : S.Nonempty then
            buildTreeRestriction d' l n M k (Acur \ boxSubspace B hc.choose) i
          else ∅).card ≤ M.card * treeDepthBound d' l M.card k := by
        refine Finset.card_biUnion_le.trans
          ((Finset.sum_le_sum fun B _ ↦ ?_).trans
            (by rw [Finset.sum_const, Nat.nsmul_eq_mul]))
        split_ifs with hc
        · exact card_buildTreeRestriction_le hd' hl ih hn hM huniv k _
            ((coveringNumber_mono hM Finset.sdiff_subset).trans hAcur_le) i
        · simp
      exact (Finset.card_union_le _ _).trans
        ((Nat.add_le_add (hXnode_le i) hchildren_le).trans (le_max_right _ _))

private lemma false_of_treeNodeStep_none {d' l m t k : ℕ}
    {n : Fin d' → ℕ} (hn : ∀ i, 0 < n i)
    {M : Finset (Finset (Fin d'))} {A Acur : Finset (∀ i : Fin d', Fin (n i))}
    (hcovA : coveringNumber M A = l) (htm : t + m < l)
    (hprev : HasCoveringNumberLe M (A \ Acur) t)
    (X : ∀ i : Fin d', Finset (Fin (n i)))
    (hsubX : ∀ i, buildTreeRestriction d' l n M (k + 1) Acur i ⊆ X i)
    (hstep : treeNodeStep d' l n Acur = none)
    (T : Fin m → Finset (∀ i : Fin d', Fin (n i)))
    (hTfam : ∀ j, IsFamilySubspace M (T j))
    (hTcov : ∀ x ∈ boxRestrict Acur X, ∃ j, x ∈ T j) : False := by
  have : ∀ j : Fin d', Nonempty (Fin (n j)) := fun j ↦ ⟨⟨0, hn j⟩⟩
  simp only [buildTreeRestriction, hstep] at hsubX
  have hbox_eq : boxRestrict Acur X = Acur :=
    boxRestrict_eq_self_of_subset fun x hx i ↦ hsubX i (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  rw [hbox_eq] at hTcov
  have hsubA : A ⊆ (A \ Acur) ∪ Acur := fun x hx ↦ by
    by_cases hxAc : x ∈ Acur
    · exact Finset.mem_union_right _ hxAc
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxAc⟩)
  have hle : coveringNumber M A ≤ t + m := by
    rw [coveringNumber_def]
    exact Nat.sInf_le ((hprev.union ((hasCoveringNumberLe_iff M Acur m).mpr
      ⟨T, hTfam, hTcov⟩)).subset hsubA)
  omega

private lemma buildTreeRestriction_sound {d' l : ℕ} (hd' : 2 ≤ d') (hl : 1 ≤ l)
    {n : Fin d' → ℕ} (hn : ∀ i, 0 < n i)
    {M : Finset (Finset (Fin d'))} (hM : M.Nonempty) (huniv : Finset.univ ∉ M)
    {A : Finset (∀ i : Fin d', Fin (n i))} (hcovA : coveringNumber M A = l)
    (X : ∀ i : Fin d', Finset (Fin (n i))) :
    ∀ (m t : ℕ), t + m < l →
      ∀ (Acur : Finset (∀ i : Fin d', Fin (n i))),
        coveringNumber M Acur ≤ l →
        HasCoveringNumberLe M (A \ Acur) t →
        (∀ i, buildTreeRestriction d' l n M (l - t) Acur i ⊆ X i) →
        ∀ (T : Fin m → Finset (∀ i : Fin d', Fin (n i))),
          (∀ j, IsFamilySubspace M (T j)) →
          (∀ x ∈ boxRestrict Acur X, ∃ j, x ∈ T j) →
          False
  | 0, t, htm, Acur, _, hprev, hsubX, T, hTfam, hTcov => by
    classical
    have : ∀ j : Fin d', Nonempty (Fin (n j)) := fun j ↦ ⟨⟨0, hn j⟩⟩
    obtain ⟨k, hk⟩ : ∃ k, l - t = k + 1 := ⟨l - t - 1, by omega⟩
    rw [hk] at hsubX
    rcases hstep : treeNodeStep d' l n Acur with _ | ⟨C, S, Xnode⟩
    · exact false_of_treeNodeStep_none hn hcovA htm hprev X hsubX hstep T hTfam hTcov
    · simp only [buildTreeRestriction, hstep] at hsubX
      obtain ⟨hC, _, _, hlow_node⟩ := treeNodeStep_some_spec hstep
      have hlow_X : l + 1 ≤ coveringNumber (lowerOrderFamily C) (boxRestrict (Acur ∩ S) X) :=
        hlow_node.trans (coveringNumber_mono (lowerOrderFamily_nonempty hC)
          (boxRestrict_mono_right _ fun i ↦ Finset.Subset.trans Finset.subset_union_left (hsubX i)))
      have hemp : boxRestrict (Acur ∩ S) X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun x hx ↦ Fin.elim0 (hTcov x (boxRestrict_mono_left Finset.inter_subset_left X hx)).choose
      rw [hemp, coveringNumber_empty] at hlow_X
      omega
  | m' + 1, t, htm, Acur, hAcur_le, hprev, hsubX, T, hTfam, hTcov => by
    classical
    have : ∀ j : Fin d', Nonempty (Fin (n j)) := fun j ↦ ⟨⟨0, hn j⟩⟩
    obtain ⟨k, hk⟩ : ∃ k, l - t = k + 1 := ⟨l - t - 1, by omega⟩
    rw [hk] at hsubX
    rcases hstep : treeNodeStep d' l n Acur with _ | ⟨C, S, Xnode⟩
    · exact false_of_treeNodeStep_none hn hcovA htm hprev X hsubX hstep T hTfam hTcov
    · simp only [buildTreeRestriction, hstep] at hsubX
      obtain ⟨hC, hCS, _, hlow_node⟩ := treeNodeStep_some_spec hstep
      have hlow_X : l + 1 ≤ coveringNumber (lowerOrderFamily C) (boxRestrict (Acur ∩ S) X) :=
        hlow_node.trans (coveringNumber_mono (lowerOrderFamily_nonempty hC)
          (boxRestrict_mono_right _ fun i ↦ Finset.Subset.trans Finset.subset_union_left (hsubX i)))
      obtain ⟨j₀, hSj₀⟩ := exists_superset_in_cover hC hCS
        ((boxRestrict_subset _ _).trans Finset.inter_subset_right) hlow_X hTfam
        (fun x hx ↦ hTcov x (boxRestrict_mono_left Finset.inter_subset_left X hx)) (by omega)
      let c := hCS.nonempty.choose
      obtain ⟨B, hBM, hBT⟩ := (isFamilySubspace_iff M (T j₀)).mp (hTfam j₀)
      have hTj₀ : T j₀ = boxSubspace B c :=
        hBT.eq_boxSubspace_of_mem (hSj₀ hCS.nonempty.choose_spec)
      let Acur' := Acur \ boxSubspace B c
      have hsubX' : ∀ i, buildTreeRestriction d' l n M (l - (t + 1)) Acur' i ⊆ X i := by
        rw [show l - (t + 1) = k by omega]
        intro i x hx
        apply hsubX i
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨B, hBM, ?_⟩)
        split_ifs with hc
        · exact hx
        · exact False.elim (hc hCS.nonempty)
      have hprev' : HasCoveringNumberLe M (A \ Acur') (t + 1) := by
        have hsubA : A \ Acur' ⊆ (A \ Acur) ∪ boxSubspace B c := fun x hx ↦ by
          obtain ⟨hxA, hxnot⟩ := Finset.mem_sdiff.mp hx
          by_cases hxB : x ∈ boxSubspace B c
          · exact Finset.mem_union_right _ hxB
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, fun hxAc ↦ hxnot
              (Finset.mem_sdiff.mpr ⟨hxAc, hxB⟩)⟩)
        exact (hprev.union ((hasCoveringNumberLe_iff M (boxSubspace B c) 1).mpr
          ⟨fun _ ↦ boxSubspace B c,
            fun _ ↦ isFamilySubspace_boxSubspace hBM c, fun _ hx ↦ ⟨0, hx⟩⟩)).subset hsubA
      refine buildTreeRestriction_sound hd' hl hn hM huniv hcovA X m' (t + 1) (by omega)
        Acur' ((coveringNumber_mono hM Finset.sdiff_subset).trans hAcur_le) hprev' hsubX'
        (fun j ↦ T (j₀.succAbove j)) (fun j ↦ hTfam (j₀.succAbove j)) ?_
      intro x hx
      obtain ⟨hxAc', hxX⟩ := mem_boxRestrict_iff.mp hx
      obtain ⟨hxAc, hxnotB⟩ := Finset.mem_sdiff.mp hxAc'
      obtain ⟨s, hxs⟩ := hTcov x (mem_boxRestrict_iff.mpr ⟨hxAc, hxX⟩)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq
        (show s ≠ j₀ from fun hEq ↦ hxnotB (hTj₀ ▸ hEq ▸ hxs))
      exact ⟨j, hxs⟩

private lemma exists_boxRestrict_of_univ_mem {d l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    {n : Fin d → ℕ} (hn : ∀ i, 0 < n i) {M : Finset (Finset (Fin d))}
    (hM : M.Nonempty) (huniv : (Finset.univ : Finset (Fin d)) ∈ M)
    {A : Finset (∀ i : Fin d, Fin (n i))} (hcov : l ≤ coveringNumber M A) :
    ∃ X : ∀ i : Fin d, Finset (Fin (n i)),
      (∀ i, (X i).card ≤ treeSizeBound d l M.card) ∧
      l ≤ coveringNumber M (boxRestrict A X) := by
  have : ∀ i : Fin d, Nonempty (Fin (n i)) := fun i ↦ ⟨⟨0, hn i⟩⟩
  have hle1 : coveringNumber M A ≤ 1 := coveringNumber_univ_mem_le_one huniv A
  have hl1 : l = 1 := by omega
  subst hl1
  have hAne : A.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hcov
  obtain ⟨a, ha⟩ := hAne
  refine ⟨fun i ↦ {a i}, fun i ↦ ?_, ?_⟩
  · simp only [Finset.card_singleton]
    exact one_le_treeSizeBound d 1 M.card hd le_rfl (Finset.card_pos.mpr hM)
  · have ha_mem : a ∈ boxRestrict A (fun i ↦ {a i}) :=
      mem_boxRestrict_iff.mpr ⟨ha, fun i ↦ Finset.mem_singleton.mpr rfl⟩
    exact (coveringNumber_singleton hM a).symm.trans_le
      (coveringNumber_mono hM (Finset.singleton_subset_iff.mpr ha_mem))

/-- Every finite lattice subset $A$ with $\mathrm{Mc}(A) \ge l \ge 1$ admits coordinate subsets
$X_i$ of cardinality at most `treeSizeBound d l M.card` such that $\mathrm{Mc}(A(X)) \ge l$. -/
theorem exists_boxRestrict_same_coveringNumber_treeSizeBound :
    ∀ (d : ℕ) (_hd : 1 ≤ d) (l : ℕ) (_hl : 1 ≤ l) (n : Fin d → ℕ) (_hn : ∀ i, 0 < n i)
      (M : Finset (Finset (Fin d))) (_hM : M.Nonempty) (A : Finset (∀ i : Fin d, Fin (n i))),
      l ≤ coveringNumber M A →
      ∃ X : ∀ i : Fin d, Finset (Fin (n i)),
        (∀ i, (X i).card ≤ treeSizeBound d l M.card) ∧
        l ≤ coveringNumber M (boxRestrict A X)
  | 0, hd, _, _, _, _, _, _, _, _ => by omega
  | 1, _, l, hl, n, hn, M, hM, A, hcov => by
    classical
    have : ∀ i : Fin 1, Nonempty (Fin (n i)) := fun i ↦ ⟨⟨0, hn i⟩⟩
    by_cases huniv : (Finset.univ : Finset (Fin 1)) ∈ M
    · exact exists_boxRestrict_of_univ_mem le_rfl hl hn hM huniv hcov
    · obtain ⟨A₀, hA₀A, hA₀cov⟩ := exists_subset_coveringNumber_eq hM A hcov
      have h_eq_empty : ∀ B ∈ M, B = ∅ := fun B hBM ↦ by
        by_contra hBne
        have hunivB : B = Finset.univ := by
          ext i; rw [Subsingleton.elim i 0]; simp only [Finset.mem_univ, iff_true]
          obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hBne
          rwa [Subsingleton.elim j 0] at hj
        exact huniv (hunivB ▸ hBM)
      have hMeq : M = {∅} := by
        ext B; simp only [Finset.mem_singleton]
        exact ⟨h_eq_empty B, fun hB ↦ by
          obtain ⟨B₀, hB₀M⟩ := hM; rw [hB, ← h_eq_empty B₀ hB₀M]; exact hB₀M⟩
      have hA₀card : A₀.card = l := by rwa [hMeq, coveringNumber_singleton_empty] at hA₀cov
      let X : ∀ i : Fin 1, Finset (Fin (n i)) := fun i ↦ A₀.image fun x ↦ x i
      refine ⟨X, fun i ↦ Finset.card_image_le.trans (le_of_eq hA₀card), ?_⟩
      have hbox : boxRestrict A₀ X = A₀ :=
        boxRestrict_eq_self_of_subset fun x hx i ↦ Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rw [← hA₀cov, ← hbox]
      exact coveringNumber_mono hM (boxRestrict_mono_left hA₀A X)
  | d + 2, _, l, hl, n, hn, M, hM, A, hcov => by
    classical
    have : ∀ i : Fin (d + 2), Nonempty (Fin (n i)) := fun i ↦ ⟨⟨0, hn i⟩⟩
    by_cases huniv : (Finset.univ : Finset (Fin (d + 2))) ∈ M
    · exact exists_boxRestrict_of_univ_mem (by omega) hl hn hM huniv hcov
    · obtain ⟨A₀, hA₀A, hA₀cov⟩ := exists_subset_coveringNumber_eq hM A hcov
      let ih : BoxRestrictBoundIH (d + 2) :=
        fun d₁ hd₁ _ ↦ exists_boxRestrict_same_coveringNumber_treeSizeBound d₁ hd₁
      let X := buildTreeRestriction (d + 2) l n M l A₀
      refine ⟨X, fun i ↦ (card_buildTreeRestriction_le (by omega) hl ih hn hM huniv l A₀
        (le_of_eq hA₀cov) i).trans (treeDepthBound_l_le_treeSizeBound hl (Finset.card_pos.mpr hM)),
        ?_⟩
      have hleA₀ : l ≤ coveringNumber M (boxRestrict A₀ X) := by
        by_contra hlt
        have hlt' : coveringNumber M (boxRestrict A₀ X) < l := Nat.lt_of_not_ge hlt
        obtain ⟨T, hTfam, hTcov⟩ := (hasCoveringNumberLe_iff M (boxRestrict A₀ X) _).mp
          (hasCoveringNumberLe_coveringNumber hM (boxRestrict A₀ X))
        exact buildTreeRestriction_sound (by omega) hl hn hM huniv hA₀cov X
          (coveringNumber M (boxRestrict A₀ X)) 0 (by omega) A₀ (le_of_eq hA₀cov)
          (by simp [hasCoveringNumberLe_zero_iff]) (fun _ ↦ Finset.Subset.rfl) T hTfam hTcov
      exact hleA₀.trans (coveringNumber_mono hM (boxRestrict_mono_left hA₀A X))

end TreeRestriction

end Papers.arxiv_2311_03344
