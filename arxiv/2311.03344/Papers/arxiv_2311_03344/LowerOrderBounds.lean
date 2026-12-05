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

/-!
# Lower-Order Coordinate Families and Subspace Size Bounds

This module formalizes the lower-order family $C^* = \{C \setminus \{j\} : j \in C\}$ and the
descending-subspaces size bound (Proposition 4.1 of `arXiv:2311.03344`), together with two
structural helpers used in counting covering decompositions and building bounded-size restrictions.

## Main declarations

- `Papers.arxiv_2311_03344.lowerOrderFamily`: the family $C^* = \{C \setminus \{j\} : j \in C\}$
  of codimension-$1$ subsets of $C$, with `lowerOrderFamily_def`, `mem_lowerOrderFamily_iff`,
  `lowerOrderFamily_nonempty`, `card_lowerOrderFamily`, `subset_of_mem_lowerOrderFamily`,
  `card_eq_sub_one_of_mem_lowerOrderFamily`, and `card_lt_of_mem_lowerOrderFamily`.
- `Papers.arxiv_2311_03344.card_le_pow_mul_coveringNumber_of_subspace_bound`: if for every
  $B \in M$, nonempty $C \subseteq B$, and $C$-box subspace $S$, the intersection $A \cap S$ has
  $C^*$-covering number at most $l$, then $|A| \le l^{\max_{B \in M} |B|} \cdot \mathrm{Mc}(A)$.
- `Papers.arxiv_2311_03344.card_le_pow_of_univ_notMem_and_subspace_bound`: the specialization
  $|E| \le l^d$ when `Finset.univ ∉ M` and $\mathrm{Mc}(E) \le l$.
- `Papers.arxiv_2311_03344.exists_superset_in_cover`: if $A \cap S$ has $C^*$-covering number
  at least $l + 1$, then any $M$-cover of $A \cap S$ of length at most $l$ contains a subspace
  covering all of $S$.

## Source correspondence

Section 4.1 and the Case 1 / Case 2 structural claims of Sections 4.2–4.3 in
`main.tex` (`arXiv:2311.03344v1`):

- :
  `Papers.arxiv_2311_03344.lowerOrderFamily`,
  `Papers.arxiv_2311_03344.card_le_pow_mul_coveringNumber_of_subspace_bound`.

## Formalization Notes

None in Section 4.1.
-/

public section

namespace Papers.arxiv_2311_03344

open PaperLib.Combinatorics

/-! ### Lower-Order Coordinate Families -/

section LowerOrderFamily

variable {ι : Type*} [DecidableEq ι]

/-- The family $C^* = \{C \setminus \{j\} : j \in C\}$ of codimension-$1$ subsets of $C$. -/
@[expose] def lowerOrderFamily (C : Finset ι) : Finset (Finset ι) :=
  C.image fun j ↦ C.erase j

/-- Definitional unfolding of `lowerOrderFamily`. -/
lemma lowerOrderFamily_def (C : Finset ι) :
    lowerOrderFamily C = C.image fun j ↦ C.erase j := rfl

@[simp, grind =]
lemma mem_lowerOrderFamily_iff {C B : Finset ι} :
    B ∈ lowerOrderFamily C ↔ ∃ j ∈ C, C.erase j = B := by
  simp [lowerOrderFamily_def]

/-- If `C` is nonempty, then `lowerOrderFamily C` is nonempty. -/
lemma lowerOrderFamily_nonempty {C : Finset ι} (hC : C.Nonempty) :
    (lowerOrderFamily C).Nonempty :=
  let ⟨j, hj⟩ := hC; ⟨C.erase j, mem_lowerOrderFamily_iff.mpr ⟨j, hj, rfl⟩⟩

/-- The cardinality of `lowerOrderFamily C` equals `C.card`. -/
lemma card_lowerOrderFamily (C : Finset ι) :
    (lowerOrderFamily C).card = C.card := by
  rw [lowerOrderFamily_def, Finset.card_image_of_injOn]
  intro j₁ hj₁ j₂ hj₂ heq
  by_contra hne
  have hj₂_mem : j₂ ∈ C.erase j₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hj₂⟩
  change C.erase j₁ = C.erase j₂ at heq
  rw [heq] at hj₂_mem
  exact (Finset.notMem_erase j₂ C) hj₂_mem

/-- Every member of `lowerOrderFamily C` is a subset of `C`. -/
lemma subset_of_mem_lowerOrderFamily {C B : Finset ι} (hB : B ∈ lowerOrderFamily C) :
    B ⊆ C := by
  obtain ⟨j, _, rfl⟩ := mem_lowerOrderFamily_iff.mp hB
  exact Finset.erase_subset j C

/-- Every member of `lowerOrderFamily C` has cardinality `C.card - 1`. -/
lemma card_eq_sub_one_of_mem_lowerOrderFamily {C B : Finset ι}
    (hB : B ∈ lowerOrderFamily C) :
    B.card = C.card - 1 := by
  obtain ⟨j, hj, rfl⟩ := mem_lowerOrderFamily_iff.mp hB
  exact Finset.card_erase_of_mem hj

/-- Every member of `lowerOrderFamily C` has strictly smaller cardinality than `C`. -/
lemma card_lt_of_mem_lowerOrderFamily {C B : Finset ι} (hB : B ∈ lowerOrderFamily C) :
    B.card < C.card := by
  obtain ⟨j, hj, rfl⟩ := mem_lowerOrderFamily_iff.mp hB
  exact Finset.card_erase_lt_of_mem hj

end LowerOrderFamily

/-! ### Bounded Size from Bounded Lower-Order Subspace Coverings (Proposition 4.1) -/

section BoundedSize

private def familyLexMeasure {d : ℕ} (M : Finset (Finset (Fin d))) : ℕ × ℕ :=
  (M.sup Finset.card, (M.filter fun B ↦ B.card = M.sup Finset.card).card)

private lemma exists_mem_card_eq_sup {d : ℕ} {M : Finset (Finset (Fin d))} (hM : M.Nonempty) :
    ∃ B ∈ M, B.card = M.sup Finset.card := by
  classical
  have himg : (M.image Finset.card).Nonempty := hM.image Finset.card
  obtain ⟨B, hBM, hBeq⟩ := Finset.mem_image.mp (Finset.max'_mem _ himg)
  refine ⟨B, hBM, le_antisymm (Finset.le_sup hBM) ?_⟩
  have hsup_le : M.sup Finset.card ≤ (M.image Finset.card).max' himg :=
    Finset.sup_le fun B' hB'M ↦
      Finset.le_max' _ _ (Finset.mem_image.mpr ⟨B', hB'M, rfl⟩)
  exact hsup_le.trans hBeq.symm.le

private lemma familyLexMeasure_step_lt {d : ℕ} {M : Finset (Finset (Fin d))}
    {Bmax : Finset (Fin d)} (hBmax : Bmax ∈ M) (hcard : Bmax.card = M.sup Finset.card)
    (_hpos : 1 ≤ Bmax.card) :
    Prod.Lex (· < ·) (· < ·)
      (familyLexMeasure ((M.erase Bmax) ∪ lowerOrderFamily Bmax))
      (familyLexMeasure M) := by
  set τ := M.sup Finset.card
  set M₁ := (M.erase Bmax) ∪ lowerOrderFamily Bmax
  set τ₁ := M₁.sup Finset.card
  have hτ₁_le : τ₁ ≤ τ := by
    refine Finset.sup_le fun B hBM₁ ↦ ?_
    rcases Finset.mem_union.mp hBM₁ with hB_er | hB_low
    · exact Finset.le_sup (Finset.mem_of_mem_erase hB_er)
    · have hlt : B.card < Bmax.card := card_lt_of_mem_lowerOrderFamily hB_low
      omega
  by_cases hlt : τ₁ < τ
  · exact Prod.Lex.left _ _ hlt
  · have heq : τ₁ = τ := Nat.le_antisymm hτ₁_le (Nat.not_lt.mp hlt)
    change Prod.Lex (· < ·) (· < ·)
      (τ₁, (M₁.filter fun B ↦ B.card = τ₁).card)
      (τ, (M.filter fun B ↦ B.card = τ).card)
    rw [heq]
    refine Prod.Lex.right _ ?_
    have hsub : M₁.filter (fun B ↦ B.card = τ) ⊆
        (M.filter fun B ↦ B.card = τ).erase Bmax := by
      intro B hB
      obtain ⟨hBM₁, hBcard⟩ := Finset.mem_filter.mp hB
      rcases Finset.mem_union.mp hBM₁ with hB_er | hB_low
      · obtain ⟨hne, hBM⟩ := Finset.mem_erase.mp hB_er
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hBM, hBcard⟩⟩
      · have hltB : B.card < Bmax.card := card_lt_of_mem_lowerOrderFamily hB_low
        omega
    calc
      (M₁.filter fun B ↦ B.card = τ).card
        ≤ ((M.filter fun B ↦ B.card = τ).erase Bmax).card := Finset.card_le_card hsub
      _ < (M.filter fun B ↦ B.card = τ).card :=
        Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hBmax, hcard⟩)

private lemma card_le_sum_pow_of_cover {d l : ℕ} {α : Fin d → Type*}
    (_hl : 1 ≤ l) [∀ i : Fin d, Finite (α i)] [∀ i : Fin d, Nonempty (α i)] :
    ∀ (μ : ℕ × ℕ) {M : Finset (Finset (Fin d))}, familyLexMeasure M = μ →
      M.Nonempty → ∀ (A : Finset (∀ i : Fin d, α i)),
      (∀ B ∈ M, ∀ C : Finset (Fin d), C.Nonempty → C ⊆ B →
        ∀ S, IsBoxSubspace C S →
          coveringNumber (lowerOrderFamily C) (@Finset.filter _ (· ∈ S) (Classical.decPred _) A) ≤
            l) →
      ∀ {k : ℕ} (B : Fin k → Finset (Fin d)) (S : Fin k → Finset (∀ i : Fin d, α i)),
      (∀ r, B r ∈ M) → (∀ r, IsBoxSubspace (B r) (S r)) →
      (∀ x ∈ A, ∃ r, x ∈ S r) →
      A.card ≤ ∑ r : Fin k, l ^ (B r).card := by
  classical
  have := fun i : Fin d ↦ Fintype.ofFinite (α i)
  intro μ
  refine (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction
    (C := fun μ : ℕ × ℕ ↦ ∀ {M : Finset (Finset (Fin d))}, familyLexMeasure M = μ →
      M.Nonempty → ∀ (A : Finset (∀ i : Fin d, α i)),
      (∀ B ∈ M, ∀ C : Finset (Fin d), C.Nonempty → C ⊆ B →
        ∀ S, IsBoxSubspace C S →
          coveringNumber (lowerOrderFamily C) (@Finset.filter _ (· ∈ S) (Classical.decPred _) A) ≤
            l) →
      ∀ {k : ℕ} (B : Fin k → Finset (Fin d)) (S : Fin k → Finset (∀ i : Fin d, α i)),
      (∀ r, B r ∈ M) → (∀ r, IsBoxSubspace (B r) (S r)) →
      (∀ x ∈ A, ∃ r, x ∈ S r) →
      A.card ≤ ∑ r : Fin k, l ^ (B r).card) μ ?_
  intro μ ih M hμ hM A hsub k B S hBM hBS hcov
  set τ := M.sup Finset.card
  by_cases hτ : τ = 0
  · have hAsub : A ⊆ Finset.univ.biUnion S := fun x hx ↦
      let ⟨r, hr⟩ := hcov x hx; Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩
    have hBempty : ∀ r : Fin k, B r = ∅ := fun r ↦ by
      have hle : (B r).card ≤ 0 := hτ ▸ Finset.le_sup (hBM r)
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    have hScard : ∀ r : Fin k, (S r).card = 1 := fun r ↦ by
      have hc := (hBS r).card_eq
      rw [hBempty r, Finset.prod_empty] at hc
      exact hc
    calc
      A.card ≤ (Finset.univ.biUnion S).card := Finset.card_le_card hAsub
      _ ≤ ∑ r : Fin k, (S r).card := Finset.card_biUnion_le
      _ = ∑ _r : Fin k, 1 := Finset.sum_congr rfl fun r _ ↦ hScard r
      _ = ∑ r : Fin k, l ^ (B r).card := Finset.sum_congr rfl fun r _ ↦ by simp [hBempty r]
  · obtain ⟨Bmax, hBmaxM, hBmaxCard⟩ := exists_mem_card_eq_sup hM
    have hBmaxPos : 1 ≤ Bmax.card := by omega
    have hBmaxNe : Bmax.Nonempty := Finset.card_pos.mp (by omega)
    set M₁ := (M.erase Bmax) ∪ lowerOrderFamily Bmax
    have hM₁ : M₁.Nonempty := (lowerOrderFamily_nonempty hBmaxNe).mono Finset.subset_union_right
    have hsub₁ : ∀ B' ∈ M₁, ∀ C : Finset (Fin d), C.Nonempty → C ⊆ B' →
        ∀ T, IsBoxSubspace C T →
          coveringNumber (lowerOrderFamily C)
            (@Finset.filter _ (· ∈ T) (Classical.decPred _) A) ≤ l := by
      intro B' hB'M₁ C hC hCB' T hCT
      rcases Finset.mem_union.mp hB'M₁ with hB'_er | hB'_low
      · exact hsub B' (Finset.mem_of_mem_erase hB'_er) C hC hCB' T hCT
      · exact hsub Bmax hBmaxM C hC (hCB'.trans (subset_of_mem_lowerOrderFamily hB'_low)) T hCT
    have hltμ : Prod.Lex (· < ·) (· < ·) (familyLexMeasure M₁) μ :=
      hμ ▸ familyLexMeasure_step_lt hBmaxM hBmaxCard hBmaxPos
    have hsplit : ∀ r : Fin k, B r = Bmax →
        ∃ (B' : Fin l → Finset (Fin d)) (T : Fin l → Finset (∀ i : Fin d, α i)),
          (∀ j, B' j ∈ lowerOrderFamily Bmax) ∧
          (∀ j, IsBoxSubspace (B' j) (T j)) ∧
          ∀ x ∈ A ∩ S r, ∃ j, x ∈ T j := by
      intro r hr
      have hsub_r : coveringNumber (lowerOrderFamily Bmax) (A ∩ S r) ≤ l := by
        convert hsub Bmax hBmaxM Bmax hBmaxNe Finset.Subset.rfl (S r) (hr ▸ hBS r) using 2
        ext x; simp [Finset.mem_inter]
      obtain ⟨T, hTfam, hTcov⟩ := (hasCoveringNumberLe_iff _ _ _).mp
        ((coveringNumber_le_iff (lowerOrderFamily_nonempty hBmaxNe)).mp hsub_r)
      choose B' hB'M hB'S using fun j ↦ (isFamilySubspace_iff _ (T j)).mp (hTfam j)
      exact ⟨B', T, hB'M, hB'S, hTcov⟩
    choose B' T' hB'M hT'S hT'cov using hsplit
    let ι₁ := {r : Fin k // B r = Bmax}
    let ι₂ := {r : Fin k // B r ≠ Bmax}
    let ι_new := (ι₁ × Fin l) ⊕ ι₂
    let e : Fin (Fintype.card ι_new) ≃ ι_new := (Fintype.equivFin ι_new).symm
    let B_new : Fin (Fintype.card ι_new) → Finset (Fin d) := fun u ↦
      match e u with | Sum.inl ⟨r, j⟩ => B' r.1 r.2 j | Sum.inr r => B r.1
    let S_new : Fin (Fintype.card ι_new) → Finset (∀ i : Fin d, α i) := fun u ↦
      match e u with | Sum.inl ⟨r, j⟩ => T' r.1 r.2 j | Sum.inr r => S r.1
    have hB_new_M : ∀ u, B_new u ∈ M₁ := fun u ↦ by
      dsimp only [B_new]; rcases e u with ⟨r, j⟩ | r
      · exact Finset.mem_union_right _ (hB'M r.1 r.2 j)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨r.2, hBM r.1⟩)
    have hS_new_S : ∀ u, IsBoxSubspace (B_new u) (S_new u) := fun u ↦ by
      dsimp only [B_new, S_new]; rcases e u with ⟨r, j⟩ | r
      · exact hT'S r.1 r.2 j
      · exact hBS r.1
    have hcov_new : ∀ x ∈ A, ∃ u, x ∈ S_new u := fun x hx ↦ by
      obtain ⟨r, hr⟩ := hcov x hx
      by_cases hreq : B r = Bmax
      · obtain ⟨j, hj⟩ := hT'cov r hreq x (Finset.mem_inter.mpr ⟨hx, hr⟩)
        refine ⟨e.symm (Sum.inl ⟨⟨r, hreq⟩, j⟩), ?_⟩
        dsimp only [S_new]; rw [e.apply_symm_apply]; exact hj
      · refine ⟨e.symm (Sum.inr ⟨r, hreq⟩), ?_⟩
        dsimp only [S_new]; rw [e.apply_symm_apply]; exact hr
    have hsum_eq : (∑ u : Fin (Fintype.card ι_new), l ^ (B_new u).card) =
        ∑ r : Fin k, l ^ (B r).card := by
      have h1 : (∑ u : Fin (Fintype.card ι_new), l ^ (B_new u).card) =
          ∑ z : ι_new, l ^ (B_new (e.symm z)).card :=
        Fintype.sum_equiv e _ _ fun u ↦ by simp
      rw [h1, Fintype.sum_sum_type, Fintype.sum_prod_type]
      have h_inl : (∑ r : ι₁, ∑ j : Fin l, l ^ (B_new (e.symm (Sum.inl (r, j)))).card) =
          ∑ r : ι₁, l ^ (B r.1).card := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hterm : ∀ j : Fin l, l ^ (B_new (e.symm (Sum.inl (r, j)))).card =
            l ^ (Bmax.card - 1) := fun j ↦ by
          dsimp only [B_new]
          rw [e.apply_symm_apply, card_eq_sub_one_of_mem_lowerOrderFamily (hB'M r.1 r.2 j)]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, Nat.nsmul_eq_mul, ← pow_succ', Nat.sub_add_cancel hBmaxPos, r.2]
      have h_inr : (∑ r : ι₂, l ^ (B_new (e.symm (Sum.inr r))).card) =
          ∑ r : ι₂, l ^ (B r.1).card :=
        Finset.sum_congr rfl fun r _ ↦ by dsimp only [B_new]; rw [e.apply_symm_apply]
      rw [h_inl, h_inr]
      exact Fintype.sum_subtype_add_sum_subtype (fun r : Fin k ↦ B r = Bmax)
        (fun r : Fin k ↦ l ^ (B r).card)
    exact (ih (familyLexMeasure M₁) hltμ rfl hM₁ A hsub₁ B_new S_new hB_new_M hS_new_S
      hcov_new).trans (le_of_eq hsum_eq)

/-- If for every $B \in M$, every nonempty $C \subseteq B$, and every $C$-box subspace $S$, the
intersection $A \cap S$ has $C^*$-covering number at most $l$, then
$|A| \le l^{\max_{B \in M} |B|} \cdot \mathrm{coveringNumber}(M, A)$. -/
theorem card_le_pow_mul_coveringNumber_of_subspace_bound {d l : ℕ} {α : Fin d → Type*}
    (_hd : 1 ≤ d) (hl : 1 ≤ l) [∀ i : Fin d, Finite (α i)] [∀ i : Fin d, Nonempty (α i)]
    [DecidableEq (∀ i : Fin d, α i)]
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty) (A : Finset (∀ i : Fin d, α i))
    (hsub : ∀ B ∈ M, ∀ C : Finset (Fin d), C.Nonempty → C ⊆ B →
      ∀ S, IsBoxSubspace C S → coveringNumber (lowerOrderFamily C) (A ∩ S) ≤ l) :
    A.card ≤ l ^ (M.sup Finset.card) * coveringNumber M A := by
  classical
  obtain ⟨S, hS, hcov⟩ := (hasCoveringNumberLe_iff M A _).mp
    (hasCoveringNumberLe_coveringNumber hM A)
  choose B hBM hBS using fun r ↦ (isFamilySubspace_iff M (S r)).mp (hS r)
  have hsub' : ∀ B ∈ M, ∀ C : Finset (Fin d), C.Nonempty → C ⊆ B →
      ∀ S', IsBoxSubspace C S' →
        coveringNumber (lowerOrderFamily C) (@Finset.filter _ (· ∈ S') (Classical.decPred _) A) ≤
          l := by
    intro B' hB'M C hC hCB' S' hCS'
    convert hsub B' hB'M C hC hCB' S' hCS' using 2
    ext x; simp [Finset.mem_inter]
  have hle := card_le_sum_pow_of_cover hl (familyLexMeasure M) rfl hM A hsub' B S hBM hBS hcov
  calc
    A.card ≤ ∑ r : Fin (coveringNumber M A), l ^ (B r).card := hle
    _ ≤ ∑ _r : Fin (coveringNumber M A), l ^ (M.sup Finset.card) :=
      Finset.sum_le_sum fun r _ ↦ Nat.pow_le_pow_right hl (Finset.le_sup (hBM r))
    _ = l ^ (M.sup Finset.card) * coveringNumber M A := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_comm]

/-- When `Finset.univ ∉ M`, `coveringNumber M E ≤ l`, and every nonempty $C$-subspace intersection
has $C^*$-covering number at most $l$, the cardinality of $E$ is at most $l^d$. -/
lemma card_le_pow_of_univ_notMem_and_subspace_bound {d l : ℕ} {α : Fin d → Type*}
    (hd : 1 ≤ d) (hl : 1 ≤ l) [∀ i : Fin d, Finite (α i)] [∀ i : Fin d, Nonempty (α i)]
    [DecidableEq (∀ i : Fin d, α i)]
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty) (huniv : Finset.univ ∉ M)
    {E : Finset (∀ i : Fin d, α i)} (hcov : coveringNumber M E ≤ l)
    (hsub : ∀ B ∈ M, ∀ C : Finset (Fin d), C.Nonempty → C ⊆ B →
      ∀ S, IsBoxSubspace C S → coveringNumber (lowerOrderFamily C) (E ∩ S) ≤ l) :
    E.card ≤ l ^ d := by
  have hsup : M.sup Finset.card ≤ d - 1 := by
    refine Finset.sup_le fun B hBM ↦ ?_
    have hne : B ≠ Finset.univ := fun hEq ↦ huniv (hEq ▸ hBM)
    have hlt : B.card < (Finset.univ : Finset (Fin d)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ B, hne⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    omega
  calc
    E.card ≤ l ^ (M.sup Finset.card) * coveringNumber M E :=
      card_le_pow_mul_coveringNumber_of_subspace_bound hd hl hM E hsub
    _ ≤ l ^ (d - 1) * l := Nat.mul_le_mul (Nat.pow_le_pow_right hl hsup) hcov
    _ = l ^ (d - 1 + 1) := (pow_succ l (d - 1)).symm
    _ = l ^ d := by rw [Nat.sub_add_cancel hd]

/-- If `E ⊆ S` for a `C`-box subspace `S` (`C` nonempty) has `lowerOrderFamily C`-covering number
at least `l + 1`, then any covering of `E` by `m + 1 ≤ l` $M$-subspaces must include a subspace
containing all of `S`. -/
lemma exists_superset_in_cover {d l m : ℕ} {α : Fin d → Type*}
    [∀ i : Fin d, Finite (α i)] [∀ i : Fin d, Nonempty (α i)]
    {M : Finset (Finset (Fin d))}
    {C : Finset (Fin d)} (hC : C.Nonempty) {S : Finset (∀ i : Fin d, α i)}
    (hCS : IsBoxSubspace C S) {E : Finset (∀ i : Fin d, α i)} (hES : E ⊆ S)
    (hlow : l + 1 ≤ coveringNumber (lowerOrderFamily C) E)
    {T : Fin (m + 1) → Finset (∀ i : Fin d, α i)}
    (hTfam : ∀ j, IsFamilySubspace M (T j))
    (hTcov : ∀ x ∈ E, ∃ j, x ∈ T j) (hm : m < l) :
    ∃ j : Fin (m + 1), S ⊆ T j := by
  classical
  have := fun i ↦ Fintype.ofFinite (α i)
  by_contra hnot
  push Not at hnot
  obtain ⟨c, hc⟩ := hCS.nonempty
  obtain ⟨j₀, hj₀C⟩ := hC
  have hcov : HasCoveringNumberLe (lowerOrderFamily C) E (m + 1) := by
    rw [hasCoveringNumberLe_iff_exists_subsets]
    refine ⟨fun r ↦ E ∩ T r, fun r ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hne : (S ∩ T r).Nonempty
      · obtain ⟨z, hz⟩ := hne
        obtain ⟨hzS, hzT⟩ := Finset.mem_inter.mp hz
        obtain ⟨B, _, hBT⟩ := (isFamilySubspace_iff M (T r)).mp (hTfam r)
        have hSeqz : S = boxSubspace C z := hCS.eq_boxSubspace_of_mem hzS
        have hTeqz : T r = boxSubspace B z := hBT.eq_boxSubspace_of_mem hzT
        have hnCB : ¬ (C ⊆ B) := fun hCB ↦ hnot r
          (hSeqz ▸ hTeqz ▸ boxSubspace_subset_of_subset hCB (self_mem_boxSubspace B z))
        obtain ⟨j, hjC, hjB⟩ := Finset.not_subset.mp hnCB
        refine ⟨boxSubspace (C.erase j) z,
          isFamilySubspace_boxSubspace (mem_lowerOrderFamily_iff.mpr ⟨j, hjC, rfl⟩) z,
          fun y hy ↦ ?_⟩
        obtain ⟨hyE, hyT⟩ := Finset.mem_inter.mp hy
        have hyS : y ∈ boxSubspace C z := hSeqz ▸ hES hyE
        rw [mem_boxSubspace_iff] at hyS
        rw [hTeqz, mem_boxSubspace_iff] at hyT
        refine mem_boxSubspace_iff.mpr fun i hi ↦ ?_
        by_cases hij : i = j
        · subst hij; exact hyT i hjB
        · exact hyS i fun hiC ↦ hi (Finset.mem_erase.mpr ⟨hij, hiC⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hemp : E ∩ T r = ∅ := by
          ext w
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hwE hwT
          have : w ∈ S ∩ T r := Finset.mem_inter.mpr ⟨hES hwE, hwT⟩
          simp [hne] at this
        dsimp only
        rw [hemp]
        exact ⟨boxSubspace (C.erase j₀) c,
          isFamilySubspace_boxSubspace (mem_lowerOrderFamily_iff.mpr ⟨j₀, hj₀C, rfl⟩) c,
          Finset.empty_subset _⟩
    · obtain ⟨r, hr⟩ := hTcov x hx
      exact ⟨r, Finset.mem_inter.mpr ⟨hx, hr⟩⟩
  have hle : coveringNumber (lowerOrderFamily C) E ≤ m + 1 := by
    rw [coveringNumber_def]
    exact Nat.sInf_le hcov
  omega

end BoundedSize

end Papers.arxiv_2311_03344
