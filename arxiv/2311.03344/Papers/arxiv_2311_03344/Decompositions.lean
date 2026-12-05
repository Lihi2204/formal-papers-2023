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
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_03344.LowerOrderBounds

/-!
# Counting Covering Decompositions and Diagonal Lattice Subsets

This module formalizes the upper bound $(|M| l^d)^l$ on the number of length-$l$ $M$-covering
decompositions of any lattice subset $A$ with $\mathrm{Mc}(A) = l$ (Theorem 2.5), together with
the exact count $l! |M|^l$ on diagonal lattice subsets (Example 2.6) and the $l = 1, n_i = 1$
boundary counterexample.

## Main declarations

- `Papers.arxiv_2311_03344.coveringDecompositions`: the finite set of length-$l$ $M$-covering
  decompositions of $A$, with `coveringDecompositions_def` and `mem_coveringDecompositions_iff`.
- `Papers.arxiv_2311_03344.card_coveringDecompositions_le`: upper bound $(|M| l^d)^l$ on the
  number of length-$l$ $M$-covering decompositions when $\mathrm{Mc}(A) = l$.
- `Papers.arxiv_2311_03344.diagonalLatticeSubset`: the diagonal lattice subset
  $\{(k, \dots, k) : k \in \mathrm{Fin}\ l\}$, with `diagonalLatticeSubset_def`,
  `mem_diagonalLatticeSubset_iff`, `coveringNumber_diagonalLatticeSubset`,
  `card_coveringDecompositions_diagonalLatticeSubset`,
  `card_coveringDecompositions_diagonalLatticeSubset_of_two_le`, and
  `exists_counterexample_example_2_6_l_eq_one`.

## Source correspondence

Sections 2.3 and 4.2 of `main.tex` (`arXiv:2311.03344v1`):

- :
  `Papers.arxiv_2311_03344.coveringDecompositions`,
  `Papers.arxiv_2311_03344.card_coveringDecompositions_le`.
- Example 2.6 (Section 2, lines 234–237):
  `Papers.arxiv_2311_03344.diagonalLatticeSubset`,
  `Papers.arxiv_2311_03344.coveringNumber_diagonalLatticeSubset`,
  `Papers.arxiv_2311_03344.card_coveringDecompositions_diagonalLatticeSubset`,
  `Papers.arxiv_2311_03344.card_coveringDecompositions_diagonalLatticeSubset_of_two_le`,
  `Papers.arxiv_2311_03344.exists_counterexample_example_2_6_l_eq_one`.

## Formalization Notes

- In Example 2.6 (`arXiv:2311.03344v1`, Section 2), the count $l! |M|^l$ of length-$l$
  $M$-covering decompositions of $\{(i, \dots, i) : i \in [l]\}$ is stated under
  $\min(n_1, \dots, n_d) \ge l$, which fails at $l = 1, n_i = 1, |M| \ge 2$ (for example
  $d = 2, l = 1, n_1 = n_2 = 1, M = \{\{1\}, \{2\}\}$, where there is $1$ decomposition rather
  than $2$). Adding $\min(n_1, \dots, n_d) \ge 2$ (automatic for $l \ge 2$) restores $l! |M|^l$.
-/

public section

namespace Papers.arxiv_2311_03344

open PaperLib.Combinatorics

/-! ### Bounding the Number of Covering Decompositions (Theorem 2.5) -/

section CoveringDecompositions

/-- The finite set of length-`l` $M$-covering decompositions of `A`, consisting of `l`-tuples
`(S_0, ..., S_{l-1})` of $M$-subspaces whose union contains `A`. -/
@[expose] noncomputable def coveringDecompositions {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) (l : ℕ) :
    Finset (Fin l → Finset (∀ i, α i)) := by
  classical
  exact Finset.univ.filter fun S ↦
    (∀ r, IsFamilySubspace M (S r)) ∧ A ⊆ Finset.univ.biUnion S

/-- Definitional unfolding of `coveringDecompositions`. -/
lemma coveringDecompositions_def {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (M : Finset (Finset ι)) (A : Finset (∀ i, α i)) (l : ℕ) :
    coveringDecompositions M A l = by
      classical
      exact Finset.univ.filter fun S ↦
        (∀ r, IsFamilySubspace M (S r)) ∧ A ⊆ Finset.univ.biUnion S := rfl

@[simp, grind =]
lemma mem_coveringDecompositions_iff {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] {M : Finset (Finset ι)} {A : Finset (∀ i, α i)} {l : ℕ}
    {S : Fin l → Finset (∀ i, α i)} :
    S ∈ coveringDecompositions M A l ↔
      (∀ r, IsFamilySubspace M (S r)) ∧ ∀ x ∈ A, ∃ r, x ∈ S r := by
  classical
  rw [coveringDecompositions_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hsub x hx
    obtain ⟨r, _, hxr⟩ := Finset.mem_biUnion.mp (hsub hx)
    exact ⟨r, hxr⟩
  · intro hcov x hx
    obtain ⟨r, hxr⟩ := hcov x hx
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hxr⟩

private lemma nonempty_inter_of_mem_coveringDecompositions {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {M : Finset (Finset ι)}
    {A : Finset (∀ i, α i)} {m : ℕ} (hcov : coveringNumber M A = m + 1)
    {S : Fin (m + 1) → Finset (∀ i, α i)} (hS : S ∈ coveringDecompositions M A (m + 1))
    (r : Fin (m + 1)) :
    ∃ x ∈ A, x ∈ S r := by
  obtain ⟨hSfam, hSub⟩ := mem_coveringDecompositions_iff.mp hS
  by_contra hemp
  push Not at hemp
  have hle : coveringNumber M A ≤ m := by
    rw [coveringNumber_def]
    refine Nat.sInf_le ((hasCoveringNumberLe_iff M A m).mpr
      ⟨fun j ↦ S (r.succAbove j), fun j ↦ hSfam (r.succAbove j), fun x hx ↦ ?_⟩)
    obtain ⟨s, hxs⟩ := hSub x hx
    have hsr : s ≠ r := fun hEq ↦ hemp x hx (hEq ▸ hxs)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hsr
    exact ⟨j, hxs⟩
  omega

private lemma card_coveringDecompositions_eq_one {d : ℕ} {α : Fin d → Type*}
    [∀ i : Fin d, Fintype (α i)]
    {M : Finset (Finset (Fin d))} {A : Finset (∀ i : Fin d, α i)}
    (hcov : coveringNumber M A = 1) :
    (coveringDecompositions M A 1).card ≤ M.card * 1 ^ d := by
  classical
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hcov
  obtain ⟨a, ha⟩ := hAne
  let cand : Finset (Finset (∀ i : Fin d, α i)) := M.image fun B ↦ boxSubspace B a
  have hsub : (coveringDecompositions M A 1).image (fun T ↦ T 0) ⊆ cand := by
    intro S hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hTfam, hTsub⟩ := mem_coveringDecompositions_iff.mp hT
    obtain ⟨B, hBM, hBT⟩ := (isFamilySubspace_iff M (T 0)).mp (hTfam 0)
    have ha0 : a ∈ T 0 := by
      obtain ⟨r, har⟩ := hTsub a ha
      rwa [Subsingleton.elim r 0] at har
    exact Finset.mem_image.mpr ⟨B, hBM, (hBT.eq_boxSubspace_of_mem ha0).symm⟩
  have hinj : Set.InjOn (fun T : Fin 1 → Finset (∀ i : Fin d, α i) ↦ T 0)
      (coveringDecompositions M A 1) := fun _ _ _ _ h ↦ funext fun r ↦ by
    rw [Subsingleton.elim r 0]; exact h
  calc
    (coveringDecompositions M A 1).card
      = ((coveringDecompositions M A 1).image (fun T ↦ T 0)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ cand.card := Finset.card_le_card hsub
    _ ≤ M.card := Finset.card_image_le
    _ = M.card * 1 ^ d := by simp

private lemma card_coveringDecompositions_case2 {d l : ℕ} {α : Fin d → Type*}
    (hd : 1 ≤ d) (hl : 1 ≤ l) [∀ i : Fin d, Fintype (α i)] [∀ i : Fin d, Nonempty (α i)]
    [DecidableEq (∀ i : Fin d, α i)]
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty) {A : Finset (∀ i : Fin d, α i)}
    (hcov : coveringNumber M A = l)
    (hsub : ∀ B ∈ M, ∀ C : Finset (Fin d), C.Nonempty → C ⊆ B →
      ∀ S, IsBoxSubspace C S → coveringNumber (lowerOrderFamily C) (A ∩ S) ≤ l) :
    (coveringDecompositions M A l).card ≤ (M.card * l ^ d) ^ l := by
  classical
  have hAcard : A.card ≤ l ^ d := by
    by_cases huniv : (Finset.univ : Finset (Fin d)) ∈ M
    · have hle1 : coveringNumber M A ≤ 1 := coveringNumber_univ_mem_le_one huniv A
      have hleq1 : l = 1 := by omega
      subst hleq1
      simpa [hcov] using card_le_pow_mul_coveringNumber_of_subspace_bound hd le_rfl hM A hsub
    · exact card_le_pow_of_univ_notMem_and_subspace_bound hd hl hM huniv (le_of_eq hcov) hsub
  let hit : Finset (Finset (∀ i : Fin d, α i)) :=
    A.biUnion fun a ↦ M.image fun B ↦ boxSubspace B a
  have hhit_card : hit.card ≤ M.card * l ^ d := by
    calc
      hit.card ≤ ∑ a ∈ A, (M.image fun B ↦ boxSubspace B a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A, M.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = A.card * M.card := by simp
      _ ≤ l ^ d * M.card := Nat.mul_le_mul_right M.card hAcard
      _ = M.card * l ^ d := Nat.mul_comm _ _
  have hpi : coveringDecompositions M A l ⊆ Fintype.piFinset fun _ : Fin l ↦ hit := by
    intro T hT
    rw [Fintype.mem_piFinset]
    intro r
    rcases l with _ | m
    · exact Fin.elim0 r
    · obtain ⟨a, haA, har⟩ := nonempty_inter_of_mem_coveringDecompositions hcov hT r
      obtain ⟨hTfam, _⟩ := mem_coveringDecompositions_iff.mp hT
      obtain ⟨B, hBM, hBT⟩ := (isFamilySubspace_iff M (T r)).mp (hTfam r)
      exact Finset.mem_biUnion.mpr ⟨a, haA,
        Finset.mem_image.mpr ⟨B, hBM, (hBT.eq_boxSubspace_of_mem har).symm⟩⟩
  exact ((Finset.card_le_card hpi).trans (by simp)).trans (Nat.pow_le_pow_left hhit_card l)

private lemma card_filter_coveringDecompositions_le {d m : ℕ} {α : Fin d → Type*}
    [∀ i : Fin d, Fintype (α i)]
    [DecidableEq (∀ i : Fin d, α i)]
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty) {A : Finset (∀ i : Fin d, α i)}
    (hcov : coveringNumber M A = m + 1)
    (ih : ∀ A' : Finset (∀ i : Fin d, α i),
      coveringNumber M A' = m → (coveringDecompositions M A' m).card ≤ (M.card * m ^ d) ^ m)
    (_hm : 1 ≤ m) (r : Fin (m + 1)) {B' : Finset (Fin d)} (hB'M : B' ∈ M)
    (c : ∀ i : Fin d, α i) :
    ((coveringDecompositions M A (m + 1)).filter
      fun T ↦ T r = boxSubspace B' c).card ≤
      (M.card * m ^ d) ^ m := by
  classical
  let proj : (Fin (m + 1) → Finset (∀ i : Fin d, α i)) →
      (Fin m → Finset (∀ i : Fin d, α i)) := fun T j ↦ T (r.succAbove j)
  have himg_sub : ((coveringDecompositions M A (m + 1)).filter
      fun T ↦ T r = boxSubspace B' c).image proj ⊆
      coveringDecompositions M (A \ boxSubspace B' c) m := by
    intro T' hT'
    obtain ⟨T, hTf, rfl⟩ := Finset.mem_image.mp hT'
    obtain ⟨hT, hTr⟩ := Finset.mem_filter.mp hTf
    obtain ⟨hTfam, hTsub⟩ := mem_coveringDecompositions_iff.mp hT
    refine mem_coveringDecompositions_iff.mpr ⟨fun j ↦ hTfam (r.succAbove j), fun x hx ↦ ?_⟩
    obtain ⟨hxA, hxnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨s, hxs⟩ := hTsub x hxA
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq
      (show s ≠ r from fun hEq ↦ hxnot (hTr ▸ hEq ▸ hxs))
    exact ⟨j, hxs⟩
  have hinj : Set.InjOn proj
      ((coveringDecompositions M A (m + 1)).filter fun T ↦ T r = boxSubspace B' c) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    funext s
    by_cases hsr : s = r
    · subst hsr; exact (Finset.mem_filter.mp hT₁).2.trans (Finset.mem_filter.mp hT₂).2.symm
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hsr
      exact congr_fun hEq j
  have hcard_le : ((coveringDecompositions M A (m + 1)).filter
      fun T ↦ T r = boxSubspace B' c).card ≤
      (coveringDecompositions M (A \ boxSubspace B' c) m).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg_sub
  have hcov_low : m ≤ coveringNumber M (A \ boxSubspace B' c) := by
    have hunion : A ⊆ (A \ boxSubspace B' c) ∪ boxSubspace B' c := fun x hx ↦ by
      by_cases hxB : x ∈ boxSubspace B' c
      · exact Finset.mem_union_right _ hxB
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
    have hle1 : coveringNumber M (boxSubspace B' c) ≤ 1 := by
      rw [coveringNumber_def]
      exact Nat.sInf_le ((hasCoveringNumberLe_iff M (boxSubspace B' c) 1).mpr
        ⟨fun _ ↦ boxSubspace B' c,
          fun _ ↦ isFamilySubspace_boxSubspace hB'M c, fun _ hx ↦ ⟨0, hx⟩⟩)
    have hstep : m + 1 ≤ coveringNumber M (A \ boxSubspace B' c) + 1 :=
      (hcov ▸ coveringNumber_mono hM hunion).trans
        ((coveringNumber_union_le hM _ _).trans (Nat.add_le_add_left hle1 _))
    omega
  have hcov_high : coveringNumber M (A \ boxSubspace B' c) ≤ m + 1 :=
    hcov ▸ coveringNumber_mono hM Finset.sdiff_subset
  by_cases hcov_eq : coveringNumber M (A \ boxSubspace B' c) = m
  · exact hcard_le.trans (ih _ hcov_eq)
  · have hcov_succ : coveringNumber M (A \ boxSubspace B' c) = m + 1 := by omega
    have hemp : coveringDecompositions M (A \ boxSubspace B' c) m = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T' hT'
      obtain ⟨hT'fam, hT'sub⟩ := mem_coveringDecompositions_iff.mp hT'
      have hle : coveringNumber M (A \ boxSubspace B' c) ≤ m := by
        rw [coveringNumber_def]
        exact Nat.sInf_le ((hasCoveringNumberLe_iff M _ m).mpr ⟨T', hT'fam, hT'sub⟩)
      omega
    rw [hemp, Finset.card_empty] at hcard_le
    exact hcard_le.trans (Nat.zero_le _)

/-- If $\mathrm{coveringNumber}(M, A) = l$ ($d, l \ge 1$), then there are at most $(|M| l^d)^l$
length-$l$ $M$-covering decompositions of $A$. -/
theorem card_coveringDecompositions_le {d l : ℕ} {α : Fin d → Type*}
    (hd : 1 ≤ d) (hl : 1 ≤ l) [∀ i : Fin d, Fintype (α i)] [∀ i : Fin d, Nonempty (α i)]
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty) (A : Finset (∀ i : Fin d, α i))
    (hcov : coveringNumber M A = l) :
    (coveringDecompositions M A l).card ≤ (M.card * l ^ d) ^ l := by
  classical
  induction l generalizing A with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · simpa using card_coveringDecompositions_eq_one hcov
    · set m := m' + 1
      by_cases hcase1 : ∃ (C : Finset (Fin d)) (S : Finset (∀ i : Fin d, α i)),
          C.Nonempty ∧ IsBoxSubspace C S ∧
          m + 2 ≤ coveringNumber (lowerOrderFamily C) (A ∩ S)
      · obtain ⟨C, S, hC, hCS, hlow⟩ := hcase1
        obtain ⟨c, hc⟩ := hCS.nonempty
        let cand : Finset (Finset (∀ i : Fin d, α i)) := M.image fun B ↦ boxSubspace B c
        have hdecomp_sub : coveringDecompositions M A (m + 1) ⊆
            Finset.univ.biUnion fun r : Fin (m + 1) ↦
              cand.biUnion fun S' ↦
                (coveringDecompositions M A (m + 1)).filter fun T ↦ T r = S' := by
          intro T hT
          obtain ⟨hTfam, hTsub⟩ := mem_coveringDecompositions_iff.mp hT
          have hTcov_int : ∀ x ∈ A ∩ S, ∃ s : Fin (m + 1), x ∈ T s := fun x hx ↦
            hTsub x (Finset.mem_inter.mp hx).1
          obtain ⟨r, hr⟩ := exists_superset_in_cover hC hCS Finset.inter_subset_right hlow hTfam
            hTcov_int (by omega : m < m + 1)
          obtain ⟨B, hBM, hBT⟩ := (isFamilySubspace_iff M (T r)).mp (hTfam r)
          have hS'cand : T r ∈ cand :=
            Finset.mem_image.mpr ⟨B, hBM, (hBT.eq_boxSubspace_of_mem (hr hc)).symm⟩
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
            Finset.mem_biUnion.mpr ⟨T r, hS'cand, Finset.mem_filter.mpr ⟨hT, rfl⟩⟩⟩
        have hstep1 : m + 1 ≤ (m + 1) ^ d :=
          (pow_one (m + 1)).symm.trans_le (Nat.pow_le_pow_right (by omega) hd)
        have hstep2 : (M.card * m ^ d) ^ m ≤ (M.card * (m + 1) ^ d) ^ m :=
          Nat.pow_le_pow_left
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) d)) m
        calc
          (coveringDecompositions M A (m + 1)).card
            ≤ ∑ r : Fin (m + 1), (cand.biUnion fun S' ↦
                (coveringDecompositions M A (m + 1)).filter fun T ↦ T r = S').card :=
              (Finset.card_le_card hdecomp_sub).trans Finset.card_biUnion_le
          _ ≤ ∑ _r : Fin (m + 1), M.card * (M.card * m ^ d) ^ m := by
              refine Finset.sum_le_sum fun r _ ↦ Finset.card_biUnion_le.trans ?_
              have hcand_le :
                  ∑ S' ∈ cand, ((coveringDecompositions M A (m + 1)).filter
                    fun T ↦ T r = S').card ≤
                  ∑ _S' ∈ cand, (M.card * m ^ d) ^ m := by
                refine Finset.sum_le_sum fun S' hS' ↦ ?_
                obtain ⟨B', hB'M, rfl⟩ := Finset.mem_image.mp hS'
                exact card_filter_coveringDecompositions_le hM hcov (ih (by omega))
                  (by omega) r hB'M c
              refine hcand_le.trans ?_
              rw [Finset.sum_const, Nat.nsmul_eq_mul]
              exact Nat.mul_le_mul_right _ Finset.card_image_le
          _ = (m + 1) * M.card * (M.card * m ^ d) ^ m := by simp [mul_assoc]
          _ ≤ (m + 1) ^ d * M.card * (M.card * (m + 1) ^ d) ^ m :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hstep1) hstep2
          _ = (M.card * (m + 1) ^ d) * (M.card * (m + 1) ^ d) ^ m := by ring
          _ = (M.card * (m + 1) ^ d) ^ (m + 1) := (pow_succ' _ m).symm
      · push Not at hcase1
        refine card_coveringDecompositions_case2 hd (by omega) hM hcov ?_
        intro B _ C hC _ S hCS
        have hlt := hcase1 C S hC hCS
        omega

end CoveringDecompositions

/-! ### Diagonal Lattice Subsets (Example 2.6) -/

section DiagonalLatticeSubset

private def diagPoint {d : ℕ} {n : Fin d → ℕ} {l : ℕ} (hl : ∀ i, l ≤ n i)
    (k : Fin l) : ∀ i : Fin d, Fin (n i) :=
  fun i ↦ ⟨k.1, lt_of_lt_of_le k.2 (hl i)⟩

/-- The diagonal lattice subset $\{(k, \dots, k) : k \in \mathrm{Fin}\ l\}$ inside
$\prod_{i : \mathrm{Fin}\ d} \mathrm{Fin}\ (n\ i)$. -/
@[expose] def diagonalLatticeSubset (d : ℕ) (n : Fin d → ℕ) (l : ℕ) (hl : ∀ i, l ≤ n i) :
    Finset (∀ i : Fin d, Fin (n i)) :=
  Finset.univ.image fun k : Fin l ↦ fun i : Fin d ↦ ⟨k.1, lt_of_lt_of_le k.2 (hl i)⟩

/-- Definitional unfolding of `diagonalLatticeSubset`. -/
lemma diagonalLatticeSubset_def (d : ℕ) (n : Fin d → ℕ) (l : ℕ) (hl : ∀ i, l ≤ n i) :
    diagonalLatticeSubset d n l hl =
      Finset.univ.image fun k : Fin l ↦ fun i : Fin d ↦ ⟨k.1, lt_of_lt_of_le k.2 (hl i)⟩ := rfl

@[simp, grind =]
lemma mem_diagonalLatticeSubset_iff {d : ℕ} {n : Fin d → ℕ} {l : ℕ} {hl : ∀ i, l ≤ n i}
    {x : ∀ i : Fin d, Fin (n i)} :
    x ∈ diagonalLatticeSubset d n l hl ↔
      ∃ k : Fin l, (fun i : Fin d ↦ (⟨k.1, lt_of_lt_of_le k.2 (hl i)⟩ : Fin (n i))) = x := by
  simp [diagonalLatticeSubset_def]

private lemma diagPoint_injective {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ} {l : ℕ}
    (hl : ∀ i, l ≤ n i) :
    Function.Injective (diagPoint hl) := by
  intro k₁ k₂ hEq
  have h0 : (diagPoint hl k₁ ⟨0, hd⟩).1 = (diagPoint hl k₂ ⟨0, hd⟩).1 :=
    congr_arg Fin.val (congr_fun hEq ⟨0, hd⟩)
  exact Fin.ext h0

private lemma not_both_diagPoint_mem_isFamilySubspace {d : ℕ} {n : Fin d → ℕ} {l : ℕ}
    (hl : ∀ i, l ≤ n i) {M : Finset (Finset (Fin d))} (huniv : Finset.univ ∉ M)
    {S : Finset (∀ i : Fin d, Fin (n i))} (hS : IsFamilySubspace M S)
    {k₁ k₂ : Fin l} (hk₁ : diagPoint hl k₁ ∈ S) (hk₂ : diagPoint hl k₂ ∈ S) :
    k₁ = k₂ := by
  obtain ⟨B, hBM, hBS⟩ := (isFamilySubspace_iff M S).mp hS
  have hBne : B ≠ Finset.univ := fun hEq ↦ huniv (hEq ▸ hBM)
  have hex : ∃ i, i ∉ B := by
    by_contra h
    push Not at h
    exact hBne (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨i, hi⟩ := hex
  have hval : (diagPoint hl k₁ i).1 = (diagPoint hl k₂ i).1 :=
    congr_arg Fin.val
      ((isCoordConstantOn_iff B S).mp ((isBoxSubspace_iff B S).mp hBS).1 _ hk₁ _ hk₂ i hi)
  exact Fin.ext hval

/-- For $d \ge 1$ and any nonempty family $M$ not containing $\mathrm{univ}$, the diagonal lattice
subset of size $l$ has $M$-covering number equal to $l$. -/
theorem coveringNumber_diagonalLatticeSubset {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ}
    {l : ℕ} (_hl1 : 1 ≤ l) (hl : ∀ i, l ≤ n i)
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty) (huniv : Finset.univ ∉ M) :
    coveringNumber M (diagonalLatticeSubset d n l hl) = l := by
  have hcard : (diagonalLatticeSubset d n l hl).card = l := by
    rw [diagonalLatticeSubset_def]
    change (Finset.univ.image (diagPoint hl)).card = l
    rw [Finset.card_image_of_injective _ (diagPoint_injective hd hl),
      Finset.card_univ, Fintype.card_fin]
  apply le_antisymm ((coveringNumber_le_card hM _).trans (le_of_eq hcard))
  rw [le_coveringNumber_iff hM]
  intro m hm
  obtain ⟨S, hS, hcov⟩ := (hasCoveringNumberLe_iff M _ m).mp hm
  have hex : ∀ k : Fin l, ∃ r : Fin m, diagPoint hl k ∈ S r := fun k ↦
    hcov (diagPoint hl k) (mem_diagonalLatticeSubset_iff.mpr ⟨k, rfl⟩)
  choose f hf using hex
  have hinj : Function.Injective f := fun k₁ k₂ hEq ↦
    not_both_diagPoint_mem_isFamilySubspace hl huniv (hS (f k₁)) (hf k₁) (hEq ▸ hf k₂)
  simpa using Fintype.card_le_of_injective f hinj

/-- When every fiber has size at least $2$ (in particular whenever $l \ge 2$), the diagonal lattice
subset of size $l$ has exactly $l! |M|^l$ length-$l$ $M$-covering decompositions. -/
theorem card_coveringDecompositions_diagonalLatticeSubset {d : ℕ} (hd : 1 ≤ d)
    {n : Fin d → ℕ} {l : ℕ} (hl1 : 1 ≤ l) (hl : ∀ i, l ≤ n i) (hn2 : ∀ i, 2 ≤ n i)
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty) (huniv : Finset.univ ∉ M) :
    (coveringDecompositions M (diagonalLatticeSubset d n l hl) l).card =
      Nat.factorial l * M.card ^ l := by
  classical
  set D := diagonalLatticeSubset d n l hl
  have hcovD : coveringNumber M D = l := coveringNumber_diagonalLatticeSubset hd hl1 hl hM huniv
  have hcard2 : ∀ i : Fin d, 2 ≤ Fintype.card (Fin (n i)) := fun i ↦ by
    rw [Fintype.card_fin]; exact hn2 i
  let build : Equiv.Perm (Fin l) × (Fin l → M) → Fin l → Finset (∀ i : Fin d, Fin (n i)) :=
    fun p r ↦ boxSubspace (p.2 r).1 (diagPoint hl (p.1 r))
  have hmem_build : ∀ p, build p ∈ coveringDecompositions M D l := by
    intro ⟨σ, B⟩
    refine mem_coveringDecompositions_iff.mpr ⟨fun r ↦ isFamilySubspace_boxSubspace (B r).2 _,
      fun x hx ↦ ?_⟩
    obtain ⟨k, rfl⟩ := mem_diagonalLatticeSubset_iff.mp hx
    refine ⟨σ.symm k, ?_⟩
    dsimp only [build]
    rw [σ.apply_symm_apply]
    exact self_mem_boxSubspace _ _
  have hinj_build : Function.Injective build := by
    intro ⟨σ₁, B₁⟩ ⟨σ₂, B₂⟩ hEq
    have hσ : σ₁ = σ₂ := by
      refine Equiv.ext fun r ↦ ?_
      have hmem : diagPoint hl (σ₁ r) ∈ build (σ₂, B₂) r := by
        rw [← congr_fun hEq r]
        exact self_mem_boxSubspace _ _
      exact not_both_diagPoint_mem_isFamilySubspace hl huniv
        (isFamilySubspace_boxSubspace (B₂ r).2 _) hmem (self_mem_boxSubspace _ _)
    subst hσ
    have hB : B₁ = B₂ := by
      funext r
      apply Subtype.ext
      exact ((boxSubspace_eq_iff hcard2).mp (congr_fun hEq r)).1
    exact Prod.ext rfl hB
  have hsurj_build : ∀ S ∈ coveringDecompositions M D l, ∃ p, build p = S := by
    intro S hS
    obtain ⟨hSfam, hSsub⟩ := mem_coveringDecompositions_iff.mp hS
    have hex_k : ∀ r : Fin l, ∃ k : Fin l, diagPoint hl k ∈ S r := by
      intro r
      rcases l with _ | m
      · omega
      · obtain ⟨x, hxD, hxr⟩ := nonempty_inter_of_mem_coveringDecompositions hcovD hS r
        obtain ⟨k, rfl⟩ := mem_diagonalLatticeSubset_iff.mp hxD
        exact ⟨k, hxr⟩
    choose f hf using hex_k
    have hfsurj : Function.Surjective f := by
      intro k
      obtain ⟨r, hkr⟩ := hSsub (diagPoint hl k) (mem_diagonalLatticeSubset_iff.mpr ⟨k, rfl⟩)
      exact ⟨r, not_both_diagPoint_mem_isFamilySubspace hl huniv (hSfam r) (hf r) hkr⟩
    have hfinj : Function.Injective f := (Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨hfsurj, rfl⟩ |>.1
    let σ : Equiv.Perm (Fin l) := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
    have hB_ex : ∀ r : Fin l, ∃ B ∈ M, S r = boxSubspace B (diagPoint hl (σ r)) := by
      intro r
      obtain ⟨B, hBM, hBS⟩ := (isFamilySubspace_iff M (S r)).mp (hSfam r)
      exact ⟨B, hBM, hBS.eq_boxSubspace_of_mem (hf r)⟩
    choose B hBM hBeq using hB_ex
    refine ⟨(σ, fun r ↦ ⟨B r, hBM r⟩), funext fun r ↦ ?_⟩
    exact (hBeq r).symm
  have heq_img : coveringDecompositions M D l = Finset.univ.image build := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨hsurj_build S, fun ⟨p, hp⟩ ↦ hp ▸ hmem_build p⟩
  rw [heq_img, Finset.card_image_of_injective _ hinj_build, Finset.card_univ]
  simp [Fintype.card_prod, Fintype.card_perm]

/-- For $l \ge 2$ and $\min_i n_i \ge l$, the diagonal lattice subset of size $l$ has exactly
$l! |M|^l$ length-$l$ $M$-covering decompositions. -/
theorem card_coveringDecompositions_diagonalLatticeSubset_of_two_le {d : ℕ} (hd : 1 ≤ d)
    {n : Fin d → ℕ} {l : ℕ} (hl2 : 2 ≤ l) (hl : ∀ i, l ≤ n i)
    {M : Finset (Finset (Fin d))} (hM : M.Nonempty) (huniv : Finset.univ ∉ M) :
    (coveringDecompositions M (diagonalLatticeSubset d n l hl) l).card =
      Nat.factorial l * M.card ^ l :=
  card_coveringDecompositions_diagonalLatticeSubset hd (by omega) hl (fun i ↦ hl2.trans (hl i))
    hM huniv

/-- Boundary witness for Example 2.6 (`arXiv:2311.03344v1`, Section 2): when `d = 2`, `l = 1`,
`n = ![1, 1]`, and `M = {{0}, {1}}`, every `B`-subspace collapses to the single point `(0, 0)`, so
the number of length-`1` decompositions is `1`, whereas `1! * |M|^1 = 2`. -/
theorem exists_counterexample_example_2_6_l_eq_one :
    ∃ (d l : ℕ) (n : Fin d → ℕ) (hl : ∀ i, l ≤ n i)
      (M : Finset (Finset (Fin d))) (_hM : M.Nonempty) (_huniv : Finset.univ ∉ M),
      1 ≤ d ∧ 1 ≤ l ∧
      (coveringDecompositions M (diagonalLatticeSubset d n l hl) l).card ≠
        Nat.factorial l * M.card ^ l := by
  let n : Fin 2 → ℕ := fun _ ↦ 1
  have hl : ∀ i : Fin 2, 1 ≤ n i := fun _ ↦ le_rfl
  let M : Finset (Finset (Fin 2)) := {({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))}
  have hM : M.Nonempty := ⟨{0}, by simp [M]⟩
  have huniv : (Finset.univ : Finset (Fin 2)) ∉ M := by decide
  refine ⟨2, 1, n, hl, M, hM, huniv, by omega, le_rfl, ?_⟩
  have hsub_u : coveringDecompositions M (diagonalLatticeSubset 2 n 1 hl) 1 ⊆
      {fun _ : Fin 1 ↦ (Finset.univ : Finset (∀ i : Fin 2, Fin (n i)))} := by
    intro S hS
    rw [Finset.mem_singleton]
    funext r
    rw [Subsingleton.elim r 0]
    ext x
    have hx0 : x = fun _ ↦ 0 := funext fun i ↦ by
      have : Subsingleton (Fin (n i)) := ⟨fun a b ↦ Fin.ext (by
        have ha := a.2; have hb := b.2; dsimp only [n] at ha hb; omega)⟩
      exact Subsingleton.elim (x i) 0
    subst hx0
    obtain ⟨_, hSsub⟩ := mem_coveringDecompositions_iff.mp hS
    have hmem0 : diagPoint hl (0 : Fin 1) ∈ diagonalLatticeSubset 2 n 1 hl :=
      mem_diagonalLatticeSubset_iff.mpr ⟨0, rfl⟩
    obtain ⟨s, hs⟩ := hSsub _ hmem0
    rw [Subsingleton.elim s 0] at hs
    have hdiag0 : diagPoint hl (0 : Fin 1) = fun _ ↦ 0 := funext fun _ ↦ rfl
    rw [hdiag0] at hs
    simp [hs]
  have hsub1 : (coveringDecompositions M (diagonalLatticeSubset 2 n 1 hl) 1).card ≤ 1 :=
    (Finset.card_le_card hsub_u).trans (by simp)
  have hMcard : M.card = 2 := by decide
  rw [hMcard]
  simp only [Nat.factorial_one, pow_one, one_mul]
  omega

end DiagonalLatticeSubset

end Papers.arxiv_2311_03344
