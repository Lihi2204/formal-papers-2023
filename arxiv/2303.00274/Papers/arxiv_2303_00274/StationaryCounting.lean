module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Wang, "Locally Optimal Eigenvectors of
   Regular Simplex Tensors", arXiv:2303.00274, https://arxiv.org/abs/2303.00274v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00274.StationaryPoints
public import Papers.arxiv_2303_00274.EvenThreeSpectrum
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stationary Point Counting and Projective Sign Equivalence

This module formalizes projective sign equivalence on `Fin n → ℝ` and the stationary-point
counting results of Section 4 in Lei Wang, *"Locally Optimal Eigenvectors of Regular Simplex
Tensors"* (`arXiv:2303.00274v1`):

- **Projective sign quotient**: `projSignSetoid`, `ProjectiveVec`, `toProjectiveVec`,
  `IsProjectiveStationary`, and the 2-to-1 fiber identity `two_mul_ncard_projectiveStationary`.
- **Odd-order count** (`\label{Theorem_structureofall}`(iii), `HOS_tri.tex:1104, 1255-1288`):
  finiteness and exact counts `2 ^ n - 2` (ordered vectors) and `2 ^ (n - 1) - 1` (up to sign)
  for odd `m ≥ 3` and `n ≥ 3`.
- **Even-order counts** (`\label{Theorem_structureofall}`(iv), `HOS_tri.tex:1106-1115,
  1291-1319`):
  - For `n = 3` and even `m ≥ 6`, exact finiteness and projective count `6` (raw count `12`).
  - For `m = 4` and `n ≥ 3` with `¬ (3 ∣ n)`, exact finiteness and projective count
    `(3 ^ (n - 1) - 1) / 2` (raw count `3 ^ (n - 1) - 1`).
- **Source discrepancies**:
  In `arXiv:2303.00274v1`, `\label{Theorem_structureofall}`(iv) (`HOS_tri.tex:1106-1115`) states
  `K_{m,n} = (3 ^ (n - 1) - 1) / 2` unconditionally for all `n ≥ 3` and even `m ≥ 4` (with `6`
  for `n = 3, m ≥ 6`). Two statement discrepancies occur when `3 ∣ n` or `m ≥ 6, n ≥ 4`:
  1. For `(n, m) = (6, 4)`, the projective stationary set (and hence the projective real
     E-eigenvector set of `regularSimplexTensor 4 W`) is infinite rather than `(3 ^ 5 - 1) / 2`
     (`infinite_projectiveStationary_six_four`,
     `infinite_zEigenpair_regularSimplexTensor_six_four`).
  2. For `(n, m) = (6, 6)`, the projective stationary set is finite (`finite_stationary_six_six`,
     `finite_projectiveStationary_six_six`) and has cardinality strictly greater than
     `(3 ^ 5 - 1) / 2 = 121` (`lt_ncard_projectiveStationary_six_six`).

## Main declarations

- `Papers.arxiv_2303_00274.projSignSetoid`, `Papers.arxiv_2303_00274.ProjectiveVec`,
  `Papers.arxiv_2303_00274.toProjectiveVec`, `Papers.arxiv_2303_00274.IsProjectiveStationary`
- `Papers.arxiv_2303_00274.two_mul_ncard_projectiveStationary`
- `Papers.arxiv_2303_00274.finite_stationary_of_odd`,
  `Papers.arxiv_2303_00274.ncard_stationary_of_odd`,
  `Papers.arxiv_2303_00274.finite_projectiveStationary_of_odd`,
  `Papers.arxiv_2303_00274.ncard_projectiveStationary_of_odd`
- `Papers.arxiv_2303_00274.finite_projectiveStationary_three_of_even_six_le`,
  `Papers.arxiv_2303_00274.ncard_projectiveStationary_three_of_even_six_le`
- `Papers.arxiv_2303_00274.finite_projectiveStationary_four_of_not_dvd`,
  `Papers.arxiv_2303_00274.ncard_projectiveStationary_four_of_not_dvd`
- `Papers.arxiv_2303_00274.infinite_projectiveStationary_six_four`,
  `Papers.arxiv_2303_00274.infinite_zEigenpair_regularSimplexTensor_six_four`
- `Papers.arxiv_2303_00274.finite_projectiveStationary_six_six`,
  `Papers.arxiv_2303_00274.lt_ncard_projectiveStationary_six_six`
-/

public section

namespace Papers.arxiv_2303_00274

open scoped Matrix Finset

/-! ### Projective Sign Equivalence and Projective Stationary Points -/

/-- Sign equivalence on `Fin n → ℝ`, identifying `u` and `v` when `u = v` or `u = -v`. -/
def projSignSetoid (n : ℕ) : Setoid (Fin n → ℝ) where
  r u v := u = v ∨ u = -v
  iseqv := {
    refl := fun _ ↦ Or.inl rfl
    symm := by
      intro u v h; rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (neg_neg v).symm
    trans := by
      intro u v w huv hvw; rcases huv with rfl | rfl <;> rcases hvw with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (neg_neg w)]
  }

/-- Two vectors are related by `projSignSetoid n` if and only if they are equal or opposite. -/
@[simp]
theorem projSignSetoid_rel_iff {n : ℕ} (u v : Fin n → ℝ) :
    (projSignSetoid n).r u v ↔ u = v ∨ u = -v := by rfl

/-- Quotient of `Fin n → ℝ` by global sign `u ~ ±u`. -/
abbrev ProjectiveVec (n : ℕ) : Type := Quotient (projSignSetoid n)

/-- Canonical projection from `Fin n → ℝ` onto `ProjectiveVec n`. -/
def toProjectiveVec {n : ℕ} (u : Fin n → ℝ) : ProjectiveVec n :=
  Quotient.mk (projSignSetoid n) u

/-- Definitional unfolding of `toProjectiveVec` as `Quotient.mk`. -/
theorem toProjectiveVec_def {n : ℕ} (u : Fin n → ℝ) :
    toProjectiveVec u = Quotient.mk (projSignSetoid n) u := by rfl

/-- Equality of projective sign classes holds if and only if the representatives agree up to
global sign. -/
theorem toProjectiveVec_eq_iff {n : ℕ} {u v : Fin n → ℝ} :
    toProjectiveVec u = toProjectiveVec v ↔ u = v ∨ u = -v := by
  rw [toProjectiveVec_def, toProjectiveVec_def, Quotient.eq]; rfl

/-- Negating a vector preserves its projective sign class. -/
@[simp]
theorem toProjectiveVec_neg {n : ℕ} (u : Fin n → ℝ) :
    toProjectiveVec (-u) = toProjectiveVec u :=
  toProjectiveVec_eq_iff.mpr (Or.inr rfl)

/-- Every projective sign class admits a vector representative. -/
theorem toProjectiveVec_surjective (n : ℕ) : Function.Surjective (@toProjectiveVec n) :=
  Quotient.exists_rep

/-- Projective stationarity of a sign class `q : ProjectiveVec n` for order `m`, lifted from
first-order KKT stationarity of either sign representative. -/
def IsProjectiveStationary (m : ℕ) {n : ℕ} : ProjectiveVec n → Prop :=
  Quotient.lift (fun u : Fin n → ℝ ↦
    IsReformulatedStationary m u ∨ IsReformulatedStationary m (-u))
    (by rintro u v (rfl | rfl); exacts [rfl, by simp [neg_neg, or_comm]])

/-- Projective stationarity of `toProjectiveVec u` holds iff `u` or `-u` is stationary. -/
theorem isProjectiveStationary_mk_iff_or (m : ℕ) {n : ℕ} (u : Fin n → ℝ) :
    IsProjectiveStationary m (toProjectiveVec u) ↔
      IsReformulatedStationary m u ∨ IsReformulatedStationary m (-u) := by rfl

/-- For `1 ≤ m`, `toProjectiveVec u` is projectively stationary iff `u` is stationary. -/
@[simp]
theorem isProjectiveStationary_mk_iff {m n : ℕ} (hm : 1 ≤ m) (u : Fin n → ℝ) :
    IsProjectiveStationary m (toProjectiveVec u) ↔ IsReformulatedStationary m u := by
  rw [isProjectiveStationary_mk_iff_or]
  exact ⟨fun h ↦ h.elim id fun hneg ↦ by simpa using hneg.neg hm, Or.inl⟩

private lemma ne_neg_self_of_isReformulatedStationary {m n : ℕ} {u : Fin n → ℝ}
    (hu : IsReformulatedStationary m u) : u ≠ -u := by
  obtain ⟨α, β, hkkt⟩ := (isReformulatedStationary_iff m u).mp hu
  have huF := ((isReformulatedKKT_iff m u α β).mp hkkt).1
  intro heq
  have hzero : ∀ i : Fin n, u i = 0 := fun i ↦ by
    have hi := congrFun heq i; simp only [Pi.neg_apply] at hi; linarith
  linarith [(mem_reformulatedFeasibleSet_iff.mp huF).1,
    show u ⬝ᵥ u = 0 by simp [dotProduct, hzero]]

private lemma projectiveStationary_eq_image {m n : ℕ} (hm : 1 ≤ m) :
    {q : ProjectiveVec n | IsProjectiveStationary m q} =
      toProjectiveVec '' {u : Fin n → ℝ | IsReformulatedStationary m u} := by
  ext q; obtain ⟨u, rfl⟩ := toProjectiveVec_surjective n q
  simp only [Set.mem_ofPred_eq, isProjectiveStationary_mk_iff hm, Set.mem_image]
  refine ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨v, hv, hvu⟩ ↦ ?_⟩
  rcases toProjectiveVec_eq_iff.mp hvu.symm with rfl | rfl
  exacts [hv, hv.neg hm]

/-- For `1 ≤ m`, the projective stationary set is finite if and only if the raw stationary set is
finite. -/
theorem finite_projectiveStationary_iff {m n : ℕ} (hm : 1 ≤ m) :
    {q : ProjectiveVec n | IsProjectiveStationary m q}.Finite ↔
      {u : Fin n → ℝ | IsReformulatedStationary m u}.Finite := by
  rw [projectiveStationary_eq_image hm]
  refine ⟨fun hfin ↦ ?_, fun hfin ↦ hfin.image toProjectiveVec⟩
  let fam : ProjectiveVec n → Set (Fin n → ℝ) := fun q ↦ {w | toProjectiveVec w = q}
  refine (hfin.biUnion (t := fam) fun q _ ↦ ?_).subset fun u hu ↦
    Set.mem_biUnion (t := fam) ⟨u, hu, rfl⟩ rfl
  obtain ⟨v, rfl⟩ := toProjectiveVec_surjective n q
  exact ({v, -v} : Set (Fin n → ℝ)).toFinite.subset fun u hu ↦
    by simpa [fam, toProjectiveVec_eq_iff] using hu

/-- Every projective stationary class for `1 ≤ m` has exactly two opposite unit-norm vector
representatives, so twice the projective count equals the raw stationary count. -/
theorem two_mul_ncard_projectiveStationary {m n : ℕ} (hm : 1 ≤ m)
    (hfin : {u : Fin n → ℝ | IsReformulatedStationary m u}.Finite) :
    2 * Set.ncard {q : ProjectiveVec n | IsProjectiveStationary m q} =
      Set.ncard {u : Fin n → ℝ | IsReformulatedStationary m u} := by
  classical
  let F : Finset (Fin n → ℝ) := hfin.toFinset
  have hQ_eq : {q : ProjectiveVec n | IsProjectiveStationary m q} =
      ((F.image toProjectiveVec : Finset (ProjectiveVec n)) : Set (ProjectiveVec n)) := by
    rw [projectiveStationary_eq_image hm, Finset.coe_image, Set.Finite.coe_toFinset]
  rw [hQ_eq, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card _ hfin,
    Finset.card_eq_sum_card_image toProjectiveVec F]
  have hfiber : ∀ q ∈ F.image toProjectiveVec,
      (F.filter fun u ↦ toProjectiveVec u = q).card = 2 := by
    intro q hq
    obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp hq
    have hu_stat : IsReformulatedStationary m u := hfin.mem_toFinset.mp huF
    have hfilt : F.filter (fun w ↦ toProjectiveVec w = toProjectiveVec u) = {u, -u} := by
      ext w
      rw [Finset.mem_filter, hfin.mem_toFinset, Set.mem_ofPred_eq, toProjectiveVec_eq_iff,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ h.2, ?_⟩
      rintro (rfl | rfl)
      exacts [⟨hu_stat, Or.inl rfl⟩, ⟨hu_stat.neg hm, Or.inr rfl⟩]
    rw [hfilt]
    exact Finset.card_pair (ne_neg_self_of_isReformulatedStationary hu_stat)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Two-Valued Subset Parameterization and Odd-Order Counting -/

private noncomputable def twoValSubsetVec (n : ℕ) (A : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ A then twoValPos n A.card else twoValNeg n A.card

private def nonTrivSubsets (n : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Finset (Fin n))).erase ∅).erase Finset.univ

private lemma mem_nonTrivSubsets_iff {n : ℕ} {A : Finset (Fin n)} :
    A ∈ nonTrivSubsets n ↔ A.Nonempty ∧ A ≠ Finset.univ := by
  simp [nonTrivSubsets, Finset.nonempty_iff_ne_empty, and_comm]

private lemma card_bounds_of_mem_nonTrivSubsets {n : ℕ} {A : Finset (Fin n)}
    (hA : A ∈ nonTrivSubsets n) : 1 ≤ A.card ∧ A.card < n := by
  obtain ⟨hne, hne_univ⟩ := mem_nonTrivSubsets_iff.mp hA
  refine ⟨Finset.card_pos.mpr hne, lt_of_le_of_ne ?_ fun hcard ↦ hne_univ ?_⟩
  · simpa using Finset.card_le_univ A
  · exact Finset.eq_univ_of_card A (by simpa using hcard)

private lemma card_nonTrivSubsets {n : ℕ} (hn : 1 ≤ n) :
    (nonTrivSubsets n).card = 2 ^ n - 2 := by
  have huniv_ne : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hmem1 : (Finset.univ : Finset (Fin n)) ∈
      (Finset.univ : Finset (Finset (Fin n))).erase ∅ :=
    Finset.mem_erase.mpr ⟨huniv_ne, Finset.mem_univ _⟩
  rw [nonTrivSubsets, Finset.card_erase_of_mem hmem1,
    Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]
  omega

private lemma twoValSubsetVec_injOn (n : ℕ) :
    Set.InjOn (twoValSubsetVec n) (nonTrivSubsets n : Set (Finset (Fin n))) := by
  have hrec : ∀ {A : Finset (Fin n)}, A ∈ nonTrivSubsets n →
      {i : Fin n | 0 < twoValSubsetVec n A i} = (A : Set (Fin n)) := fun {A} hA ↦ by
    obtain ⟨hk1, hkn⟩ := card_bounds_of_mem_nonTrivSubsets hA
    ext i; rw [Set.mem_ofPred_eq, Finset.mem_coe, twoValSubsetVec]
    by_cases hi : i ∈ A
    · simp [hi, twoValPos_pos hk1 hkn]
    · simp [hi, not_lt.mpr (twoValNeg_neg hk1 hkn).le]
  intro A hA B hB hAB
  rw [← Finset.coe_inj, ← hrec hA, ← hrec hB, hAB]

private lemma card_filter_lt_fin {n k : ℕ} (hkn : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ j.1 < k)).card = k := by
  have heq : Finset.univ.filter (fun j : Fin n ↦ j.1 < k) =
      (Finset.univ : Finset (Fin k)).image (Fin.castLE hkn) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hkn), Finset.card_fin]

private lemma exists_perm_twoValSubsetVec {n : ℕ} {A : Finset (Fin n)}
    (hA : A ∈ nonTrivSubsets n) :
    ∃ π : Equiv.Perm (Fin n),
      twoValSubsetVec n A =
        π.permMatrix ℝ *ᵥ twoBlockVec n A.card (twoValPos n A.card) (twoValNeg n A.card) := by
  classical
  obtain ⟨_, hkn⟩ := card_bounds_of_mem_nonTrivSubsets hA
  let B : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < A.card)
  have hcardB : B.card = A.card := card_filter_lt_fin hkn.le
  have hcardC : (Aᶜ : Finset (Fin n)).card = (Bᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Finset.card_compl, hcardB]
  let e₁ : A ≃ B := A.equivOfCardEq hcardB.symm
  let e₂ : (Aᶜ : Finset (Fin n)) ≃ (Bᶜ : Finset (Fin n)) := Aᶜ.equivOfCardEq hcardC
  let π : Equiv.Perm (Fin n) := {
    toFun := fun i ↦ if hi : i ∈ A then (e₁ ⟨i, hi⟩).1 else (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).1
    invFun := fun j ↦
      if hj : j ∈ B then (e₁.symm ⟨j, hj⟩).1 else (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
    left_inv := fun i ↦ by
      by_cases hi : i ∈ A
      · simp [hi, (e₁ ⟨i, hi⟩).2]
      · simp [hi, Finset.mem_compl.mp (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).2]
    right_inv := fun j ↦ by
      by_cases hj : j ∈ B
      · simp [hj, (e₁.symm ⟨j, hj⟩).2]
      · simp [hj, Finset.mem_compl.mp (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩).2]
  }
  refine ⟨π, ?_⟩
  ext i
  rw [Matrix.permMatrix_mulVec, Function.comp_apply, twoBlockVec_apply, twoValSubsetVec]
  by_cases hi : i ∈ A
  · have hB : π i ∈ B := by simp [π, hi]
    simp [hi, (Finset.mem_filter.mp hB).2]
  · have hB : π i ∉ B := by
      simpa [π, hi] using Finset.mem_compl.mp (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).2
    have hlt : ¬ ((π i).1 < A.card) := fun h ↦ hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [hi, hlt]

private noncomputable def twoValSet (n : ℕ) : Set (Fin n → ℝ) :=
  twoValSubsetVec n '' (nonTrivSubsets n : Set (Finset (Fin n)))

private lemma finite_twoValSet (n : ℕ) : (twoValSet n).Finite :=
  (nonTrivSubsets n).finite_toSet.image (twoValSubsetVec n)

private lemma ncard_twoValSet {n : ℕ} (hn : 1 ≤ n) : (twoValSet n).ncard = 2 ^ n - 2 := by
  rw [twoValSet, (twoValSubsetVec_injOn n).ncard_image, Set.ncard_coe_finset,
    card_nonTrivSubsets hn]

private lemma mem_twoValSet_iff {n : ℕ} {u : Fin n → ℝ} :
    u ∈ twoValSet n ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ ∃ π : Equiv.Perm (Fin n),
        u = π.permMatrix ℝ *ᵥ twoBlockVec n k (twoValPos n k) (twoValNeg n k) := by
  rw [twoValSet, Set.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨hk1, hkn⟩ := card_bounds_of_mem_nonTrivSubsets hA
    obtain ⟨π, hπ⟩ := exists_perm_twoValSubsetVec hA
    exact ⟨A.card, hk1, by omega, π, hπ⟩
  · rintro ⟨k, hk1, hkn1, π, rfl⟩
    have hkn : k < n := by omega
    let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (π i).1 < k)
    have hcardA : A.card = k := by
      have heq : A = (Finset.univ.filter (fun j : Fin n ↦ j.1 < k)).map π.symm.toEmbedding := by
        ext i; simp [A]
      rw [heq, Finset.card_map, card_filter_lt_fin hkn.le]
    have hA_mem : A ∈ nonTrivSubsets n := by
      rw [mem_nonTrivSubsets_iff]
      refine ⟨Finset.card_pos.mp (by omega), fun huniv ↦ ?_⟩
      have : A.card = n := by rw [huniv, Finset.card_fin]
      omega
    refine ⟨A, hA_mem, ?_⟩
    ext i
    rw [twoValSubsetVec, hcardA, Matrix.permMatrix_mulVec, Function.comp_apply, twoBlockVec_apply]
    simp [A]

private lemma twoValSet_mem_stationary (m : ℕ) {n : ℕ} {u : Fin n → ℝ} (hu : u ∈ twoValSet n) :
    IsReformulatedStationary m u := by
  obtain ⟨k, hk1, _, π, rfl⟩ := mem_twoValSet_iff.mp hu
  exact isReformulatedStationary_permMatrix_twoBlockVec m hk1 (by omega) π

private lemma twoValSet_entry_ne_zero {n : ℕ} {u : Fin n → ℝ} (hu : u ∈ twoValSet n)
    (i : Fin n) : u i ≠ 0 := by
  obtain ⟨A, hA, rfl⟩ := hu
  obtain ⟨hk1, hkn⟩ := card_bounds_of_mem_nonTrivSubsets hA
  rw [twoValSubsetVec]; split_ifs
  exacts [(twoValPos_pos hk1 hkn).ne', (twoValNeg_neg hk1 hkn).ne]

private lemma ncard_range_of_mem_twoValSet {n : ℕ} {u : Fin n → ℝ} (hu : u ∈ twoValSet n) :
    (Set.range u).ncard = 2 := by
  obtain ⟨A, hA, rfl⟩ := hu
  obtain ⟨hk1, hkn⟩ := card_bounds_of_mem_nonTrivSubsets hA
  obtain ⟨⟨i₁, hi₁⟩, hne_univ⟩ := mem_nonTrivSubsets_iff.mp hA
  obtain ⟨i₂, hi₂⟩ : ∃ i₂ : Fin n, i₂ ∉ A := by
    by_contra! hall; exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  have hrng : Set.range (twoValSubsetVec n A) = {twoValPos n A.card, twoValNeg n A.card} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, twoValSubsetVec]
    exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi]; split_ifs <;> simp,
      fun h ↦ h.elim (fun hx ↦ ⟨i₁, by simp [hi₁, hx]⟩) (fun hx ↦ ⟨i₂, by simp [hi₂, hx]⟩)⟩
  rw [hrng]
  exact Set.ncard_pair (twoValNeg_lt_twoValPos hk1 hkn).ne'

/-- For odd `m ≥ 3`, the set of stationary vectors in `Fin n → ℝ` is finite. -/
theorem finite_stationary_of_odd {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    {u : Fin n → ℝ | IsReformulatedStationary m u}.Finite :=
  (finite_twoValSet n).subset fun _ hu ↦
    mem_twoValSet_iff.mpr ((isReformulatedStationary_iff_exists_twoBlockVec_of_odd hm hodd).mp hu)

/-- For odd `m ≥ 3` and `n ≥ 3`, there are `2 ^ n - 2` raw stationary vectors in `Fin n → ℝ`. -/
theorem ncard_stationary_of_odd {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hn : 3 ≤ n) :
    Set.ncard {u : Fin n → ℝ | IsReformulatedStationary m u} = 2 ^ n - 2 := by
  have heq : {u : Fin n → ℝ | IsReformulatedStationary m u} = twoValSet n := by
    ext u; rw [Set.mem_ofPred_eq, mem_twoValSet_iff,
      isReformulatedStationary_iff_exists_twoBlockVec_of_odd hm hodd]
  rw [heq, ncard_twoValSet (by omega)]

/-- For odd `m ≥ 3`, the set of projective stationary classes in `ProjectiveVec n` is finite. -/
theorem finite_projectiveStationary_of_odd {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    {q : ProjectiveVec n | IsProjectiveStationary m q}.Finite :=
  (finite_projectiveStationary_iff (by omega)).mpr (finite_stationary_of_odd hm hodd)

/-- For odd `m ≥ 3` and `n ≥ 3`, the number of projective stationary classes in `ProjectiveVec n`
equals `2 ^ (n - 1) - 1`. -/
theorem ncard_projectiveStationary_of_odd {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hn : 3 ≤ n) :
    Set.ncard {q : ProjectiveVec n | IsProjectiveStationary m q} = 2 ^ (n - 1) - 1 := by
  have hmul := two_mul_ncard_projectiveStationary (n := n) (by omega : 1 ≤ m)
    (finite_stationary_of_odd hm hodd)
  rw [ncard_stationary_of_odd hm hodd hn] at hmul
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-! ### Even-Order Stationary Count for `n = 3` and `m ≥ 6` -/

private noncomputable def threeAntisymVec : Fin 3 → ℝ :=
  threeBlockVec 3 1 1 (1 / Real.sqrt 2) 0 (-1 / Real.sqrt 2)

private lemma threeAntisymVec_zero : threeAntisymVec 0 = 1 / Real.sqrt 2 := by
  simp [threeAntisymVec, threeBlockVec_apply]

private lemma threeAntisymVec_one : threeAntisymVec 1 = 0 := by
  simp [threeAntisymVec, threeBlockVec_apply]

private lemma threeAntisymVec_two : threeAntisymVec 2 = -(1 / Real.sqrt 2) := by
  rw [threeAntisymVec, threeBlockVec_apply]; norm_num; ring

private noncomputable def threeValThreeSet : Set (Fin 3 → ℝ) :=
  Set.range (fun π : Equiv.Perm (Fin 3) ↦ π.permMatrix ℝ *ᵥ threeAntisymVec)

private lemma isReformulatedStationary_threeAntisymVec {m : ℕ} (hm_even : Even m) (hm : 2 ≤ m) :
    IsReformulatedStationary m threeAntisymVec := by
  let r : ℝ := 1 / Real.sqrt 2
  have hr2 : r ^ 2 = 1 / 2 := by dsimp [r]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  refine (isReformulatedStationary_iff m threeAntisymVec).mpr ⟨r ^ (m - 2), 0, ?_⟩
  rw [isReformulatedKKT_iff, mem_reformulatedFeasibleSet_iff]
  refine ⟨⟨?_, ?_⟩, fun i ↦ ?_⟩
  · rw [dotProduct, Fin.sum_univ_three, threeAntisymVec_zero, threeAntisymVec_one,
      threeAntisymVec_two]
    linear_combination 2 * hr2
  · rw [dotProduct, Fin.sum_univ_three, threeAntisymVec_zero, threeAntisymVec_one,
      threeAntisymVec_two, onesVec_apply, onesVec_apply, onesVec_apply]; ring
  · have hodd1 : Odd (m - 1) := by obtain ⟨t, rfl⟩ := hm_even; exact ⟨t - 1, by omega⟩
    have hm1 : m - 1 = (m - 2) + 1 := by omega
    fin_cases i <;> dsimp
    · rw [threeAntisymVec_zero, hm1, pow_succ]; ring
    · rw [threeAntisymVec_one, zero_pow (by omega : m - 1 ≠ 0)]; ring
    · rw [threeAntisymVec_two, hodd1.neg_pow, hm1, pow_succ]; ring

private lemma ncard_threeValThreeSet : threeValThreeSet.ncard = 6 := by
  have hinj : Function.Injective threeAntisymVec := by
    have hr_pos : 0 < (1 : ℝ) / Real.sqrt 2 := by positivity
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | rfl
      | exfalso
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          threeAntisymVec_zero, threeAntisymVec_one, threeAntisymVec_two] at hij
        linarith
  rw [threeValThreeSet, Set.ncard_range_of_injective]
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  · intro π₁ π₂ h
    ext i
    have hi : (π₁.permMatrix ℝ *ᵥ threeAntisymVec) i = (π₂.permMatrix ℝ *ᵥ threeAntisymVec) i :=
      congrFun h i
    rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec, Function.comp_apply,
      Function.comp_apply] at hi
    exact congrArg Fin.val (hinj hi)

private lemma eq_union_stationary_three_of_even_six_le {m : ℕ} (hm_even : Even m) (hm : 6 ≤ m) :
    {u : Fin 3 → ℝ | IsReformulatedStationary m u} = twoValSet 3 ∪ threeValThreeSet := by
  ext u; rw [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · intro hu
    rcases isReformulatedStationary_even_structure (by omega) hm_even hu with
      h2 | ⟨p, q, s, hp, hq, hs, hpqs, c, d, e, hed, hdc, π, hu_eq⟩
    · exact Or.inl (mem_twoValSet_iff.mpr h2)
    · have hp1 : p = 1 := by omega
      have hq1 : q = 1 := by omega
      subst hp1 hq1
      obtain ⟨α, β, hkkt⟩ := (isReformulatedStationary_iff m u).mp hu
      rw [hu_eq] at hkkt
      have hnm : ((3 : ℕ), m) ≠ (3, 4) := fun h ↦ by injection h with _ hm4; omega
      obtain ⟨rfl, rfl, rfl, -, -⟩ :=
        threeBlockVec_one_q_one_eq_zero_symm hm_even (by omega) (le_refl 1) rfl hnm hed hdc hkkt
      exact Or.inr ⟨π, hu_eq.symm⟩
  · rintro (hu2 | ⟨π, rfl⟩)
    · exact twoValSet_mem_stationary m hu2
    · exact (isReformulatedStationary_permMatrix_mulVec_iff m π threeAntisymVec).mpr
        (isReformulatedStationary_threeAntisymVec hm_even (by omega))

/-- For even `m ≥ 6`, the set of raw stationary vectors in `Fin 3 → ℝ` is finite. -/
theorem finite_stationary_three_of_even_six_le {m : ℕ} (hm_even : Even m) (hm : 6 ≤ m) :
    {u : Fin 3 → ℝ | IsReformulatedStationary m u}.Finite := by
  rw [eq_union_stationary_three_of_even_six_le hm_even hm]
  exact (finite_twoValSet 3).union (Set.finite_range _)

/-- For even `m ≥ 6`, there are exactly `12` raw stationary vectors in `Fin 3 → ℝ`. -/
theorem ncard_stationary_three_of_even_six_le {m : ℕ} (hm_even : Even m) (hm : 6 ≤ m) :
    Set.ncard {u : Fin 3 → ℝ | IsReformulatedStationary m u} = 12 := by
  have hfin3 : threeValThreeSet.Finite := Set.finite_range _
  rw [eq_union_stationary_three_of_even_six_le hm_even hm,
    Set.ncard_union_eq _ (finite_twoValSet 3) hfin3,
    ncard_twoValSet (by omega), ncard_threeValThreeSet]
  · norm_num
  · rw [Set.disjoint_left]
    rintro u hu2 ⟨π, rfl⟩
    have h0 : (π.permMatrix ℝ *ᵥ threeAntisymVec) (π.symm 1) = 0 := by
      rw [Matrix.permMatrix_mulVec, Function.comp_apply, Equiv.apply_symm_apply]
      exact threeAntisymVec_one
    exact twoValSet_entry_ne_zero hu2 (π.symm 1) h0

/-- For even `m ≥ 6`, the set of projective stationary classes in `ProjectiveVec 3` is finite. -/
theorem finite_projectiveStationary_three_of_even_six_le {m : ℕ} (hm_even : Even m) (hm : 6 ≤ m) :
    {q : ProjectiveVec 3 | IsProjectiveStationary m q}.Finite :=
  (finite_projectiveStationary_iff (by omega)).mpr
    (finite_stationary_three_of_even_six_le hm_even hm)

/-- For even `m ≥ 6`, there are exactly `6` projective stationary classes in `ProjectiveVec 3`. -/
theorem ncard_projectiveStationary_three_of_even_six_le {m : ℕ} (hm_even : Even m) (hm : 6 ≤ m) :
    Set.ncard {q : ProjectiveVec 3 | IsProjectiveStationary m q} = 6 := by
  have hmul := two_mul_ncard_projectiveStationary (n := 3) (by omega : 1 ≤ m)
    (finite_stationary_three_of_even_six_le hm_even hm)
  rw [ncard_stationary_three_of_even_six_le hm_even hm] at hmul
  omega

/-! ### Order-4 Stationary Count when `¬ (3 ∣ n)` -/

private def surjZeroColorings (n : ℕ) (hn : 1 ≤ n) : Finset (Fin n → Fin 3) :=
  (Finset.univ : Finset (Fin n → Fin 3)).filter fun f ↦
    f ⟨0, hn⟩ = 0 ∧ (∃ i, f i = 1) ∧ (∃ i, f i = 2)

private lemma card_surjZeroColorings {n : ℕ} (hn : 1 ≤ n) :
    (surjZeroColorings n hn).card = 3 ^ (n - 1) - (2 ^ n - 1) ∧ 2 ^ n - 1 ≤ 3 ^ (n - 1) := by
  let Z₀ : Finset (Fin n → Fin 3) := Finset.univ.filter (fun f ↦ f ⟨0, hn⟩ = 0)
  let A₂ : Finset (Fin n → Fin 3) := Z₀.filter (fun f ↦ ∀ i, f i ≠ 2)
  let A₁ : Finset (Fin n → Fin 3) := Z₀.filter (fun f ↦ ∀ i, f i ≠ 1)
  have hZ_card : Z₀.card = 3 ^ (n - 1) := by
    let emb : (Fin (n - 1) → Fin 3) → (Fin n → Fin 3) :=
      fun h i ↦ if hi : i.1 = 0 then 0 else h ⟨i.1 - 1, by omega⟩
    have hinj : Function.Injective emb := fun h₁ h₂ heq ↦ by
      ext j; have hj := congrFun heq ⟨j.1 + 1, by omega⟩
      simp only [emb, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel] at hj
      exact congrArg Fin.val hj
    have heq : Z₀ = Finset.univ.image emb := by
      ext f; simp only [Z₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hf0 ↦ ⟨fun j ↦ f ⟨j.1 + 1, by omega⟩, ?_⟩, fun ⟨h, hh⟩ ↦ by simp [← hh, emb]⟩
      ext i; by_cases hi : i.1 = 0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
        simp [emb, hi0, hf0]
      · simp [emb, hi, show (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i from
          Fin.ext (Nat.sub_add_cancel (by omega))]
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have htwo_card : ∀ c : Fin 3, c ≠ 0 →
      (Z₀.filter fun f ↦ ∀ i, f i = 0 ∨ f i = c).card = 2 ^ (n - 1) := fun c hc0 ↦ by
    let emb : (Fin (n - 1) → Bool) → (Fin n → Fin 3) :=
      fun h i ↦ if hi : i.1 = 0 then 0 else if h ⟨i.1 - 1, by omega⟩ then c else 0
    have hinj : Function.Injective emb := fun h₁ h₂ heq ↦ by
      ext j; have hj := congrFun heq ⟨j.1 + 1, by omega⟩
      simp only [emb, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel] at hj
      cases hb₁ : h₁ j <;> cases hb₂ : h₂ j <;> simp [hb₁, hb₂, hc0, hc0.symm] at hj ⊢
    have heq : Z₀.filter (fun f ↦ ∀ i, f i = 0 ∨ f i = c) = Finset.univ.image emb := by
      ext f
      simp only [Z₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨hf0, hfc⟩ ↦ ⟨fun j ↦ decide (f ⟨j.1 + 1, by omega⟩ = c), ?_⟩, ?_⟩
      · ext i; by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
          simp [emb, hi0, hf0]
        · have hi1 : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i :=
            Fin.ext (Nat.sub_add_cancel (by omega))
          rcases hfc i with h0 | hc
          · simp [emb, hi, hi1, h0, hc0.symm]
          · simp [emb, hi, hi1, hc]
      · rintro ⟨h, rfl⟩
        refine ⟨by simp [emb], fun i ↦ ?_⟩
        dsimp [emb]; split_ifs <;> simp
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> decide
  have hA2_card : A₂.card = 2 ^ (n - 1) := by
    have heq : A₂ = Z₀.filter (fun f ↦ ∀ i, f i = 0 ∨ f i = 1) := by
      ext f; simp only [A₂, Finset.mem_filter]
      refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
      generalize f i = r; fin_cases r <;> decide
    rw [heq, htwo_card 1 (by decide)]
  have hA1_card : A₁.card = 2 ^ (n - 1) := by
    have heq : A₁ = Z₀.filter (fun f ↦ ∀ i, f i = 0 ∨ f i = 2) := by
      ext f; simp only [A₁, Finset.mem_filter]
      refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
      generalize f i = r; fin_cases r <;> decide
    rw [heq, htwo_card 2 (by decide)]
  have hinter : A₂ ∩ A₁ = {fun _ ↦ 0} := by
    ext f; simp only [A₂, A₁, Z₀, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨fun ⟨⟨_, h2⟩, ⟨_, h1⟩⟩ ↦ funext fun i ↦ ?_, fun hf ↦ by simp [hf]⟩
    rcases hfin3 (f i) with h | h | h
    exacts [h, absurd h (h1 i), absurd h (h2 i)]
  have hunion_card : (A₂ ∪ A₁).card = 2 ^ n - 1 := by
    have hc := Finset.card_union_add_card_inter A₂ A₁
    rw [hA2_card, hA1_card, hinter, Finset.card_singleton] at hc
    have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_two]
    omega
  have hsub : A₂ ∪ A₁ ⊆ Z₀ :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle : 2 ^ n - 1 ≤ 3 ^ (n - 1) := by
    have := Finset.card_le_card hsub; rwa [hunion_card, hZ_card] at this
  have hsdiff : surjZeroColorings n hn = Z₀ \ (A₂ ∪ A₁) := by
    ext f; simp only [surjZeroColorings, Z₀, A₂, A₁, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    push Not; tauto
  rw [hsdiff, Finset.card_sdiff_of_subset hsub, hZ_card, hunion_card]
  exact ⟨rfl, hle⟩

private def colorCount {n : ℕ} (f : Fin n → Fin 3) (r : Fin 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ f i = r)).card

private lemma sum_comp_fin3 {n : ℕ} (f : Fin n → Fin 3) (g : Fin 3 → ℝ) :
    ∑ i : Fin n, g (f i) =
      (colorCount f 0 : ℝ) * g 0 + (colorCount f 1 : ℝ) * g 1 + (colorCount f 2 : ℝ) * g 2 := by
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := f) (fun i _ ↦ Finset.mem_univ (f i)) (fun i ↦ g (f i))).symm
  rw [hfib, Fin.sum_univ_three]
  have hterm : ∀ r : Fin 3,
      ∑ i ∈ Finset.univ.filter (fun i ↦ f i = r), g (f i) = (colorCount f r : ℝ) * g r :=
    fun r ↦ by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul, colorCount]
  rw [hterm 0, hterm 1, hterm 2]

private def vRaw {n : ℕ} (f : Fin n → Fin 3) (r : Fin 3) : ℝ :=
  if r.1 = 0 then (colorCount f 2 : ℝ) - colorCount f 1
  else if r.1 = 1 then (colorCount f 0 : ℝ) - colorCount f 2
  else (colorCount f 1 : ℝ) - colorCount f 0

private lemma vRaw_injective {n : ℕ} (hndvd : ¬ (3 ∣ n)) (f : Fin n → Fin 3) :
    Function.Injective (vRaw f) := by
  have hsum : (colorCount f 0 : ℝ) + colorCount f 1 + colorCount f 2 = n := by
    have h := sum_comp_fin3 f (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  intro r₁ r₂ heq
  fin_cases r₁ <;> fin_cases r₂
  all_goals
    first
    | rfl
    | exfalso; dsimp [vRaw] at heq; apply hndvd
      first
      | exact ⟨colorCount f 0, by exact_mod_cast (by linarith : (n : ℝ) = 3 * colorCount f 0)⟩
      | exact ⟨colorCount f 1, by exact_mod_cast (by linarith : (n : ℝ) = 3 * colorCount f 1)⟩
      | exact ⟨colorCount f 2, by exact_mod_cast (by linarith : (n : ℝ) = 3 * colorCount f 2)⟩

private lemma vRaw_normSq_pos {n : ℕ} (hndvd : ¬ (3 ∣ n)) {f : Fin n → Fin 3}
    (hsurj : Function.Surjective f) : 0 < ∑ i : Fin n, (vRaw f (f i)) ^ 2 := by
  have hinj := vRaw_injective hndvd f
  have hne : vRaw f 0 ≠ 0 ∨ vRaw f 1 ≠ 0 := by
    by_contra! h; exact absurd (hinj (h.1.trans h.2.symm)) (by decide)
  rcases hne with h0 | h1
  · obtain ⟨i₀, hi₀⟩ := hsurj 0
    exact lt_of_lt_of_le (by rw [hi₀]; exact sq_pos_of_ne_zero h0)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  · obtain ⟨i₁, hi₁⟩ := hsurj 1
    exact lt_of_lt_of_le (by rw [hi₁]; exact sq_pos_of_ne_zero h1)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₁))

private noncomputable def surjColorVec {n : ℕ} (f : Fin n → Fin 3) : Fin n → ℝ :=
  fun i ↦ vRaw f (f i) / Real.sqrt (∑ j : Fin n, (vRaw f (f j)) ^ 2)

private lemma vieta_cubic_kkt {x₀ x₁ x₂ : ℝ} (hsum : x₀ + x₁ + x₂ = 0) {t : ℝ}
    (ht : t = x₀ ∨ t = x₁ ∨ t = x₂) :
    t ^ 3 - (-(x₀ * x₁ + x₁ * x₂ + x₂ * x₀)) * t - x₀ * x₁ * x₂ = 0 := by
  have hfac : t ^ 3 - (-(x₀ * x₁ + x₁ * x₂ + x₂ * x₀)) * t - x₀ * x₁ * x₂ =
      (t - x₀) * (t - x₁) * (t - x₂) + (x₀ + x₁ + x₂) * t ^ 2 := by ring
  rw [hfac, hsum, zero_mul, add_zero]
  rcases ht with rfl | rfl | rfl <;> ring

private lemma isReformulatedStationary_surjColorVec {n : ℕ} (hndvd : ¬ (3 ∣ n))
    {f : Fin n → Fin 3} (hsurj : Function.Surjective f) :
    IsReformulatedStationary 4 (surjColorVec f) := by
  have hN_pos : 0 < ∑ j : Fin n, (vRaw f (f j)) ^ 2 := vRaw_normSq_pos hndvd hsurj
  let s : ℝ := Real.sqrt (∑ j : Fin n, (vRaw f (f j)) ^ 2)
  have hs_sq : s ^ 2 = ∑ j : Fin n, (vRaw f (f j)) ^ 2 := Real.sq_sqrt hN_pos.le
  let x : Fin 3 → ℝ := fun r ↦ vRaw f r / s
  have hx_sum : x 0 + x 1 + x 2 = 0 := by
    dsimp [x]; rw [← add_div, ← add_div, show vRaw f 0 + vRaw f 1 + vRaw f 2 = 0 by
      dsimp [vRaw]; ring, zero_div]
  refine (isReformulatedStationary_iff 4 (surjColorVec f)).mpr
    ⟨-(x 0 * x 1 + x 1 * x 2 + x 2 * x 0), x 0 * x 1 * x 2, ?_⟩
  rw [isReformulatedKKT_iff, mem_reformulatedFeasibleSet_iff]
  refine ⟨⟨?_, ?_⟩, fun i ↦ ?_⟩
  · have hdot : surjColorVec f ⬝ᵥ surjColorVec f = (∑ j : Fin n, (vRaw f (f j)) ^ 2) / s ^ 2 := by
      simp only [dotProduct, surjColorVec, s, ← sq, div_pow, ← Finset.sum_div]
    rw [hdot, hs_sq, div_self hN_pos.ne']
  · have hdot1 : surjColorVec f ⬝ᵥ onesVec n = (∑ j : Fin n, vRaw f (f j)) / s := by
      simp only [dotProduct, surjColorVec, onesVec_apply, mul_one, s, ← Finset.sum_div]
    have hw0 : ∑ j : Fin n, vRaw f (f j) = 0 := by rw [sum_comp_fin3]; dsimp [vRaw]; ring
    rw [hdot1, hw0, zero_div]
  · change (x (f i)) ^ 3 - (-(x 0 * x 1 + x 1 * x 2 + x 2 * x 0)) * x (f i) -
        x 0 * x 1 * x 2 = 0
    refine vieta_cubic_kkt hx_sum ?_
    generalize f i = r; fin_cases r <;> simp

private lemma ncard_range_surjColorVec {n : ℕ} (hndvd : ¬ (3 ∣ n)) {f : Fin n → Fin 3}
    (hsurj : Function.Surjective f) : (Set.range (surjColorVec f)).ncard = 3 := by
  have hs_pos : 0 < Real.sqrt (∑ j : Fin n, (vRaw f (f j)) ^ 2) :=
    Real.sqrt_pos.mpr (vRaw_normSq_pos hndvd hsurj)
  let g : Fin 3 → ℝ := fun r ↦ vRaw f r / Real.sqrt (∑ j : Fin n, (vRaw f (f j)) ^ 2)
  have hg_inj : Function.Injective g := fun r₁ r₂ h ↦
    vRaw_injective hndvd f ((div_left_inj₀ hs_pos.ne').mp h)
  have hrng : Set.range (surjColorVec f) = Set.range g := by
    ext y
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨f i, hi⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    obtain ⟨i, hi⟩ := hsurj r
    exact ⟨i, by dsimp [surjColorVec, g] at hr ⊢; rw [hi, hr]⟩
  rw [hrng, Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma surjColorVec_swap_one_two {n : ℕ} (f : Fin n → Fin 3) :
    surjColorVec (Equiv.swap (1 : Fin 3) 2 ∘ f) = -surjColorVec f := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hcnt : ∀ r : Fin 3, colorCount (σ ∘ f) r = colorCount f (σ r) := fun r ↦ by
    simp only [colorCount, Function.comp_apply]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by simpa [σ] using congrArg σ h, fun h ↦ by simpa [σ] using congrArg σ h⟩
  have hv : ∀ i : Fin n, vRaw (σ ∘ f) ((σ ∘ f) i) = -vRaw f (f i) := fun i ↦ by
    have h0 := hcnt 0; have h1 := hcnt 1; have h2 := hcnt 2
    have s0 : σ 0 = 0 := by decide
    have s1 : σ 1 = 2 := by decide
    have s2 : σ 2 = 1 := by decide
    rw [s0] at h0; rw [s1] at h1; rw [s2] at h2
    simp only [Function.comp_apply]
    rcases (by generalize f i = r; fin_cases r <;> decide : f i = 0 ∨ f i = 1 ∨ f i = 2) with
      h | h | h
    · rw [h, s0]; dsimp [vRaw]; rw [h1, h2]; ring
    · rw [h, s1]; dsimp [vRaw]; rw [h0, h1]; ring
    · rw [h, s2]; dsimp [vRaw]; rw [h0, h2]; ring
  have hsq : ∑ j : Fin n, (vRaw (σ ∘ f) ((σ ∘ f) j)) ^ 2 = ∑ j : Fin n, (vRaw f (f j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hv j, neg_sq]
  ext i
  change vRaw (σ ∘ f) ((σ ∘ f) i) / Real.sqrt (∑ j : Fin n, (vRaw (σ ∘ f) ((σ ∘ f) j)) ^ 2) =
    -(vRaw f (f i) / Real.sqrt (∑ j : Fin n, (vRaw f (f j)) ^ 2))
  rw [hv i, hsq, neg_div]

private lemma surj_of_mem_surjZeroColorings {n : ℕ} {hn : 1 ≤ n} {f : Fin n → Fin 3}
    (hf : f ∈ surjZeroColorings n hn) : f ⟨0, hn⟩ = 0 ∧ Function.Surjective f := by
  obtain ⟨_, hf0, ⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := Finset.mem_filter.mp hf
  refine ⟨hf0, fun r ↦ ?_⟩
  fin_cases r; exacts [⟨⟨0, hn⟩, hf0⟩, ⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩]

private lemma surjColorVec_injOn {n : ℕ} (hn : 3 ≤ n) (hndvd : ¬ (3 ∣ n)) :
    Set.InjOn (surjColorVec (n := n)) (surjZeroColorings n (by omega)) := by
  intro f hf g hg hfg
  obtain ⟨hf0, hfs⟩ := surj_of_mem_surjZeroColorings hf
  obtain ⟨hg0, hgs⟩ := surj_of_mem_surjZeroColorings hg
  let i₀ : Fin n := ⟨0, by omega⟩
  have hsf : 0 < Real.sqrt (∑ j : Fin n, (vRaw f (f j)) ^ 2) :=
    Real.sqrt_pos.mpr (vRaw_normSq_pos hndvd hfs)
  have hsg : 0 < Real.sqrt (∑ j : Fin n, (vRaw g (g j)) ^ 2) :=
    Real.sqrt_pos.mpr (vRaw_normSq_pos hndvd hgs)
  have hfib : ∀ i j : Fin n, f i = f j ↔ g i = g j := fun i j ↦ by
    have h1 : f i = f j ↔ surjColorVec f i = surjColorVec f j :=
      ⟨fun h ↦ by simp [surjColorVec, h],
        fun h ↦ vRaw_injective hndvd f ((div_left_inj₀ hsf.ne').mp h)⟩
    have h2 : g i = g j ↔ surjColorVec g i = surjColorVec g j :=
      ⟨fun h ↦ by simp [surjColorVec, h],
        fun h ↦ vRaw_injective hndvd g ((div_left_inj₀ hsg.ne').mp h)⟩
    rw [h1, h2, hfg]
  obtain ⟨i₁, hi₁⟩ := hfs 1
  obtain ⟨i₂, hi₂⟩ := hfs 2
  have hgi1_ne0 : g i₁ ≠ 0 := fun h ↦ by
    have := (hfib i₁ i₀).mpr (h.trans hg0.symm)
    rw [hi₁, hf0] at this; exact absurd this (by decide)
  have hgi2_ne0 : g i₂ ≠ 0 := fun h ↦ by
    have := (hfib i₂ i₀).mpr (h.trans hg0.symm)
    rw [hi₂, hf0] at this; exact absurd this (by decide)
  have hgi12 : g i₁ ≠ g i₂ := fun h ↦ by
    have := (hfib i₁ i₂).mpr h; rw [hi₁, hi₂] at this; exact absurd this (by decide)
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> decide
  by_cases hcase : g i₁ = 1
  · have hgi2 : g i₂ = 2 := by
      rcases hfin3 (g i₂) with h | h | h
      exacts [absurd h hgi2_ne0, absurd (hcase.trans h.symm) hgi12, h]
    ext i
    rcases hfin3 (f i) with h | h | h
    · rw [h, (hfib i i₀).mp (h.trans hf0.symm), hg0]
    · rw [h, (hfib i i₁).mp (h.trans hi₁.symm), hcase]
    · rw [h, (hfib i i₂).mp (h.trans hi₂.symm), hgi2]
  · have hgi1 : g i₁ = 2 := by
      rcases hfin3 (g i₁) with h | h | h
      exacts [absurd h hgi1_ne0, absurd h hcase, h]
    have hgi2 : g i₂ = 1 := by
      rcases hfin3 (g i₂) with h | h | h
      exacts [absurd h hgi2_ne0, h, absurd (hgi1.trans h.symm) hgi12]
    have hg_swap : g = Equiv.swap (1 : Fin 3) 2 ∘ f := by
      ext i; simp only [Function.comp_apply]
      rcases hfin3 (f i) with h | h | h
      · rw [h, (hfib i i₀).mp (h.trans hf0.symm), hg0]; decide
      · rw [h, (hfib i i₁).mp (h.trans hi₁.symm), hgi1]; decide
      · rw [h, (hfib i i₂).mp (h.trans hi₂.symm), hgi2]; decide
    rw [hg_swap, surjColorVec_swap_one_two] at hfg
    exact absurd hfg (ne_neg_self_of_isReformulatedStationary
      (isReformulatedStationary_surjColorVec hndvd hfs))

private lemma eq_union_stationary_four_of_not_dvd {n : ℕ} (hn : 3 ≤ n) (hndvd : ¬ (3 ∣ n)) :
    {u : Fin n → ℝ | IsReformulatedStationary 4 u} =
      twoValSet n ∪ surjColorVec '' (surjZeroColorings n (by omega) : Set (Fin n → Fin 3)) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  ext u; rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
  constructor
  · intro hu
    rcases isReformulatedStationary_even_structure (le_refl 4) (by decide) hu with
      h2 | ⟨p, q, s, hp, hq, hs, hpqs, c, d, e, hed, hdc, π, hu_eq⟩
    · exact Or.inl (mem_twoValSet_iff.mpr h2)
    · right
      obtain ⟨α, β, hkkt⟩ := (isReformulatedStationary_iff 4 u).mp hu
      obtain ⟨huF, hroot⟩ := (isReformulatedKKT_iff 4 u α β).mp hkkt
      obtain ⟨hu_norm, hu_sum0⟩ := mem_reformulatedFeasibleSet_iff.mp huF
      have hic : u (π.symm ⟨0, by omega⟩) = c := by
        rw [hu_eq, Matrix.permMatrix_mulVec, Function.comp_apply, Equiv.apply_symm_apply,
          threeBlockVec_apply]; simp [show 0 < p by omega]
      have hid : u (π.symm ⟨p, by omega⟩) = d := by
        rw [hu_eq, Matrix.permMatrix_mulVec, Function.comp_apply, Equiv.apply_symm_apply,
          threeBlockVec_apply]; simp [show p < p + q by omega]
      have hie : u (π.symm ⟨p + q, by omega⟩) = e := by
        rw [hu_eq, Matrix.permMatrix_mulVec, Function.comp_apply, Equiv.apply_symm_apply,
          threeBlockVec_apply]; simp [show ¬ (p + q < p) by omega]
      have hsum_cde : c + d + e = 0 := by
        have hc : c ^ 3 - α * c - β = 0 := by simpa [hic] using hroot (π.symm ⟨0, by omega⟩)
        have hd : d ^ 3 - α * d - β = 0 := by simpa [hid] using hroot (π.symm ⟨p, by omega⟩)
        have he : e ^ 3 - α * e - β = 0 := by simpa [hie] using hroot (π.symm ⟨p + q, by omega⟩)
        have hcd : c ^ 2 + c * d + d ^ 2 - α = 0 :=
          mul_left_cancel₀ (sub_ne_zero.mpr hdc.ne') (by linear_combination hc - hd)
        have hde : d ^ 2 + d * e + e ^ 2 - α = 0 :=
          mul_left_cancel₀ (sub_ne_zero.mpr hed.ne') (by linear_combination hd - he)
        exact mul_left_cancel₀ (sub_ne_zero.mpr (hed.trans hdc).ne')
          (by linear_combination hcd - hde)
      have hu_in_cde : ∀ i : Fin n, u i = c ∨ u i = d ∨ u i = e := fun i ↦ by
        rw [hu_eq, Matrix.permMatrix_mulVec, Function.comp_apply, threeBlockVec_apply]
        split_ifs <;> simp
      have hex_ord : ∃ x : Fin 3 → ℝ, x 0 = u i₀ ∧ Function.Injective x ∧
          x 0 + x 1 + x 2 = 0 ∧ (∀ i, u i = x 0 ∨ u i = x 1 ∨ u i = x 2) ∧
          (∀ r : Fin 3, ∃ i, u i = x r) := by
        rcases hu_in_cde i₀ with h0 | h0 | h0
        · refine ⟨![c, d, e], h0.symm, ?_, by simpa using hsum_cde,
            fun i ↦ by simpa using hu_in_cde i, fun r ↦ ?_⟩
          · intro r₁ r₂ h; fin_cases r₁ <;> fin_cases r₂ <;> simp at h ⊢ <;> linarith
          · fin_cases r; exacts [⟨_, hic⟩, ⟨_, hid⟩, ⟨_, hie⟩]
        · refine ⟨![d, c, e], h0.symm, ?_, by dsimp; linarith,
            fun i ↦ by rcases hu_in_cde i with h | h | h <;> simp [h], fun r ↦ ?_⟩
          · intro r₁ r₂ h; fin_cases r₁ <;> fin_cases r₂ <;> simp at h ⊢ <;> linarith
          · fin_cases r; exacts [⟨_, hid⟩, ⟨_, hic⟩, ⟨_, hie⟩]
        · refine ⟨![e, c, d], h0.symm, ?_, by dsimp; linarith,
            fun i ↦ by rcases hu_in_cde i with h | h | h <;> simp [h], fun r ↦ ?_⟩
          · intro r₁ r₂ h; fin_cases r₁ <;> fin_cases r₂ <;> simp at h ⊢ <;> linarith
          · fin_cases r; exacts [⟨_, hie⟩, ⟨_, hic⟩, ⟨_, hid⟩]
      obtain ⟨x, hx0, hx_inj, hx_sum, hu_x, hx_att⟩ := hex_ord
      classical
      let f₀ : Fin n → Fin 3 := fun i ↦ if u i = x 0 then 0 else if u i = x 1 then 1 else 2
      have hux : ∀ i : Fin n, x (f₀ i) = u i := fun i ↦ by
        dsimp [f₀]; rcases hu_x i with h | h | h
        · simp [h]
        · simp [h, show x 1 ≠ x 0 from fun he ↦ absurd (hx_inj he) (by decide)]
        · simp [h, show x 2 ≠ x 0 from fun he ↦ absurd (hx_inj he) (by decide),
            show x 2 ≠ x 1 from fun he ↦ absurd (hx_inj he) (by decide)]
      have hf₀_i0 : f₀ i₀ = 0 := hx_inj (by rw [hux i₀, hx0])
      have hf₀_surj : Function.Surjective f₀ := fun r ↦
        let ⟨i, hi⟩ := hx_att r; ⟨i, hx_inj (by rw [hux i, hi])⟩
      have hwsum : (colorCount f₀ 0 : ℝ) * x 0 + (colorCount f₀ 1 : ℝ) * x 1 +
          (colorCount f₀ 2 : ℝ) * x 2 = 0 := by
        have h1 : ∑ i : Fin n, x (f₀ i) = 0 := by
          have : ∑ i : Fin n, u i = 0 := by simpa [dotProduct, onesVec_apply] using hu_sum0
          simpa [hux] using this
        rwa [sum_comp_fin3] at h1
      have hcross01 : vRaw f₀ 0 * x 1 = vRaw f₀ 1 * x 0 := by
        dsimp [vRaw]; linear_combination (colorCount f₀ 2 : ℝ) * hx_sum - hwsum
      have hcross02 : vRaw f₀ 0 * x 2 = vRaw f₀ 2 * x 0 := by
        dsimp [vRaw]; linear_combination hwsum - (colorCount f₀ 1 : ℝ) * hx_sum
      have hcross12 : vRaw f₀ 1 * x 2 = vRaw f₀ 2 * x 1 := by
        dsimp [vRaw]; linear_combination (colorCount f₀ 0 : ℝ) * hx_sum - hwsum
      have hex_lam : ∃ lam : ℝ, ∀ r : Fin 3, x r = lam * vRaw f₀ r := by
        by_cases hv0 : vRaw f₀ 0 ≠ 0
        · refine ⟨x 0 / vRaw f₀ 0, fun r ↦ ?_⟩
          fin_cases r <;> dsimp
          · exact (div_mul_cancel₀ (x 0) hv0).symm
          · change x 1 = x 0 / vRaw f₀ 0 * vRaw f₀ 1
            rw [div_mul_eq_mul_div, mul_comm (x 0), ← hcross01, mul_div_cancel_left₀ _ hv0]
          · rw [div_mul_eq_mul_div, mul_comm (x 0), ← hcross02, mul_div_cancel_left₀ _ hv0]
        · push Not at hv0
          have hv1 : vRaw f₀ 1 ≠ 0 := fun h1 ↦
            absurd (vRaw_injective hndvd f₀ (hv0.trans h1.symm)) (by decide)
          refine ⟨x 1 / vRaw f₀ 1, fun r ↦ ?_⟩
          fin_cases r <;> dsimp
          · have hx0_z : x 0 = 0 := mul_left_cancel₀ hv1 (by rw [← hcross01, hv0]; ring)
            change x 0 = x 1 / vRaw f₀ 1 * vRaw f₀ 0; simp [hx0_z, hv0]
          · exact (div_mul_cancel₀ (x 1) hv1).symm
          · rw [div_mul_eq_mul_div, mul_comm (x 1), ← hcross12, mul_div_cancel_left₀ _ hv1]
      obtain ⟨lam, hlam⟩ := hex_lam
      have hN_pos : 0 < ∑ j : Fin n, (vRaw f₀ (f₀ j)) ^ 2 := vRaw_normSq_pos hndvd hf₀_surj
      let sN : ℝ := Real.sqrt (∑ j : Fin n, (vRaw f₀ (f₀ j)) ^ 2)
      have hlam_sq : lam ^ 2 = (1 / sN) ^ 2 := by
        have hdot : ∑ j : Fin n, (u j) ^ 2 = 1 := by simpa [dotProduct, sq] using hu_norm
        have hexp : ∑ j : Fin n, (u j) ^ 2 = lam ^ 2 * ∑ j : Fin n, (vRaw f₀ (f₀ j)) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hux j, hlam (f₀ j), mul_pow]
        rw [hdot] at hexp; rw [div_pow, one_pow, Real.sq_sqrt hN_pos.le]
        exact eq_one_div_of_mul_eq_one_left hexp.symm
      have hmem_surj : ∀ g : Fin n → Fin 3, g i₀ = 0 → Function.Surjective g →
          g ∈ surjZeroColorings n (by omega) := fun g hg0 hgs ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg0, hgs 1, hgs 2⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hlam_sq with rfl | rfl
      · refine ⟨f₀, hmem_surj f₀ hf₀_i0 hf₀_surj, ?_⟩
        ext i; rw [← hux i, hlam (f₀ i), surjColorVec]; dsimp [sN]; ring
      · let f₁ : Fin n → Fin 3 := Equiv.swap 1 2 ∘ f₀
        have hf₁_i0 : f₁ i₀ = 0 := by
          change Equiv.swap (1 : Fin 3) 2 (f₀ i₀) = 0; rw [hf₀_i0]; decide
        refine ⟨f₁, hmem_surj f₁ hf₁_i0 ((Equiv.swap 1 2).surjective.comp hf₀_surj), ?_⟩
        rw [surjColorVec_swap_one_two]
        ext i; rw [← hux i, hlam (f₀ i), Pi.neg_apply, surjColorVec]; dsimp [sN]; ring
  · rintro (hu2 | ⟨f, hf, rfl⟩)
    · exact twoValSet_mem_stationary 4 hu2
    · exact isReformulatedStationary_surjColorVec hndvd (surj_of_mem_surjZeroColorings hf).2

/-- For `n ≥ 3` not divisible by `3`, the set of raw stationary vectors for `m = 4` is finite. -/
theorem finite_stationary_four_of_not_dvd {n : ℕ} (hn : 3 ≤ n) (hndvd : ¬ (3 ∣ n)) :
    {u : Fin n → ℝ | IsReformulatedStationary 4 u}.Finite := by
  rw [eq_union_stationary_four_of_not_dvd hn hndvd]
  exact (finite_twoValSet n).union ((surjZeroColorings n (by omega)).finite_toSet.image _)

/-- For `n ≥ 3` not divisible by `3`, there are `3 ^ (n - 1) - 1` raw stationary vectors for
`m = 4`. -/
theorem ncard_stationary_four_of_not_dvd {n : ℕ} (hn : 3 ≤ n) (hndvd : ¬ (3 ∣ n)) :
    Set.ncard {u : Fin n → ℝ | IsReformulatedStationary 4 u} = 3 ^ (n - 1) - 1 := by
  have hdisj : Disjoint (twoValSet n)
      (surjColorVec '' (surjZeroColorings n (by omega) : Set (Fin n → Fin 3))) := by
    rw [Set.disjoint_left]
    rintro u hu2 ⟨f, hf, rfl⟩
    have h1 := ncard_range_of_mem_twoValSet hu2
    have h2 := ncard_range_surjColorVec hndvd (surj_of_mem_surjZeroColorings hf).2
    omega
  obtain ⟨hcard_surj, hle⟩ := card_surjZeroColorings (n := n) (by omega)
  have h2_ge : 2 ≤ 2 ^ n := by
    calc 2 ≤ 2 ^ 3 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  rw [eq_union_stationary_four_of_not_dvd hn hndvd,
    Set.ncard_union_eq hdisj (finite_twoValSet n)
      ((surjZeroColorings n (by omega)).finite_toSet.image _),
    ncard_twoValSet (by omega), (surjColorVec_injOn hn hndvd).ncard_image,
    Set.ncard_coe_finset, hcard_surj]
  omega

/-- For `n ≥ 3` not divisible by `3`, the set of projective stationary classes for `m = 4` is
finite. -/
theorem finite_projectiveStationary_four_of_not_dvd {n : ℕ} (hn : 3 ≤ n) (hndvd : ¬ (3 ∣ n)) :
    {q : ProjectiveVec n | IsProjectiveStationary 4 q}.Finite :=
  (finite_projectiveStationary_iff (by decide)).mpr (finite_stationary_four_of_not_dvd hn hndvd)

/-- For `n ≥ 3` not divisible by `3`, the number of projective stationary classes for `m = 4`
equals `(3 ^ (n - 1) - 1) / 2`. -/
theorem ncard_projectiveStationary_four_of_not_dvd {n : ℕ} (hn : 3 ≤ n) (hndvd : ¬ (3 ∣ n)) :
    Set.ncard {q : ProjectiveVec n | IsProjectiveStationary 4 q} = (3 ^ (n - 1) - 1) / 2 := by
  have hmul := two_mul_ncard_projectiveStationary (n := n) (by decide : 1 ≤ 4)
    (finite_stationary_four_of_not_dvd hn hndvd)
  rw [ncard_stationary_four_of_not_dvd hn hndvd] at hmul
  omega

/-! ### Continuum Counterexample for `(n, m) = (6, 4)` -/

private noncomputable def sixFourProfile (θ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then Real.cos θ * (1 / 2) + Real.sin θ * (1 / (2 * Real.sqrt 3))
  else if k = 1 then Real.cos θ * (-1 / 2) + Real.sin θ * (1 / (2 * Real.sqrt 3))
  else Real.sin θ * (-1 / Real.sqrt 3)

private noncomputable def sixFourVec (θ : ℝ) (i : Fin 6) : ℝ :=
  sixFourProfile θ (i.1 / 2)

private lemma isReformulatedStationary_sixFourVec (θ : ℝ) :
    IsReformulatedStationary 4 (sixFourVec θ) := by
  let x₀ := sixFourProfile θ 0; let x₁ := sixFourProfile θ 1; let x₂ := sixFourProfile θ 2
  have hr3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx_sum : x₀ + x₁ + x₂ = 0 := by
    dsimp [x₀, x₁, x₂, sixFourProfile]; field_simp [hr3_ne]; ring
  have hx_sq : 2 * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) = 1 := by
    have h1 : (1 / (2 * Real.sqrt 3)) ^ 2 = (1 / 12 : ℝ) := by
      rw [div_pow, mul_pow, hr3_sq]; norm_num
    have h2 : (-1 / Real.sqrt 3) ^ 2 = (1 / 3 : ℝ) := by rw [div_pow, hr3_sq]; norm_num
    have hexp : 2 * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) =
        Real.cos θ ^ 2 + 4 * Real.sin θ ^ 2 * (1 / (2 * Real.sqrt 3)) ^ 2 +
          2 * Real.sin θ ^ 2 * (-1 / Real.sqrt 3) ^ 2 := by
      dsimp [x₀, x₁, x₂, sixFourProfile]; ring
    rw [hexp, h1, h2]
    linear_combination Real.cos_sq_add_sin_sq θ
  refine (isReformulatedStationary_iff 4 (sixFourVec θ)).mpr
    ⟨-(x₀ * x₁ + x₁ * x₂ + x₂ * x₀), x₀ * x₁ * x₂, ?_⟩
  rw [isReformulatedKKT_iff, mem_reformulatedFeasibleSet_iff]
  refine ⟨⟨?_, ?_⟩, fun i ↦ ?_⟩
  · rw [dotProduct, Fin.sum_univ_six]
    change x₀ * x₀ + x₀ * x₀ + x₁ * x₁ + x₁ * x₁ + x₂ * x₂ + x₂ * x₂ = 1
    linear_combination hx_sq
  · rw [dotProduct, Fin.sum_univ_six]; simp only [onesVec_apply, mul_one]
    change x₀ + x₀ + x₁ + x₁ + x₂ + x₂ = 0; linear_combination 2 * hx_sum
  · refine vieta_cubic_kkt hx_sum ?_
    fin_cases i <;> simp [sixFourVec, x₀, x₁, x₂]

/-- For `(n, m) = (6, 4)`, the set of projective stationary classes in `ProjectiveVec 6` is
infinite. -/
theorem infinite_projectiveStationary_six_four :
    {q : ProjectiveVec 6 | IsProjectiveStationary 4 q}.Infinite := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsub : (fun θ : ℝ ↦ toProjectiveVec (sixFourVec θ)) '' Set.Ioo 0 (Real.pi / 2) ⊆
      {q : ProjectiveVec 6 | IsProjectiveStationary 4 q} := by
    rintro _ ⟨θ, -, rfl⟩
    rw [Set.mem_ofPred_eq, isProjectiveStationary_mk_iff (by decide)]
    exact isReformulatedStationary_sixFourVec θ
  refine ((Set.Ioo_infinite (div_pos hpi two_pos)).image ?_).mono hsub
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hdiff : ∀ θ : ℝ, sixFourVec θ 0 - sixFourVec θ 2 = Real.cos θ := fun θ ↦ by
    dsimp [sixFourVec, sixFourProfile]; ring
  have hc₁ : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₁.1], hθ₁.2⟩
  have hc₂ : 0 < Real.cos θ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₂.1], hθ₂.2⟩
  rcases toProjectiveVec_eq_iff.mp heq with huv | huv
  · have hcos : Real.cos θ₁ = Real.cos θ₂ := by
      rw [← hdiff θ₁, ← hdiff θ₂, congrFun huv 0, congrFun huv 2]
    exact Real.injOn_cos ⟨hθ₁.1.le, by linarith [hθ₁.2]⟩ ⟨hθ₂.1.le, by linarith [hθ₂.2]⟩ hcos
  · have h0 := congrFun huv 0; have h2 := congrFun huv 2
    simp only [Pi.neg_apply] at h0 h2
    linarith [hdiff θ₁, hdiff θ₂]

/-- For any regular simplex frame `W` of size `5 × 6`, `regularSimplexTensor 4 W` admits
infinitely many projective real E-eigenvectors in `ProjectiveVec 5`. -/
theorem infinite_zEigenpair_regularSimplexTensor_six_four
    {W : Matrix (Fin 5) (Fin 6) ℝ} (hW : IsRegularSimplexFrame 6 W) :
    {q : ProjectiveVec 5 | ∃ (lam : ℝ) (v : Fin 5 → ℝ),
      q = toProjectiveVec v ∧
        (regularSimplexTensor 4 (n := 6) W).IsZEigenpair lam v}.Infinite := by
  have hneg_inv : ∀ u : Fin 6 → ℝ, simplexCoordInv W (-u) = -simplexCoordInv W u := fun u ↦ by
    ext i; simp [simplexCoordInv_apply, Matrix.mulVec]
  let liftInv : ProjectiveVec 6 → ProjectiveVec 5 :=
    Quotient.lift (fun u ↦ toProjectiveVec (simplexCoordInv W u)) (by
      rintro u v (rfl | rfl); exacts [rfl, by rw [hneg_inv, toProjectiveVec_neg]])
  have hsub : liftInv '' {q : ProjectiveVec 6 | IsProjectiveStationary 4 q} ⊆
      {q : ProjectiveVec 5 | ∃ (lam : ℝ) (v : Fin 5 → ℝ),
        q = toProjectiveVec v ∧ (regularSimplexTensor 4 (n := 6) W).IsZEigenpair lam v} := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, rfl⟩ := toProjectiveVec_surjective 6 q
    rw [Set.mem_ofPred_eq, isProjectiveStationary_mk_iff (by decide),
      isReformulatedStationary_iff] at hq
    obtain ⟨α, β, hkkt⟩ := hq
    have hu0 : u ⬝ᵥ onesVec 6 = 0 :=
      (mem_reformulatedFeasibleSet_iff.mp ((isReformulatedKKT_iff 4 u α β).mp hkkt).1).2
    have hsc_ne : simplexScaleFactor 4 6 ≠ 0 := (simplexScaleFactor_pos 4 (by decide)).ne'
    refine ⟨α * simplexScaleFactor 4 6, simplexCoordInv W u, rfl, ?_⟩
    rw [isZEigenpair_regularSimplexTensor_iff (n := 6) (by decide) (by decide) hW,
      simplexCoordMap_simplexCoordInv (by decide) hW hu0, mul_div_cancel_right₀ α hsc_ne]
    exact ⟨β, hkkt⟩
  refine (infinite_projectiveStationary_six_four.image ?_).mono hsub
  intro q₁ hq₁ q₂ hq₂ heq
  obtain ⟨u₁, rfl⟩ := toProjectiveVec_surjective 6 q₁
  obtain ⟨u₂, rfl⟩ := toProjectiveVec_surjective 6 q₂
  rw [Set.mem_ofPred_eq, isProjectiveStationary_mk_iff (by decide),
    isReformulatedStationary_iff] at hq₁ hq₂
  obtain ⟨α₁, β₁, hkkt₁⟩ := hq₁; obtain ⟨α₂, β₂, hkkt₂⟩ := hq₂
  have hu₁0 : u₁ ⬝ᵥ onesVec 6 = 0 :=
    (mem_reformulatedFeasibleSet_iff.mp ((isReformulatedKKT_iff 4 u₁ α₁ β₁).mp hkkt₁).1).2
  have hu₂0 : u₂ ⬝ᵥ onesVec 6 = 0 :=
    (mem_reformulatedFeasibleSet_iff.mp ((isReformulatedKKT_iff 4 u₂ α₂ β₂).mp hkkt₂).1).2
  rcases toProjectiveVec_eq_iff.mp heq with hinv | hinv
  · apply toProjectiveVec_eq_iff.mpr; left
    rw [← simplexCoordMap_simplexCoordInv (by decide) hW hu₁0,
      ← simplexCoordMap_simplexCoordInv (by decide) hW hu₂0, hinv]
  · apply toProjectiveVec_eq_iff.mpr; right
    have hnu₂0 : (-u₂) ⬝ᵥ onesVec 6 = 0 := by simp [hu₂0]
    rw [← hneg_inv u₂] at hinv
    rw [← simplexCoordMap_simplexCoordInv (by decide) hW hu₁0,
      ← simplexCoordMap_simplexCoordInv (by decide) hW hnu₂0, hinv]

/-! ### Finiteness and Lower Bound `> 121` for `(n, m) = (6, 6)` -/

private def h3Poly {R : Type*} [CommRing R] (c d e : R) : R :=
  (c + e) * (c ^ 2 + e ^ 2) + d * (c ^ 2 + c * e + e ^ 2) + d ^ 2 * (c + e) + d ^ 3

private lemma h3Poly_smul (t c d e : ℝ) :
    h3Poly (t * c) (t * d) (t * e) = t ^ 3 * h3Poly c d e := by dsimp [h3Poly]; ring

private lemma h3Poly_eq_zero_iff_quintic_kkt {c d e : ℝ} (hed : e < d) (hdc : d < c) :
    (∃ α β : ℝ, c ^ 5 - α * c - β = 0 ∧ d ^ 5 - α * d - β = 0 ∧ e ^ 5 - α * e - β = 0) ↔
      h3Poly c d e = 0 := by
  refine ⟨fun ⟨α, β, hc, hd, he⟩ ↦ ?_, fun hh3 ↦ ?_⟩
  · have hcd : c ^ 4 + c ^ 3 * d + c ^ 2 * d ^ 2 + c * d ^ 3 + d ^ 4 - α = 0 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hdc.ne') (by linear_combination hc - hd)
    have hde : d ^ 4 + d ^ 3 * e + d ^ 2 * e ^ 2 + d * e ^ 3 + e ^ 4 - α = 0 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hed.ne') (by linear_combination hd - he)
    exact mul_left_cancel₀ (sub_ne_zero.mpr (hed.trans hdc).ne')
      (by dsimp [h3Poly]; linear_combination hcd - hde)
  · let α := c ^ 4 + c ^ 3 * d + c ^ 2 * d ^ 2 + c * d ^ 3 + d ^ 4
    refine ⟨α, c ^ 5 - α * c, by ring, by dsimp [α]; ring, ?_⟩
    dsimp [α]; dsimp [h3Poly] at hh3; linear_combination (d - e) * (c - e) * hh3

private lemma finite_threeBlock_params_six (p q s : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hpqs : p + q + s = 6) :
    {(c, d, e) : ℝ × ℝ × ℝ | e < d ∧ d < c ∧
      ∃ α β : ℝ, IsReformulatedKKT 6 (threeBlockVec 6 p q c d e) α β}.Finite := by
  let S := {(c, d, e) : ℝ × ℝ × ℝ | e < d ∧ d < c ∧
    ∃ α β : ℝ, IsReformulatedKKT 6 (threeBlockVec 6 p q c d e) α β}
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmem_props : ∀ x ∈ S, (p : ℝ) * x.1 + q * x.2.1 + s * x.2.2 = 0 ∧
      (p : ℝ) * x.1 ^ 2 + q * x.2.1 ^ 2 + s * x.2.2 ^ 2 = 1 ∧ h3Poly x.1 x.2.1 x.2.2 = 0 := by
    rintro ⟨c, d, e⟩ ⟨hed, hdc, α, β, hkkt⟩; dsimp
    obtain ⟨huF, hroot⟩ := (isReformulatedKKT_iff 6 _ α β).mp hkkt
    obtain ⟨hu_norm, hu_sum0⟩ := mem_reformulatedFeasibleSet_iff.mp huF
    have hsplit : ∀ g : ℝ → ℝ, ∑ i : Fin 6, g (threeBlockVec 6 p q c d e i) =
        (p : ℝ) * g c + q * g d + s * g e := fun g ↦ by
      have hs_eq : (s : ℝ) = 6 - p - q := by
        linarith [show (p : ℝ) + q + s = 6 by exact_mod_cast hpqs]
      rw [hs_eq]
      have : p ≤ 4 := by omega
      have : q ≤ 4 := by omega
      interval_cases p <;> interval_cases q <;> try omega
      all_goals rw [Fin.sum_univ_six]; simp only [threeBlockVec_apply]; norm_num; ring
    have hc_r : c ^ 5 - α * c - β = 0 := by
      simpa [threeBlockVec_apply, show 0 < p by omega] using hroot ⟨0, by omega⟩
    have hd_r : d ^ 5 - α * d - β = 0 := by
      simpa [threeBlockVec_apply, show p < p + q by omega] using hroot ⟨p, by omega⟩
    have he_r : e ^ 5 - α * e - β = 0 := by
      simpa [threeBlockVec_apply, show ¬ (p + q < p) by omega] using hroot ⟨p + q, by omega⟩
    refine ⟨?_, ?_, (h3Poly_eq_zero_iff_quintic_kkt hed hdc).mp ⟨α, β, hc_r, hd_r, he_r⟩⟩
    · have h0 : ∑ i : Fin 6, threeBlockVec 6 p q c d e i = 0 := by
        simpa [dotProduct, onesVec_apply] using hu_sum0
      have hs1 := hsplit id; dsimp at hs1; linarith
    · have h1 : ∑ i : Fin 6, threeBlockVec 6 p q c d e i * threeBlockVec 6 p q c d e i = 1 :=
        hu_norm
      have hs2 := hsplit (fun x ↦ x * x); simp only [← sq] at h1 hs2; linarith
  have hS0 : (S ∩ {x | x.2.1 = 0}).Finite := by
    let K0 : ℝ := (p : ℝ) + (p : ℝ) ^ 2 / s
    have hK0_pos : 0 < K0 := by dsimp [K0]; positivity
    let r0 : ℝ := 1 / Real.sqrt K0
    refine (({(r0, 0, -(p : ℝ) * r0 / s), (-r0, 0, (p : ℝ) * r0 / s)} :
      Set (ℝ × ℝ × ℝ)).toFinite).subset ?_
    rintro ⟨c, d, e⟩ ⟨hxS, hd0⟩; dsimp at hd0; subst hd0
    obtain ⟨hsum, hsq, -⟩ := hmem_props (c, 0, e) hxS; dsimp at hsum hsq
    have he_eq : e = -(p : ℝ) * c / s := by field_simp [hs_ne]; linarith
    have hc_sq : c ^ 2 = r0 ^ 2 := by
      rw [he_eq] at hsq
      have h1 : c ^ 2 * K0 = 1 := by dsimp [K0]; field_simp [hs_ne] at hsq ⊢; linarith
      dsimp [r0]; rw [div_pow, one_pow, Real.sq_sqrt hK0_pos.le]
      exact eq_one_div_of_mul_eq_one_left h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with rfl | rfl <;> [left; right] <;> simp [he_eq]
  have hSne : (S ∩ {x | x.2.1 ≠ 0}).Finite := by
    let P : Polynomial ℝ :=
      h3Poly (Polynomial.C (s : ℝ) * Polynomial.X) (Polynomial.C (s : ℝ))
        (-(Polynomial.C (p : ℝ) * Polynomial.X + Polynomial.C (q : ℝ)))
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      have hev := congrArg (Polynomial.eval 1) h0
      simp only [P, h3Poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
        mul_one] at hev
      have hpq_eq : (p : ℝ) + q = 6 - s := by
        linarith [show (p : ℝ) + q + s = 6 by exact_mod_cast hpqs]
      rw [hpq_eq] at hev
      have : s ≤ 4 := by omega
      interval_cases s <;> norm_num at hev
    let Kt : ℝ → ℝ := fun t ↦ (p : ℝ) * t ^ 2 + q + (s : ℝ) * (((p : ℝ) * t + q) / s) ^ 2
    let mkPt : ℝ × Bool → ℝ × ℝ × ℝ := fun ⟨t, b⟩ ↦
      let d := if b then 1 / Real.sqrt (Kt t) else -(1 / Real.sqrt (Kt t))
      (t * d, d, -((p : ℝ) * t + q) / s * d)
    refine (((P.roots.toFinset.finite_toSet).prod (Set.toFinite (Set.univ : Set Bool))).image
      mkPt).subset ?_
    rintro ⟨c, d, e⟩ ⟨hxS, hd_ne⟩; dsimp at hd_ne
    obtain ⟨hsum, hsq, hh3⟩ := hmem_props (c, d, e) hxS; dsimp at hsum hsq hh3
    let t : ℝ := c / d
    have hc_eq : c = t * d := (div_mul_cancel₀ c hd_ne).symm
    have he_eq : e = -((p : ℝ) * t + q) / s * d := by
      rw [hc_eq] at hsum; field_simp [hs_ne]; linarith
    have ht_root : t ∈ (P.roots.toFinset : Set ℝ) := by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      have heval : Polynomial.eval t P = h3Poly ((s : ℝ) * t) s (-((p : ℝ) * t + q)) := by
        simp [P, h3Poly]
      have hscale : h3Poly ((s : ℝ) * t) s (-((p : ℝ) * t + q)) =
          (s / d) ^ 3 * h3Poly c d e := by
        rw [← h3Poly_smul (s / d) c d e]; congr 1
        · rw [hc_eq]; field_simp [hd_ne]
        · field_simp [hd_ne]
        · rw [he_eq]; field_simp [hd_ne, hs_ne]
      rw [heval, hscale, hh3, mul_zero]
    have hKt_pos : 0 < Kt t := by
      dsimp [Kt]; have : (0 : ℝ) < q := Nat.cast_pos.mpr hq; positivity
    have hd_sq : d ^ 2 = (1 / Real.sqrt (Kt t)) ^ 2 := by
      rw [hc_eq, he_eq] at hsq
      have h1 : d ^ 2 * Kt t = 1 := by dsimp [Kt]; linear_combination hsq
      rw [div_pow, one_pow, Real.sq_sqrt hKt_pos.le]
      exact eq_one_div_of_mul_eq_one_left h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd_sq with hd_pos | hd_neg
    · exact ⟨(t, true), ⟨ht_root, trivial⟩, by simp [mkPt, hc_eq, he_eq, hd_pos]⟩
    · exact ⟨(t, false), ⟨ht_root, trivial⟩, by simp [mkPt, hc_eq, he_eq, hd_neg]⟩
  exact (hS0.union hSne).subset fun x hx ↦
    by_cases (fun hd : x.2.1 = 0 ↦ Or.inl ⟨hx, hd⟩) (fun hd ↦ Or.inr ⟨hx, hd⟩)

/-- For `(n, m) = (6, 6)`, the set of raw stationary vectors in `Fin 6 → ℝ` is finite. -/
theorem finite_stationary_six_six :
    {u : Fin 6 → ℝ | IsReformulatedStationary 6 u}.Finite := by
  let idxSet : Set (Equiv.Perm (Fin 6) × Fin 7 × Fin 7) := Set.univ
  let fiber : Equiv.Perm (Fin 6) × Fin 7 × Fin 7 → Set (Fin 6 → ℝ) := fun ⟨π, p, q⟩ ↦
    if h : 1 ≤ p.1 ∧ 1 ≤ q.1 ∧ 1 ≤ 6 - p.1 - q.1 ∧ p.1 + q.1 + (6 - p.1 - q.1) = 6 then
      (fun x : ℝ × ℝ × ℝ ↦ π.permMatrix ℝ *ᵥ threeBlockVec 6 p.1 q.1 x.1 x.2.1 x.2.2) ''
        {(c, d, e) : ℝ × ℝ × ℝ | e < d ∧ d < c ∧
          ∃ α β : ℝ, IsReformulatedKKT 6 (threeBlockVec 6 p.1 q.1 c d e) α β}
    else ∅
  have hfin_3 : (⋃ idx ∈ idxSet, fiber idx).Finite := by
    refine (Set.toFinite idxSet).biUnion fun ⟨π, p, q⟩ _ ↦ ?_
    dsimp [fiber]; split_ifs with h
    · exact (finite_threeBlock_params_six p.1 q.1 (6 - p.1 - q.1)
        h.1 h.2.1 h.2.2.1 h.2.2.2).image _
    · exact Set.finite_empty
  refine ((finite_twoValSet 6).union hfin_3).subset fun u hu ↦ ?_
  rcases isReformulatedStationary_even_structure (by decide) (by decide) hu with
    h2 | ⟨p, q, s, hp, hq, hs, hpqs, c, d, e, hed, hdc, π, hu_eq⟩
  · exact Or.inl (mem_twoValSet_iff.mpr h2)
  · right
    obtain ⟨α, β, hkkt⟩ := (isReformulatedStationary_iff 6 u).mp hu
    rw [hu_eq, isReformulatedKKT_permMatrix_mulVec_iff] at hkkt
    refine Set.mem_biUnion (x := (π, ⟨p, by omega⟩, ⟨q, by omega⟩)) trivial ?_
    have hcond : 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ 6 - p - q ∧ p + q + (6 - p - q) = 6 := by omega
    simp only [fiber, hcond]
    exact ⟨(c, d, e), ⟨hed, hdc, α, β, hkkt⟩, hu_eq.symm⟩

/-- For `(n, m) = (6, 6)`, the set of projective stationary classes in `ProjectiveVec 6` is
finite. -/
theorem finite_projectiveStationary_six_six :
    {q : ProjectiveVec 6 | IsProjectiveStationary 6 q}.Finite :=
  (finite_projectiveStationary_iff (by decide)).mpr finite_stationary_six_six

private def disjPairs (k₁ k₂ : ℕ) : Finset (Finset (Fin 6) × Finset (Fin 6)) :=
  (Finset.powersetCard k₁ Finset.univ).biUnion fun A ↦
    (Finset.powersetCard k₂ (Finset.univ \ A)).image (A, ·)

private def threeDisjointVec (a b c : ℝ) (p : Finset (Fin 6) × Finset (Fin 6)) (i : Fin 6) : ℝ :=
  if i ∈ p.1 then a else if i ∈ p.2 then b else c

private lemma mem_disjPairs_props {k₁ k₂ : ℕ} {p : Finset (Fin 6) × Finset (Fin 6)}
    (hp : p ∈ disjPairs k₁ k₂) : p.1.card = k₁ ∧ p.2.card = k₂ ∧ Disjoint p.1 p.2 := by
  obtain ⟨A, hA, hpB⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hpB
  obtain ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp hB
  exact ⟨(Finset.mem_powersetCard.mp hA).2, hB_card,
    Finset.disjoint_right.mpr fun i hiB hiA ↦ (Finset.mem_sdiff.mp (hB_sub hiB)).2 hiA⟩

private lemma card_disjPairs (k₁ k₂ : ℕ) :
    (disjPairs k₁ k₂).card = Nat.choose 6 k₁ * Nat.choose (6 - k₁) k₂ := by
  rw [disjPairs, Finset.card_biUnion]
  · have hinner : ∀ A ∈ Finset.powersetCard k₁ (Finset.univ : Finset (Fin 6)),
        ((Finset.powersetCard k₂ (Finset.univ \ A)).image (A, ·)).card =
          Nat.choose (6 - k₁) k₂ := fun A hA ↦ by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Finset.card_fin, (Finset.mem_powersetCard.mp hA).2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
      smul_eq_mul]
  · intro A₁ _ A₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    rintro _ h₁ h₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h₂
    exact hne (Prod.mk.inj heq).1.symm

private lemma threeDisjointVec_injOn {k₁ k₂ : ℕ} {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : Set.InjOn (threeDisjointVec a b c) (disjPairs k₁ k₂ : Set _) := by
  intro p₁ hp₁ p₂ hp₂ heq
  obtain ⟨_, _, hd₁⟩ := mem_disjPairs_props hp₁; obtain ⟨_, _, hd₂⟩ := mem_disjPairs_props hp₂
  have hA : ∀ p : Finset (Fin 6) × Finset (Fin 6),
      {i : Fin 6 | threeDisjointVec a b c p i = a} = (p.1 : Set (Fin 6)) := fun p ↦ by
    ext i; simp only [Set.mem_ofPred_eq, Finset.mem_coe, threeDisjointVec]
    by_cases h1 : i ∈ p.1
    · simp [h1]
    · by_cases h2 : i ∈ p.2 <;> simp [h1, h2, hab.symm, hac.symm]
  have hB : ∀ p : Finset (Fin 6) × Finset (Fin 6), Disjoint p.1 p.2 →
      {i : Fin 6 | threeDisjointVec a b c p i = b} = (p.2 : Set (Fin 6)) := fun p hd ↦ by
    ext i; simp only [Set.mem_ofPred_eq, Finset.mem_coe, threeDisjointVec]
    by_cases h1 : i ∈ p.1
    · simp [h1, Finset.disjoint_left.mp hd h1, hab]
    · by_cases h2 : i ∈ p.2 <;> simp [h1, h2, hbc.symm]
  ext1
  · rw [← Finset.coe_inj, ← hA p₁, ← hA p₂, heq]
  · rw [← Finset.coe_inj, ← hB p₁ hd₁, ← hB p₂ hd₂, heq]

private lemma isStationary_threeDisjointVec {k₁ k₂ : ℕ} {a b c α β : ℝ}
    (hsum : (k₁ : ℝ) * a + k₂ * b + ((6 - k₁ - k₂ : ℕ) : ℝ) * c = 0)
    (hsq : (k₁ : ℝ) * a ^ 2 + k₂ * b ^ 2 + ((6 - k₁ - k₂ : ℕ) : ℝ) * c ^ 2 = 1)
    (ha : a ^ 5 - α * a - β = 0) (hb : b ^ 5 - α * b - β = 0) (hc : c ^ 5 - α * c - β = 0)
    {p : Finset (Fin 6) × Finset (Fin 6)} (hp : p ∈ disjPairs k₁ k₂) :
    IsReformulatedStationary 6 (threeDisjointVec a b c p) := by
  obtain ⟨hA, hB, hAB⟩ := mem_disjPairs_props hp
  have hsplit : ∀ g : ℝ → ℝ, ∑ i : Fin 6, g (threeDisjointVec a b c p i) =
      (k₁ : ℝ) * g a + k₂ * g b + ((6 - k₁ - k₂ : ℕ) : ℝ) * g c := fun g ↦ by
    let C : Finset (Fin 6) := (Finset.univ \ p.1) \ p.2
    have hunion : (Finset.univ : Finset (Fin 6)) = (p.1 ∪ p.2) ∪ C := by
      ext i; simp only [C, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and]; tauto
    have hdC : Disjoint (p.1 ∪ p.2) C := Finset.disjoint_left.mpr fun i hi hc ↦ by
      simp [C] at hi hc; tauto
    have hcardC : C.card = 6 - k₁ - k₂ := by
      have hsubB : p.2 ⊆ Finset.univ \ p.1 := fun i hi ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_right.mp hAB hi⟩
      rw [Finset.card_sdiff_of_subset hsubB, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_fin, hA, hB]
    have h1 : ∑ i ∈ p.1, g (threeDisjointVec a b c p i) = ∑ _i ∈ p.1, g a :=
      Finset.sum_congr rfl fun i hi ↦ by simp [threeDisjointVec, hi]
    have h2 : ∑ i ∈ p.2, g (threeDisjointVec a b c p i) = ∑ _i ∈ p.2, g b :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [threeDisjointVec, Finset.disjoint_right.mp hAB hi, hi]
    have h3 : ∑ i ∈ C, g (threeDisjointVec a b c p i) = ∑ _i ∈ C, g c :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp only [C, Finset.mem_sdiff] at hi; simp [threeDisjointVec, hi.1.2, hi.2]
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdC, Finset.sum_union hAB, h1, h2, h3, Finset.sum_const,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
      hA, hB, hcardC]
  refine (isReformulatedStationary_iff 6 _).mpr ⟨α, β, ?_⟩
  rw [isReformulatedKKT_iff, mem_reformulatedFeasibleSet_iff]
  refine ⟨⟨?_, ?_⟩, fun i ↦ by dsimp [threeDisjointVec]; split_ifs; exacts [ha, hb, hc]⟩
  · have h := hsplit (fun x ↦ x * x); rw [dotProduct]; simp only [← sq] at h ⊢; rw [h, hsq]
  · have h := hsplit id; rw [dotProduct]; simpa [onesVec_apply, hsum] using h

private lemma exists_params_132_six :
    ∃ c₀ d₀ e₀ : ℝ, e₀ < 0 ∧ 0 < d₀ ∧ d₀ < c₀ ∧
      c₀ + 3 * d₀ + 2 * e₀ = 0 ∧ c₀ ^ 2 + 3 * d₀ ^ 2 + 2 * e₀ ^ 2 = 1 ∧
      ∃ α β : ℝ, c₀ ^ 5 - α * c₀ - β = 0 ∧ d₀ ^ 5 - α * d₀ - β = 0 ∧ e₀ ^ 5 - α * e₀ - β = 0 := by
  let g : ℝ → ℝ := fun t ↦ h3Poly (-3 - 2 * t) 1 t
  have hcont : Continuous g := by dsimp [g, h3Poly]; fun_prop
  have hg3 : g (-3) = 10 := by dsimp [g, h3Poly]; norm_num
  have hg2 : g (-2) = -2 := by dsimp [g, h3Poly]; norm_num
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (g (-3)) (g (-2)) := by
    rw [hg3, hg2, Set.uIcc_of_ge (by norm_num)]; constructor <;> norm_num
  obtain ⟨t₀, ht₀_mem, hgt₀⟩ := intermediate_value_uIcc hcont.continuousOn h0_mem
  rw [Set.uIcc_of_le (by norm_num)] at ht₀_mem
  have ht₀_lt : t₀ < -2 := lt_of_le_of_ne ht₀_mem.2 fun h ↦ by
    rw [h, hg2] at hgt₀; norm_num at hgt₀
  let C₀ := -3 - 2 * t₀; let M₀ := C₀ ^ 2 + 3 * (1 : ℝ) ^ 2 + 2 * t₀ ^ 2
  have hM_pos : 0 < M₀ := by dsimp [M₀]; positivity
  let s₀ := Real.sqrt M₀
  have hs_pos : 0 < s₀ := Real.sqrt_pos.mpr hM_pos
  let c₀ := C₀ / s₀; let d₀ := 1 / s₀; let e₀ := t₀ / s₀
  have he_neg : e₀ < 0 := div_neg_of_neg_of_pos (by linarith) hs_pos
  have hd_pos : 0 < d₀ := div_pos one_pos hs_pos
  have hdc : d₀ < c₀ := (div_lt_div_iff_of_pos_right hs_pos).mpr (by dsimp [C₀]; linarith)
  have hh3 : h3Poly c₀ d₀ e₀ = 0 := by
    have hsm := h3Poly_smul (1 / s₀) C₀ 1 t₀
    rw [show 1 / s₀ * C₀ = c₀ by dsimp [c₀]; ring, show 1 / s₀ * 1 = d₀ by dsimp [d₀]; ring,
      show 1 / s₀ * t₀ = e₀ by dsimp [e₀]; ring,
      show h3Poly C₀ 1 t₀ = 0 from hgt₀, mul_zero] at hsm
    exact hsm
  refine ⟨c₀, d₀, e₀, he_neg, hd_pos, hdc,
    by dsimp [c₀, d₀, e₀, C₀]; field_simp [hs_pos.ne']; ring, ?_,
    (h3Poly_eq_zero_iff_quintic_kkt (he_neg.trans hd_pos) hdc).mpr hh3⟩
  have hexp : c₀ ^ 2 + 3 * d₀ ^ 2 + 2 * e₀ ^ 2 = M₀ / s₀ ^ 2 := by
    dsimp [c₀, d₀, e₀, M₀]; field_simp [hs_pos.ne']
  rw [hexp, Real.sq_sqrt hM_pos.le, div_self hM_pos.ne']

/-- For `(n, m) = (6, 6)`, the projective stationary set has strictly more than
`(3 ^ (6 - 1) - 1) / 2 = 121` elements (in fact at least `136`). -/
theorem lt_ncard_projectiveStationary_six_six :
    121 < Set.ncard {q : ProjectiveVec 6 | IsProjectiveStationary 6 q} := by
  obtain ⟨c₀, d₀, e₀, he_neg, hd_pos, hdc, hsum0, hsq1, α₀, β₀, hc_kkt, hd_kkt, he_kkt⟩ :=
    exists_params_132_six
  let fam222 : Set (Fin 6 → ℝ) := threeDisjointVec (1 / 2) (-(1 / 2)) 0 '' (disjPairs 2 2 : Set _)
  let pos132 : Set (Fin 6 → ℝ) := threeDisjointVec c₀ d₀ e₀ '' (disjPairs 1 3 : Set _)
  let neg132 : Set (Fin 6 → ℝ) := (fun u ↦ -u) '' pos132
  have h222_props : ∀ u ∈ fam222, IsReformulatedStationary 6 u ∧ ∃ i, u i = 0 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hA2, hB2, hAB⟩ := mem_disjPairs_props hp
    have hsubB : p.2 ⊆ Finset.univ \ p.1 := fun i hi ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.disjoint_right.mp hAB hi⟩
    have hcardC : ((Finset.univ \ p.1) \ p.2).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsubB, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_fin, hA2, hB2]
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [hcardC]; decide)
    simp only [Finset.mem_sdiff] at hi₀
    exact ⟨isStationary_threeDisjointVec (α := 1 / 16) (β := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hp,
      ⟨i₀, by simp [threeDisjointVec, hi₀.1.2, hi₀.2]⟩⟩
  have hpos_props : ∀ u ∈ pos132, IsReformulatedStationary 6 u ∧ (∀ j, u j ≠ 0) ∧
      (∃ j₁ j₂, 0 < u j₁ ∧ 0 < u j₂ ∧ u j₁ ≠ u j₂) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hA1, hB3, hAB⟩ := mem_disjPairs_props hp
    obtain ⟨jA, hjA⟩ := Finset.card_pos.mp (by rw [hA1]; decide)
    obtain ⟨jB, hjB⟩ := Finset.card_pos.mp (by rw [hB3]; decide)
    have hjBA : jB ∉ p.1 := Finset.disjoint_right.mp hAB hjB
    exact ⟨isStationary_threeDisjointVec (by norm_num; linarith) (by norm_num; linarith)
      hc_kkt hd_kkt he_kkt hp,
      fun j ↦ by dsimp [threeDisjointVec]; split_ifs <;> linarith,
      ⟨jA, jB, by simp [threeDisjointVec, hjA, hd_pos.trans hdc],
        by simp [threeDisjointVec, hjBA, hjB, hd_pos],
        by simp [threeDisjointVec, hjA, hjBA, hjB]; linarith⟩⟩
  have hneg_props : ∀ v ∈ neg132, IsReformulatedStationary 6 v ∧ (∀ j, v j ≠ 0) ∧
      (∀ j₁ j₂, 0 < v j₁ → 0 < v j₂ → v j₁ = v j₂) ∧
      (∃ j₁ j₂, v j₁ < 0 ∧ v j₂ < 0 ∧ v j₁ ≠ v j₂) := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hu_stat, hu_no0, j₁, j₂, hj₁, hj₂, hj12⟩ := hpos_props u hu
    obtain ⟨p, _, rfl⟩ := hu
    have hval : ∀ k, 0 < (-threeDisjointVec c₀ d₀ e₀ p) k →
        (-threeDisjointVec c₀ d₀ e₀ p) k = -e₀ := fun k hk ↦ by
      simp only [Pi.neg_apply, threeDisjointVec] at hk ⊢; split_ifs at hk ⊢ <;> linarith
    exact ⟨hu_stat.neg (by decide), fun j h0 ↦ hu_no0 j (neg_eq_zero.mp h0),
      fun k₁ k₂ hk₁ hk₂ ↦ (hval k₁ hk₁).trans (hval k₂ hk₂).symm,
      ⟨j₁, j₂, neg_lt_zero.mpr hj₁, neg_lt_zero.mpr hj₂, fun h ↦ hj12 (neg_inj.mp h)⟩⟩
  have h2val_const : ∀ u ∈ twoValSet 6,
      (∀ j₁ j₂, 0 < u j₁ → 0 < u j₂ → u j₁ = u j₂) ∧
      (∀ j₁ j₂, u j₁ < 0 → u j₂ < 0 → u j₁ = u j₂) := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨hk1, hkn⟩ := card_bounds_of_mem_nonTrivSubsets hA
    have hp : ∀ j, 0 < twoValSubsetVec 6 A j → twoValSubsetVec 6 A j = twoValPos 6 A.card :=
      fun j hj ↦ by
        dsimp [twoValSubsetVec] at hj ⊢; split_ifs at hj ⊢
        · rfl
        · linarith [twoValNeg_neg hk1 hkn]
    have hn : ∀ j, twoValSubsetVec 6 A j < 0 → twoValSubsetVec 6 A j = twoValNeg 6 A.card :=
      fun j hj ↦ by
        dsimp [twoValSubsetVec] at hj ⊢; split_ifs at hj ⊢
        · linarith [twoValPos_pos hk1 hkn]
        · rfl
    exact ⟨fun j₁ j₂ h1 h2 ↦ (hp j₁ h1).trans (hp j₂ h2).symm,
      fun j₁ j₂ h1 h2 ↦ (hn j₁ h1).trans (hn j₂ h2).symm⟩
  have hd_pos_neg : Disjoint pos132 neg132 := Set.disjoint_left.mpr fun u hp hn ↦ by
    obtain ⟨_, _, j₁, j₂, h1, h2, hne⟩ := hpos_props u hp
    exact hne ((hneg_props u hn).2.2.1 j₁ j₂ h1 h2)
  have hd_2_222 : Disjoint (twoValSet 6) fam222 := Set.disjoint_left.mpr fun u hu2 hu222 ↦ by
    obtain ⟨_, i, hi0⟩ := h222_props u hu222
    exact twoValSet_entry_ne_zero hu2 i hi0
  have hd_all : Disjoint (twoValSet 6 ∪ fam222) (pos132 ∪ neg132) := by
    rw [Set.disjoint_left]; rintro u (hu2 | hu222) (hp | hn)
    · obtain ⟨_, _, j₁, j₂, h1, h2, hne⟩ := hpos_props u hp
      exact hne ((h2val_const u hu2).1 j₁ j₂ h1 h2)
    · obtain ⟨_, _, _, j₁, j₂, h1, h2, hne⟩ := hneg_props u hn
      exact hne ((h2val_const u hu2).2 j₁ j₂ h1 h2)
    · obtain ⟨_, i, hi0⟩ := h222_props u hu222; exact (hpos_props u hp).2.1 i hi0
    · obtain ⟨_, i, hi0⟩ := h222_props u hu222; exact (hneg_props u hn).2.1 i hi0
  have hpos_fin : pos132.Finite := (disjPairs 1 3).finite_toSet.image _
  have hneg_fin : neg132.Finite := hpos_fin.image _
  have h222_fin : fam222.Finite := (disjPairs 2 2).finite_toSet.image _
  let witnessSet := (twoValSet 6 ∪ fam222) ∪ (pos132 ∪ neg132)
  have hw_sub : witnessSet ⊆ {u : Fin 6 → ℝ | IsReformulatedStationary 6 u} := by
    rintro u ((hu2 | hu222) | (hp | hn))
    exacts [twoValSet_mem_stationary 6 hu2, (h222_props u hu222).1,
      (hpos_props u hp).1, (hneg_props u hn).1]
  have hw_card : witnessSet.ncard = 272 := by
    rw [Set.ncard_union_eq hd_all ((finite_twoValSet 6).union h222_fin) (hpos_fin.union hneg_fin),
      Set.ncard_union_eq hd_2_222 (finite_twoValSet 6) h222_fin,
      Set.ncard_union_eq hd_pos_neg hpos_fin hneg_fin, ncard_twoValSet (by omega),
      (threeDisjointVec_injOn (by norm_num) (by norm_num) (by norm_num)).ncard_image,
      Set.ncard_coe_finset, card_disjPairs,
      Set.ncard_image_of_injective pos132 neg_injective,
      (threeDisjointVec_injOn hdc.ne' (by linarith) (by linarith)).ncard_image,
      Set.ncard_coe_finset, card_disjPairs]
    decide
  have hle : 272 ≤ Set.ncard {u : Fin 6 → ℝ | IsReformulatedStationary 6 u} :=
    hw_card ▸ Set.ncard_le_ncard hw_sub finite_stationary_six_six
  have hmul := two_mul_ncard_projectiveStationary (n := 6) (by decide : 1 ≤ 6)
    finite_stationary_six_six
  omega

end Papers.arxiv_2303_00274
