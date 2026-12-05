module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Conner, Mateusz Michalek, Michael
   Schindler, Balazs Szendroi, "Polynomial systems admitting a simultaneous solution",
   arXiv:2306.02085, https://arxiv.org/abs/2306.02085, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.12.015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02085.CascadingMatrix

/-!
# Minor Walks and Reduced Minor Walks

This module formalizes the combinatorial characterization of nonzero maximal minors of the
cascading matrices $M_k$ via minor walks and the structural properties of reduced minor walks
from Section 3 of Conner, Michałek, Schindler, and Szendrői (`arXiv:2306.02085`).

## Main declarations

- Minor walks and maximal minors: `IsMinorWalk`, `walkOfRow`, `isMinorWalk_walkOfRow`,
  `rowOfWalk`, `isLexRowStrictMono_rowOfWalk`, `genericCascadingMatrix_rowOfWalk_ne_zero`,
  `equivMinorWalk`, `equivNonzeroMaximalMinorWalk`, `leadingTerm_maximalMinor_eq_monomial_walk`.
- Reduced minor walks: `deleteWalkIdx`, `IsReducedMinorWalk`, `isReducedMinorWalk_iff`,
  `IsReducedMinorWalk.injective`, `IsReducedMinorWalk.eq_of_range_eq`,
  `IsReducedMinorWalk.range_eq_of_subset`, `IsReducedMinorWalk.not_range_ssubset`,
  `IsMinorWalk.exists_reduced_subwalk`, `IsReducedMinorWalk.length_le_two_mul`,
  `altReducedWalk`, `isReducedMinorWalk_altReducedWalk`, `exists_isReducedMinorWalk_length_two_mul`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.02085`, Section 3,
lines 247–327):
- Definition of minor walks and Proposition 10 (lines 247–270): `IsMinorWalk`, `walkOfRow`,
  `rowOfWalk`, `equivMinorWalk`, `equivNonzeroMaximalMinorWalk`,
  `leadingTerm_maximalMinor_eq_monomial_walk`.
- Definition of reduced minor walks and Lemma 11 (`\label{lem:reduced}`, lines 280–327):
  `IsReducedMinorWalk`, `isReducedMinorWalk_iff`, `IsReducedMinorWalk.injective`,
  `IsReducedMinorWalk.eq_of_range_eq`, `IsReducedMinorWalk.range_eq_of_subset`,
  `IsReducedMinorWalk.not_range_ssubset`, `IsMinorWalk.exists_reduced_subwalk`,
  `IsReducedMinorWalk.length_le_two_mul`, `exists_isReducedMinorWalk_length_two_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2306_02085

open MvPolynomial
open scoped MonomialOrder

/-! ### 1. Minor walks and bijection with nonzero maximal minors (`Proposition 10`) -/

section MinorWalk

/-- A sequence `w : Fin len → Fin n × Fin (d + 1)` is a minor walk if `0 < len`, its second
coordinate starts at `0` and ends at `d`, and each step either decreases/preserves the second
coordinate or increases it by `1` while strictly increasing the first coordinate. -/
def IsMinorWalk (n d len : ℕ) (w : Fin len → Fin n × Fin (d + 1)) : Prop :=
  0 < len ∧
    (∀ s : Fin len, ∀ hs : s.1 + 1 < len,
      (w ⟨s.1 + 1, hs⟩).2.1 ≤ (w s).2.1 ∨
        ((w ⟨s.1 + 1, hs⟩).2.1 = (w s).2.1 + 1 ∧ (w s).1.1 < (w ⟨s.1 + 1, hs⟩).1.1)) ∧
    (∀ h0 : 0 < len, (w ⟨0, h0⟩).2.1 = 0) ∧
    (∀ hlast : 0 < len, (w ⟨len - 1, Nat.sub_lt hlast Nat.one_pos⟩).2.1 = d)

private lemma isMinorWalk_step_le_succ {n d len : ℕ} {w : Fin len → Fin n × Fin (d + 1)}
    (hw : IsMinorWalk n d len w) (s : Fin len) (hs : s.1 + 1 < len) :
    (w ⟨s.1 + 1, hs⟩).2.1 ≤ (w s).2.1 + 1 := by
  rcases hw.2.1 s hs with hle | ⟨heq, _⟩ <;> omega

private lemma isMinorWalk_snd_le {n d len : ℕ} {w : Fin len → Fin n × Fin (d + 1)}
    (hw : IsMinorWalk n d len w) (s : Fin len) :
    (w s).2.1 ≤ s.1 := by
  obtain ⟨m, hm⟩ := s
  induction m with
  | zero =>
    have h0 := hw.2.2.1 hm
    exact le_of_eq h0
  | succ m ih =>
    have hstep := isMinorWalk_step_le_succ hw ⟨m, by omega⟩ hm
    have ihm := ih (by omega)
    dsimp only at hstep ihm ⊢
    omega

private lemma isMinorWalk_dist_le {n d len : ℕ} {w : Fin len → Fin n × Fin (d + 1)}
    (hw : IsMinorWalk n d len w) :
    ∀ m : ℕ, ∀ hm : m < len, d ≤ (w ⟨m, hm⟩).2.1 + (len - 1 - m) := by
  have hlen := hw.1
  suffices h : ∀ r : ℕ, r ≤ len - 1 →
      ∀ hm : len - 1 - r < len, d ≤ (w ⟨len - 1 - r, hm⟩).2.1 + r by
    intro m hm
    have h1 := h (len - 1 - m) (by omega) (by omega)
    have hidx : (⟨len - 1 - (len - 1 - m), by omega⟩ : Fin len) = ⟨m, hm⟩ := by
      ext; dsimp only; omega
    rw [hidx] at h1
    exact h1
  intro r
  induction r with
  | zero =>
    intro _ hm
    have hlast := hw.2.2.2 hlen
    have hidx : (⟨len - 1 - 0, hm⟩ : Fin len) = ⟨len - 1, Nat.sub_lt hlen Nat.one_pos⟩ := by
      ext; simp
    rw [hidx, hlast]
    omega
  | succ r ih =>
    intro hr hm
    have hm' : len - 1 - r < len := by omega
    have ihr := ih (by omega) hm'
    have hlt1 : len - 1 - (r + 1) + 1 < len := by omega
    have hstep := isMinorWalk_step_le_succ hw ⟨len - 1 - (r + 1), hm⟩ hlt1
    have hidx : (⟨len - 1 - (r + 1) + 1, hlt1⟩ : Fin len) =
        ⟨len - 1 - r, hm'⟩ := by
      ext; dsimp only; omega
    rw [hidx] at hstep
    omega

/-- In a minor walk of length `d + k`, every index `s` satisfies `s.1 - (w s).2.1 < k`. -/
theorem isMinorWalk_sub_lt {k n d : ℕ} {w : Fin (d + k) → Fin n × Fin (d + 1)}
    (hw : IsMinorWalk n d (d + k) w) (s : Fin (d + k)) :
    s.1 - (w s).2.1 < k := by
  have hdist := isMinorWalk_dist_le hw s.1 s.2
  have hs_eq : (⟨s.1, s.2⟩ : Fin (d + k)) = s := rfl
  rw [hs_eq] at hdist
  have h0 := isMinorWalk_dist_le hw 0 hw.1
  have hv0 := hw.2.2.1 hw.1
  have hlen : 1 ≤ d + k := hw.1
  have hs := s.2
  omega

/-- The lattice walk `Fin (d + k) → Fin n × Fin (d + 1)` associated with a list of rows whose
diagonal entries in `genericCascadingMatrix` are nonzero. -/
def walkOfRow {K : Type*} [CommSemiring K] [Nontrivial K] {k n d : ℕ}
    {row : Fin (d + k) → Fin k × Fin n}
    (hnz : ∀ s : Fin (d + k), genericCascadingMatrix K k n d (row s) s ≠ 0) :
    Fin (d + k) → Fin n × Fin (d + 1) :=
  fun s ↦
    ((row s).2, ⟨s.1 - (row s).1.1,
      Nat.lt_succ_of_le (genericCascadingMatrix_ne_zero_iff.1 (hnz s)).2⟩)

/-- A lexicographically strictly increasing tuple of `d + k` rows with nonzero diagonal entries in
`genericCascadingMatrix` defines a minor walk of length `d + k`. -/
theorem isMinorWalk_walkOfRow {K : Type*} [CommSemiring K] [Nontrivial K] {k n d : ℕ}
    (hk : 1 ≤ k) {row : Fin (d + k) → Fin k × Fin n}
    (hrow : IsLexRowStrictMono row)
    (hnz : ∀ s : Fin (d + k), genericCascadingMatrix K k n d (row s) s ≠ 0) :
    IsMinorWalk n d (d + k) (walkOfRow hnz) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro s hs
    have hlt : s < ⟨s.1 + 1, hs⟩ := Nat.lt_succ_self s.1
    have hb1 := (genericCascadingMatrix_ne_zero_iff.1 (hnz s)).1
    have hb2 := (genericCascadingMatrix_ne_zero_iff.1 (hnz ⟨s.1 + 1, hs⟩)).1
    dsimp only at hb2
    rcases hrow hlt with hr1 | ⟨hr1, hr2⟩
    · left
      simp only [walkOfRow]
      have hrl : (row s).1.1 < (row ⟨s.1 + 1, hs⟩).1.1 := hr1
      omega
    · right
      simp only [walkOfRow]
      have heq : (row s).1.1 = (row ⟨s.1 + 1, hs⟩).1.1 := congrArg Fin.val hr1
      exact ⟨by omega, hr2⟩
  · intro h0
    have hb := (genericCascadingMatrix_ne_zero_iff.1 (hnz ⟨0, h0⟩)).1
    simp only [walkOfRow]
    omega
  · intro hlast
    have hnz_last := genericCascadingMatrix_ne_zero_iff.1
      (hnz ⟨d + k - 1, Nat.sub_lt hlast Nat.one_pos⟩)
    have hb1 := hnz_last.1
    have hb2 := hnz_last.2
    have hr := (row ⟨d + k - 1, Nat.sub_lt hlast Nat.one_pos⟩).1.2
    simp only [walkOfRow]
    dsimp only at hb1 hb2 hr
    omega

/-- The row selection `Fin (d + k) → Fin k × Fin n` associated with a minor walk of length
`d + k`. -/
def rowOfWalk {k n d : ℕ} {w : Fin (d + k) → Fin n × Fin (d + 1)}
    (hw : IsMinorWalk n d (d + k) w) :
    Fin (d + k) → Fin k × Fin n :=
  fun s ↦ (⟨s.1 - (w s).2.1, isMinorWalk_sub_lt hw s⟩, (w s).1)

private lemma isLexRowStrictMono_of_succ {m k n : ℕ} {row : Fin m → Fin k × Fin n}
    (h : ∀ s : Fin m, ∀ hs : s.1 + 1 < m,
      (row s).1 < (row ⟨s.1 + 1, hs⟩).1 ∨
        ((row s).1 = (row ⟨s.1 + 1, hs⟩).1 ∧ (row s).2 < (row ⟨s.1 + 1, hs⟩).2)) :
    IsLexRowStrictMono row := by
  have haux : ∀ (b : ℕ) (hb : b < m) (a : ℕ) (ha : a < m), a < b →
      (row ⟨a, ha⟩).1 < (row ⟨b, hb⟩).1 ∨
        ((row ⟨a, ha⟩).1 = (row ⟨b, hb⟩).1 ∧ (row ⟨a, ha⟩).2 < (row ⟨b, hb⟩).2) := by
    intro b
    induction b with
    | zero => intro _ _ _ hab; omega
    | succ b ih =>
      intro hb a ha hab
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hab) with rfl | hlt
      · exact h ⟨a, ha⟩ hb
      · have h1 := ih (by omega) a ha hlt
        have h2 := h ⟨b, by omega⟩ hb
        rcases h1 with h1a | ⟨h1a, h1b⟩
        · rcases h2 with h2a | ⟨h2a, _⟩
          · exact Or.inl (lt_trans h1a h2a)
          · exact Or.inl (h2a ▸ h1a)
        · rcases h2 with h2a | ⟨h2a, h2b⟩
          · exact Or.inl (h1a ▸ h2a)
          · exact Or.inr ⟨h1a.trans h2a, lt_trans h1b h2b⟩
  intro s t hst
  exact haux t.1 t.2 s.1 s.2 hst

/-- The row list `rowOfWalk hw` is strictly increasing in the lexicographic row order of
`M_k`. -/
theorem isLexRowStrictMono_rowOfWalk {k n d : ℕ} {w : Fin (d + k) → Fin n × Fin (d + 1)}
    (hw : IsMinorWalk n d (d + k) w) :
    IsLexRowStrictMono (rowOfWalk hw) := by
  refine isLexRowStrictMono_of_succ fun s hs ↦ ?_
  have hle1 := isMinorWalk_snd_le hw s
  have hle2 := isMinorWalk_snd_le hw ⟨s.1 + 1, hs⟩
  rcases hw.2.1 s hs with hv | ⟨hv, hu⟩
  · left
    simp only [rowOfWalk, Fin.lt_def]
    dsimp only at hle1 hle2 hv
    omega
  · right
    simp only [rowOfWalk, Fin.ext_iff, Fin.lt_def]
    dsimp only at hle1 hle2 hv hu
    exact ⟨by omega, hu⟩

/-- Every diagonal entry of `genericCascadingMatrix` on `rowOfWalk hw` is nonzero over a
nontrivial coefficient ring. -/
theorem genericCascadingMatrix_rowOfWalk_ne_zero {K : Type*} [CommSemiring K] [Nontrivial K]
    {k n d : ℕ} {w : Fin (d + k) → Fin n × Fin (d + 1)}
    (hw : IsMinorWalk n d (d + k) w) (s : Fin (d + k)) :
    genericCascadingMatrix K k n d (rowOfWalk hw s) s ≠ 0 := by
  rw [genericCascadingMatrix_ne_zero_iff]
  have hle := isMinorWalk_snd_le hw s
  have hvd : (w s).2.1 ≤ d := Nat.lt_succ_iff.1 (w s).2.2
  simp only [rowOfWalk]
  exact ⟨by omega, by omega⟩

/-- **Bijection between nonzero maximal minors and minor walks (Proposition 10).** For `1 ≤ k`,
`walkOfRow` and `rowOfWalk` establish an equivalence between lexicographically ordered `d + k`
row selections with nonzero diagonal entries in `M_k` and minor walks of length `d + k`. -/
def equivMinorWalk (K : Type*) [CommRing K] [Nontrivial K] {k n d : ℕ} (hk : 1 ≤ k) :
    { row : Fin (d + k) → Fin k × Fin n //
        IsLexRowStrictMono row ∧ ∀ s, genericCascadingMatrix K k n d (row s) s ≠ 0 } ≃
      { w : Fin (d + k) → Fin n × Fin (d + 1) // IsMinorWalk n d (d + k) w } where
  toFun r := ⟨walkOfRow r.2.2, isMinorWalk_walkOfRow hk r.2.1 r.2.2⟩
  invFun w := ⟨rowOfWalk w.2, isLexRowStrictMono_rowOfWalk w.2,
    genericCascadingMatrix_rowOfWalk_ne_zero (K := K) w.2⟩
  left_inv r := by
    ext s
    · simp only [rowOfWalk, walkOfRow]
      have hle : (r.1 s).1.1 ≤ s.1 := (genericCascadingMatrix_ne_zero_iff.1 (r.2.2 s)).1
      omega
    · rfl
  right_inv w := by
    ext s
    · rfl
    · simp only [walkOfRow, rowOfWalk]
      have hle : (w.1 s).2.1 ≤ s.1 := isMinorWalk_snd_le w.2 s
      omega

/-- **Bijection between nonzero maximal minors of `M_k` and minor walks (Proposition 10).** For
`1 ≤ k`, the nonzero `(d + k) × (d + k)` maximal minors of `genericCascadingMatrix K k n d`
(indexed by lexicographically strictly increasing row selections) are in bijection with minor
walks of length `d + k`. -/
def equivNonzeroMaximalMinorWalk (K : Type*) [CommRing K] [Nontrivial K] {k n d : ℕ}
    (hk : 1 ≤ k) :
    { row : Fin (d + k) → Fin k × Fin n //
        IsLexRowStrictMono row ∧
          ((genericCascadingMatrix K k n d).submatrix row id).det ≠ 0 } ≃
      { w : Fin (d + k) → Fin n × Fin (d + 1) // IsMinorWalk n d (d + k) w } :=
  (Equiv.subtypeEquivRight fun _ ↦
      and_congr_right fun hrow ↦
        det_submatrix_genericCascadingMatrix_ne_zero_iff (K := K) hrow strictMono_id).trans
    (equivMinorWalk K hk)

/-- **Leading monomial of the maximal minor of a minor walk (Proposition 10).** Under
`cascadingMonomialOrder n d`, the leading term of the maximal minor indexed by `rowOfWalk hw` is
the product of the variables along the walk `w`, counted with multiplicity. -/
theorem leadingTerm_maximalMinor_eq_monomial_walk (K : Type*) [CommRing K] {k n d : ℕ}
    {w : Fin (d + k) → Fin n × Fin (d + 1)} (hw : IsMinorWalk n d (d + k) w) :
    (cascadingMonomialOrder n d).leadingTerm
        ((genericCascadingMatrix K k n d).submatrix (rowOfWalk hw) id).det =
      MvPolynomial.monomial (∑ s : Fin (d + k), Finsupp.single (w s) 1) 1 := by
  rw [leadingTerm_maximalMinor_genericCascadingMatrix (isLexRowStrictMono_rowOfWalk hw)]
  have hdiag :
      (∏ s : Fin (d + k), genericCascadingMatrix K k n d (rowOfWalk hw s) s) =
        ∏ s : Fin (d + k), MvPolynomial.monomial (Finsupp.single (w s) 1) (1 : K) := by
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hle := isMinorWalk_snd_le hw s
    have hvd : (w s).2.1 ≤ d := Nat.lt_succ_iff.1 (w s).2.2
    rw [genericCascadingMatrix_apply_of_mem _ (by simp [rowOfWalk])
      (by simp [rowOfWalk]; omega), MvPolynomial.X]
    congr 3
    ext
    · rfl
    · simp only [rowOfWalk]
      omega
  rw [hdiag]
  induction (Finset.univ : Finset (Fin (d + k))) using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs, ih,
      MvPolynomial.monomial_mul_monomial, one_mul]

end MinorWalk

/-! ### 2. Reduced minor walks (`Lemma 11`, `\label{lem:reduced}`) -/

section ReducedMinorWalk

/-- The order-preserving embedding `Fin (len - 1) → Fin len` skipping index `s : Fin len`. -/
def deleteWalkIdx (len : ℕ) (s : Fin len) (t : Fin (len - 1)) : Fin len :=
  ⟨if t.1 < s.1 then t.1 else t.1 + 1, by
    have ht := t.2
    have hs := s.2
    split_ifs <;> omega⟩

@[simp]
theorem deleteWalkIdx_apply (len : ℕ) (s : Fin len) (t : Fin (len - 1)) :
    deleteWalkIdx len s t =
      ⟨if t.1 < s.1 then t.1 else t.1 + 1, by
        have ht := t.2
        have hs := s.2
        split_ifs <;> omega⟩ :=
  rfl

/-- A minor walk is *reduced* if it is minimal under inclusion, i.e., deleting any single step
never produces a minor walk. -/
def IsReducedMinorWalk (n d len : ℕ) (w : Fin len → Fin n × Fin (d + 1)) : Prop :=
  IsMinorWalk n d len w ∧ ∀ s : Fin len, ¬ IsMinorWalk n d (len - 1) (w ∘ deleteWalkIdx len s)

private lemma isMinorWalk_delete_zero {n d len : ℕ} {w : Fin len → Fin n × Fin (d + 1)}
    (hw : IsMinorWalk n d len w) (hlen : 2 ≤ len)
    (hv1 : ∀ h1 : 1 < len, (w ⟨1, h1⟩).2.1 = 0) :
    IsMinorWalk n d (len - 1) (w ∘ deleteWalkIdx len ⟨0, by omega⟩) := by
  have hdel (t : Fin (len - 1)) :
      deleteWalkIdx len ⟨0, by omega⟩ t = ⟨t.1 + 1, by have := t.2; omega⟩ := by
    ext; simp [deleteWalkIdx]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro s hs
    simp only [Function.comp_apply, hdel]
    have hs2 := s.2
    exact hw.2.1 ⟨s.1 + 1, by omega⟩ (by dsimp only; omega)
  · intro h0
    simp only [Function.comp_apply, hdel]
    exact hv1 (by omega)
  · intro hlast
    simp only [Function.comp_apply, hdel]
    have hidx : (⟨len - 1 - 1 + 1, by omega⟩ : Fin len) =
        ⟨len - 1, Nat.sub_lt hw.1 Nat.one_pos⟩ := by ext; dsimp only; omega
    rw [hidx]
    exact hw.2.2.2 hw.1

private lemma isMinorWalk_delete_last {n d len : ℕ} {w : Fin len → Fin n × Fin (d + 1)}
    (hw : IsMinorWalk n d len w) (hlen : 2 ≤ len)
    (hv2 : ∀ h2 : len - 2 < len, (w ⟨len - 2, h2⟩).2.1 = d) :
    IsMinorWalk n d (len - 1) (w ∘ deleteWalkIdx len ⟨len - 1, by omega⟩) := by
  have hdel (t : Fin (len - 1)) :
      deleteWalkIdx len ⟨len - 1, by omega⟩ t = ⟨t.1, by have := t.2; omega⟩ := by
    ext; simp only [deleteWalkIdx]; split_ifs <;> omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro s hs
    simp only [Function.comp_apply, hdel]
    exact hw.2.1 ⟨s.1, by omega⟩ (by dsimp only; omega)
  · intro h0
    simp only [Function.comp_apply, hdel]
    exact hw.2.2.1 hw.1
  · intro hlast
    simp only [Function.comp_apply, hdel]
    have hidx : (⟨len - 1 - 1, by omega⟩ : Fin len) = ⟨len - 2, by omega⟩ := by
      ext; dsimp only; omega
    rw [hidx]
    exact hv2 (by omega)

private lemma isMinorWalk_delete_mid {n d len : ℕ} {w : Fin len → Fin n × Fin (d + 1)}
    (hw : IsMinorWalk n d len w) {s : Fin len} (hs0 : 1 ≤ s.1) (hs1 : s.1 + 1 < len)
    (hbridge :
      (w ⟨s.1 + 1, hs1⟩).2.1 ≤ (w ⟨s.1 - 1, by omega⟩).2.1 ∨
        ((w ⟨s.1 + 1, hs1⟩).2.1 = (w ⟨s.1 - 1, by omega⟩).2.1 + 1 ∧
          (w ⟨s.1 - 1, by omega⟩).1.1 < (w ⟨s.1 + 1, hs1⟩).1.1)) :
    IsMinorWalk n d (len - 1) (w ∘ deleteWalkIdx len s) := by
  have hlt (t : Fin (len - 1)) (ht : t.1 < s.1) :
      deleteWalkIdx len s t = ⟨t.1, by have := t.2; omega⟩ := by
    ext; simp [deleteWalkIdx, ht]
  have hge (t : Fin (len - 1)) (ht : s.1 ≤ t.1) :
      deleteWalkIdx len s t = ⟨t.1 + 1, by have := t.2; omega⟩ := by
    ext; simp [deleteWalkIdx, not_lt.2 ht]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro t ht
    by_cases ht1 : t.1 + 1 < s.1
    · simp only [Function.comp_apply, hlt t (by omega), hlt ⟨t.1 + 1, ht⟩ ht1]
      exact hw.2.1 ⟨t.1, by omega⟩ (by dsimp only; omega)
    · by_cases ht2 : t.1 + 1 = s.1
      · have h1 : deleteWalkIdx len s t = ⟨s.1 - 1, by omega⟩ := by
          rw [hlt t (by omega)]; ext; dsimp only; omega
        have h2 : deleteWalkIdx len s ⟨t.1 + 1, ht⟩ = ⟨s.1 + 1, hs1⟩ := by
          rw [hge ⟨t.1 + 1, ht⟩ (by dsimp only; omega)]; ext; dsimp only; omega
        simp only [Function.comp_apply, h1, h2]
        exact hbridge
      · have hge1 : s.1 ≤ t.1 := by omega
        have hge2 : s.1 ≤ (⟨t.1 + 1, ht⟩ : Fin (len - 1)).1 := by dsimp only; omega
        simp only [Function.comp_apply, hge t hge1, hge ⟨t.1 + 1, ht⟩ hge2]
        exact hw.2.1 ⟨t.1 + 1, by omega⟩ (by dsimp only; omega)
  · intro h0
    rw [Function.comp_apply, hlt ⟨0, h0⟩ (by dsimp only; omega)]
    exact hw.2.2.1 hw.1
  · intro hlast
    have hidx : deleteWalkIdx len s ⟨len - 1 - 1, Nat.sub_lt hlast Nat.one_pos⟩ =
        ⟨len - 1, Nat.sub_lt hw.1 Nat.one_pos⟩ := by
      rw [hge _ (by dsimp only; omega)]; ext; dsimp only; omega
    rw [Function.comp_apply, hidx]
    exact hw.2.2.2 hw.1

/-- **Characterization of reduced minor walks (`Lemma 11`, `\label{lem:reduced}`).** A minor walk
is reduced if and only if its second coordinate is nondecreasing, equals `1` at index `1` and
`d - 1` at index `len - 2` (when `2 ≤ len`), and at every plateau `v_{s+1} = v_s` it satisfies
`1 ≤ s`, `s + 2 < len`, `v_s = v_{s-1} + 1`, `v_{s+2} = v_{s+1} + 1`, `u_{s+2} ≤ u_s`, and
`u_{s+1} ≤ u_{s-1}` (whence `u_{s+1} < u_s`). -/
theorem isReducedMinorWalk_iff {n d len : ℕ} {w : Fin len → Fin n × Fin (d + 1)} :
    IsReducedMinorWalk n d len w ↔
      IsMinorWalk n d len w ∧
        (∀ s : Fin len, ∀ hs : s.1 + 1 < len, (w s).2.1 ≤ (w ⟨s.1 + 1, hs⟩).2.1) ∧
        (2 ≤ len →
          (∀ h1 : 1 < len, (w ⟨1, h1⟩).2.1 = 1) ∧
          (∀ h2 : len - 2 < len, (w ⟨len - 2, h2⟩).2.1 = d - 1)) ∧
        (∀ s : Fin len, ∀ hs1 : s.1 + 1 < len, (w ⟨s.1 + 1, hs1⟩).2.1 = (w s).2.1 →
          1 ≤ s.1 ∧ s.1 + 2 < len ∧
            (∀ hs0 : s.1 - 1 < len, (w s).2.1 = (w ⟨s.1 - 1, hs0⟩).2.1 + 1) ∧
            (∀ hs2 : s.1 + 2 < len, (w ⟨s.1 + 2, hs2⟩).2.1 = (w ⟨s.1 + 1, hs1⟩).2.1 + 1) ∧
            (∀ hs2 : s.1 + 2 < len, (w ⟨s.1 + 2, hs2⟩).1.1 ≤ (w s).1.1) ∧
            (∀ hs0 : s.1 - 1 < len, (w ⟨s.1 + 1, hs1⟩).1.1 ≤ (w ⟨s.1 - 1, hs0⟩).1.1) ∧
            (w ⟨s.1 + 1, hs1⟩).1.1 < (w s).1.1) := by
  refine ⟨fun ⟨hw, hred⟩ ↦ ?_, fun ⟨hw, hmono, hend, hplat⟩ ↦ ?_⟩
  · have hmono : ∀ s : Fin len, ∀ hs : s.1 + 1 < len,
        (w s).2.1 ≤ (w ⟨s.1 + 1, hs⟩).2.1 := by
      intro s hs
      by_contra! hlt
      have hlen : 2 ≤ len := by omega
      have hs0 : 1 ≤ s.1 := by
        by_contra h0
        have hs_val : s.1 = 0 := by omega
        have hs_eq : s = ⟨0, hw.1⟩ := Fin.ext hs_val
        have hs1_eq : (⟨s.1 + 1, hs⟩ : Fin len) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hv0 := hw.2.2.1 hw.1
        have hlt' : (w ⟨1, by omega⟩).2.1 < (w s).2.1 := by simpa [hs1_eq] using hlt
        have hw_s : w s = w ⟨0, hw.1⟩ := congrArg w hs_eq
        rw [hw_s] at hlt'
        omega
      have hs_lt : s.1 < len := s.2
      have hstep := isMinorWalk_step_le_succ hw ⟨s.1 - 1, by omega⟩ (by dsimp only; omega)
      have hidx :
          (⟨(⟨s.1 - 1, by omega⟩ : Fin len).1 + 1, by dsimp only; omega⟩ : Fin len) = s := by
        ext; dsimp only; omega
      rw [hidx] at hstep
      exact hred s (isMinorWalk_delete_mid hw hs0 hs (Or.inl (by omega)))
    have hend : 2 ≤ len →
        (∀ h1 : 1 < len, (w ⟨1, h1⟩).2.1 = 1) ∧
        (∀ h2 : len - 2 < len, (w ⟨len - 2, h2⟩).2.1 = d - 1) := by
      intro hlen
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · have h0 := hw.2.2.1 hw.1
        have hstep := isMinorWalk_step_le_succ hw ⟨0, hw.1⟩ h1
        have h01 : (⟨0 + 1, h1⟩ : Fin len) = ⟨1, h1⟩ := rfl
        rw [h01] at hstep
        have hm := hmono ⟨0, hw.1⟩ h1
        rw [h01] at hm
        by_contra hne
        exact hred ⟨0, hw.1⟩ (isMinorWalk_delete_zero hw hlen fun h1' ↦ by
          have : (⟨1, h1'⟩ : Fin len) = ⟨1, h1⟩ := rfl
          rw [this]; omega)
      · have hlast := hw.2.2.2 hw.1
        have hstep := isMinorWalk_step_le_succ hw ⟨len - 2, h2⟩ (by dsimp only; omega)
        have hidx : (⟨(⟨len - 2, h2⟩ : Fin len).1 + 1, by dsimp only; omega⟩ : Fin len) =
            ⟨len - 1, Nat.sub_lt hw.1 Nat.one_pos⟩ := by ext; dsimp only; omega
        rw [hidx, hlast] at hstep
        have hvd : (w ⟨len - 2, h2⟩).2.1 ≤ d := Nat.lt_succ_iff.1 (w ⟨len - 2, h2⟩).2.2
        by_contra hne
        convert hred ⟨len - 1, Nat.sub_lt hw.1 Nat.one_pos⟩
          (isMinorWalk_delete_last hw hlen fun h2' ↦ by
            have : (⟨len - 2, h2'⟩ : Fin len) = ⟨len - 2, h2⟩ := rfl
            rw [this]; omega) using 2
    refine ⟨hw, hmono, hend, fun s hs1 hv ↦ ?_⟩
    have hlen : 2 ≤ len := by omega
    have hs0 : 1 ≤ s.1 := by
      by_contra h0
      have hs_val : s.1 = 0 := by omega
      have hs_eq : s = ⟨0, hw.1⟩ := Fin.ext hs_val
      have hs1_eq : (⟨s.1 + 1, hs1⟩ : Fin len) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hv0 := hw.2.2.1 hw.1
      have hv1 := (hend hlen).1 (by omega)
      have hv' : (w ⟨1, by omega⟩).2.1 = (w s).2.1 := by simpa [hs1_eq] using hv
      have hw_s : w s = w ⟨0, hw.1⟩ := congrArg w hs_eq
      rw [hw_s] at hv'
      omega
    have hs2 : s.1 + 2 < len := by
      by_contra hge
      have hlen2 : len - 2 < len := by omega
      have hs_lt : s.1 < len := s.2
      have hs_eq : s = ⟨len - 2, hlen2⟩ := by ext; dsimp only; omega
      have hv2 := (hend hlen).2 hlen2
      have hlast := hw.2.2.2 hw.1
      have hidx : (⟨len - 2 + 1, by omega⟩ : Fin len) =
          ⟨len - 1, Nat.sub_lt hw.1 Nat.one_pos⟩ := by ext; dsimp only; omega
      have hv' : (w ⟨len - 2 + 1, by omega⟩).2.1 = (w ⟨len - 2, hlen2⟩).2.1 := by
        simpa [hs_eq] using hv
      rw [hidx, hlast] at hv'
      have hv1 := (hend hlen).1 (by omega)
      have hv0 := hw.2.2.1 hw.1
      have hle01 := hmono ⟨0, hw.1⟩ (by omega)
      have h01 : (⟨0 + 1, (by omega : 1 < len)⟩ : Fin len) = ⟨1, (by omega : 1 < len)⟩ := rfl
      rw [h01] at hle01
      omega
    have hvs0 : ∀ h0 : s.1 - 1 < len, (w s).2.1 = (w ⟨s.1 - 1, h0⟩).2.1 + 1 := by
      intro h0
      have hs_lt : s.1 < len := s.2
      have hm := hmono ⟨s.1 - 1, h0⟩ (by dsimp only; omega)
      have hst := isMinorWalk_step_le_succ hw ⟨s.1 - 1, h0⟩ (by dsimp only; omega)
      have hidx : (⟨(⟨s.1 - 1, h0⟩ : Fin len).1 + 1, by dsimp only; omega⟩ : Fin len) = s := by
        ext; dsimp only; omega
      rw [hidx] at hm hst
      by_contra hne
      exact hred s (isMinorWalk_delete_mid hw hs0 hs1 (Or.inl (by omega)))
    have hvs2 : ∀ h2 : s.1 + 2 < len, (w ⟨s.1 + 2, h2⟩).2.1 = (w ⟨s.1 + 1, hs1⟩).2.1 + 1 := by
      intro h2
      have hm := hmono ⟨s.1 + 1, hs1⟩ h2
      have hst := isMinorWalk_step_le_succ hw ⟨s.1 + 1, hs1⟩ h2
      have hidx : (⟨s.1 + 1 + 1, h2⟩ : Fin len) = ⟨s.1 + 2, h2⟩ := rfl
      rw [hidx] at hm hst
      by_contra hne
      have hidx_s2 : (⟨(⟨s.1 + 1, hs1⟩ : Fin len).1 + 1, h2⟩ : Fin len) = ⟨s.1 + 2, h2⟩ := rfl
      have hidx_s0 : ∀ h0' : (⟨s.1 + 1, hs1⟩ : Fin len).1 - 1 < len,
          (⟨(⟨s.1 + 1, hs1⟩ : Fin len).1 - 1, h0'⟩ : Fin len) = s := fun _ ↦ by
        ext; dsimp only; omega
      refine hred ⟨s.1 + 1, hs1⟩
        (isMinorWalk_delete_mid hw (by dsimp only; omega) h2 (Or.inl ?_))
      rw [hidx_s2, hidx_s0]
      omega
    have hus2 : ∀ h2 : s.1 + 2 < len, (w ⟨s.1 + 2, h2⟩).1.1 ≤ (w s).1.1 := by
      intro h2
      by_contra! hgt
      have hv2 : (w ⟨s.1 + 2, h2⟩).2.1 = (w ⟨s.1 + 1, hs1⟩).2.1 + 1 := hvs2 h2
      have hidx_s2 : (⟨(⟨s.1 + 1, hs1⟩ : Fin len).1 + 1, h2⟩ : Fin len) = ⟨s.1 + 2, h2⟩ := rfl
      have hidx_s0 : ∀ h0' : (⟨s.1 + 1, hs1⟩ : Fin len).1 - 1 < len,
          (⟨(⟨s.1 + 1, hs1⟩ : Fin len).1 - 1, h0'⟩ : Fin len) = s := fun _ ↦ by
        ext; dsimp only; omega
      refine hred ⟨s.1 + 1, hs1⟩
        (isMinorWalk_delete_mid hw (by dsimp only; omega) h2 (Or.inr ⟨?_, ?_⟩))
      · have h_lhs : (w ⟨(⟨s.1 + 1, hs1⟩ : Fin len).1 + 1, h2⟩).2.1 = (w ⟨s.1 + 2, h2⟩).2.1 := rfl
        have h_rhs : (w ⟨(⟨s.1 + 1, hs1⟩ : Fin len).1 - 1, by dsimp only; omega⟩).2.1 =
            (w s).2.1 := by
          congr 2
        rw [h_lhs, h_rhs, hv2, hv]
      · change (w ⟨(⟨s.1 + 1, hs1⟩ : Fin len).1 + 1, h2⟩).1.1 > _
        rw [hidx_s2, hidx_s0]
        exact hgt
    have hus0 : ∀ h0 : s.1 - 1 < len, (w ⟨s.1 + 1, hs1⟩).1.1 ≤ (w ⟨s.1 - 1, h0⟩).1.1 := by
      intro h0
      by_contra! hgt
      have hv0 := hvs0 h0
      exact hred s (isMinorWalk_delete_mid hw hs0 hs1 (Or.inr ⟨by omega, hgt⟩))
    have hu_lt : (w ⟨s.1 + 1, hs1⟩).1.1 < (w s).1.1 := by
      have hv2 := hvs2 hs2
      rcases hw.2.1 ⟨s.1 + 1, hs1⟩ hs2 with hle | ⟨_, hlt⟩
      · have : (⟨s.1 + 1 + 1, hs2⟩ : Fin len) = ⟨s.1 + 2, hs2⟩ := rfl
        rw [this] at hle
        omega
      · have : (⟨s.1 + 1 + 1, hs2⟩ : Fin len) = ⟨s.1 + 2, hs2⟩ := rfl
        rw [this] at hlt
        exact lt_of_lt_of_le hlt (hus2 hs2)
    exact ⟨hs0, hs2, hvs0, hvs2, hus2, hus0, hu_lt⟩
  · refine ⟨hw, fun s hw' ↦ ?_⟩
    have hlen : 2 ≤ len := by have := hw'.1; omega
    by_cases hs0 : s.1 = 0
    · have hv0 := hw'.2.2.1 hw'.1
      have hdel0 : deleteWalkIdx len s ⟨0, hw'.1⟩ = ⟨1, by omega⟩ := by
        ext; simp [deleteWalkIdx, hs0]
      rw [Function.comp_apply, hdel0] at hv0
      have hv1 := (hend hlen).1 (by omega)
      omega
    · by_cases hslast : s.1 = len - 1
      · have hlast := hw'.2.2.2 hw'.1
        have hidx : deleteWalkIdx len s
            ⟨len - 1 - 1, Nat.sub_lt hw'.1 Nat.one_pos⟩ = ⟨len - 2, by omega⟩ := by
          ext; simp only [deleteWalkIdx]; split_ifs <;> omega
        rw [Function.comp_apply, hidx] at hlast
        have hv2 := (hend hlen).2 (by omega)
        have hv1 := (hend hlen).1 (by omega)
        have hv0 := hw.2.2.1 hw.1
        have hm01 := hmono ⟨0, hw.1⟩ (by omega)
        omega
      · have hs_lt : s.1 < len := s.2
        have h1 : deleteWalkIdx len s ⟨s.1 - 1, by omega⟩ = ⟨s.1 - 1, by omega⟩ := by
          ext; simp only [deleteWalkIdx]; split_ifs <;> omega
        have h2 : deleteWalkIdx len s ⟨s.1, by omega⟩ = ⟨s.1 + 1, by omega⟩ := by
          ext; simp only [deleteWalkIdx]; split_ifs <;> omega
        have hstep := hw'.2.1 ⟨s.1 - 1, by omega⟩ (by dsimp only; omega)
        have hidx : (⟨(⟨s.1 - 1, by omega⟩ : Fin (len - 1)).1 + 1, by dsimp only; omega⟩ :
            Fin (len - 1)) = ⟨s.1, by omega⟩ := by ext; dsimp only; omega
        rw [hidx] at hstep
        simp only [Function.comp_apply, h1, h2] at hstep
        have hm1 := hmono ⟨s.1 - 1, by omega⟩ (by dsimp only; omega)
        have hm2 := hmono s (by omega)
        have hidx1 : (⟨(⟨s.1 - 1, by omega⟩ : Fin len).1 + 1, by dsimp only; omega⟩ : Fin len) =
            s := by ext; dsimp only; omega
        rw [hidx1] at hm1
        rcases hstep with hle | ⟨heq, hlt⟩
        · have hv_eq : (w ⟨s.1 + 1, by omega⟩).2.1 = (w s).2.1 := by omega
          have hp := hplat s (by omega) hv_eq
          have hvs0 := hp.2.2.1 (by omega)
          omega
        · rcases eq_or_lt_of_le hm2 with heq2 | hlt2
          · have hp := hplat s (by omega) heq2.symm
            have hus0 := hp.2.2.2.2.2.1 (by omega)
            have hlt' : (w ⟨s.1 - 1, by omega⟩).1.1 < (w ⟨s.1 + 1, by omega⟩).1.1 := by
              convert hlt using 2
            exact not_lt_of_ge hus0 hlt'
          · have hv_eq_prev :
                (w ⟨(⟨s.1 - 1, by omega⟩ : Fin len).1 + 1, by dsimp only; omega⟩).2.1 =
                (w ⟨s.1 - 1, by omega⟩).2.1 := by
              rw [hidx1]
              have : (w ⟨s.1 + 1, by omega⟩).2.1 = (w ⟨s.1 - 1, by omega⟩).2.1 + 1 := heq
              omega
            have hp := hplat ⟨s.1 - 1, by omega⟩ (by dsimp only; omega) hv_eq_prev
            have hus2 := hp.2.2.2.2.1 (by dsimp only; omega)
            have hidx2 : (⟨(⟨s.1 - 1, by omega⟩ : Fin len).1 + 2, by dsimp only; omega⟩ : Fin len) =
                ⟨s.1 + 1, by omega⟩ := by
              ext; dsimp only; omega
            have hus2' : (w ⟨s.1 + 1, by omega⟩).1.1 ≤ (w ⟨s.1 - 1, by omega⟩).1.1 := by
              simpa only [hidx2] using hus2
            have hlt' : (w ⟨s.1 - 1, by omega⟩).1.1 < (w ⟨s.1 + 1, by omega⟩).1.1 := by
              convert hlt using 2
            exact not_lt_of_ge hus2' hlt'

private lemma isReducedMinorWalk_snd_monotone {n d len : ℕ} {w : Fin len → Fin n × Fin (d + 1)}
    (hw : IsReducedMinorWalk n d len w) :
    Monotone (fun s : Fin len ↦ (w s).2.1) := by
  have hmono := (isReducedMinorWalk_iff.1 hw).2.1
  have hnat : ∀ (ib ia : ℕ) (ha : ia < len) (hb : ib < len),
      ia ≤ ib → (w ⟨ia, ha⟩).2.1 ≤ (w ⟨ib, hb⟩).2.1 := by
    intro ib
    induction ib with
    | zero =>
      intro ia ha hb hib
      have h0 : ia = 0 := by omega
      subst h0
      exact le_rfl
    | succ ib ih =>
      intro ia ha hb hib
      rcases eq_or_lt_of_le hib with h_eq | hlt
      · subst h_eq
        exact le_rfl
      · exact le_trans (ih ia ha (by omega) (by omega)) (hmono ⟨ib, by omega⟩ hb)
  intro a b hab
  exact hnat b.1 a.1 a.2 b.2 hab

private lemma isReducedMinorWalk_jump_forbidden {n d len : ℕ} {w : Fin len → Fin n × Fin (d + 1)}
    (hw : IsReducedMinorWalk n d len w) {s t : Fin len} (hst : s.1 + 2 ≤ t.1) :
    (w s).2.1 + 2 ≤ (w t).2.1 ∨
      ((w t).2.1 = (w s).2.1 + 1 ∧ (w t).1.1 ≤ (w s).1.1) := by
  obtain ⟨_, hmono, _, hplat⟩ := isReducedMinorWalk_iff.1 hw
  have hsnd := isReducedMinorWalk_snd_monotone hw
  have hstep2 : ∀ (m : ℕ) (hm : m + 2 < len),
      (w ⟨m, by omega⟩).2.1 + 1 ≤ (w ⟨m + 2, hm⟩).2.1 := by
    intro m hm
    have hm1 : (w ⟨m, by omega⟩).2.1 ≤ (w ⟨m + 1, by omega⟩).2.1 :=
      hmono ⟨m, by omega⟩ (show m + 1 < len by omega)
    have hm2 : (w ⟨m + 1, by omega⟩).2.1 ≤ (w ⟨m + 2, hm⟩).2.1 :=
      hmono ⟨m + 1, by omega⟩ hm
    rcases eq_or_lt_of_le hm1 with heq1 | hlt1
    · have hp := hplat ⟨m, by omega⟩ (show m + 1 < len by omega) heq1.symm
      have hv2 : (w ⟨m + 2, hm⟩).2.1 = (w ⟨m + 1, by omega⟩).2.1 + 1 := hp.2.2.2.1 hm
      omega
    · omega
  obtain ⟨wf1, hwf1⟩ : ∃ f : ℕ → ℕ, ∀ (i : ℕ) (hi : i < len), f i = (w ⟨i, hi⟩).1.1 :=
    ⟨fun i ↦ if hi : i < len then (w ⟨i, hi⟩).1.1 else 0, fun i hi ↦ by simp [hi]⟩
  obtain ⟨wf2, hwf2⟩ : ∃ f : ℕ → ℕ, ∀ (i : ℕ) (hi : i < len), f i = (w ⟨i, hi⟩).2.1 :=
    ⟨fun i ↦ if hi : i < len then (w ⟨i, hi⟩).2.1 else 0, fun i hi ↦ by simp [hi]⟩
  have hwf1_fin : ∀ x : Fin len, wf1 x.1 = (w x).1.1 := fun x ↦ by
    rw [hwf1 x.1 x.2]
  have hwf2_fin : ∀ x : Fin len, wf2 x.1 = (w x).2.1 := fun x ↦ by
    rw [hwf2 x.1 x.2]
  have hmono_nat : ∀ i : ℕ, i + 1 < len → wf2 i ≤ wf2 (i + 1) := by
    intro i hi
    rw [hwf2 i (by omega), hwf2 (i + 1) hi]
    exact hmono ⟨i, by omega⟩ hi
  have hstep2_nat : ∀ i : ℕ, i + 2 < len → wf2 i + 1 ≤ wf2 (i + 2) := by
    intro i hi
    rw [hwf2 i (by omega), hwf2 (i + 2) hi]
    exact hstep2 i hi
  have hplat_nat : ∀ i : ℕ, i + 1 < len → wf2 (i + 1) = wf2 i →
      1 ≤ i ∧ i + 2 < len ∧ wf2 i = wf2 (i - 1) + 1 ∧ wf2 (i + 2) = wf2 (i + 1) + 1 ∧
        wf1 (i + 2) ≤ wf1 i ∧ wf1 (i + 1) ≤ wf1 (i - 1) ∧ wf1 (i + 1) < wf1 i := by
    intro i hi hvi
    rw [hwf2 (i + 1) hi, hwf2 i (by omega)] at hvi
    have hp := hplat ⟨i, by omega⟩ hi hvi
    refine ⟨hp.1, hp.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hwf2 i (by omega), hwf2 (i - 1) (by omega)]; exact hp.2.2.1 (by omega)
    · rw [hwf2 (i + 2) hp.2.1, hwf2 (i + 1) hi]; exact hp.2.2.2.1 hp.2.1
    · rw [hwf1 (i + 2) hp.2.1, hwf1 i (by omega)]; exact hp.2.2.2.2.1 hp.2.1
    · rw [hwf1 (i + 1) hi, hwf1 (i - 1) (by omega)]; exact hp.2.2.2.2.2.1 (by omega)
    · rw [hwf1 (i + 1) hi, hwf1 i (by omega)]; exact hp.2.2.2.2.2.2
  rw [← hwf2_fin s, ← hwf2_fin t, ← hwf1_fin s, ← hwf1_fin t]
  have ht_lt : t.1 < len := t.2
  rcases eq_or_lt_of_le hst with heq | hgt
  · rw [← heq] at ht_lt ⊢
    have hm1 := hmono_nat s.1 (by omega)
    have hm2 := hmono_nat (s.1 + 1) (by omega)
    have h2_eq : wf2 (s.1 + 1 + 1) = wf2 (s.1 + 2) := congrArg wf2 (by omega)
    rw [h2_eq] at hm2
    rcases eq_or_lt_of_le hm1 with heq1 | hlt1
    · obtain ⟨_, _, _, hv2, hu2, _, _⟩ := hplat_nat s.1 (by omega) heq1.symm
      exact Or.inr ⟨by omega, hu2⟩
    · rcases eq_or_lt_of_le hm2 with heq2 | hlt2
      · obtain ⟨_, _, hv1_eq, _, _, hus0, _⟩ :=
          hplat_nat (s.1 + 1) (by omega) (by rw [h2_eq]; exact heq2.symm)
        have hv1_eq' : wf2 (s.1 + 1) = wf2 s.1 + 1 := by
          have e2 : wf2 (s.1 + 1 - 1) = wf2 s.1 := congrArg wf2 (by omega)
          rwa [e2] at hv1_eq
        have hus0' : wf1 (s.1 + 2) ≤ wf1 s.1 := by
          have e1 : wf1 (s.1 + 1 + 1) = wf1 (s.1 + 2) := congrArg wf1 (by omega)
          have e2 : wf1 (s.1 + 1 - 1) = wf1 s.1 := congrArg wf1 (by omega)
          rwa [e1, e2] at hus0
        exact Or.inr ⟨heq2.symm.trans hv1_eq', hus0'⟩
      · exact Or.inl (by omega)
  · have hs2 := hstep2_nat s.1 (by omega)
    have hm23 := hmono_nat (s.1 + 2) (by omega)
    have h3_eq : wf2 (s.1 + 2 + 1) = wf2 (s.1 + 3) := congrArg wf2 (by omega)
    rw [h3_eq] at hm23
    rcases eq_or_lt_of_le (show s.1 + 3 ≤ t.1 by omega) with heq3 | hgt3
    · rw [← heq3] at ht_lt ⊢
      have hm1 := hmono_nat s.1 (by omega)
      rcases eq_or_lt_of_le hm23 with heq23 | hlt23
      · obtain ⟨_, _, hv2_eq, _, _, hu31, _⟩ :=
          hplat_nat (s.1 + 2) (by omega) (by rw [h3_eq]; exact heq23.symm)
        have hv2_eq' : wf2 (s.1 + 2) = wf2 (s.1 + 1) + 1 := by
          have e1 : wf2 (s.1 + 2 - 1) = wf2 (s.1 + 1) := congrArg wf2 (by omega)
          rwa [e1] at hv2_eq
        have hu31' : wf1 (s.1 + 3) ≤ wf1 (s.1 + 1) := by
          have e1 : wf1 (s.1 + 2 + 1) = wf1 (s.1 + 3) := congrArg wf1 (by omega)
          have e2 : wf1 (s.1 + 2 - 1) = wf1 (s.1 + 1) := congrArg wf1 (by omega)
          rwa [e1, e2] at hu31
        rcases eq_or_lt_of_le hm1 with heq01 | hlt01
        · obtain ⟨_, _, _, _, _, _, hu10⟩ := hplat_nat s.1 (by omega) heq01.symm
          exact Or.inr ⟨by omega, le_trans hu31' (le_of_lt hu10)⟩
        · exact Or.inl (by omega)
      · exact Or.inl (by omega)
    · left
      have h4 : s.1 + 4 < len := by have := t.2; omega
      have hs4 := hstep2_nat (s.1 + 2) (by omega)
      have h4_eq : wf2 (s.1 + 2 + 2) = wf2 (s.1 + 4) := congrArg wf2 (by omega)
      rw [h4_eq] at hs4
      have htail : wf2 (s.1 + 4) ≤ wf2 t.1 := by
        rw [hwf2 (s.1 + 4) h4, hwf2_fin t]
        exact hsnd (Fin.mk_le_mk.2 (show s.1 + 4 ≤ t.1 by omega))
      omega

/-- A reduced minor walk visits every lattice vertex at most once (`Lemma 11`). -/
theorem IsReducedMinorWalk.injective {n d len : ℕ} {w : Fin len → Fin n × Fin (d + 1)}
    (hw : IsReducedMinorWalk n d len w) :
    Function.Injective w := by
  intro s t heq
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have hlt' : s.1 + 1 ≤ t.1 := Nat.succ_le_of_lt hlt
    rcases eq_or_lt_of_le hlt' with hs1 | hs2
    · have ht_eq : t = ⟨s.1 + 1, by omega⟩ := Fin.ext hs1.symm
      have hv : (w ⟨s.1 + 1, by omega⟩).2.1 = (w s).2.1 := by
        rw [← ht_eq]; exact congrArg (fun p ↦ p.2.1) heq.symm
      have hu : (w ⟨s.1 + 1, by omega⟩).1.1 = (w s).1.1 := by
        rw [← ht_eq]; exact congrArg (fun p ↦ p.1.1) heq.symm
      have hp := (isReducedMinorWalk_iff.1 hw).2.2.2 s (by omega) hv
      omega
    · have hjump := isReducedMinorWalk_jump_forbidden hw hs2
      have hv : (w s).2.1 = (w t).2.1 := congrArg (fun p ↦ p.2.1) heq
      omega
  · rfl
  · have hgt' : t.1 + 1 ≤ s.1 := Nat.succ_le_of_lt hgt
    rcases eq_or_lt_of_le hgt' with ht1 | ht2
    · have hs_eq : s = ⟨t.1 + 1, by omega⟩ := Fin.ext ht1.symm
      have hv : (w ⟨t.1 + 1, by omega⟩).2.1 = (w t).2.1 := by
        rw [← hs_eq]; exact congrArg (fun p ↦ p.2.1) heq
      have hu : (w ⟨t.1 + 1, by omega⟩).1.1 = (w t).1.1 := by
        rw [← hs_eq]; exact congrArg (fun p ↦ p.1.1) heq
      have hp := (isReducedMinorWalk_iff.1 hw).2.2.2 t (by omega) hv
      omega
    · have hjump := isReducedMinorWalk_jump_forbidden hw ht2
      have hv : (w t).2.1 = (w s).2.1 := congrArg (fun p ↦ p.2.1) heq.symm
      omega

/-- **Uniqueness of reduced minor walks (`Lemma 11`, `\label{lem:reduced}`).** Two reduced minor
walks visiting the exact same set of lattice vertices have the same length and coincide
pointwise. -/
theorem IsReducedMinorWalk.eq_of_range_eq {n d len₁ len₂ : ℕ}
    {w₁ : Fin len₁ → Fin n × Fin (d + 1)} {w₂ : Fin len₂ → Fin n × Fin (d + 1)}
    (hw₁ : IsReducedMinorWalk n d len₁ w₁) (hw₂ : IsReducedMinorWalk n d len₂ w₂)
    (hrange : Set.range w₁ = Set.range w₂) :
    ∃ hlen : len₁ = len₂, ∀ s : Fin len₁, w₁ s = w₂ ⟨s.1, hlen ▸ s.2⟩ := by
  have hcard : len₁ = len₂ := by
    have h1 : (Finset.univ.image w₁).card = len₁ := by
      rw [Finset.card_image_of_injective _ hw₁.injective, Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.image w₂).card = len₂ := by
      rw [Finset.card_image_of_injective _ hw₂.injective, Finset.card_univ, Fintype.card_fin]
    have himg : Finset.univ.image w₁ = Finset.univ.image w₂ := by
      ext x
      simpa using Set.ext_iff.1 hrange x
    rw [← h1, himg, h2]
  subst hcard
  refine ⟨rfl, ?_⟩
  have hex : ∀ j : Fin len₁, ∃ r : Fin len₁, w₂ r = w₁ j := fun j ↦
    Set.mem_range.1 (hrange ▸ Set.mem_range_self j)
  choose f hf using hex
  have hf_inj : Function.Injective f := fun a b hab ↦
    hw₁.injective (by rw [← hf a, ← hf b, hab])
  have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
  have hf0 : f ⟨0, hw₁.1.1⟩ = ⟨0, hw₂.1.1⟩ := by
    have hv0 : (w₂ (f ⟨0, hw₁.1.1⟩)).2.1 = 0 := by rw [hf, hw₁.1.2.2.1 hw₁.1.1]
    by_contra hne
    have hpos : 1 ≤ (f ⟨0, hw₁.1.1⟩).1 := by
      have : (f ⟨0, hw₁.1.1⟩).1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      omega
    have hlen : 2 ≤ len₁ := by
      have := (f ⟨0, hw₁.1.1⟩).2
      omega
    have hv1 := (isReducedMinorWalk_iff.1 hw₂).2.2.1 hlen |>.1 (by omega)
    have hm := isReducedMinorWalk_snd_monotone hw₂
      (show (⟨1, by omega⟩ : Fin len₁) ≤ f ⟨0, hw₁.1.1⟩ from Fin.mk_le_mk.2 hpos)
    have hm' : (1 : ℕ) ≤ (w₂ (f ⟨0, hw₁.1.1⟩)).2.1 := hv1.symm.trans_le hm
    omega
  have hf_le : ∀ m : ℕ, ∀ hm : m < len₁, (f ⟨m, hm⟩).1 ≤ m := by
    intro m
    induction m with
    | zero =>
      intro hm
      have : (⟨0, hm⟩ : Fin len₁) = ⟨0, hw₁.1.1⟩ := rfl
      rw [this, hf0]
    | succ m ih =>
      intro hm
      have ihm := ih (by omega)
      have hstep := hw₁.1.2.1 ⟨m, by omega⟩ hm
      rw [← hf ⟨m, by omega⟩, ← hf ⟨m + 1, hm⟩] at hstep
      have hnot_jump : ¬ ((f ⟨m, by omega⟩).1 + 2 ≤ (f ⟨m + 1, hm⟩).1) := by
        intro hjump
        rcases isReducedMinorWalk_jump_forbidden hw₂ hjump with h1 | ⟨h1, h2⟩ <;> omega
      omega
  have hf_eq : ∀ j : Fin len₁, f j = j := by
    have hsum : ∑ j : Fin len₁, (f j).1 = ∑ j : Fin len₁, j.1 :=
      Fintype.sum_bijective f ⟨hf_inj, hf_surj⟩ _ _ fun _ ↦ rfl
    have heq_val := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hf_le j.1 j.2)).1 hsum
    exact fun j ↦ Fin.ext (heq_val j (Finset.mem_univ j))
  intro s
  rw [← hf s, hf_eq s]

/-- **Minimality of visited vertex sets of reduced minor walks (`Lemma 11`,
`\label{lem:reduced}`).** No minor walk can visit a proper subset of the vertices visited by a
reduced minor walk. -/
theorem IsReducedMinorWalk.range_eq_of_subset {n d len₁ len₂ : ℕ}
    {w₁ : Fin len₁ → Fin n × Fin (d + 1)} {w₂ : Fin len₂ → Fin n × Fin (d + 1)}
    (hw₁ : IsReducedMinorWalk n d len₁ w₁) (hw₂ : IsMinorWalk n d len₂ w₂)
    (hsub : Set.range w₂ ⊆ Set.range w₁) :
    Set.range w₂ = Set.range w₁ := by
  have hex : ∀ r : Fin len₂, ∃ j : Fin len₁, w₁ j = w₂ r := fun r ↦
    Set.mem_range.1 (hsub ⟨r, rfl⟩)
  choose f hf using hex
  have hf0 : f ⟨0, hw₂.1⟩ = ⟨0, hw₁.1.1⟩ := by
    have hv0 : (w₁ (f ⟨0, hw₂.1⟩)).2.1 = 0 := by rw [hf, hw₂.2.2.1 hw₂.1]
    by_contra hne
    have hpos : 1 ≤ (f ⟨0, hw₂.1⟩).1 := by
      have : (f ⟨0, hw₂.1⟩).1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      omega
    have hlen : 2 ≤ len₁ := by have := (f ⟨0, hw₂.1⟩).2; omega
    have hv1 := (isReducedMinorWalk_iff.1 hw₁).2.2.1 hlen |>.1 (by omega)
    have hm := isReducedMinorWalk_snd_monotone hw₁
      (show (⟨1, by omega⟩ : Fin len₁) ≤ f ⟨0, hw₂.1⟩ from Fin.mk_le_mk.2 hpos)
    have hm' : (1 : ℕ) ≤ (w₁ (f ⟨0, hw₂.1⟩)).2.1 := hv1.symm.trans_le hm
    omega
  have hflast : f ⟨len₂ - 1, Nat.sub_lt hw₂.1 Nat.one_pos⟩ =
      ⟨len₁ - 1, Nat.sub_lt hw₁.1.1 Nat.one_pos⟩ := by
    have hvd : (w₁ (f ⟨len₂ - 1, Nat.sub_lt hw₂.1 Nat.one_pos⟩)).2.1 = d := by
      rw [hf, hw₂.2.2.2 hw₂.1]
    by_contra hne
    have hlt_last : (f ⟨len₂ - 1, Nat.sub_lt hw₂.1 Nat.one_pos⟩).1 < len₁ - 1 := by
      have h1 := (f ⟨len₂ - 1, Nat.sub_lt hw₂.1 Nat.one_pos⟩).2
      have h2 : (f ⟨len₂ - 1, Nat.sub_lt hw₂.1 Nat.one_pos⟩).1 ≠ len₁ - 1 :=
        fun h ↦ hne (Fin.ext h)
      omega
    have hlen : 2 ≤ len₁ := by omega
    have hv1 := (isReducedMinorWalk_iff.1 hw₁).2.2.1 hlen |>.1 (by omega)
    have hd1 : 1 ≤ d := by
      have := (w₁ ⟨1, by omega⟩).2.2
      omega
    have hvlast := (isReducedMinorWalk_iff.1 hw₁).2.2.1 hlen |>.2 (by omega)
    have hm := isReducedMinorWalk_snd_monotone hw₁
      (show f ⟨len₂ - 1, Nat.sub_lt hw₂.1 Nat.one_pos⟩ ≤ ⟨len₁ - 2, by omega⟩ from
        Fin.mk_le_mk.2 (by omega))
    have hm' : (w₁ (f ⟨len₂ - 1, Nat.sub_lt hw₂.1 Nat.one_pos⟩)).2.1 ≤ d - 1 :=
      hm.trans hvlast.le
    omega
  have hf_step : ∀ r : Fin len₂, ∀ hr : r.1 + 1 < len₂,
      (f ⟨r.1 + 1, hr⟩).1 ≤ (f r).1 + 1 := by
    intro r hr
    by_contra! hjump
    have hstep := hw₂.2.1 r hr
    rw [← hf r, ← hf ⟨r.1 + 1, hr⟩] at hstep
    rcases isReducedMinorWalk_jump_forbidden hw₁ (show (f r).1 + 2 ≤ (f ⟨r.1 + 1, hr⟩).1 by omega)
      with h1 | ⟨h1, h2⟩ <;> omega
  refine Set.Subset.antisymm hsub ?_
  rintro _ ⟨j, rfl⟩
  let S : Finset (Fin len₂) := Finset.univ.filter fun r : Fin len₂ ↦ (f r).1 ≤ j.1
  have hS_ne : S.Nonempty := ⟨⟨0, hw₂.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    rw [hf0]; exact Nat.zero_le _⟩⟩
  let r₀ : Fin len₂ := S.max' hS_ne
  have hr₀_le : (f r₀).1 ≤ j.1 := (Finset.mem_filter.1 (S.max'_mem hS_ne)).2
  have hfr₀ : f r₀ = j := by
    by_cases hlast : r₀.1 = len₂ - 1
    · have hr₀_eq : r₀ = ⟨len₂ - 1, Nat.sub_lt hw₂.1 Nat.one_pos⟩ := Fin.ext hlast
      rw [hr₀_eq, hflast] at hr₀_le ⊢
      exact Fin.ext (by have := j.2; dsimp only at hr₀_le ⊢; omega)
    · have hr1 : r₀.1 + 1 < len₂ := by have := r₀.2; omega
      have hnotS : ⟨r₀.1 + 1, hr1⟩ ∉ S := fun hmem ↦ by
        have hle := S.le_max' ⟨r₀.1 + 1, hr1⟩ hmem
        change r₀.1 + 1 ≤ r₀.1 at hle
        omega
      have hgt : j.1 < (f ⟨r₀.1 + 1, hr1⟩).1 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotS
        exact hnotS
      have hst := hf_step r₀ hr1
      exact Fin.ext (by omega)
  exact ⟨r₀, by rw [← hf r₀, hfr₀]⟩

/-- No minor walk can visit a strict subset of the vertices of a reduced minor walk (`Lemma 11`). -/
theorem IsReducedMinorWalk.not_range_ssubset {n d len₁ len₂ : ℕ}
    {w₁ : Fin len₁ → Fin n × Fin (d + 1)} {w₂ : Fin len₂ → Fin n × Fin (d + 1)}
    (hw₁ : IsReducedMinorWalk n d len₁ w₁) (hw₂ : IsMinorWalk n d len₂ w₂) :
    ¬ Set.range w₂ ⊂ Set.range w₁ :=
  fun hssub ↦ hssub.ne (hw₁.range_eq_of_subset hw₂ hssub.subset)

/-- Every minor walk contains the visited vertex set of some reduced minor walk (`Lemma 11`). -/
theorem IsMinorWalk.exists_reduced_subwalk {n d len : ℕ} {w : Fin len → Fin n × Fin (d + 1)}
    (hw : IsMinorWalk n d len w) :
    ∃ (len' : ℕ) (w' : Fin len' → Fin n × Fin (d + 1)),
      IsReducedMinorWalk n d len' w' ∧ Set.range w' ⊆ Set.range w := by
  induction len with
  | zero => exact absurd hw.1 (Nat.lt_irrefl 0)
  | succ len ih =>
    by_cases hred : ∀ s : Fin (len + 1), ¬ IsMinorWalk n d len (w ∘ deleteWalkIdx (len + 1) s)
    · exact ⟨len + 1, w, ⟨hw, hred⟩, Set.Subset.rfl⟩
    · push Not at hred
      obtain ⟨s, hs⟩ := hred
      obtain ⟨len', w', hw', hsub⟩ := ih hs
      exact ⟨len', w', hw', Set.Subset.trans hsub (Set.range_comp_subset_range _ _)⟩

/-- For `1 ≤ d`, every reduced minor walk has length at most `2 * d`. -/
theorem IsReducedMinorWalk.length_le_two_mul {n d len : ℕ} (hd : 1 ≤ d)
    {w : Fin len → Fin n × Fin (d + 1)} (hw : IsReducedMinorWalk n d len w) :
    len ≤ 2 * d := by
  obtain ⟨_, hmono, hend, hplat⟩ := isReducedMinorWalk_iff.1 hw
  have hstep2 : ∀ s : Fin len, ∀ hs2 : s.1 + 2 < len,
      (w s).2.1 + 1 ≤ (w ⟨s.1 + 2, hs2⟩).2.1 := by
    intro s hs2
    have hm1 := hmono s (by omega)
    have hm2 := hmono ⟨s.1 + 1, by omega⟩ hs2
    have hidx : (⟨s.1 + 1 + 1, hs2⟩ : Fin len) = ⟨s.1 + 2, hs2⟩ := rfl
    rw [hidx] at hm2
    rcases eq_or_lt_of_le hm1 with heq | hlt
    · have hp := hplat s (by omega) heq.symm
      have hv2 := hp.2.2.2.1 hs2
      omega
    · omega
  by_contra! hgt
  have hgt' : 2 * d + 1 ≤ len := hgt
  have hlen : 2 ≤ len := by omega
  have hodd : ∀ m : ℕ, ∀ hm : 2 * m + 1 < len,
      m + 1 ≤ (w ⟨2 * m + 1, hm⟩).2.1 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hv1 := (hend hlen).1 hm
      change 0 + 1 ≤ (w ⟨1, hm⟩).2.1
      omega
    | succ m ih =>
      intro hm
      have ihm := ih (by omega)
      have hs2 := hstep2 ⟨2 * m + 1, by omega⟩ hm
      have hidx : (⟨2 * m + 1 + 2, hm⟩ : Fin len) = ⟨2 * (m + 1) + 1, hm⟩ := by
        ext; dsimp only; omega
      rw [hidx] at hs2
      omega
  have hm := hodd (d - 1) (by omega)
  have hidx : (⟨2 * (d - 1) + 1, by omega⟩ : Fin len) = ⟨2 * d - 1, by omega⟩ := by
    ext; dsimp only; omega
  rw [hidx] at hm
  have hmon_last := isReducedMinorWalk_snd_monotone hw
    (show (⟨2 * d - 1, by omega⟩ : Fin len) ≤ ⟨len - 2, by omega⟩ by
      change 2 * d - 1 ≤ len - 2; omega)
  dsimp only at hmon_last
  have hv_last := (hend hlen).2 (by omega)
  omega

/-- Alternating reduced minor walk of maximum length `2 * d` supported on rows `a < b`. -/
def altReducedWalk {n d : ℕ} (_hd : 1 ≤ d) {a b : Fin n} (_hab : a < b) :
    Fin (2 * d) → Fin n × Fin (d + 1) :=
  fun s ↦ (if s.1 % 2 = 0 then a else b, ⟨(s.1 + 1) / 2, by omega⟩)

@[simp]
theorem altReducedWalk_apply {n d : ℕ} (hd : 1 ≤ d) {a b : Fin n} (hab : a < b)
    (s : Fin (2 * d)) :
    altReducedWalk hd hab s = (if s.1 % 2 = 0 then a else b, ⟨(s.1 + 1) / 2, by omega⟩) :=
  rfl

/-- `altReducedWalk hd hab` is a reduced minor walk of length `2 * d`. -/
theorem isReducedMinorWalk_altReducedWalk {n d : ℕ} (hd : 1 ≤ d) {a b : Fin n} (hab : a < b) :
    IsReducedMinorWalk n d (2 * d) (altReducedWalk hd hab) := by
  rw [isReducedMinorWalk_iff]
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hev : s.1 % 2 = 0
    · right
      simp only [altReducedWalk, hev, ↓reduceIte]
      have hmod : (s.1 + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]
      exact ⟨by omega, hab⟩
    · left
      simp only [altReducedWalk]
      omega
  · intro _; simp [altReducedWalk]
  · intro _; simp only [altReducedWalk]; omega
  · intro s hs; simp only [altReducedWalk]; omega
  · intro _
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · simp only [altReducedWalk]
    · simp only [altReducedWalk]; omega
  · intro s hs1 hv
    simp only [altReducedWalk] at hv
    have hs_odd : s.1 % 2 = 1 := by omega
    have hs_pos : 1 ≤ s.1 := by omega
    have hs2 : s.1 + 2 < 2 * d := by omega
    refine ⟨hs_pos, hs2, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, ?_⟩
    · simp only [altReducedWalk]; omega
    · simp only [altReducedWalk]; omega
    · simp [altReducedWalk, hs_odd]
    · simp only [altReducedWalk]
      have hmod1 : (s.1 + 1) % 2 = 0 := by omega
      have hmod0 : (s.1 - 1) % 2 = 0 := by omega
      simp [hmod1, hmod0]
    · simp only [altReducedWalk, hs_odd]
      have hmod1 : (s.1 + 1) % 2 = 0 := by omega
      simp [hmod1, hab]

/-- When `2 ≤ n` and `1 ≤ d`, the upper bound `2 * d` on the length of a reduced minor walk is
achieved. -/
theorem exists_isReducedMinorWalk_length_two_mul {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃ w : Fin (2 * d) → Fin n × Fin (d + 1), IsReducedMinorWalk n d (2 * d) w :=
  ⟨altReducedWalk hd (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by
      change (0 : ℕ) < 1; omega),
    isReducedMinorWalk_altReducedWalk hd _⟩

end ReducedMinorWalk

end Papers.arxiv_2306_02085
