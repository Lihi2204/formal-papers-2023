module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geremias Polanco, "Decomposition of Beatty
   and Complementary Sequences", arXiv:2305.15361, https://arxiv.org/abs/2305.15361. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Beatty.Basic
public import PaperLib.NumberTheory.Beatty.SortJoin

/-!
# Core Definitions for Decomposition of Beatty and Complementary Sequences

This module defines the foundational combinatorial objects and recursive algorithms from Geremias
Polanco's *Decomposition of Beatty and Complementary Sequences* (`arXiv:2305.15361`):

- Complementary subsets $A, B \subseteq \mathbb{N}$ partitioning $\mathbb{N}_{>0}$, together with
  open and half-open interval counting functions `countBetween` and `countHalfOpen`.
- The positive-integer minimum excludant `mexPos` / `mexPosSet` and the $k$-skipping minimum
  excludant `mexPosK` / `mexPosKSet` (selecting the $(k + 1)$-st smallest positive integer
  excluded from a `Finset ℕ` or arbitrary `Set ℕ`).
- The Minimum Excluded (MEX) algorithm (`mexPair`, `mexSeqA`, `mexSeqB`) and verification of the
  first five Wythoff rows (`wythoff_mex_table_values`).
- The Minimum Excluded with Skipping (MES) algorithm (`mesPair`, `mesSeqA`, `mesSeqB`, `mesSetA`,
  `mesSetB`) and its auxiliary counting sequences `mesSeqR` and `mesSeqROpen`.
- The $1$-indexed sortjoin `seqSortJoinNat` with $k$ copies of $\mathbb{N}$, positive-index
  fiber multiplicity `seqFiberCount`, and the defining-sequence relation `IsDefiningSeq`.

## Main declarations

- `Papers.arxiv_2305_15361.IsComplementarySets`, `Papers.arxiv_2305_15361.countBetween`,
  `Papers.arxiv_2305_15361.countHalfOpen`, `Papers.arxiv_2305_15361.countBetween_add_compl`
- `Papers.arxiv_2305_15361.mexPos`, `Papers.arxiv_2305_15361.mexPosK`,
  `Papers.arxiv_2305_15361.mexPosK_strictMono`,
  `Papers.arxiv_2305_15361.card_excluded_Ico_mexPosK`,
  `Papers.arxiv_2305_15361.mexPosK_eq_iff`,
  `Papers.arxiv_2305_15361.mexPosK_three_evens_witness`
- `Papers.arxiv_2305_15361.mexPosSet`, `Papers.arxiv_2305_15361.mexPosKSet`,
  `Papers.arxiv_2305_15361.mexPosSet_coe_finset`,
  `Papers.arxiv_2305_15361.mexPosKSet_coe_finset`,
  `Papers.arxiv_2305_15361.mexPosKSet_eq_iff_of_pos`,
  `Papers.arxiv_2305_15361.mexPosKSet_three_evens_infinite_witness`
- `Papers.arxiv_2305_15361.mexPair`, `Papers.arxiv_2305_15361.mexSeqA`,
  `Papers.arxiv_2305_15361.mexSeqB`, `Papers.arxiv_2305_15361.wythoff_mex_table_values`
- `Papers.arxiv_2305_15361.mesPair`, `Papers.arxiv_2305_15361.mesSeqA`,
  `Papers.arxiv_2305_15361.mesSeqB`, `Papers.arxiv_2305_15361.mesSetA`,
  `Papers.arxiv_2305_15361.mesSetB`, `Papers.arxiv_2305_15361.mesSeqR`,
  `Papers.arxiv_2305_15361.mesSeqROpen`
- `Papers.arxiv_2305_15361.seqSortJoinNat`, `Papers.arxiv_2305_15361.seqFiberCount`,
  `Papers.arxiv_2305_15361.seqFiberCount_eq_fiberCountSeq`,
  `Papers.arxiv_2305_15361.IsDefiningSeq`

## Source correspondence

- `main.tex` (Section 1, lines 127–129; Section 4, line 405):
  complementary sets of positive integers and interval counting functions.
- Definition 3.1 (Section 3, line 205), Definition 3.3 (line 247), and Example 1 (line 251):
  `mexPos`, `mexPosK`, `mexPosSet`, `mexPosKSet`, the finite witness
  $\mathrm{mex}_3(\{2, 4, 6, 8\}) = 7$, and the infinite witness
  $\mathrm{mex}_3(\{2, 4, 6, 8, \dots\}) = 7$.
- Definition 3.2 (line 219) and Table 1 (line 229): MEX algorithm and Wythoff table values.
- Definition 3.4 (line 260) and Definition 3.7 (line 386): MES algorithm and
  auxiliary sequence $R$.
- Definition 3.5 (line 371) and Definition 3.6 (line 380): $1$-indexed sortjoin
  $D \star \mathbb{Z}_0^{k - 1}$ and defining sequences.

## Formalization Notes

- `mexPosSet` and `mexPosKSet` formalize Definitions 3.1 and 3.3 directly on arbitrary sets
  $S \subseteq \mathbb{N}$ (including infinite sets such as $\{2, 4, 6, 8, \dots\}$ in Example 1,
  verified in `mexPosKSet_three_evens_infinite_witness`), while `mexPos` and `mexPosK` provide the
  matching computable `Finset ℕ` definitions used by the MEX/MES algorithms and agree on coerced
  finite sets (`mexPosSet_coe_finset`, `mexPosKSet_coe_finset`).
-/

public section

namespace Papers.arxiv_2305_15361

private lemma Icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-!
## Complementary sets and interval counts
-/

section ComplementarySets

/-- Two subsets $A, B \subseteq \mathbb{N}$ are complementary sets of positive integers if they are
disjoint and their union is $\mathbb{N}_{>0} = \{n \in \mathbb{N} : n > 0\}$. -/
@[expose, nolint defsWithUnderscore] def IsComplementarySets (A B : Set ℕ) : Prop :=
  Disjoint A B ∧ A ∪ B = Set.Ioi 0

theorem isComplementarySets_iff (A B : Set ℕ) :
    IsComplementarySets A B ↔ Disjoint A B ∧ A ∪ B = Set.Ioi 0 := Iff.rfl

/-- Number of elements of $S \subseteq \mathbb{N}$ in the open integer interval $(u, v)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def countBetween (S : Set ℕ) (u v : ℕ) : ℕ :=
  Set.ncard (S ∩ Set.Ioo u v)

theorem countBetween_def (S : Set ℕ) (u v : ℕ) :
    countBetween S u v = Set.ncard (S ∩ Set.Ioo u v) := rfl

/-- Number of elements of $S \subseteq \mathbb{N}$ in the half-open integer interval $(u, v]$. -/
@[expose, nolint defsWithUnderscore] noncomputable def countHalfOpen (S : Set ℕ) (u v : ℕ) : ℕ :=
  Set.ncard (S ∩ Set.Ioc u v)

theorem countHalfOpen_def (S : Set ℕ) (u v : ℕ) :
    countHalfOpen S u v = Set.ncard (S ∩ Set.Ioc u v) := rfl

/-- When $v \le u$, the open interval $(u, v)$ is empty and `countBetween S u v = 0`. -/
theorem countBetween_eq_zero_of_ge {S : Set ℕ} {u v : ℕ} (h : v ≤ u) :
    countBetween S u v = 0 := by
  rw [countBetween_def, Set.Ioo_eq_empty (not_lt.mpr h), Set.inter_empty, Set.ncard_empty]

/-- When $v \le u$, the half-open interval $(u, v]$ is empty and `countHalfOpen S u v = 0`. -/
theorem countHalfOpen_eq_zero_of_ge {S : Set ℕ} {u v : ℕ} (h : v ≤ u) :
    countHalfOpen S u v = 0 := by
  rw [countHalfOpen_def, Set.Ioc_eq_empty (not_lt.mpr h), Set.inter_empty, Set.ncard_empty]

/-- For complementary sets $A, B$ of positive integers and $u < v$, the counts of elements of $A$
and $B$ strictly between $u$ and $v$ sum to $v - u - 1$. -/
theorem countBetween_add_compl {A B : Set ℕ} (hcomp : IsComplementarySets A B) {u v : ℕ}
    (huv : u < v) : countBetween A u v + countBetween B u v = v - u - 1 := by
  have hsub : Set.Ioo u v ⊆ Set.Ioi 0 := fun x hx ↦ by
    rw [Set.mem_Ioo] at hx; rw [Set.mem_Ioi]; omega
  have hunion : (A ∩ Set.Ioo u v) ∪ (B ∩ Set.Ioo u v) = Set.Ioo u v := by
    rw [← Set.union_inter_distrib_right, hcomp.2, Set.inter_eq_right.mpr hsub]
  have hdisj : Disjoint (A ∩ Set.Ioo u v) (B ∩ Set.Ioo u v) :=
    hcomp.1.mono Set.inter_subset_left Set.inter_subset_left
  have hfinA : (A ∩ Set.Ioo u v).Finite := (Set.finite_Ioo u v).subset Set.inter_subset_right
  have hfinB : (B ∩ Set.Ioo u v).Finite := (Set.finite_Ioo u v).subset Set.inter_subset_right
  have hins : insert v (Set.Ioo u v) = Set.Ioc u v := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_Ioo, Set.mem_Ioc]; omega
  have hcard : Set.ncard (Set.Ioo u v) = v - u - 1 := by
    have hplus := Set.ncard_insert_of_notMem (by simp : v ∉ Set.Ioo u v) (Set.finite_Ioo u v)
    have hcoe : (↑(Finset.Ioc u v) : Set ℕ) = Set.Ioc u v := Finset.coe_Ioc u v
    rw [hins, ← hcoe, Set.ncard_coe_finset, Nat.card_Ioc] at hplus
    omega
  rw [countBetween_def, countBetween_def, ← Set.ncard_union_eq hdisj hfinA hfinB, hunion, hcard]

end ComplementarySets

/-!
## Positive-integer minimum excludant and $k$-skipping minimum excludant
-/

section MexPos

/-- The positive-integer minimum excludant $\mathrm{mex}(S)$ of a finite set $S \subset \mathbb{N}$:
the smallest positive integer not belonging to $S$. -/
@[expose, nolint defsWithUnderscore] def mexPos (S : Finset ℕ) : ℕ :=
  Nat.mexGap 1 (insert 0 S)

theorem mexPos_def (S : Finset ℕ) : mexPos S = Nat.mexGap 1 (insert 0 S) := rfl

/-- `mexPos S` is always strictly positive. -/
theorem mexPos_pos (S : Finset ℕ) : 0 < mexPos S := by
  have h := Nat.mexGap_one_notMem (insert 0 S)
  rw [Finset.mem_insert] at h
  push Not at h
  exact Nat.pos_of_ne_zero h.1

/-- `mexPos S` does not belong to $S$. -/
theorem mexPos_notMem (S : Finset ℕ) : mexPos S ∉ S := by
  have h := Nat.mexGap_one_notMem (insert 0 S)
  rw [Finset.mem_insert] at h
  push Not at h
  exact h.2

/-- Every positive integer strictly smaller than `mexPos S` belongs to $S$. -/
theorem mem_of_lt_mexPos {S : Finset ℕ} {m : ℕ} (hm0 : 0 < m) (hm : m < mexPos S) : m ∈ S := by
  have h := Nat.mem_of_lt_mexGap_one hm
  rw [Finset.mem_insert] at h
  rcases h with rfl | hmS
  · omega
  · exact hmS

/-- Characterization of `mexPos S = t`. -/
theorem mexPos_eq_iff {S : Finset ℕ} {t : ℕ} :
    mexPos S = t ↔ 0 < t ∧ t ∉ S ∧ ∀ m, 0 < m → m < t → m ∈ S := by
  constructor
  · rintro rfl
    exact ⟨mexPos_pos S, mexPos_notMem S, fun m hm0 hm ↦ mem_of_lt_mexPos hm0 hm⟩
  · rintro ⟨ht0, htS, hlt⟩
    rw [mexPos_def, Nat.mexGap_one_eq_iff]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [Finset.mem_insert]; push Not; exact ⟨ht0.ne', htS⟩
    · rw [Finset.mem_insert]
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · exact Or.inr (hlt k (Nat.pos_of_ne_zero hk0) hk)

/-- Monotonicity of `mexPos` under finset inclusion. -/
theorem mexPos_mono {S T : Finset ℕ} (h : S ⊆ T) : mexPos S ≤ mexPos T :=
  Nat.mexGap_mono (Finset.insert_subset_insert 0 h)

private lemma mexPos_empty : mexPos ∅ = 1 := by
  rw [mexPos_eq_iff]
  exact ⟨by omega, by simp, fun m hm0 hm ↦ by omega⟩

private lemma mexPos_eq_of_Ico_subset {S : Finset ℕ} {t : ℕ} (ht0 : 0 < t) (htS : t ∉ S)
    (hsub : Finset.Ico 1 t ⊆ S) : mexPos S = t := by
  rw [mexPos_eq_iff]
  exact ⟨ht0, htS, fun m hm0 hm ↦ hsub (Finset.mem_Ico.mpr ⟨hm0, hm⟩)⟩

/-- The $k$-skipping positive-integer minimum excludant $\mathrm{mex}_k(S)$: the $(k + 1)$-st
smallest positive integer not belonging to $S$. -/
@[expose, nolint defsWithUnderscore] def mexPosK : ℕ → Finset ℕ → ℕ
  | 0, S => mexPos S
  | k + 1, S => mexPosK k (insert (mexPos S) S)

@[simp, grind =]
theorem mexPosK_zero (S : Finset ℕ) : mexPosK 0 S = mexPos S := rfl

theorem mexPosK_succ_left (k : ℕ) (S : Finset ℕ) :
    mexPosK (k + 1) S = mexPosK k (insert (mexPos S) S) := rfl

/-- `mexPosK k S` is always strictly positive. -/
theorem mexPosK_pos (k : ℕ) (S : Finset ℕ) : 0 < mexPosK k S := by
  induction k generalizing S with
  | zero => exact mexPos_pos S
  | succ k ih => exact ih (insert (mexPos S) S)

/-- `mexPosK k S` does not belong to $S$. -/
theorem mexPosK_notMem (k : ℕ) (S : Finset ℕ) : mexPosK k S ∉ S := by
  induction k generalizing S with
  | zero => exact mexPos_notMem S
  | succ k ih => exact fun hmem ↦ ih (insert (mexPos S) S) (Finset.mem_insert_of_mem hmem)

private lemma mexPosK_lt_succ (k : ℕ) (S : Finset ℕ) : mexPosK k S < mexPosK (k + 1) S := by
  induction k generalizing S with
  | zero =>
    have hle := mexPos_mono (Finset.subset_insert (mexPos S) S)
    have hne : mexPos (insert (mexPos S) S) ≠ mexPos S := by
      intro heq
      have hnot := mexPos_notMem (insert (mexPos S) S)
      rw [heq] at hnot
      exact hnot (Finset.mem_insert_self _ _)
    exact lt_of_le_of_ne hle hne.symm
  | succ k ih => exact ih (insert (mexPos S) S)

/-- For fixed $S$, $k \mapsto \mathrm{mex}_k(S)$ is strictly increasing. -/
theorem mexPosK_strictMono (S : Finset ℕ) : StrictMono (fun k ↦ mexPosK k S) :=
  strictMono_nat_of_lt_succ fun k ↦ mexPosK_lt_succ k S

/-- There are exactly $k$ positive integers strictly below $\mathrm{mex}_k(S)$ that are
excluded from $S$. -/
theorem card_excluded_Ico_mexPosK (k : ℕ) (S : Finset ℕ) :
    (Finset.Ico 1 (mexPosK k S) \ S).card = k := by
  induction k generalizing S with
  | zero =>
    have hempty : Finset.Ico 1 (mexPosK 0 S) \ S = ∅ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_Ico, mexPosK_zero, Finset.notMem_empty, iff_false,
        not_and, not_not]
      exact fun hx ↦ mem_of_lt_mexPos (by omega) hx.2
    rw [hempty, Finset.card_empty]
  | succ k ih =>
    let S' := insert (mexPos S) S
    have hlt : mexPos S < mexPosK k S' := mexPosK_strictMono S (Nat.succ_pos k)
    have heq : insert (mexPos S) (Finset.Ico 1 (mexPosK k S') \ S') =
        Finset.Ico 1 (mexPosK k S') \ S := by
      ext x
      simp only [S', Finset.mem_insert, Finset.mem_sdiff, Finset.mem_Ico, not_or]
      constructor
      · rintro (rfl | ⟨hx1, _, hx3⟩)
        · exact ⟨⟨mexPos_pos S, hlt⟩, mexPos_notMem S⟩
        · exact ⟨hx1, hx3⟩
      · rintro ⟨hx1, hx2⟩
        by_cases hxm : x = mexPos S
        · exact Or.inl hxm
        · exact Or.inr ⟨hx1, hxm, hx2⟩
    have hnot : mexPos S ∉ Finset.Ico 1 (mexPosK k S') \ S' := by simp [S']
    rw [mexPosK_succ_left, ← heq, Finset.card_insert_of_notMem hnot, ih S']

private lemma card_sdiff_Ico_ne_of_lt {S : Finset ℕ} {a b : ℕ} (ha0 : 0 < a) (haS : a ∉ S)
    (hab : a < b) : (Finset.Ico 1 a \ S).card ≠ (Finset.Ico 1 b \ S).card := by
  have hsub : insert a (Finset.Ico 1 a \ S) ⊆ Finset.Ico 1 b \ S := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨ha0, hab⟩, haS⟩
    · rw [Finset.mem_sdiff, Finset.mem_Ico] at hx ⊢
      exact ⟨⟨hx.1.1, hx.1.2.trans hab⟩, hx.2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp : a ∉ Finset.Ico 1 a \ S)] at hle
  omega

/-- Exact characterization of $\mathrm{mex}_k(S) = t$: $t > 0$, $t \notin S$, and exactly $k$
positive integers strictly below $t$ do not belong to $S$. -/
theorem mexPosK_eq_iff {k : ℕ} {S : Finset ℕ} {t : ℕ} :
    mexPosK k S = t ↔ 0 < t ∧ t ∉ S ∧ (Finset.Ico 1 t \ S).card = k := by
  constructor
  · rintro rfl
    exact ⟨mexPosK_pos k S, mexPosK_notMem k S, card_excluded_Ico_mexPosK k S⟩
  · rintro ⟨ht0, htS, hcard⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact card_sdiff_Ico_ne_of_lt (mexPosK_pos k S) (mexPosK_notMem k S) hlt
        ((card_excluded_Ico_mexPosK k S).trans hcard.symm)
    · exact card_sdiff_Ico_ne_of_lt ht0 htS hgt
        (hcard.trans (card_excluded_Ico_mexPosK k S).symm)

/-- Witness $\mathrm{mex}_3(\{2, 4, 6, 8\}) = 7$ (skipping the first three excluded positive
integers $1, 3, 5$). -/
theorem mexPosK_three_evens_witness : mexPosK 3 {2, 4, 6, 8} = 7 := by
  rw [mexPosK_eq_iff]
  exact ⟨by omega, by decide, by decide⟩

/-- The positive-integer minimum excludant $\mathrm{mex}(S)$ of an arbitrary set
$S \subseteq \mathbb{N}$: the smallest positive integer not belonging to $S$ (totalized to $0$ when
$\mathbb{N}_{>0} \subseteq S$). -/
@[expose, nolint defsWithUnderscore] noncomputable def mexPosSet (S : Set ℕ) : ℕ :=
  sInf (Set.Ioi 0 \ S)

theorem mexPosSet_def (S : Set ℕ) : mexPosSet S = sInf (Set.Ioi 0 \ S) := rfl

/-- When $\mathbb{N}_{>0} \setminus S$ is nonempty, `mexPosSet S` is strictly positive. -/
theorem mexPosSet_pos {S : Set ℕ} (hS : (Set.Ioi 0 \ S).Nonempty) : 0 < mexPosSet S :=
  (Nat.sInf_mem hS).1

/-- When $\mathbb{N}_{>0} \setminus S$ is nonempty, `mexPosSet S` does not belong to $S$. -/
theorem mexPosSet_notMem {S : Set ℕ} (hS : (Set.Ioi 0 \ S).Nonempty) : mexPosSet S ∉ S :=
  (Nat.sInf_mem hS).2

/-- Every positive integer strictly smaller than `mexPosSet S` belongs to $S$. -/
theorem mem_of_lt_mexPosSet {S : Set ℕ} {m : ℕ} (hm0 : 0 < m) (hm : m < mexPosSet S) :
    m ∈ S := by
  by_contra hmS
  have hle : mexPosSet S ≤ m := Nat.sInf_le ⟨hm0, hmS⟩
  omega

/-- Exact characterization of `mexPosSet S = t` for any positive $t > 0$. -/
theorem mexPosSet_eq_iff_of_pos {S : Set ℕ} {t : ℕ} (ht0 : 0 < t) :
    mexPosSet S = t ↔ t ∉ S ∧ ∀ m, 0 < m → m < t → m ∈ S := by
  constructor
  · rintro rfl
    have hne : (Set.Ioi 0 \ S).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [mexPosSet_def, hempty, Nat.sInf_empty] at ht0
      omega
    exact ⟨mexPosSet_notMem hne, fun m hm0 hm ↦ mem_of_lt_mexPosSet hm0 hm⟩
  · rintro ⟨htS, hlt⟩
    refine le_antisymm (Nat.sInf_le ⟨ht0, htS⟩) ?_
    refine le_csInf ⟨t, ht0, htS⟩ ?_
    rintro m ⟨hm0, hmS⟩
    by_contra hm
    exact hmS (hlt m hm0 (by omega))

/-- Monotonicity of `mexPosSet` under set inclusion when the larger set still excludes a positive
integer. -/
theorem mexPosSet_mono {S T : Set ℕ} (h : S ⊆ T) (hT : (Set.Ioi 0 \ T).Nonempty) :
    mexPosSet S ≤ mexPosSet T := by
  rw [mexPosSet_def, mexPosSet_def]
  exact Nat.sInf_le (⟨(Nat.sInf_mem hT).1, fun hm ↦ (Nat.sInf_mem hT).2 (h hm)⟩)

/-- For any finite set $S : \mathrm{Finset}\;\mathbb{N}$, `mexPosSet (S : Set ℕ)` agrees with
`mexPos S`. -/
theorem mexPosSet_coe_finset (S : Finset ℕ) : mexPosSet (S : Set ℕ) = mexPos S := by
  rw [mexPosSet_eq_iff_of_pos (mexPos_pos S)]
  exact ⟨mexPos_notMem S, fun m hm0 hm ↦ mem_of_lt_mexPos hm0 hm⟩

/-- Every finite subset $S \subseteq \mathbb{N}$ has infinitely many excluded positive integers. -/
theorem infinite_Ioi_sdiff_of_finite {S : Set ℕ} (hfin : S.Finite) :
    (Set.Ioi (0 : ℕ) \ S).Infinite :=
  (Set.infinite_of_injective_forall_mem Nat.succ_injective Nat.succ_pos).sdiff hfin

/-- The $k$-skipping positive-integer minimum excludant $\mathrm{mex}_k(S)$ of an arbitrary set
$S \subseteq \mathbb{N}$: the $(k + 1)$-st smallest positive integer not belonging to $S$
(totalized to $0$ when fewer than $k + 1$ positive integers are excluded from $S$). -/
@[expose, nolint defsWithUnderscore] noncomputable def mexPosKSet : ℕ → Set ℕ → ℕ
  | 0, S => mexPosSet S
  | k + 1, S => mexPosKSet k (insert (mexPosSet S) S)

@[simp, grind =]
theorem mexPosKSet_zero (S : Set ℕ) : mexPosKSet 0 S = mexPosSet S := rfl

theorem mexPosKSet_succ_left (k : ℕ) (S : Set ℕ) :
    mexPosKSet (k + 1) S = mexPosKSet k (insert (mexPosSet S) S) := rfl

private lemma infinite_Ioi_sdiff_insert {S : Set ℕ} (hinf : (Set.Ioi (0 : ℕ) \ S).Infinite)
    (x : ℕ) : (Set.Ioi 0 \ insert x S).Infinite := by
  have hdiff : Set.Ioi 0 \ insert x S = (Set.Ioi 0 \ S) \ {x} := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    tauto
  rw [hdiff]
  exact hinf.sdiff (Set.finite_singleton x)

/-- When $\mathbb{N}_{>0} \setminus S$ is infinite, `mexPosKSet k S` is strictly positive. -/
theorem mexPosKSet_pos_of_infinite {k : ℕ} {S : Set ℕ} (hinf : (Set.Ioi 0 \ S).Infinite) :
    0 < mexPosKSet k S := by
  induction k generalizing S with
  | zero => exact mexPosSet_pos hinf.nonempty
  | succ k ih => exact ih (infinite_Ioi_sdiff_insert hinf (mexPosSet S))

/-- When $\mathbb{N}_{>0} \setminus S$ is infinite, `mexPosKSet k S` does not belong to $S$. -/
theorem mexPosKSet_notMem_of_infinite {k : ℕ} {S : Set ℕ} (hinf : (Set.Ioi 0 \ S).Infinite) :
    mexPosKSet k S ∉ S := by
  induction k generalizing S with
  | zero => exact mexPosSet_notMem hinf.nonempty
  | succ k ih =>
    exact fun hmem ↦
      ih (infinite_Ioi_sdiff_insert hinf (mexPosSet S)) (Set.mem_insert_of_mem _ hmem)

private lemma mexPosKSet_lt_succ_of_infinite {k : ℕ} {S : Set ℕ}
    (hinf : (Set.Ioi 0 \ S).Infinite) : mexPosKSet k S < mexPosKSet (k + 1) S := by
  induction k generalizing S with
  | zero =>
    have hinf' := infinite_Ioi_sdiff_insert hinf (mexPosSet S)
    have hle := mexPosSet_mono (Set.subset_insert (mexPosSet S) S) hinf'.nonempty
    have hne : mexPosSet (insert (mexPosSet S) S) ≠ mexPosSet S := by
      intro heq
      have hnot := mexPosSet_notMem hinf'.nonempty
      rw [heq] at hnot
      exact hnot (Set.mem_insert _ _)
    exact lt_of_le_of_ne hle hne.symm
  | succ k ih => exact ih (infinite_Ioi_sdiff_insert hinf (mexPosSet S))

/-- When $\mathbb{N}_{>0} \setminus S$ is infinite, $k \mapsto \mathrm{mex}_k(S)$ is strictly
increasing. -/
theorem mexPosKSet_strictMono_of_infinite {S : Set ℕ} (hinf : (Set.Ioi 0 \ S).Infinite) :
    StrictMono (fun k ↦ mexPosKSet k S) :=
  strictMono_nat_of_lt_succ fun _ ↦ mexPosKSet_lt_succ_of_infinite hinf

private lemma mexPosKSet_zero_of_not_nonempty {k : ℕ} {S : Set ℕ}
    (hempty : ¬ (Set.Ioi 0 \ S).Nonempty) : mexPosKSet k S = 0 := by
  induction k generalizing S with
  | zero =>
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [mexPosKSet_zero, mexPosSet_def, hempty, Nat.sInf_empty]
  | succ k ih =>
    have hm0 : mexPosSet S = 0 := by
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [mexPosSet_def, hempty, Nat.sInf_empty]
    rw [mexPosKSet_succ_left, hm0]
    refine ih ?_
    intro ⟨x, hx0, hxS⟩
    exact hempty ⟨x, hx0, fun h ↦ hxS (Set.mem_insert_of_mem 0 h)⟩

private lemma mexPosKSet_spec_of_pos {k : ℕ} {S : Set ℕ} {t : ℕ} (ht0 : 0 < t)
    (heq : mexPosKSet k S = t) : t ∉ S ∧ (Set.Ico 1 t \ S).ncard = k := by
  induction k generalizing S with
  | zero =>
    rw [mexPosKSet_zero] at heq
    obtain ⟨htS, hlt⟩ := (mexPosSet_eq_iff_of_pos ht0).mp heq
    refine ⟨htS, ?_⟩
    have hempty : Set.Ico 1 t \ S = ∅ := by
      ext m
      simp only [Set.mem_sdiff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun hm ↦ hlt m hm.1 hm.2
    rw [hempty, Set.ncard_empty]
  | succ k ih =>
    have hne : (Set.Ioi 0 \ S).Nonempty := by
      by_contra hempty
      have hz := mexPosKSet_zero_of_not_nonempty (k := k + 1) hempty
      omega
    have hm_pos : 0 < mexPosSet S := mexPosSet_pos hne
    have hm_not : mexPosSet S ∉ S := mexPosSet_notMem hne
    rw [mexPosKSet_succ_left] at heq
    obtain ⟨htS', hcard'⟩ := ih heq
    have htS : t ∉ S := fun h ↦ htS' (Set.mem_insert_of_mem _ h)
    have hmt : mexPosSet S < t := by
      have hne_mt : mexPosSet S ≠ t := fun h ↦ htS' (h ▸ Set.mem_insert _ _)
      have hle : mexPosSet S ≤ t := Nat.sInf_le ⟨ht0, htS⟩
      omega
    have heq_set : insert (mexPosSet S) (Set.Ico 1 t \ insert (mexPosSet S) S) =
        Set.Ico 1 t \ S := by
      ext m
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_Ico, not_or]
      constructor
      · rintro (rfl | ⟨hm1, _, hm3⟩)
        · exact ⟨⟨hm_pos, hmt⟩, hm_not⟩
        · exact ⟨hm1, hm3⟩
      · rintro ⟨hm1, hm2⟩
        by_cases hmm : m = mexPosSet S
        · exact Or.inl hmm
        · exact Or.inr ⟨hm1, hmm, hm2⟩
    have hfin : (Set.Ico 1 t \ insert (mexPosSet S) S).Finite :=
      (Set.finite_Ico 1 t).sdiff
    have hnot : mexPosSet S ∉ Set.Ico 1 t \ insert (mexPosSet S) S := by simp
    refine ⟨htS, ?_⟩
    rw [← heq_set, Set.ncard_insert_of_notMem hnot hfin, hcard']

/-- Exact characterization of `mexPosKSet k S = t` for any positive $t > 0$ and arbitrary set
$S \subseteq \mathbb{N}$: $t \notin S$ and exactly $k$ positive integers strictly below $t$ do not
belong to $S$. -/
theorem mexPosKSet_eq_iff_of_pos {k : ℕ} {S : Set ℕ} {t : ℕ} (ht0 : 0 < t) :
    mexPosKSet k S = t ↔ t ∉ S ∧ (Set.Ico 1 t \ S).ncard = k := by
  constructor
  · exact mexPosKSet_spec_of_pos ht0
  · rintro ⟨htS, hcard⟩
    induction k generalizing S with
    | zero =>
      rw [mexPosKSet_zero, mexPosSet_eq_iff_of_pos ht0]
      refine ⟨htS, fun m hm0 hmt ↦ ?_⟩
      have hempty : Set.Ico 1 t \ S = ∅ :=
        (Set.ncard_eq_zero ((Set.finite_Ico 1 t).sdiff)).mp hcard
      by_contra hmS
      have hmem : m ∈ Set.Ico 1 t \ S := ⟨⟨hm0, hmt⟩, hmS⟩
      rw [hempty] at hmem
      exact hmem
    | succ k ih =>
      have hne_sdiff : (Set.Ico 1 t \ S).Nonempty := by
        rw [← Set.ncard_pos ((Set.finite_Ico 1 t).sdiff)]
        omega
      obtain ⟨m₀, ⟨hm₀1, hm₀t⟩, hm₀S⟩ := hne_sdiff
      have hne : (Set.Ioi 0 \ S).Nonempty := ⟨m₀, hm₀1, hm₀S⟩
      have hm_pos : 0 < mexPosSet S := mexPosSet_pos hne
      have hm_not : mexPosSet S ∉ S := mexPosSet_notMem hne
      have hm_lt : mexPosSet S < t := by
        have hle : mexPosSet S ≤ m₀ := Nat.sInf_le ⟨hm₀1, hm₀S⟩
        omega
      have htS' : t ∉ insert (mexPosSet S) S := by
        rw [Set.mem_insert_iff]
        rintro (h | h)
        · omega
        · exact htS h
      have heq_set : insert (mexPosSet S) (Set.Ico 1 t \ insert (mexPosSet S) S) =
          Set.Ico 1 t \ S := by
        ext m
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_Ico, not_or]
        constructor
        · rintro (rfl | ⟨hm1, _, hm3⟩)
          · exact ⟨⟨hm_pos, hm_lt⟩, hm_not⟩
          · exact ⟨hm1, hm3⟩
        · rintro ⟨hm1, hm2⟩
          by_cases hmm : m = mexPosSet S
          · exact Or.inl hmm
          · exact Or.inr ⟨hm1, hmm, hm2⟩
      have hfin : (Set.Ico 1 t \ insert (mexPosSet S) S).Finite :=
        (Set.finite_Ico 1 t).sdiff
      have hnot : mexPosSet S ∉ Set.Ico 1 t \ insert (mexPosSet S) S := by simp
      have hcard' : (Set.Ico 1 t \ insert (mexPosSet S) S).ncard = k := by
        rw [← heq_set, Set.ncard_insert_of_notMem hnot hfin] at hcard
        omega
      exact ih htS' hcard'

/-- When $\mathbb{N}_{>0} \setminus S$ is infinite, there are exactly $k$ positive integers
strictly below `mexPosKSet k S` excluded from $S$. -/
theorem ncard_excluded_Ico_mexPosKSet_of_infinite {k : ℕ} {S : Set ℕ}
    (hinf : (Set.Ioi 0 \ S).Infinite) :
    (Set.Ico 1 (mexPosKSet k S) \ S).ncard = k :=
  ((mexPosKSet_eq_iff_of_pos (mexPosKSet_pos_of_infinite hinf)).mp rfl).2

/-- For any finite set $S : \mathrm{Finset}\;\mathbb{N}$, `mexPosKSet k (S : Set ℕ)` agrees with
`mexPosK k S`. -/
theorem mexPosKSet_coe_finset (k : ℕ) (S : Finset ℕ) :
    mexPosKSet k (S : Set ℕ) = mexPosK k S := by
  induction k generalizing S with
  | zero => exact mexPosSet_coe_finset S
  | succ k ih =>
    rw [mexPosKSet_succ_left, mexPosSet_coe_finset S, ← Finset.coe_insert, ih, mexPosK_succ_left]

/-- Exact formalization of Example 1 (`main.tex` line 251): for the infinite set of positive even
integers $A = \{2, 4, 6, 8, \dots\}$, $\mathrm{mex}_3(A) = 7$. -/
theorem mexPosKSet_three_evens_infinite_witness :
    mexPosKSet 3 {n : ℕ | 0 < n ∧ Even n} = 7 := by
  rw [mexPosKSet_eq_iff_of_pos (by omega)]
  refine ⟨by decide, ?_⟩
  have hset : (Set.Ico 1 7 \ {n : ℕ | 0 < n ∧ Even n}) = (({1, 3, 5} : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ico, Set.mem_ofPred_eq, Nat.even_iff, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [hset, Set.ncard_coe_finset]
  decide

end MexPos

/-!
## MEX algorithm and Wythoff table values
-/

section MexAlgorithm

/-- Auxiliary state accumulating $(a_n, b_n)$ together with $A_n \cup B_n$ for the MEX algorithm. -/
@[expose, nolint defsWithUnderscore] def mexState (h : ℕ → ℕ) : ℕ → (ℕ × ℕ) × Finset ℕ
  | 0 => ((0, 0), ∅)
  | n + 1 =>
    let st := mexState h n
    let a := mexPos st.2
    let b := a + h (n + 1)
    ((a, b), insert a (insert b st.2))

/-- Pair $(a_n, b_n)$ produced at step $n \ge 1$ of the MEX algorithm with difference sequence $h$,
with $(a_0, b_0) = (0, 0)$. -/
@[expose, nolint defsWithUnderscore] def mexPair (h : ℕ → ℕ) (n : ℕ) : ℕ × ℕ :=
  (mexState h n).1

private lemma mexState_snd (h : ℕ → ℕ) (n : ℕ) :
    (mexState h n).2 =
      (Finset.Icc 1 n).image (fun i ↦ (mexPair h i).1) ∪
        (Finset.Icc 1 n).image (fun i ↦ (mexPair h i).2) := by
  induction n with
  | zero => simp [mexState]
  | succ n ih =>
    have h1 : (mexPair h (n + 1)).1 = mexPos (mexState h n).2 := rfl
    have h2 : (mexPair h (n + 1)).2 = mexPos (mexState h n).2 + h (n + 1) := rfl
    change insert (mexPos (mexState h n).2)
      (insert (mexPos (mexState h n).2 + h (n + 1)) (mexState h n).2) = _
    rw [← h2, ← h1, ih, Icc_one_succ, Finset.image_insert, Finset.image_insert]
    ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto

@[simp, grind =]
theorem mexPair_zero (h : ℕ → ℕ) : mexPair h 0 = (0, 0) := rfl

/-- Recursive step of the MEX algorithm for $n + 1 \ge 1$. -/
theorem mexPair_succ (h : ℕ → ℕ) (n : ℕ) :
    mexPair h (n + 1) =
      let U := (Finset.Icc 1 n).image (fun i ↦ (mexPair h i).1) ∪
        (Finset.Icc 1 n).image (fun i ↦ (mexPair h i).2)
      let a := mexPos U
      (a, a + h (n + 1)) := by
  change (mexPos (mexState h n).2, mexPos (mexState h n).2 + h (n + 1)) = _
  rw [mexState_snd]

/-- First sequence $a_n$ generated by the MEX algorithm with difference sequence $h$. -/
@[expose, nolint defsWithUnderscore] def mexSeqA (h : ℕ → ℕ) (n : ℕ) : ℕ := (mexPair h n).1

/-- Second sequence $b_n$ generated by the MEX algorithm with difference sequence $h$. -/
@[expose, nolint defsWithUnderscore] def mexSeqB (h : ℕ → ℕ) (n : ℕ) : ℕ := (mexPair h n).2

theorem mexSeqA_def (h : ℕ → ℕ) (n : ℕ) : mexSeqA h n = (mexPair h n).1 := rfl

theorem mexSeqB_def (h : ℕ → ℕ) (n : ℕ) : mexSeqB h n = (mexPair h n).2 := rfl

@[simp, grind =]
theorem mexSeqA_zero (h : ℕ → ℕ) : mexSeqA h 0 = 0 := rfl

@[simp, grind =]
theorem mexSeqB_zero (h : ℕ → ℕ) : mexSeqB h 0 = 0 := rfl

/-- Base step $a_1 = 1$ of the MEX algorithm. -/
theorem mexSeqA_one (h : ℕ → ℕ) : mexSeqA h 1 = 1 := by
  rw [mexSeqA_def, mexPair_succ]
  dsimp only
  rw [show Finset.Icc 1 0 = ∅ by simp, Finset.image_empty, Finset.image_empty,
    Finset.empty_union, mexPos_empty]

/-- Recursive step $a_{n + 1} = \mathrm{mex}(A_n \cup B_n)$ of the MEX algorithm. -/
theorem mexSeqA_succ (h : ℕ → ℕ) (n : ℕ) :
    mexSeqA h (n + 1) =
      mexPos ((Finset.Icc 1 n).image (mexSeqA h) ∪ (Finset.Icc 1 n).image (mexSeqB h)) := by
  rw [mexSeqA_def, mexPair_succ]; rfl

/-- Recursive step $b_{n + 1} = a_{n + 1} + h_{n + 1}$ of the MEX algorithm. -/
theorem mexSeqB_succ (h : ℕ → ℕ) (n : ℕ) :
    mexSeqB h (n + 1) = mexSeqA h (n + 1) + h (n + 1) := by
  rw [mexSeqB_def, mexPair_succ, mexSeqA_succ]; rfl

private lemma mexState_succ_eq (h : ℕ → ℕ) (n a : ℕ) (ha : mexPos (mexState h n).2 = a) :
    mexState h (n + 1) =
      ((a, a + h (n + 1)), insert a (insert (a + h (n + 1)) (mexState h n).2)) := by
  change ((mexPos (mexState h n).2, mexPos (mexState h n).2 + h (n + 1)),
    insert (mexPos (mexState h n).2)
      (insert (mexPos (mexState h n).2 + h (n + 1)) (mexState h n).2)) = _
  rw [ha]

/-- Verification of the first five rows of Wythoff's table generated by the MEX algorithm with
$h_n = n$. -/
theorem wythoff_mex_table_values :
    mexSeqA id 1 = 1 ∧ mexSeqB id 1 = 2 ∧
      mexSeqA id 2 = 3 ∧ mexSeqB id 2 = 5 ∧
      mexSeqA id 3 = 4 ∧ mexSeqB id 3 = 7 ∧
      mexSeqA id 4 = 6 ∧ mexSeqB id 4 = 10 ∧
      mexSeqA id 5 = 8 ∧ mexSeqB id 5 = 13 := by
  have hs1 : mexState id 1 = ((1, 2), {1, 2}) := mexState_succ_eq id 0 1 mexPos_empty
  have hs2 : mexState id 2 = ((3, 5), {3, 5, 1, 2}) := by
    rw [mexState_succ_eq id 1 3
      (by rw [hs1]; exact mexPos_eq_of_Ico_subset (by omega) (by decide) (by decide)), hs1]; rfl
  have hs3 : mexState id 3 = ((4, 7), {4, 7, 3, 5, 1, 2}) := by
    rw [mexState_succ_eq id 2 4
      (by rw [hs2]; exact mexPos_eq_of_Ico_subset (by omega) (by decide) (by decide)), hs2]; rfl
  have hs4 : mexState id 4 = ((6, 10), {6, 10, 4, 7, 3, 5, 1, 2}) := by
    rw [mexState_succ_eq id 3 6
      (by rw [hs3]; exact mexPos_eq_of_Ico_subset (by omega) (by decide) (by decide)), hs3]; rfl
  have hs5 : mexState id 5 = ((8, 13), {8, 13, 6, 10, 4, 7, 3, 5, 1, 2}) := by
    rw [mexState_succ_eq id 4 8
      (by rw [hs4]; exact mexPos_eq_of_Ico_subset (by omega) (by decide) (by decide)), hs4]; rfl
  simp only [mexSeqA_def, mexSeqB_def, mexPair, hs1, hs2, hs3, hs4, hs5]
  decide

end MexAlgorithm

/-!
## MES algorithm and auxiliary sequence $R$
-/

section MesAlgorithm

/-- Auxiliary state accumulating $(a_n, b_n)$ together with $(A_n, B_n)$ for the MES algorithm. -/
@[expose, nolint defsWithUnderscore] def mesState (c : ℕ → ℕ) : ℕ → (ℕ × ℕ) × (Finset ℕ × Finset ℕ)
  | 0 => ((0, 0), (∅, ∅))
  | n + 1 =>
    let st := mesState c n
    let a := mexPos (st.2.1 ∪ st.2.2)
    let b := mexPosK (c (n + 1)) (insert a (st.2.1 ∪ st.2.2))
    ((a, b), (insert a st.2.1, insert b st.2.2))

/-- Pair $(a_n, b_n)$ produced at step $n \ge 1$ of the MES algorithm with skipping sequence $c$,
with $(a_0, b_0) = (0, 0)$. -/
@[expose, nolint defsWithUnderscore] def mesPair (c : ℕ → ℕ) (n : ℕ) : ℕ × ℕ :=
  (mesState c n).1

private lemma mesState_snd (c : ℕ → ℕ) (n : ℕ) :
    (mesState c n).2 =
      ((Finset.Icc 1 n).image (fun i ↦ (mesPair c i).1),
        (Finset.Icc 1 n).image (fun i ↦ (mesPair c i).2)) := by
  induction n with
  | zero => simp [mesState]
  | succ n ih =>
    have h1 : (mesPair c (n + 1)).1 = mexPos ((mesState c n).2.1 ∪ (mesState c n).2.2) := rfl
    have h2 : (mesPair c (n + 1)).2 =
        mexPosK (c (n + 1))
          (insert (mesPair c (n + 1)).1 ((mesState c n).2.1 ∪ (mesState c n).2.2)) := rfl
    change (insert (mexPos ((mesState c n).2.1 ∪ (mesState c n).2.2)) (mesState c n).2.1,
      insert (mexPosK (c (n + 1))
        (insert (mexPos ((mesState c n).2.1 ∪ (mesState c n).2.2))
          ((mesState c n).2.1 ∪ (mesState c n).2.2))) (mesState c n).2.2) = _
    rw [← h1, ← h2, ih, Icc_one_succ, Finset.image_insert, Finset.image_insert]

@[simp, grind =]
theorem mesPair_zero (c : ℕ → ℕ) : mesPair c 0 = (0, 0) := rfl

/-- Recursive step of the MES algorithm for $n + 1 \ge 1$. -/
theorem mesPair_succ (c : ℕ → ℕ) (n : ℕ) :
    mesPair c (n + 1) =
      let A_prev := (Finset.Icc 1 n).image (fun i ↦ (mesPair c i).1)
      let B_prev := (Finset.Icc 1 n).image (fun i ↦ (mesPair c i).2)
      let a := mexPos (A_prev ∪ B_prev)
      let b := mexPosK (c (n + 1)) (insert a (A_prev ∪ B_prev))
      (a, b) := by
  change (mexPos ((mesState c n).2.1 ∪ (mesState c n).2.2),
    mexPosK (c (n + 1))
      (insert (mexPos ((mesState c n).2.1 ∪ (mesState c n).2.2))
        ((mesState c n).2.1 ∪ (mesState c n).2.2))) = _
  rw [mesState_snd]

/-- First sequence $a_n$ generated by the MES algorithm with skipping sequence $c$. -/
@[expose, nolint defsWithUnderscore] def mesSeqA (c : ℕ → ℕ) (n : ℕ) : ℕ := (mesPair c n).1

/-- Second sequence $b_n$ generated by the MES algorithm with skipping sequence $c$. -/
@[expose, nolint defsWithUnderscore] def mesSeqB (c : ℕ → ℕ) (n : ℕ) : ℕ := (mesPair c n).2

/-- Prefix image $A_n = \{a_k : 1 \le k \le n\}$ of the first MES sequence. -/
@[expose, nolint defsWithUnderscore] def mesSetA (c : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).image (mesSeqA c)

/-- Prefix image $B_n = \{b_k : 1 \le k \le n\}$ of the second MES sequence. -/
@[expose, nolint defsWithUnderscore] def mesSetB (c : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).image (mesSeqB c)

theorem mesSeqA_def (c : ℕ → ℕ) (n : ℕ) : mesSeqA c n = (mesPair c n).1 := rfl

theorem mesSeqB_def (c : ℕ → ℕ) (n : ℕ) : mesSeqB c n = (mesPair c n).2 := rfl

theorem mesSetA_def (c : ℕ → ℕ) (n : ℕ) : mesSetA c n = (Finset.Icc 1 n).image (mesSeqA c) := rfl

theorem mesSetB_def (c : ℕ → ℕ) (n : ℕ) : mesSetB c n = (Finset.Icc 1 n).image (mesSeqB c) := rfl

@[simp, grind =]
theorem mesSeqA_zero (c : ℕ → ℕ) : mesSeqA c 0 = 0 := rfl

@[simp, grind =]
theorem mesSeqB_zero (c : ℕ → ℕ) : mesSeqB c 0 = 0 := rfl

@[simp, grind =]
theorem mesSetA_zero (c : ℕ → ℕ) : mesSetA c 0 = ∅ := by simp [mesSetA]

@[simp, grind =]
theorem mesSetB_zero (c : ℕ → ℕ) : mesSetB c 0 = ∅ := by simp [mesSetB]

/-- Recursive expansion of $A_{n + 1} = \{a_{n + 1}\} \cup A_n$. -/
theorem mesSetA_succ (c : ℕ → ℕ) (n : ℕ) :
    mesSetA c (n + 1) = insert (mesSeqA c (n + 1)) (mesSetA c n) := by
  rw [mesSetA_def, Icc_one_succ, Finset.image_insert, mesSetA_def]

/-- Recursive expansion of $B_{n + 1} = \{b_{n + 1}\} \cup B_n$. -/
theorem mesSetB_succ (c : ℕ → ℕ) (n : ℕ) :
    mesSetB c (n + 1) = insert (mesSeqB c (n + 1)) (mesSetB c n) := by
  rw [mesSetB_def, Icc_one_succ, Finset.image_insert, mesSetB_def]

/-- Base step $a_1 = 1$ of the MES algorithm. -/
theorem mesSeqA_one (c : ℕ → ℕ) : mesSeqA c 1 = 1 := by
  rw [mesSeqA_def, mesPair_succ]
  dsimp only
  rw [show Finset.Icc 1 0 = ∅ by simp, Finset.image_empty, Finset.image_empty,
    Finset.empty_union, mexPos_empty]

/-- Recursive step $a_{n + 1} = \mathrm{mex}(A_n \cup B_n)$ of the MES algorithm. -/
theorem mesSeqA_succ (c : ℕ → ℕ) (n : ℕ) :
    mesSeqA c (n + 1) = mexPos (mesSetA c n ∪ mesSetB c n) := by
  rw [mesSeqA_def, mesPair_succ]; rfl

/-- Recursive step $b_{n + 1} = \mathrm{mex}_{c_{n + 1}}(A_{n + 1} \cup B_n)$ of the MES
algorithm. -/
theorem mesSeqB_succ (c : ℕ → ℕ) (n : ℕ) :
    mesSeqB c (n + 1) = mexPosK (c (n + 1)) (mesSetA c (n + 1) ∪ mesSetB c n) := by
  rw [mesSeqB_def, mesPair_succ]
  dsimp only
  change mexPosK (c (n + 1))
    (insert (mexPos (mesSetA c n ∪ mesSetB c n)) (mesSetA c n ∪ mesSetB c n)) = _
  rw [← mesSeqA_succ, ← Finset.insert_union, ← mesSetA_succ]

/-- Auxiliary MES counting sequence $r_n = \#\{k \in B_{n - 1} : a_n < k \le b_{n - 1}\}$ for
$n \ge 1$ (and $r_0 = 0$). -/
@[expose, nolint defsWithUnderscore] def mesSeqR (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0
  else ((mesSetB c (n - 1)).filter (fun k ↦ mesSeqA c n < k ∧ k ≤ mesSeqB c (n - 1))).card

/-- Open-interval variant $r_n^{\mathrm{open}} = \#\{k \in B_{n - 1} : a_n < k < b_n\}$ for
$n \ge 1$ (and $0$ at $n = 0$). -/
@[expose, nolint defsWithUnderscore] def mesSeqROpen (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0
  else ((mesSetB c (n - 1)).filter (fun k ↦ mesSeqA c n < k ∧ k < mesSeqB c n)).card

theorem mesSeqR_def (c : ℕ → ℕ) (n : ℕ) :
    mesSeqR c n =
      if n = 0 then 0
      else ((mesSetB c (n - 1)).filter (fun k ↦ mesSeqA c n < k ∧ k ≤ mesSeqB c (n - 1))).card :=
  rfl

theorem mesSeqROpen_def (c : ℕ → ℕ) (n : ℕ) :
    mesSeqROpen c n =
      if n = 0 then 0
      else ((mesSetB c (n - 1)).filter (fun k ↦ mesSeqA c n < k ∧ k < mesSeqB c n)).card :=
  rfl

@[simp, grind =]
theorem mesSeqR_zero (c : ℕ → ℕ) : mesSeqR c 0 = 0 := rfl

@[simp, grind =]
theorem mesSeqROpen_zero (c : ℕ → ℕ) : mesSeqROpen c 0 = 0 := rfl

@[simp, grind =]
theorem mesSeqR_succ (c : ℕ → ℕ) (n : ℕ) :
    mesSeqR c (n + 1) =
      ((mesSetB c n).filter (fun k ↦ mesSeqA c (n + 1) < k ∧ k ≤ mesSeqB c n)).card := by
  rw [mesSeqR_def]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

@[simp, grind =]
theorem mesSeqROpen_succ (c : ℕ → ℕ) (n : ℕ) :
    mesSeqROpen c (n + 1) =
      ((mesSetB c n).filter (fun k ↦ mesSeqA c (n + 1) < k ∧ k < mesSeqB c (n + 1))).card := by
  rw [mesSeqROpen_def]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

end MesAlgorithm

/-!
## $1$-indexed sortjoin and defining sequences
-/

section SortJoinAndDefining

/-- $1$-indexed sortjoin $D \star \mathbb{Z}_0^k$ of a sequence $d : \mathbb{N} \to \mathbb{N}$
with $k$ copies of $\mathbb{N}$ (returning $0$ at index $0$). -/
@[expose, nolint defsWithUnderscore] noncomputable def seqSortJoinNat
    (d : ℕ → ℕ) (k : ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else Beatty.sortJoinNat (fun m ↦ d (m + 1)) k (n - 1)

theorem seqSortJoinNat_def (d : ℕ → ℕ) (k : ℕ) (n : ℕ) :
    seqSortJoinNat d k n =
      if n = 0 then 0 else Beatty.sortJoinNat (fun m ↦ d (m + 1)) k (n - 1) := rfl

@[simp, grind =]
theorem seqSortJoinNat_zero (d : ℕ → ℕ) (k : ℕ) : seqSortJoinNat d k 0 = 0 := rfl

@[simp, grind =]
theorem seqSortJoinNat_succ (d : ℕ → ℕ) (k : ℕ) (m : ℕ) :
    seqSortJoinNat d k (m + 1) = Beatty.sortJoinNat (fun i ↦ d (i + 1)) k m := by
  simp [seqSortJoinNat_def]

/-- Multiplicity of $t \in \mathbb{N}$ among positive indices $n \ge 1$ of a sequence
$c : \mathbb{N} \to \mathbb{N}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def seqFiberCount (c : ℕ → ℕ) (t : ℕ) : ℕ :=
  Set.ncard {n : ℕ | 1 ≤ n ∧ c n = t}

theorem seqFiberCount_def (c : ℕ → ℕ) (t : ℕ) :
    seqFiberCount c t = Set.ncard {n : ℕ | 1 ≤ n ∧ c n = t} := rfl

/-- Positive-index fiber multiplicity `seqFiberCount c t` agrees with `Beatty.fiberCountSeq` of
the $0$-indexed shift $m \mapsto c(m + 1)$. -/
theorem seqFiberCount_eq_fiberCountSeq (c : ℕ → ℕ) (t : ℕ) :
    seqFiberCount c t = Beatty.fiberCountSeq (fun m ↦ c (m + 1)) t := by
  rw [seqFiberCount_def, Beatty.fiberCountSeq_def]
  refine Set.ncard_congr (fun n _ ↦ n - 1) ?_ ?_ ?_
  · intro n hn
    rw [Set.mem_ofPred_eq] at hn ⊢
    rw [Nat.sub_add_cancel hn.1]; exact hn.2
  · intro n₁ n₂ hn₁ hn₂ heq
    rw [Set.mem_ofPred_eq] at hn₁ hn₂
    omega
  · intro m hm
    rw [Set.mem_ofPred_eq] at hm
    exact ⟨m + 1, by rw [Set.mem_ofPred_eq]; exact ⟨Nat.succ_pos m, hm⟩, Nat.add_sub_cancel m 1⟩

/-- Predicate asserting that $d$ is a defining sequence for $c$ of frequency $k$: $d$ takes
positive values on $n \ge 1$, is strictly increasing on $[1, \infty)$, and satisfies
$c_n = (d \star \mathbb{Z}_0^{k - 1})_n$ for all $n \ge 1$. -/
@[expose, nolint defsWithUnderscore] def IsDefiningSeq (c d : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → 0 < d n) ∧
    StrictMonoOn d (Set.Ici 1) ∧
    ∀ n : ℕ, 1 ≤ n → c n = seqSortJoinNat d (k - 1) n

theorem isDefiningSeq_iff (c d : ℕ → ℕ) (k : ℕ) :
    IsDefiningSeq c d k ↔
      (∀ n : ℕ, 1 ≤ n → 0 < d n) ∧
        StrictMonoOn d (Set.Ici 1) ∧
        ∀ n : ℕ, 1 ≤ n → c n = seqSortJoinNat d (k - 1) n := Iff.rfl

end SortJoinAndDefining

end Papers.arxiv_2305_15361
