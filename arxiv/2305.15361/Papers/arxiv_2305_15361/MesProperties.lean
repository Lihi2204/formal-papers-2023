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

public import Papers.arxiv_2305_15361.Defs

/-!
# Structural Properties of the MES Algorithm and Partial Decomposition

This module establishes the combinatorial properties of the Minimum Excluded with Skipping (MES)
algorithm and formalizes Parts (1) and (3) of the Partial Decomposition Theorem from Geremias
Polanco's *Decomposition of Beatty and Complementary Sequences* (`arXiv:2305.15361`).

## Main declarations

- `Papers.arxiv_2305_15361.mesSeqA_pos`, `Papers.arxiv_2305_15361.mesSeqB_pos`,
  `Papers.arxiv_2305_15361.mesSeqA_lt_mesSeqB`,
  `Papers.arxiv_2305_15361.mesSeqA_strictMono`,
  `Papers.arxiv_2305_15361.mesSeqB_injOn`,
  `Papers.arxiv_2305_15361.mesSeqA_ne_mesSeqB`,
  `Papers.arxiv_2305_15361.isComplementarySets_mesSeq`: positivity, ordering, strict
  monotonicity of $a_n$, injectivity of $b_n$, disjointness, and complementarity of the MES
  output sets for any skipping sequence $c : \mathbb{N} \to \mathbb{N}$.
- `Papers.arxiv_2305_15361.mesSeqB_sub_mesSeqA_eq_open`,
  `Papers.arxiv_2305_15361.mes_skipping_unique`: exact open-interval decomposition
  $b_n - a_n = c_n + r_n^{\mathrm{open}} + 1$ for arbitrary $c$ and uniqueness of the skipping
  sequence on $n \ge 1$.
- `Papers.arxiv_2305_15361.mesSeqB_strictMono_of_monotone`,
  `Papers.arxiv_2305_15361.mesSeqR_eq_mesSeqROpen_of_monotone`,
  `Papers.arxiv_2305_15361.mesSeqR_eq_countBetween_of_monotone`,
  `Papers.arxiv_2305_15361.mesSeqC_eq_countBetween_of_monotone`,
  `Papers.arxiv_2305_15361.mesSeqR_eq_countHalfOpen_of_monotone`,
  `Papers.arxiv_2305_15361.mesSeqB_sub_mesSeqA_of_monotone`: strict monotonicity of $b_n$,
  coincidence of $r_n$ with $r_n^{\mathrm{open}}$ and with the interval counts over $B$,
  identification of $c_n$ with the open-interval count over $A$, and the identity
  $b_n - a_n = c_n + r_n + 1$ for nondecreasing $c$.
- `Papers.arxiv_2305_15361.partial1_part1`,
  `Papers.arxiv_2305_15361.partial1_part3_converse`,
  `Papers.arxiv_2305_15361.partial1_part3`: Theorem `\ref{partial1}` Parts (1) and (3)
  (together with Theorem `\ref{partial2}` Part (1)), including reconstruction of complementary
  sequences $(a, b)$ satisfying $a_n < b_n$ via the MES algorithm.
- `Papers.arxiv_2305_15361.mesSeqR_counterexample_nonmonotone`: explicit non-monotone witness
  $c_1 = 2, c_2 = 0$ where $b_1 = 4 > 3 = b_2$ and $b_2 - a_2 \ne c_2 + r_2 + 1$ using the
  half-open count $r_2$.

## Source correspondence

- Section 1 (`\label{partial2}`, Part (1)) and Section 4 (`\label{partial1}`, Part (1),
  `\eqref{mesprop4}`): `partial1_part1`.
- Section 3 and Section 4 (`\label{partial1}`, Part (3)):
  positivity, complementarity, `mesSeqB_sub_mesSeqA_eq_open`, `mes_skipping_unique`,
  monotone MES identities, `partial1_part3_converse`, and `partial1_part3`.

## Formalization Notes

- In `arXiv:2305.15361v1`, Section 1 (`\label{partial2}` Part (1)) and Section 4
  (`\label{partial1}` Parts (1) and (3)) omit the condition $a_n < b_n$ for $n \ge 1$. When
  $b_n < a_n$ (for instance upon swapping $A$ and $B$, or for
  $A = \{1\} \cup \{2n : n \ge 2\} = \{1, 4, 6, \dots\}$ and
  $B = \{2\} \cup \{2n - 1 : n \ge 2\} = \{2, 3, 5, \dots\}$ where $a_2 = 4 > 3 = b_2$), the
  difference $b_n - a_n$ cannot equal $c_n + r_n + 1 \ge 1$ and the pair cannot arise from the
  MES algorithm (which always satisfies $a_1 = 1$ and $a_n < b_n$). We include
  `∀ n, 1 ≤ n → a n < b n` explicitly in `partial1_part1`, `partial1_part3_converse`, and
  `partial1_part3`.
- In `arXiv:2305.15361v1`, Theorem `\ref{partial1}` Part (3) states that for every nonnegative
  input sequence $C$, the MES outputs satisfy $b_n - a_n = c_n + r_n + 1$ with $r_n$ defined over
  $(a_n, b_{n-1}]$ as in Definition `\ref{mescountingsequence}`. For non-monotone $c$ (such as
  $c_1 = 2, c_2 = 0$, verified in `mesSeqR_counterexample_nonmonotone`), one can have
  $b_2 < b_1$, causing $b_1$ to lie in $(a_2, b_1]$ without lying in $(a_2, b_2)$. The identity
  holds unconditionally with the open-interval count `mesSeqROpen` (`mesSeqB_sub_mesSeqA_eq_open`)
  and agrees with `mesSeqR` whenever $c$ is nondecreasing on $n \ge 1$ (or whenever $b_n$ is
  strictly increasing).
-/

@[expose] public section

namespace Papers.arxiv_2305_15361

/-!
## Private helpers for MES sets and monotonicity
-/

private lemma mem_mesSetA_iff {c : ℕ → ℕ} {n x : ℕ} :
    x ∈ mesSetA c n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ mesSeqA c i = x := by
  simp [mesSetA_def, and_assoc]

private lemma mem_mesSetB_iff {c : ℕ → ℕ} {n x : ℕ} :
    x ∈ mesSetB c n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ mesSeqB c i = x := by
  simp [mesSetB_def, and_assoc]

private lemma mesSetA_mono {c : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n) :
    mesSetA c m ⊆ mesSetA c n :=
  Finset.image_subset_image (Finset.Icc_subset_Icc_right hmn)

private lemma mesSetB_mono {c : ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n) :
    mesSetB c m ⊆ mesSetB c n :=
  Finset.image_subset_image (Finset.Icc_subset_Icc_right hmn)

private lemma mem_mesSetA_self {c : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) :
    mesSeqA c n ∈ mesSetA c n :=
  Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)

private lemma mem_mesSetB_self {c : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) :
    mesSeqB c n ∈ mesSetB c n :=
  Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)

private lemma strictMonoOn_Ici_one_of_lt_succ {f : ℕ → ℕ}
    (h : ∀ n : ℕ, 1 ≤ n → f n < f (n + 1)) : StrictMonoOn f (Set.Ici 1) := by
  have hadd : ∀ k a : ℕ, 1 ≤ a → f a < f (a + k + 1) := by
    intro k
    induction k with
    | zero => intro a ha; exact h a ha
    | succ k ih =>
      intro a ha
      exact (ih a ha).trans (h (a + k + 1) (by omega))
  intro a ha b hb hab
  have hk : b = a + (b - a - 1) + 1 := by omega
  rw [hk]
  exact hadd (b - a - 1) a ha

/-!
## Basic positivity, ordering, injectivity, and complementarity
-/

section BasicProperties

/-- Every positive-index term $a_n$ ($n \ge 1$) of the MES algorithm is strictly positive. -/
theorem mesSeqA_pos {c : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) : 0 < mesSeqA c n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mesSeqA_succ]
  exact mexPos_pos _

/-- Every positive-index term $b_n$ ($n \ge 1$) of the MES algorithm is strictly positive. -/
theorem mesSeqB_pos {c : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) : 0 < mesSeqB c n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mesSeqB_succ]
  exact mexPosK_pos _ _

/-- For every skipping sequence $c$ and every $n \ge 1$, the MES outputs satisfy $a_n < b_n$. -/
theorem mesSeqA_lt_mesSeqB {c : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) : mesSeqA c n < mesSeqB c n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hposB : 0 < mesSeqB c (m + 1) := mesSeqB_pos hn
  have hnot : mesSeqB c (m + 1) ∉ mesSetA c (m + 1) ∪ mesSetB c m := by
    rw [mesSeqB_succ]
    exact mexPosK_notMem _ _
  have hmemA : mesSeqA c (m + 1) ∈ mesSetA c (m + 1) ∪ mesSetB c m :=
    Finset.mem_union_left _ (mem_mesSetA_self hn)
  have hne : mesSeqB c (m + 1) ≠ mesSeqA c (m + 1) := fun heq ↦ hnot (heq ▸ hmemA)
  by_contra hle
  have hlt : mesSeqB c (m + 1) < mesSeqA c (m + 1) := lt_of_le_of_ne (not_lt.mp hle) hne
  rw [mesSeqA_succ] at hlt
  have hmemPrev : mesSeqB c (m + 1) ∈ mesSetA c m ∪ mesSetB c m :=
    mem_of_lt_mexPos hposB hlt
  exact hnot (Finset.union_subset_union (mesSetA_mono (Nat.le_succ m)) (fun _ hx ↦ hx) hmemPrev)

/-- For every skipping sequence $c$, the first MES sequence $a_n$ is strictly increasing on
$[1, \infty)$. -/
theorem mesSeqA_strictMono (c : ℕ → ℕ) : StrictMonoOn (mesSeqA c) (Set.Ici 1) := by
  refine strictMonoOn_Ici_one_of_lt_succ fun n hn ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hle : mesSeqA c (m + 1) ≤ mesSeqA c (m + 2) := by
    rw [mesSeqA_succ, mesSeqA_succ]
    exact mexPos_mono
      (Finset.union_subset_union (mesSetA_mono (Nat.le_succ m)) (mesSetB_mono (Nat.le_succ m)))
  have hmem : mesSeqA c (m + 1) ∈ mesSetA c (m + 1) ∪ mesSetB c (m + 1) :=
    Finset.mem_union_left _ (mem_mesSetA_self hn)
  have hnot : mesSeqA c (m + 2) ∉ mesSetA c (m + 1) ∪ mesSetB c (m + 1) := by
    rw [mesSeqA_succ]
    exact mexPos_notMem _
  exact lt_of_le_of_ne hle fun heq ↦ hnot (heq ▸ hmem)

/-- For every skipping sequence $c$, the second MES sequence $b_n$ is injective on $[1, \infty)$. -/
theorem mesSeqB_injOn (c : ℕ → ℕ) : Set.InjOn (mesSeqB c) (Set.Ici 1) := by
  intro m hm n hn heq
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hmem : mesSeqB c m ∈ mesSetA c (k + 1) ∪ mesSetB c k :=
      Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hm, by omega⟩))
    have hnot : mesSeqB c (k + 1) ∉ mesSetA c (k + 1) ∪ mesSetB c k := by
      rw [mesSeqB_succ]
      exact mexPosK_notMem _ _
    exact False.elim (hnot (heq ▸ hmem))
  · rfl
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hmem : mesSeqB c n ∈ mesSetA c (k + 1) ∪ mesSetB c k :=
      Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hn, by omega⟩))
    have hnot : mesSeqB c (k + 1) ∉ mesSetA c (k + 1) ∪ mesSetB c k := by
      rw [mesSeqB_succ]
      exact mexPosK_notMem _ _
    exact False.elim (hnot (heq.symm ▸ hmem))

/-- The MES sequences $a_m$ and $b_n$ take disjoint values on positive indices $m, n \ge 1$. -/
theorem mesSeqA_ne_mesSeqB (c : ℕ → ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    mesSeqA c m ≠ mesSeqB c n := by
  rcases le_or_gt m n with hmn | hnm
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hmem : mesSeqA c m ∈ mesSetA c (k + 1) ∪ mesSetB c k :=
      Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hm, hmn⟩))
    have hnot : mesSeqB c (k + 1) ∉ mesSetA c (k + 1) ∪ mesSetB c k := by
      rw [mesSeqB_succ]
      exact mexPosK_notMem _ _
    exact fun heq ↦ hnot (heq ▸ hmem)
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hmem : mesSeqB c n ∈ mesSetA c k ∪ mesSetB c k :=
      Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hn, by omega⟩))
    have hnot : mesSeqA c (k + 1) ∉ mesSetA c k ∪ mesSetB c k := by
      rw [mesSeqA_succ]
      exact mexPos_notMem _
    exact fun heq ↦ hnot (heq.symm ▸ hmem)

private lemma le_mesSeqA (c : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) : n ≤ mesSeqA c n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [mesSeqA_one]
    | succ m =>
      have hlt : mesSeqA c (m + 1) < mesSeqA c (m + 2) :=
        mesSeqA_strictMono c (by simp) (by simp) (by omega)
      have hle : m + 1 ≤ mesSeqA c (m + 1) := ih (by omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hle hlt)

/-- For any skipping sequence $c : \mathbb{N} \to \mathbb{N}$, the images of `mesSeqA c` and
`mesSeqB c` on $[1, \infty)$ form complementary subsets of $\mathbb{N}_{>0}$. -/
theorem isComplementarySets_mesSeq (c : ℕ → ℕ) :
    IsComplementarySets (mesSeqA c '' Set.Ici 1) (mesSeqB c '' Set.Ici 1) := by
  rw [isComplementarySets_iff]
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨m, hm, rfl⟩ ⟨n, hn, heq⟩
    exact mesSeqA_ne_mesSeqB c hm hn heq.symm
  · refine Set.Subset.antisymm ?_ ?_
    · rintro x (⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩)
      · exact mesSeqA_pos hm
      · exact mesSeqB_pos hn
    · intro k hk
      have hlt : k < mesSeqA c (k + 1) := by
        have hle := le_mesSeqA c (by omega : 1 ≤ k + 1)
        omega
      rw [mesSeqA_succ] at hlt
      have hmem := mem_of_lt_mexPos hk hlt
      rcases Finset.mem_union.mp hmem with hA | hB
      · rcases mem_mesSetA_iff.mp hA with ⟨i, hi, _, rfl⟩
        exact Or.inl ⟨i, hi, rfl⟩
      · rcases mem_mesSetB_iff.mp hB with ⟨i, hi, _, rfl⟩
        exact Or.inr ⟨i, hi, rfl⟩

end BasicProperties

/-!
## Open-interval decomposition and uniqueness of the skipping sequence
-/

section OpenDecompositionAndUniqueness

/-- For any skipping sequence $c$ and any $n \ge 1$, the MES outputs satisfy the exact
open-interval identity $b_n - a_n = c_n + r_n^{\mathrm{open}} + 1$. -/
theorem mesSeqB_sub_mesSeqA_eq_open (c : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    mesSeqB c n - mesSeqA c n = c n + mesSeqROpen c n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let S := mesSetA c (m + 1) ∪ mesSetB c m
  let I := Finset.Ico 1 (mesSeqB c (m + 1))
  have hdiff : (I \ S).card = c (m + 1) := by
    change (Finset.Ico 1 (mesSeqB c (m + 1)) \ (mesSetA c (m + 1) ∪ mesSetB c m)).card = c (m + 1)
    rw [mesSeqB_succ]
    exact card_excluded_Ico_mexPosK (c (m + 1)) (mesSetA c (m + 1) ∪ mesSetB c m)
  let F := (mesSetB c m).filter (fun k ↦ mesSeqA c (m + 1) < k ∧ k < mesSeqB c (m + 1))
  have hposA : 0 < mesSeqA c (m + 1) := mesSeqA_pos hn
  have hltAB : mesSeqA c (m + 1) < mesSeqB c (m + 1) := mesSeqA_lt_mesSeqB hn
  have hinter : I ∩ S = Finset.Icc 1 (mesSeqA c (m + 1)) ∪ F := by
    ext x
    simp only [I, S, F, Finset.mem_inter, Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx1, hxb⟩, hxS⟩
      rcases le_or_gt x (mesSeqA c (m + 1)) with hxa | hax
      · exact Or.inl ⟨hx1, hxa⟩
      · rcases hxS with hxA | hxB
        · rcases mem_mesSetA_iff.mp hxA with ⟨i, hi1, him, rfl⟩
          have hle : mesSeqA c i ≤ mesSeqA c (m + 1) :=
            (mesSeqA_strictMono c).monotoneOn hi1 (by simp) him
          omega
        · exact Or.inr ⟨hxB, hax, hxb⟩
    · rintro (⟨hx1, hxa⟩ | ⟨hxB, hax, hxb⟩)
      · refine ⟨⟨hx1, lt_of_le_of_lt hxa hltAB⟩, ?_⟩
        rcases eq_or_lt_of_le hxa with rfl | hxlt
        · exact Or.inl (mem_mesSetA_self hn)
        · rw [mesSeqA_succ] at hxlt
          have hprev := mem_of_lt_mexPos hx1 hxlt
          rcases Finset.mem_union.mp hprev with hxA | hxB
          · exact Or.inl (mesSetA_mono (Nat.le_succ m) hxA)
          · exact Or.inr hxB
      · exact ⟨⟨by omega, hxb⟩, Or.inr hxB⟩
  have hdisj : Disjoint (Finset.Icc 1 (mesSeqA c (m + 1))) F := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1
    rw [Finset.mem_filter] at hx2
    omega
  have hcard_inter : (I ∩ S).card = mesSeqA c (m + 1) + mesSeqROpen c (m + 1) := by
    rw [hinter, Finset.card_union_of_disjoint hdisj, Nat.card_Icc]
    have hF : F.card = mesSeqROpen c (m + 1) := (mesSeqROpen_succ c m).symm
    rw [hF]
    omega
  have hsplit : (I \ S).card + (I ∩ S).card = I.card := Finset.card_sdiff_add_card_inter I S
  have hI : I.card = mesSeqB c (m + 1) - 1 := Nat.card_Ico 1 (mesSeqB c (m + 1))
  rw [hdiff, hcard_inter, hI] at hsplit
  omega

/-- Two skipping sequences $c_1, c_2$ producing the same MES sequences $(a_n, b_n)$ for all
$n \ge 1$ must coincide on all $n \ge 1$. -/
theorem mes_skipping_unique {c₁ c₂ : ℕ → ℕ}
    (h : ∀ n : ℕ, 1 ≤ n → mesSeqA c₁ n = mesSeqA c₂ n ∧ mesSeqB c₁ n = mesSeqB c₂ n) :
    ∀ n : ℕ, 1 ≤ n → c₁ n = c₂ n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsetA : mesSetA c₁ (m + 1) = mesSetA c₂ (m + 1) := by
    rw [mesSetA_def, mesSetA_def]
    refine Finset.image_congr fun i hi ↦ ?_
    rw [Finset.mem_coe, Finset.mem_Icc] at hi
    exact (h i hi.1).1
  have hsetB : mesSetB c₁ m = mesSetB c₂ m := by
    rw [mesSetB_def, mesSetB_def]
    refine Finset.image_congr fun i hi ↦ ?_
    rw [Finset.mem_coe, Finset.mem_Icc] at hi
    exact (h i hi.1).2
  let S := mesSetA c₁ (m + 1) ∪ mesSetB c₁ m
  have hB : mexPosK (c₁ (m + 1)) S = mexPosK (c₂ (m + 1)) S := by
    have h1 : mesSeqB c₁ (m + 1) = mexPosK (c₁ (m + 1)) S := mesSeqB_succ c₁ m
    have h2 : mesSeqB c₂ (m + 1) = mexPosK (c₂ (m + 1)) (mesSetA c₂ (m + 1) ∪ mesSetB c₂ m) :=
      mesSeqB_succ c₂ m
    rw [← hsetA, ← hsetB] at h2
    rw [← h1, ← h2]
    exact (h (m + 1) hn).2
  exact (mexPosK_strictMono S).injective hB

end OpenDecompositionAndUniqueness

/-!
## Monotone skipping sequences and strict monotonicity of $b_n$
-/

section MonotoneSkipping

private lemma mesSeqB_lt_succ_of_step {c : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hstep : c n ≤ c (n + 1) + 1) : mesSeqB c n < mesSeqB c (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let S1 := mesSetA c (m + 1) ∪ mesSetB c m
  let S2 := mesSetA c (m + 2) ∪ mesSetB c (m + 1)
  by_cases hc0 : c (m + 1) = 0
  · have hB1 : mesSeqB c (m + 1) = mexPos S1 := by
      rw [mesSeqB_succ, hc0, mexPosK_zero]
    have hle : mesSeqB c (m + 1) ≤ mesSeqA c (m + 2) := by
      rw [hB1, mesSeqA_succ]
      exact mexPos_mono (Finset.union_subset_union (fun _ hx ↦ hx) (mesSetB_mono (Nat.le_succ m)))
    exact lt_of_le_of_lt hle (mesSeqA_lt_mesSeqB (by omega))
  · have hc_pos : 1 ≤ c (m + 1) := Nat.pos_of_ne_zero hc0
    have hm_lt : mexPos S1 < mesSeqB c (m + 1) := by
      rw [mesSeqB_succ, ← mexPosK_zero S1]
      exact mexPosK_strictMono S1 hc_pos
    have hS_ins : mesSetA c (m + 1) ∪ mesSetB c (m + 1) = insert (mesSeqB c (m + 1)) S1 := by
      rw [mesSetB_succ]
      ext x
      simp only [S1, Finset.mem_union, Finset.mem_insert]
      tauto
    have ha2 : mesSeqA c (m + 2) = mexPos S1 := by
      rw [mesSeqA_succ, hS_ins, mexPos_eq_iff]
      refine ⟨mexPos_pos S1, ?_, fun k hk0 hk ↦ ?_⟩
      · rw [Finset.mem_insert]
        push Not
        exact ⟨hm_lt.ne, mexPos_notMem S1⟩
      · exact Finset.mem_insert_of_mem (mem_of_lt_mexPos hk0 hk)
    have ha2_lt : mesSeqA c (m + 2) < mesSeqB c (m + 1) := ha2.symm ▸ hm_lt
    have ha2_pos : 0 < mesSeqA c (m + 2) := mesSeqA_pos (by omega)
    have ha2_not : mesSeqA c (m + 2) ∉ S1 := ha2 ▸ mexPos_notMem S1
    have hS2 : S2 = insert (mesSeqA c (m + 2)) (insert (mesSeqB c (m + 1)) S1) := by
      rw [show S2 = mesSetA c (m + 2) ∪ mesSetB c (m + 1) from rfl, mesSetA_succ,
        Finset.insert_union, hS_ins]
    have hdiff_eq :
        Finset.Ico 1 (mesSeqB c (m + 1)) \ S1 =
          insert (mesSeqA c (m + 2)) (Finset.Ico 1 (mesSeqB c (m + 1)) \ S2) := by
      ext x
      rw [hS2]
      simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨⟨hx1, hxb⟩, hxS1⟩
        by_cases hxa : x = mesSeqA c (m + 2)
        · exact Or.inl hxa
        · exact Or.inr ⟨⟨hx1, hxb⟩, hxa, hxb.ne, hxS1⟩
      · rintro (rfl | ⟨⟨hx1, hxb⟩, _, _, hxS1⟩)
        · exact ⟨⟨ha2_pos, ha2_lt⟩, ha2_not⟩
        · exact ⟨⟨hx1, hxb⟩, hxS1⟩
    have ha2_not_rhs : mesSeqA c (m + 2) ∉ Finset.Ico 1 (mesSeqB c (m + 1)) \ S2 := by
      rw [hS2]
      simp
    have hcard_S2 :
        (Finset.Ico 1 (mesSeqB c (m + 1)) \ S2).card + 1 = c (m + 1) := by
      have hcard_S1 : (Finset.Ico 1 (mesSeqB c (m + 1)) \ S1).card = c (m + 1) := by
        rw [mesSeqB_succ]
        exact card_excluded_Ico_mexPosK (c (m + 1)) S1
      rw [hdiff_eq, Finset.card_insert_of_notMem ha2_not_rhs] at hcard_S1
      exact hcard_S1
    by_contra hle
    have hb2_ne : mesSeqB c (m + 2) ≠ mesSeqB c (m + 1) :=
      (mesSeqB_injOn c).ne (by simp) (by simp) (by omega)
    have hb2_lt : mesSeqB c (m + 2) < mesSeqB c (m + 1) :=
      lt_of_le_of_ne (not_lt.mp hle) hb2_ne
    have hb2_pos : 0 < mesSeqB c (m + 2) := mesSeqB_pos (by omega)
    have hb2_not : mesSeqB c (m + 2) ∉ S2 := by
      rw [mesSeqB_succ]
      exact mexPosK_notMem _ _
    have hsub :
        insert (mesSeqB c (m + 2)) (Finset.Ico 1 (mesSeqB c (m + 2)) \ S2) ⊆
          Finset.Ico 1 (mesSeqB c (m + 1)) \ S2 := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hb2_pos, hb2_lt⟩, hb2_not⟩
      · rw [Finset.mem_sdiff, Finset.mem_Ico] at hx ⊢
        exact ⟨⟨hx.1.1, hx.1.2.trans hb2_lt⟩, hx.2⟩
    have hle_card := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp : mesSeqB c (m + 2) ∉
      Finset.Ico 1 (mesSeqB c (m + 2)) \ S2)] at hle_card
    have hcard_b2 : (Finset.Ico 1 (mesSeqB c (m + 2)) \ S2).card = c (m + 2) := by
      rw [mesSeqB_succ]
      exact card_excluded_Ico_mexPosK (c (m + 2)) S2
    change c (m + 1) ≤ c (m + 2) + 1 at hstep
    omega

/-- When the skipping sequence $c$ is nondecreasing on $[1, \infty)$, the second MES sequence
$b_n$ is strictly increasing on $[1, \infty)$. -/
theorem mesSeqB_strictMono_of_monotone {c : ℕ → ℕ} (hc : MonotoneOn c (Set.Ici 1)) :
    StrictMonoOn (mesSeqB c) (Set.Ici 1) :=
  strictMonoOn_Ici_one_of_lt_succ fun n hn ↦
    mesSeqB_lt_succ_of_step hn ((hc hn (by simp) (Nat.le_succ n)).trans (Nat.le_succ _))

private lemma mesSeqR_eq_mesSeqROpen_of_strictMono {c : ℕ → ℕ}
    (hb : StrictMonoOn (mesSeqB c) (Set.Ici 1)) {n : ℕ} (hn : 1 ≤ n) :
    mesSeqR c n = mesSeqROpen c n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mesSeqR_succ, mesSeqROpen_succ]
  congr 1
  ext k
  simp only [Finset.mem_filter, mem_mesSetB_iff]
  constructor
  · rintro ⟨⟨i, hi1, him, rfl⟩, hlt, _⟩
    exact ⟨⟨i, hi1, him, rfl⟩, hlt, hb hi1 (by simp) (by omega)⟩
  · rintro ⟨⟨i, hi1, him, rfl⟩, hlt, _⟩
    exact ⟨⟨i, hi1, him, rfl⟩, hlt, hb.monotoneOn hi1 (by simp; omega) him⟩

private lemma mesSeqR_eq_countBetween_of_strictMono {c : ℕ → ℕ}
    (hb : StrictMonoOn (mesSeqB c) (Set.Ici 1)) {n : ℕ} (hn : 1 ≤ n) :
    mesSeqR c n = countBetween (mesSeqB c '' Set.Ici 1) (mesSeqA c n) (mesSeqB c n) := by
  rw [mesSeqR_eq_mesSeqROpen_of_strictMono hb hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mesSeqROpen_succ, countBetween_def, ← Set.ncard_coe_finset]
  congr 1
  ext k
  simp only [Finset.mem_coe, Finset.mem_filter, mem_mesSetB_iff, Set.mem_inter_iff,
    Set.mem_image, Set.mem_Ici, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨i, hi1, _, rfl⟩, h1, h2⟩
    exact ⟨⟨i, hi1, rfl⟩, h1, h2⟩
  · rintro ⟨⟨i, hi1, rfl⟩, h1, h2⟩
    refine ⟨⟨i, hi1, ?_, rfl⟩, h1, h2⟩
    by_contra him
    have hle : mesSeqB c (m + 1) ≤ mesSeqB c i := hb.monotoneOn (by simp) hi1 (by omega)
    omega

private lemma mesSeqR_eq_countHalfOpen_of_strictMono {c : ℕ → ℕ}
    (hb : StrictMonoOn (mesSeqB c) (Set.Ici 1)) {n : ℕ} (hn : 1 ≤ n) :
    mesSeqR c n =
      countHalfOpen (mesSeqB c '' Set.Ici 1) (mesSeqA c n) (mesSeqB c (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mesSeqR_succ, countHalfOpen_def, Nat.add_sub_cancel, ← Set.ncard_coe_finset]
  congr 1
  ext k
  simp only [Finset.mem_coe, Finset.mem_filter, mem_mesSetB_iff, Set.mem_inter_iff,
    Set.mem_image, Set.mem_Ici, Set.mem_Ioc]
  cases m with
  | zero =>
    have ha1 : mesSeqA c 1 = 1 := mesSeqA_one c
    have hb0 : mesSeqB c 0 = 0 := mesSeqB_zero c
    constructor
    · rintro ⟨⟨i, hi1, him, rfl⟩, _⟩
      omega
    · rintro ⟨_, h1, h2⟩
      omega
  | succ m =>
    constructor
    · rintro ⟨⟨i, hi1, _, rfl⟩, h1, h2⟩
      exact ⟨⟨i, hi1, rfl⟩, h1, h2⟩
    · rintro ⟨⟨i, hi1, rfl⟩, h1, h2⟩
      refine ⟨⟨i, hi1, ?_, rfl⟩, h1, h2⟩
      by_contra him
      have hlt : mesSeqB c (m + 1) < mesSeqB c i := hb (by simp) hi1 (by omega)
      omega

/-- For nondecreasing skipping sequences $c$, the half-open count `mesSeqR c n` agrees with
the open-interval count `mesSeqROpen c n` for all $n \ge 1$. -/
theorem mesSeqR_eq_mesSeqROpen_of_monotone {c : ℕ → ℕ} (hc : MonotoneOn c (Set.Ici 1))
    {n : ℕ} (hn : 1 ≤ n) : mesSeqR c n = mesSeqROpen c n :=
  mesSeqR_eq_mesSeqROpen_of_strictMono (mesSeqB_strictMono_of_monotone hc) hn

/-- For nondecreasing skipping sequences $c$, $r_n$ counts the elements of the MES output set
$B$ strictly between $a_n$ and $b_n$. -/
theorem mesSeqR_eq_countBetween_of_monotone {c : ℕ → ℕ} (hc : MonotoneOn c (Set.Ici 1))
    {n : ℕ} (hn : 1 ≤ n) :
    mesSeqR c n = countBetween (mesSeqB c '' Set.Ici 1) (mesSeqA c n) (mesSeqB c n) :=
  mesSeqR_eq_countBetween_of_strictMono (mesSeqB_strictMono_of_monotone hc) hn

/-- For nondecreasing skipping sequences $c$, $c_n$ counts the elements of the MES output set
$A$ strictly between $a_n$ and $b_n$. -/
theorem mesSeqC_eq_countBetween_of_monotone {c : ℕ → ℕ} (hc : MonotoneOn c (Set.Ici 1))
    {n : ℕ} (hn : 1 ≤ n) :
    c n = countBetween (mesSeqA c '' Set.Ici 1) (mesSeqA c n) (mesSeqB c n) := by
  have hsum :=
    countBetween_add_compl (isComplementarySets_mesSeq c) (mesSeqA_lt_mesSeqB (c := c) hn)
  have hdiff := mesSeqB_sub_mesSeqA_eq_open c hn
  have hR1 := mesSeqR_eq_mesSeqROpen_of_monotone hc hn
  have hR2 := mesSeqR_eq_countBetween_of_monotone hc hn
  omega

/-- For nondecreasing skipping sequences $c$, $r_n$ counts the elements of the MES output set
$B$ in the half-open interval $(a_n, b_{n - 1}]$. -/
theorem mesSeqR_eq_countHalfOpen_of_monotone {c : ℕ → ℕ} (hc : MonotoneOn c (Set.Ici 1))
    {n : ℕ} (hn : 1 ≤ n) :
    mesSeqR c n =
      countHalfOpen (mesSeqB c '' Set.Ici 1) (mesSeqA c n) (mesSeqB c (n - 1)) :=
  mesSeqR_eq_countHalfOpen_of_strictMono (mesSeqB_strictMono_of_monotone hc) hn

/-- For nondecreasing skipping sequences $c$, the MES outputs satisfy $b_n - a_n = c_n + r_n + 1$
for all $n \ge 1$. -/
theorem mesSeqB_sub_mesSeqA_of_monotone {c : ℕ → ℕ} (hc : MonotoneOn c (Set.Ici 1))
    {n : ℕ} (hn : 1 ≤ n) : mesSeqB c n - mesSeqA c n = c n + mesSeqR c n + 1 := by
  rw [mesSeqB_sub_mesSeqA_eq_open c hn, mesSeqR_eq_mesSeqROpen_of_monotone hc hn]

end MonotoneSkipping

/-!
## Partial Decomposition Theorem Parts (1) and (3)
-/

section PartialDecomposition

/-- Converse MES reconstruction for complementary sets: given complementary sets $A, B$
enumerated by strictly increasing sequences $a, b$ on $[1, \infty)$ with $a_n < b_n$, running
the MES algorithm on $c_n = \#(A \cap (a_n, b_n))$ recovers $a_n$, $b_n$, and
$r_n = \#(B \cap (a_n, b_n))$ for all $n \ge 1$. -/
theorem partial1_part3_converse {A B : Set ℕ} {a b : ℕ → ℕ} (hcomp : IsComplementarySets A B)
    (hA : A = a '' Set.Ici 1) (hB : B = b '' Set.Ici 1) (ha : StrictMonoOn a (Set.Ici 1))
    (hb : StrictMonoOn b (Set.Ici 1)) (hab : ∀ n : ℕ, 1 ≤ n → a n < b n) :
    let c := fun n ↦ countBetween A (a n) (b n)
    ∀ n : ℕ, 1 ≤ n →
      mesSeqA c n = a n ∧ mesSeqB c n = b n ∧ mesSeqR c n = countBetween B (a n) (b n) := by
  intro c
  have hmemA_pos : ∀ i : ℕ, 1 ≤ i → 0 < a i := by
    intro i hi
    have hAi : a i ∈ A := hA ▸ ⟨i, hi, rfl⟩
    have hOi : a i ∈ Set.Ioi 0 := hcomp.2 ▸ Or.inl hAi
    exact hOi
  have hmemB_pos : ∀ i : ℕ, 1 ≤ i → 0 < b i := by
    intro i hi
    have hBi : b i ∈ B := hB ▸ ⟨i, hi, rfl⟩
    have hOi : b i ∈ Set.Ioi 0 := hcomp.2 ▸ Or.inr hBi
    exact hOi
  have hAB_seq : ∀ n : ℕ, 1 ≤ n → mesSeqA c n = a n ∧ mesSeqB c n = b n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hsetA_prev : mesSetA c m = (Finset.Icc 1 m).image a := by
        rw [mesSetA_def]
        refine Finset.image_congr fun i hi ↦ ?_
        rw [Finset.mem_coe, Finset.mem_Icc] at hi
        exact (ih i (by omega) hi.1).1
      have hsetB_prev : mesSetB c m = (Finset.Icc 1 m).image b := by
        rw [mesSetB_def]
        refine Finset.image_congr fun i hi ↦ ?_
        rw [Finset.mem_coe, Finset.mem_Icc] at hi
        exact (ih i (by omega) hi.1).2
      have ha_eq : mesSeqA c (m + 1) = a (m + 1) := by
        rw [mesSeqA_succ, hsetA_prev, hsetB_prev, mexPos_eq_iff]
        refine ⟨hmemA_pos (m + 1) hn, ?_, fun k hk0 hk ↦ ?_⟩
        · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
          rintro (⟨i, ⟨hi1, him⟩, hai⟩ | ⟨i, ⟨hi1, _⟩, hbi⟩)
          · have hlt : a i < a (m + 1) := ha hi1 (by simp) (by omega)
            omega
          · have hAi : a (m + 1) ∈ A := hA ▸ ⟨m + 1, hn, rfl⟩
            have hBi : b i ∈ B := hB ▸ ⟨i, hi1, rfl⟩
            exact Set.disjoint_left.mp hcomp.1 hAi (hbi ▸ hBi)
        · have hkO : k ∈ A ∪ B := hcomp.2 ▸ hk0
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
          rcases hkO with hkA | hkB
          · rw [hA] at hkA
            rcases hkA with ⟨i, hi1, rfl⟩
            refine Or.inl ⟨i, ⟨hi1, ?_⟩, rfl⟩
            by_contra him
            have hle : a (m + 1) ≤ a i := ha.monotoneOn hn hi1 (by omega)
            omega
          · rw [hB] at hkB
            rcases hkB with ⟨i, hi1, rfl⟩
            refine Or.inr ⟨i, ⟨hi1, ?_⟩, rfl⟩
            by_contra him
            have hle : b (m + 1) ≤ b i := hb.monotoneOn hn hi1 (by omega)
            have hlt : a (m + 1) < b (m + 1) := hab (m + 1) hn
            omega
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hsetA_cur : mesSetA c (m + 1) = (Finset.Icc 1 (m + 1)).image a := by
        rw [mesSetA_succ, ha_eq, hsetA_prev, hIcc, Finset.image_insert]
      have hb_eq : mesSeqB c (m + 1) = b (m + 1) := by
        rw [mesSeqB_succ, hsetA_cur, hsetB_prev, mexPosK_eq_iff]
        refine ⟨hmemB_pos (m + 1) hn, ?_, ?_⟩
        · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
          rintro (⟨i, ⟨hi1, _⟩, hai⟩ | ⟨i, ⟨hi1, him⟩, hbi⟩)
          · have hAi : a i ∈ A := hA ▸ ⟨i, hi1, rfl⟩
            have hBi : b (m + 1) ∈ B := hB ▸ ⟨m + 1, hn, rfl⟩
            exact Set.disjoint_left.mp hcomp.1 (hai ▸ hAi) hBi
          · have hlt : b i < b (m + 1) := hb hi1 (by simp) (by omega)
            omega
        · let S := (Finset.Icc 1 (m + 1)).image a ∪ (Finset.Icc 1 m).image b
          have hset_eq :
              (↑(Finset.Ico 1 (b (m + 1)) \ S) : Set ℕ) = A ∩ Set.Ioo (a (m + 1)) (b (m + 1)) := by
            ext x
            simp only [S, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_union,
              Finset.mem_image, Finset.mem_Icc, Set.mem_inter_iff, Set.mem_Ioo]
            constructor
            · rintro ⟨⟨hx1, hxb⟩, hxnot⟩
              have hxO : x ∈ A ∪ B := hcomp.2 ▸ hx1
              rcases hxO with hxA | hxB
              · refine ⟨hxA, ?_, hxb⟩
                rw [hA] at hxA
                rcases hxA with ⟨i, hi1, rfl⟩
                have him : m + 1 < i := by
                  by_contra hle
                  exact hxnot (Or.inl ⟨i, ⟨hi1, by omega⟩, rfl⟩)
                exact ha hn hi1 him
              · rw [hB] at hxB
                rcases hxB with ⟨i, hi1, rfl⟩
                have him : i ≤ m := by
                  by_contra hlt
                  have hle : b (m + 1) ≤ b i := hb.monotoneOn hn hi1 (by omega)
                  omega
                exact False.elim (hxnot (Or.inr ⟨i, ⟨hi1, him⟩, rfl⟩))
            · rintro ⟨hxA, hax, hxb⟩
              have ha_pos := hmemA_pos (m + 1) hn
              refine ⟨⟨by omega, hxb⟩, ?_⟩
              rintro (⟨i, ⟨hi1, him⟩, rfl⟩ | ⟨i, ⟨hi1, _⟩, rfl⟩)
              · have hle : a i ≤ a (m + 1) := ha.monotoneOn hi1 hn him
                omega
              · have hBi : b i ∈ B := hB ▸ ⟨i, hi1, rfl⟩
                exact Set.disjoint_left.mp hcomp.1 hxA hBi
          change (Finset.Ico 1 (b (m + 1)) \ S).card = countBetween A (a (m + 1)) (b (m + 1))
          rw [countBetween_def, ← Set.ncard_coe_finset, hset_eq]
      exact ⟨ha_eq, hb_eq⟩
  have hb_mes : StrictMonoOn (mesSeqB c) (Set.Ici 1) := by
    intro i hi j hj hij
    rw [(hAB_seq i hi).2, (hAB_seq j hj).2]
    exact hb hi hj hij
  have hB_img : mesSeqB c '' Set.Ici 1 = B := by
    rw [hB]
    exact Set.image_congr fun i hi ↦ (hAB_seq i hi).2
  intro n hn
  refine ⟨(hAB_seq n hn).1, (hAB_seq n hn).2, ?_⟩
  rw [mesSeqR_eq_countBetween_of_strictMono hb_mes hn, hB_img, (hAB_seq n hn).1,
    (hAB_seq n hn).2]

/-- Difference decomposition for complementary sets: for any pair of complementary sets $A, B$
enumerated by strictly increasing sequences $a_n < b_n$, we have
$b_n - a_n = c_n + r_n + 1$ where $c_n$ and $r_n$ count elements of $A$ and $B$ strictly
between $a_n$ and $b_n$. -/
theorem partial1_part1 {A B : Set ℕ} {a b : ℕ → ℕ} (hcomp : IsComplementarySets A B)
    (hA : A = a '' Set.Ici 1) (hB : B = b '' Set.Ici 1) (ha : StrictMonoOn a (Set.Ici 1))
    (hb : StrictMonoOn b (Set.Ici 1)) (hab : ∀ n : ℕ, 1 ≤ n → a n < b n) {n : ℕ}
    (hn : 1 ≤ n) :
    b n - a n = countBetween A (a n) (b n) + countBetween B (a n) (b n) + 1 := by
  let c : ℕ → ℕ := fun k ↦ countBetween A (a k) (b k)
  have hconv := partial1_part3_converse hcomp hA hB ha hb hab
  have hb_mes : StrictMonoOn (mesSeqB c) (Set.Ici 1) := by
    intro i hi j hj hij
    rw [(hconv i hi).2.1, (hconv j hj).2.1]
    exact hb hi hj hij
  have hopen := mesSeqB_sub_mesSeqA_eq_open c hn
  have hR : mesSeqR c n = mesSeqROpen c n := mesSeqR_eq_mesSeqROpen_of_strictMono hb_mes hn
  obtain ⟨ha_eq, hb_eq, hr_eq⟩ := hconv n hn
  rw [ha_eq, hb_eq] at hopen
  rw [hopen, ← hR, hr_eq]

/-- Combinatorial MES decomposition and characterization of complementary sequences: for every
skipping sequence $c$, the MES algorithm produces complementary sets satisfying
$b_n - a_n = c_n + r_n^{\mathrm{open}} + 1$ (and $b_n - a_n = c_n + r_n + 1$ when $c$ is
nondecreasing on $[1, \infty)$); conversely, given strictly increasing sequences $a, b$ on
$[1, \infty)$ enumerating $A, B$, the pair $(A, B)$ is complementary with $a_n < b_n$ for all
$n \ge 1$ if and only if some skipping sequence $c$ generates $a$ and $b$ via the MES algorithm
with $b_n - a_n = c_n + r_n + 1$. -/
theorem partial1_part3 :
    (∀ c : ℕ → ℕ,
      IsComplementarySets (mesSeqA c '' Set.Ici 1) (mesSeqB c '' Set.Ici 1) ∧
        (∀ n : ℕ, 1 ≤ n → mesSeqB c n - mesSeqA c n = c n + mesSeqROpen c n + 1) ∧
        (MonotoneOn c (Set.Ici 1) →
          ∀ n : ℕ, 1 ≤ n → mesSeqB c n - mesSeqA c n = c n + mesSeqR c n + 1)) ∧
      (∀ {A B : Set ℕ} {a b : ℕ → ℕ},
        A = a '' Set.Ici 1 → B = b '' Set.Ici 1 →
        StrictMonoOn a (Set.Ici 1) → StrictMonoOn b (Set.Ici 1) →
        ((IsComplementarySets A B ∧ ∀ n : ℕ, 1 ≤ n → a n < b n) ↔
          ∃ c : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n →
            mesSeqA c n = a n ∧ mesSeqB c n = b n ∧
              mesSeqR c n = countBetween B (a n) (b n) ∧
              b n - a n = c n + mesSeqR c n + 1)) := by
  refine ⟨fun c ↦ ⟨isComplementarySets_mesSeq c,
      fun n hn ↦ mesSeqB_sub_mesSeqA_eq_open c hn,
      fun hc n hn ↦ mesSeqB_sub_mesSeqA_of_monotone hc hn⟩, ?_⟩
  intro A B a b hA hB ha hb
  constructor
  · rintro ⟨hcomp, hab⟩
    refine ⟨fun n ↦ countBetween A (a n) (b n), fun n hn ↦ ?_⟩
    obtain ⟨ha_eq, hb_eq, hr_eq⟩ := partial1_part3_converse hcomp hA hB ha hb hab n hn
    have hdiff := partial1_part1 hcomp hA hB ha hb hab hn
    refine ⟨ha_eq, hb_eq, hr_eq, ?_⟩
    dsimp only at hr_eq ⊢
    omega
  · rintro ⟨c, hc⟩
    have hA_img : A = mesSeqA c '' Set.Ici 1 := by
      rw [hA]
      exact (Set.image_congr fun i hi ↦ (hc i hi).1).symm
    have hB_img : B = mesSeqB c '' Set.Ici 1 := by
      rw [hB]
      exact (Set.image_congr fun i hi ↦ (hc i hi).2.1).symm
    refine ⟨?_, fun n hn ↦ ?_⟩
    · rw [hA_img, hB_img]
      exact isComplementarySets_mesSeq c
    · rw [← (hc n hn).1, ← (hc n hn).2.1]
      exact mesSeqA_lt_mesSeqB hn

end PartialDecomposition

/-!
## Non-monotone skipping sequence counterexample for half-open $r_n$
-/

section NonMonotoneCounterexample

/-- Explicit non-monotone skipping sequence $c$ ($c_1 = 2$ and $c_n = 0$ for $n \ne 1$) showing
that $b_2 < b_1$, $r_2 = 1 \ne 0 = r_2^{\mathrm{open}}$, and $b_2 - a_2 \ne c_2 + r_2 + 1$. -/
theorem mesSeqR_counterexample_nonmonotone :
    let c : ℕ → ℕ := fun n ↦ if n = 1 then 2 else 0
    mesSeqA c 1 = 1 ∧ mesSeqB c 1 = 4 ∧
      mesSeqA c 2 = 2 ∧ mesSeqB c 2 = 3 ∧
      mesSeqR c 2 = 1 ∧ mesSeqROpen c 2 = 0 ∧
      mesSeqB c 2 - mesSeqA c 2 ≠ c 2 + mesSeqR c 2 + 1 := by
  intro c
  have ha1 : mesSeqA c 1 = 1 := mesSeqA_one c
  have hb1 : mesSeqB c 1 = 4 := by
    rw [mesSeqB_succ, mesSetA_succ, mesSetA_zero, mesSetB_zero, ha1,
      show c 1 = 2 from rfl, mexPosK_eq_iff]
    exact ⟨by omega, by decide, by decide⟩
  have ha2 : mesSeqA c 2 = 2 := by
    rw [mesSeqA_succ, mesSetA_succ, mesSetA_zero, mesSetB_succ, mesSetB_zero, ha1, hb1,
      mexPos_eq_iff]
    refine ⟨by omega, by decide, fun m hm0 hm ↦ ?_⟩
    have hm1 : m = 1 := by omega
    rw [hm1]
    decide
  have hb2 : mesSeqB c 2 = 3 := by
    rw [mesSeqB_succ, mesSetA_succ, mesSetA_succ, mesSetA_zero, mesSetB_succ, mesSetB_zero,
      ha1, hb1, ha2, show c 2 = 0 from rfl, mexPosK_eq_iff]
    exact ⟨by omega, by decide, by decide⟩
  have hr2 : mesSeqR c 2 = 1 := by
    rw [mesSeqR_succ, mesSetB_succ, mesSetB_zero, hb1, ha2]
    decide
  have hro2 : mesSeqROpen c 2 = 0 := by
    rw [mesSeqROpen_succ, mesSetB_succ, mesSetB_zero, hb1, ha2, hb2]
    decide
  have hc2 : c 2 = 0 := rfl
  refine ⟨ha1, hb1, ha2, hb2, hr2, hro2, ?_⟩
  rw [ha2, hb2, hr2, hc2]
  omega

/-- Explicit complementary pair $A = \{1\} \cup \{2n : n \ge 2\} = \{1, 4, 6, \dots\}$ and
$B = \{2\} \cup \{2n - 1 : n \ge 2\} = \{2, 3, 5, \dots\}$ with $a_1 = 1 < 2 = b_1$ yet
$a_2 = 4 > 3 = b_2$, refuting the unguarded claims in Theorem `\ref{partial2}` (1) and Theorem
`\ref{partial1}` (1), (3) when $a_n < b_n$ is omitted: $(b_2 - a_2 : \mathbb{Z}) = -1 \ne 1 =
c_2 + r_2 + 1$, and neither $(a, b)$ nor $(b, a)$ is generated by the MES algorithm. -/
theorem partial1_part1_counterexample_ordering :
    let a : ℕ → ℕ := fun n ↦ if n ≤ 1 then n else 2 * n
    let b : ℕ → ℕ := fun n ↦ if n = 0 then 0 else if n = 1 then 2 else 2 * n - 1
    let A := a '' Set.Ici 1
    let B := b '' Set.Ici 1
    IsComplementarySets A B ∧
      StrictMonoOn a (Set.Ici 1) ∧ StrictMonoOn b (Set.Ici 1) ∧
      (a 1 = 1 ∧ b 1 = 2 ∧ a 2 = 4 ∧ b 2 = 3) ∧
      ((b 2 : ℤ) - (a 2 : ℤ) ≠
        (countBetween A (a 2) (b 2) : ℤ) + (countBetween B (a 2) (b 2) : ℤ) + 1) ∧
      (¬ ∃ c : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → mesSeqA c n = a n ∧ mesSeqB c n = b n) ∧
      (¬ ∃ c : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → mesSeqA c n = b n ∧ mesSeqB c n = a n) := by
  intro a b A B
  have hcomp : IsComplementarySets A B := by
    rw [isComplementarySets_iff]
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro x ⟨m, hm, rfl⟩ ⟨n, hn, heq⟩
      have hm1 : 1 ≤ m := Set.mem_Ici.1 hm
      have hn1 : 1 ≤ n := Set.mem_Ici.1 hn
      dsimp only [a, b] at heq
      split_ifs at heq <;> omega
    · ext x
      simp only [A, B, Set.mem_union, Set.mem_image, Set.mem_Ici, Set.mem_Ioi]
      constructor
      · rintro (⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩)
        · dsimp only [a]
          split_ifs <;> omega
        · dsimp only [b]
          split_ifs <;> omega
      · intro hx
        rcases eq_or_lt_of_le (by omega : 1 ≤ x) with rfl | hx2
        · exact Or.inl ⟨1, le_rfl, rfl⟩
        · rcases eq_or_lt_of_le (by omega : 2 ≤ x) with rfl | hx3
          · exact Or.inr ⟨1, le_rfl, rfl⟩
          · rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · refine Or.inl ⟨k, by omega, ?_⟩
              dsimp only [a]
              split_ifs <;> omega
            · refine Or.inr ⟨k + 1, by omega, ?_⟩
              dsimp only [b]
              split_ifs <;> omega
  have ha_mono : StrictMonoOn a (Set.Ici 1) := by
    intro m hm n hn hmn
    have hm1 : 1 ≤ m := Set.mem_Ici.1 hm
    have hn1 : 1 ≤ n := Set.mem_Ici.1 hn
    dsimp only [a]
    split_ifs <;> omega
  have hb_mono : StrictMonoOn b (Set.Ici 1) := by
    intro m hm n hn hmn
    have hm1 : 1 ≤ m := Set.mem_Ici.1 hm
    have hn1 : 1 ≤ n := Set.mem_Ici.1 hn
    dsimp only [b]
    split_ifs <;> omega
  have hvals : a 1 = 1 ∧ b 1 = 2 ∧ a 2 = 4 ∧ b 2 = 3 := by decide
  have hdiff :
      (b 2 : ℤ) - (a 2 : ℤ) ≠
        (countBetween A (a 2) (b 2) : ℤ) + (countBetween B (a 2) (b 2) : ℤ) + 1 := by
    have hc2 : countBetween A (a 2) (b 2) = 0 := countBetween_eq_zero_of_ge (by decide)
    have hr2 : countBetween B (a 2) (b 2) = 0 := countBetween_eq_zero_of_ge (by decide)
    rw [hc2, hr2]
    omega
  have hnot1 : ¬ ∃ c : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → mesSeqA c n = a n ∧ mesSeqB c n = b n := by
    rintro ⟨c, hc⟩
    have hlt := mesSeqA_lt_mesSeqB (c := c) (n := 2) (by omega)
    obtain ⟨ha2, hb2⟩ := hc 2 (by omega)
    omega
  have hnot2 : ¬ ∃ c : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → mesSeqA c n = b n ∧ mesSeqB c n = a n := by
    rintro ⟨c, hc⟩
    have ha1 := mesSeqA_one c
    obtain ⟨hb1, _⟩ := hc 1 (by omega)
    omega
  exact ⟨hcomp, ha_mono, hb_mono, hvals, hdiff, hnot1, hnot2⟩

end NonMonotoneCounterexample

end Papers.arxiv_2305_15361
