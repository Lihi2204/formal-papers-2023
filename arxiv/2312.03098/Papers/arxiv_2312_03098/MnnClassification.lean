module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Emamy-K., Gustavo A. Melendez Rios,
   "ST-Distributive and ST-Modular Lattices", arXiv:2312.03098 (v1),
   https://arxiv.org/abs/2312.03098. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03098.Mnn

/-!
# Classification of Constrained Maximal $ST$-Pairs of $\mathbf{M}_{n,n}$

This module formalizes the structural classification of constrained maximal $ST$-pairs of
$\mathbf{M}_{n,n}$ (`n ≥ 3`) from Subsection 2.5 of M. R. Emamy-K. and Gustavo A. Meléndez Ríos,
*"ST-distributive and ST-modular Lattices"* (`arXiv:2312.03098v1`), under standard Lean axioms.
The companion file `MnnCounts.lean` establishes pairwise disjointness of the five types and their
exact counts matching Tables 2–4 and Corollary 1.

## Main declarations

- `IsType1TChain`, `IsType2SLink`, `IsType3STwoLinks`, `IsType4SLevel`, `IsType5SLevelMinusLink`,
  `isType1TChain_iff_table4`: the five structural types of constrained maximal $ST$-pairs of
  $\mathbf{M}_{n,n}$ and the four explicit `T-chain` forms.
- `type1TChain_isConstrainedMaximalSTPair`, `s_link_isConstrainedMaximalSTPair_a`,
  `s_link_isConstrainedMaximalSTPair_b`, `type2SLink_isConstrainedMaximalSTPair`,
  `s_2_links_isConstrainedMaximalSTPair`, `type3STwoLinks_isConstrainedMaximalSTPair`,
  `s_level_isConstrainedMaximalSTPair_a`, `s_level_isConstrainedMaximalSTPair_b`,
  `type4SLevel_isConstrainedMaximalSTPair`, `s_level_minus_link_isConstrainedMaximalSTPair_a`,
  `s_level_minus_link_isConstrainedMaximalSTPair_b`,
  `type5SLevelMinusLink_isConstrainedMaximalSTPair`: constrained maximality of all five types for
  `3 ≤ n` (with Type 3 holding for all `n : ℕ`).
- `s_link_not_maximal_when_eq_link_mnn3`, `s_level_not_maximal_when_eq_link_mnn3`,
  `t_restrict_counterexample_empty_mnn3`: Lean counterexamples on `Mnn 3` documenting omitted side
  conditions in the source preprint.
- `t_restrict`, `isConstrainedMaximalSTPair_mnn_iff`: restriction on `T` across both levels and the
  complete classification of constrained maximal $ST$-pairs of `Mnn n` for `3 ≤ n`.

## Source correspondence

In `ST-distr_and_ST-mod_paper_v3.tex` (`arXiv:2312.03098v1`):
- Subsection 2.5: Remark 1, Table 4, Propositions 4–7, Lemma 2, and Theorem 1: `IsType1TChain`,
  `IsType2SLink`, `IsType3STwoLinks`,
  `IsType4SLevel`, `IsType5SLevelMinusLink`, `isType1TChain_iff_table4`,
  `s_link_isConstrainedMaximalSTPair_a`, `s_link_isConstrainedMaximalSTPair_b`,
  `s_2_links_isConstrainedMaximalSTPair`, `s_level_isConstrainedMaximalSTPair_a`,
  `s_level_isConstrainedMaximalSTPair_b`, `s_level_minus_link_isConstrainedMaximalSTPair_a`,
  `s_level_minus_link_isConstrainedMaximalSTPair_b`, `t_restrict`,
  `isConstrainedMaximalSTPair_mnn_iff`.

## Formalization Notes

In `arXiv:2312.03098v1`, Subsection 2.5:
1. Proposition 4 (`\label{s-link}`, line 906) writes *"Let $l, x \in L_1$ where $l$ is the link.
   If $S = \{l\}$ and $T = L_2 \cup \{x\}$, then $(S, T)$ is a maximal $ST$-pair of
   $\mathbf{M}_{n,n}$"* without the hypothesis $x \neq l$ (which is recorded explicitly in Table
   4, lines 977–979). When $x = l$, $S$ and $T$ share $l$ and are not
   disjoint, and `T' = L_2` is strictly contained in `L_2 ∪ {a_1}`; see
   `s_link_not_maximal_when_eq_link_mnn3` and `s_link_isConstrainedMaximalSTPair_a`.
2. Proposition 6 (`\label{s-level}`, line 926) writes *"Let $l, x \in L_1$ where $l$ is the link.
   If $S = L_2$ and $T = \{l, x\}$, then $(S, T)$ is a maximal $ST$-pair of $\mathbf{M}_{n,n}$"*
   without the hypothesis $x \neq l$ (explicit in Table 4, lines 991–993). When $x = l$, $T = \{l\}$
   is a singleton chain so $(S, T)$ is search-feasible and $ST$-distributive but strictly contained
   in both Type 1 and Type 4 pairs; see `s_level_not_maximal_when_eq_link_mnn3` and
   `s_level_isConstrainedMaximalSTPair_a`.
3. Lemma 2 (`\label{t_restrict}`, line 948) writes *"If $S, T \subseteq \mathbf{M}_{n,n}^*$ are
   disjoint subsets such that $\mathbf{M}_{n,n}$ is $ST$-distributive, then $T$ cannot contain four
   elements, two from each level of $\mathbf{M}_{n,n}$"* while using $S \neq \emptyset$ at the end
   of the proof (line 951). At $S = \emptyset$, $\mathbf{M}_{3,3}$ is vacuously $ST$-distributive
   for $T = \{a_1, a_2, b_1, b_2\}$; see `t_restrict_counterexample_empty_mnn3` and `t_restrict`
   with `S.Nonempty`.
-/

@[expose] public section

namespace Papers.arxiv_2312_03098

/-! ### 1. The Five Types of Maximal $ST$-Pairs, Maximality Proofs, and Errata -/

/-- Type 1 (`T-chain`): `T` is a nonempty chain inside `nonIdentityElems` and
`S = nonIdentityElems \ T`. -/
def IsType1TChain {n : ℕ} (S T : Set (Mnn n)) : Prop :=
  T ⊆ nonIdentityElems ∧ T.Nonempty ∧ IsChain (· ≤ ·) T ∧ S = nonIdentityElems \ T

/-- Definitional equality for `IsType1TChain`. -/
theorem isType1TChain_def {n : ℕ} (S T : Set (Mnn n)) :
    IsType1TChain S T =
      (T ⊆ nonIdentityElems ∧ T.Nonempty ∧ IsChain (· ≤ ·) T ∧ S = nonIdentityElems \ T) := rfl

/-- Conjunctive characterization of `IsType1TChain`. -/
@[simp, grind =] theorem isType1TChain_iff {n : ℕ} {S T : Set (Mnn n)} :
    IsType1TChain S T ↔
      T ⊆ nonIdentityElems ∧ T.Nonempty ∧ IsChain (· ≤ ·) T ∧ S = nonIdentityElems \ T := Iff.rfl

/-- Type 2 (`S-link`): `S` is a singleton `{l}` at one link and `T` is the opposite level together
with one non-link element from `l`'s level. -/
def IsType2SLink {n : ℕ} (S T : Set (Mnn n)) : Prop :=
  (∃ i l : Fin n, i ≠ l ∧ l.val + 1 = n ∧ S = {.a l} ∧ T = levelB n ∪ {.a i}) ∨
    (∃ j l : Fin n, j ≠ l ∧ l.val = 0 ∧ S = {.b l} ∧ T = levelA n ∪ {.b j})

/-- Definitional equality for `IsType2SLink`. -/
theorem isType2SLink_def {n : ℕ} (S T : Set (Mnn n)) :
    IsType2SLink S T =
      ((∃ i l : Fin n, i ≠ l ∧ l.val + 1 = n ∧ S = {.a l} ∧ T = levelB n ∪ {.a i}) ∨
        (∃ j l : Fin n, j ≠ l ∧ l.val = 0 ∧ S = {.b l} ∧ T = levelA n ∪ {.b j})) := rfl

/-- Disjunctive characterization of `IsType2SLink`. -/
@[simp, grind =] theorem isType2SLink_iff {n : ℕ} {S T : Set (Mnn n)} :
    IsType2SLink S T ↔
      (∃ i l : Fin n, i ≠ l ∧ l.val + 1 = n ∧ S = {.a l} ∧ T = levelB n ∪ {.a i}) ∨
        (∃ j l : Fin n, j ≠ l ∧ l.val = 0 ∧ S = {.b l} ∧ T = levelA n ∪ {.b j}) := Iff.rfl

/-- Type 3 (`S-2-links`): `S` consists of both link elements `{a_n, b_1}` and `T` consists of one
non-link element from each level. -/
def IsType3STwoLinks {n : ℕ} (S T : Set (Mnn n)) : Prop :=
  ∃ i l₁ j l₂ : Fin n,
    i ≠ l₁ ∧ l₁.val + 1 = n ∧ j ≠ l₂ ∧ l₂.val = 0 ∧ S = {.a l₁, .b l₂} ∧ T = {.a i, .b j}

/-- Definitional equality for `IsType3STwoLinks`. -/
theorem isType3STwoLinks_def {n : ℕ} (S T : Set (Mnn n)) :
    IsType3STwoLinks S T =
      (∃ i l₁ j l₂ : Fin n,
        i ≠ l₁ ∧ l₁.val + 1 = n ∧ j ≠ l₂ ∧ l₂.val = 0 ∧
          S = {.a l₁, .b l₂} ∧ T = {.a i, .b j}) := rfl

/-- Existential characterization of `IsType3STwoLinks`. -/
@[simp, grind =] theorem isType3STwoLinks_iff {n : ℕ} {S T : Set (Mnn n)} :
    IsType3STwoLinks S T ↔
      ∃ i l₁ j l₂ : Fin n,
        i ≠ l₁ ∧ l₁.val + 1 = n ∧ j ≠ l₂ ∧ l₂.val = 0 ∧
          S = {.a l₁, .b l₂} ∧ T = {.a i, .b j} := Iff.rfl

/-- Type 4 (`S-level`): `S` is one full level and `T` consists of the link of the opposite level
together with one non-link element from that opposite level. -/
def IsType4SLevel {n : ℕ} (S T : Set (Mnn n)) : Prop :=
  (∃ i l : Fin n, i ≠ l ∧ l.val + 1 = n ∧ S = levelB n ∧ T = {.a i, .a l}) ∨
    (∃ j l : Fin n, j ≠ l ∧ l.val = 0 ∧ S = levelA n ∧ T = {.b l, .b j})

/-- Definitional equality for `IsType4SLevel`. -/
theorem isType4SLevel_def {n : ℕ} (S T : Set (Mnn n)) :
    IsType4SLevel S T =
      ((∃ i l : Fin n, i ≠ l ∧ l.val + 1 = n ∧ S = levelB n ∧ T = {.a i, .a l}) ∨
        (∃ j l : Fin n, j ≠ l ∧ l.val = 0 ∧ S = levelA n ∧ T = {.b l, .b j})) := rfl

/-- Disjunctive characterization of `IsType4SLevel`. -/
@[simp, grind =] theorem isType4SLevel_iff {n : ℕ} {S T : Set (Mnn n)} :
    IsType4SLevel S T ↔
      (∃ i l : Fin n, i ≠ l ∧ l.val + 1 = n ∧ S = levelB n ∧ T = {.a i, .a l}) ∨
        (∃ j l : Fin n, j ≠ l ∧ l.val = 0 ∧ S = levelA n ∧ T = {.b l, .b j}) := Iff.rfl

/-- Type 5 (`S-level-minus-link`): `S` is one level minus its link and `T` consists of both links
plus one non-link element from the opposite level. -/
def IsType5SLevelMinusLink {n : ℕ} (S T : Set (Mnn n)) : Prop :=
  (∃ i l₁ l₂ : Fin n, i ≠ l₁ ∧ l₁.val + 1 = n ∧ l₂.val = 0 ∧
      S = levelB n \ {.b l₂} ∧ T = {.a i, .a l₁, .b l₂}) ∨
    (∃ j l₁ l₂ : Fin n, j ≠ l₂ ∧ l₁.val + 1 = n ∧ l₂.val = 0 ∧
      S = levelA n \ {.a l₁} ∧ T = {.a l₁, .b l₂, .b j})

/-- Definitional equality for `IsType5SLevelMinusLink`. -/
theorem isType5SLevelMinusLink_def {n : ℕ} (S T : Set (Mnn n)) :
    IsType5SLevelMinusLink S T =
      ((∃ i l₁ l₂ : Fin n, i ≠ l₁ ∧ l₁.val + 1 = n ∧ l₂.val = 0 ∧
          S = levelB n \ {.b l₂} ∧ T = {.a i, .a l₁, .b l₂}) ∨
        (∃ j l₁ l₂ : Fin n, j ≠ l₂ ∧ l₁.val + 1 = n ∧ l₂.val = 0 ∧
          S = levelA n \ {.a l₁} ∧ T = {.a l₁, .b l₂, .b j})) := rfl

/-- Disjunctive characterization of `IsType5SLevelMinusLink`. -/
@[simp, grind =] theorem isType5SLevelMinusLink_iff {n : ℕ} {S T : Set (Mnn n)} :
    IsType5SLevelMinusLink S T ↔
      (∃ i l₁ l₂ : Fin n, i ≠ l₁ ∧ l₁.val + 1 = n ∧ l₂.val = 0 ∧
          S = levelB n \ {.b l₂} ∧ T = {.a i, .a l₁, .b l₂}) ∨
        (∃ j l₁ l₂ : Fin n, j ≠ l₂ ∧ l₁.val + 1 = n ∧ l₂.val = 0 ∧
          S = levelA n \ {.a l₁} ∧ T = {.a l₁, .b l₂, .b j}) := Iff.rfl

private theorem chain_mnn_cases {n : ℕ} {T : Set (Mnn n)} (hTsub : T ⊆ nonIdentityElems)
    (hTne : T.Nonempty) (hTch : IsChain (· ≤ ·) T) :
    (∃ i : Fin n, T = {.a i}) ∨ (∃ j : Fin n, T = {.b j}) ∨
      (∃ i j : Fin n, j.val = 0 ∧ T = {.a i, .b j}) ∨
      (∃ i j : Fin n, i.val + 1 = n ∧ T = {.a i, .b j}) := by
  have hsubA : ∀ a₁ ∈ T, ∀ a₂ ∈ T, a₁ ∈ levelA n → a₂ ∈ levelA n → a₁ = a₂ := by
    rintro _ h1 _ h2 ⟨i₁, rfl⟩ ⟨i₂, rfl⟩
    by_contra hne
    rcases hTch h1 h2 hne with h | h
    · exact hne (congr_arg Mnn.a (Mnn.a_le_a.mp h))
    · exact hne (congr_arg Mnn.a (Mnn.a_le_a.mp h)).symm
  have hsubB : ∀ b₁ ∈ T, ∀ b₂ ∈ T, b₁ ∈ levelB n → b₂ ∈ levelB n → b₁ = b₂ := by
    rintro _ h1 _ h2 ⟨j₁, rfl⟩ ⟨j₂, rfl⟩
    by_contra hne
    rcases hTch h1 h2 hne with h | h
    · exact hne (congr_arg Mnn.b (Mnn.b_le_b.mp h))
    · exact hne (congr_arg Mnn.b (Mnn.b_le_b.mp h)).symm
  by_cases hA : ∃ i : Fin n, (.a i : Mnn n) ∈ T
  · rcases hA with ⟨i, hiT⟩
    by_cases hB : ∃ j : Fin n, (.b j : Mnn n) ∈ T
    · rcases hB with ⟨j, hjT⟩
      have hcmp : (.a i : Mnn n) ≤ .b j := by
        rcases hTch hiT hjT (Mnn.a_ne_b i j) with h | h
        · exact h
        · exact absurd h (Mnn.not_b_le_a j i)
      have hTeq : T = {.a i, .b j} := by
        ext x; refine ⟨fun hx ↦ ?_, ?_⟩
        · have hx' := hTsub hx; rw [nonIdentityElems_mnn_eq] at hx'
          rcases hx' with ⟨k, rfl⟩ | ⟨l, rfl⟩
          · exact Or.inl (hsubA (.a k) hx (.a i) hiT ⟨k, rfl⟩ ⟨i, rfl⟩)
          · exact Or.inr (hsubB (.b l) hx (.b j) hjT ⟨l, rfl⟩ ⟨j, rfl⟩)
        · rintro (rfl | rfl) <;> assumption
      rcases Mnn.a_le_b.mp hcmp with hi | hj
      · exact Or.inr (Or.inr (Or.inr ⟨i, j, hi, hTeq⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨i, j, hj, hTeq⟩))
    · refine Or.inl ⟨i, ?_⟩
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hiT⟩
      have hx' := hTsub hx; rw [nonIdentityElems_mnn_eq] at hx'
      rcases hx' with ⟨k, rfl⟩ | ⟨l, rfl⟩
      · exact hsubA (.a k) hx (.a i) hiT ⟨k, rfl⟩ ⟨i, rfl⟩
      · exact absurd ⟨l, hx⟩ hB
  · rcases hTne with ⟨x₀, hx₀⟩
    have hx₀' := hTsub hx₀; rw [nonIdentityElems_mnn_eq] at hx₀'
    rcases hx₀' with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact absurd ⟨i, hx₀⟩ hA
    · refine Or.inr (Or.inl ⟨j, ?_⟩)
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hx₀⟩
      have hx' := hTsub hx; rw [nonIdentityElems_mnn_eq] at hx'
      rcases hx' with ⟨k, rfl⟩ | ⟨l, rfl⟩
      · exact absurd ⟨k, hx⟩ hA
      · exact hsubB (.b l) hx (.b j) hx₀ ⟨l, rfl⟩ ⟨j, rfl⟩

/-- Equivalence between `IsType1TChain S T` and the four explicit parametric forms of Type 1
(`T-chain`) for `1 ≤ n`. -/
theorem isType1TChain_iff_table4 {n : ℕ} (hn : 1 ≤ n) {S T : Set (Mnn n)} :
    IsType1TChain S T ↔
      S = nonIdentityElems \ T ∧
        ((∃ i : Fin n, T = {.a i}) ∨ (∃ j : Fin n, T = {.b j}) ∨
          (∃ i : Fin n, T = {.a i, linkB hn}) ∨
          (∃ j : Fin n, T = {linkA hn, .b j})) := by
  constructor
  · rintro ⟨hTsub, hTne, hTch, rfl⟩
    refine ⟨rfl, ?_⟩
    rcases chain_mnn_cases hTsub hTne hTch with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, hj, rfl⟩ |
        ⟨i, j, hi, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · have hjeq : j = ⟨0, hn⟩ := Fin.ext hj
      exact Or.inr (Or.inr (Or.inl ⟨i, by rw [hjeq]; rfl⟩))
    · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact Or.inr (Or.inr (Or.inr ⟨j, by rw [hieq]; rfl⟩))
  · rintro ⟨rfl, ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩⟩
    · exact ⟨by rintro x hx; simp_all, ⟨.a i, rfl⟩, IsChain.singleton, rfl⟩
    · exact ⟨by rintro x hx; simp_all, ⟨.b j, rfl⟩, IsChain.singleton, rfl⟩
    · have hB : linkB hn = .b ⟨0, hn⟩ := rfl
      rw [hB]
      refine ⟨by rintro _ (rfl | rfl) <;> simp, ⟨.a i, Or.inl rfl⟩, ?_, rfl⟩
      rintro x (rfl | rfl) y (rfl | rfl) hne
      · exact absurd rfl hne
      · exact Or.inl (Mnn.a_le_b.mpr (Or.inr rfl))
      · exact Or.inr (Mnn.a_le_b.mpr (Or.inr rfl))
      · exact absurd rfl hne
    · have hA : linkA hn = .a ⟨n - 1, by omega⟩ := rfl
      rw [hA]
      refine ⟨by rintro _ (rfl | rfl) <;> simp, ⟨.a ⟨n - 1, by omega⟩, Or.inl rfl⟩, ?_, rfl⟩
      rintro x (rfl | rfl) y (rfl | rfl) hne
      · exact absurd rfl hne
      · exact Or.inl (Mnn.a_le_b.mpr (Or.inl (by dsimp; omega)))
      · exact Or.inr (Mnn.a_le_b.mpr (Or.inl (by dsimp; omega)))
      · exact absurd rfl hne

private theorem a_not_mem_levelB {n : ℕ} (i : Fin n) : (.a i : Mnn n) ∉ levelB n := by
  rintro ⟨j, hj⟩; cases hj

private theorem b_not_mem_levelA {n : ℕ} (j : Fin n) : (.b j : Mnn n) ∉ levelA n := by
  rintro ⟨i, hi⟩; cases hi

private theorem exists_nonlink_a {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k.val + 1 ≠ n := by
  rcases eq_or_ne i.val 0 with h0 | h0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega, by dsimp; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ h0 (congr_arg Fin.val h).symm, by dsimp; omega⟩

private theorem exists_nonlink_b {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    ∃ k : Fin n, k ≠ j ∧ k.val ≠ 0 := by
  rcases eq_or_ne j.val 1 with h1 | h1
  · exact ⟨⟨2, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega, by dsimp; omega⟩
  · exact ⟨⟨1, by omega⟩, fun h ↦ h1 (congr_arg Fin.val h).symm, by dsimp; omega⟩

/-- Every Type 1 (`T-chain`) pair is a constrained maximal $ST$-pair of `Mnn n` for `3 ≤ n`. -/
theorem type1TChain_isConstrainedMaximalSTPair {n : ℕ} (hn : 3 ≤ n) {S T : Set (Mnn n)}
    (h : IsType1TChain S T) : IsConstrainedMaximalSTPair S T := by
  rcases h with ⟨hTsub, hTne, hTch, rfl⟩
  have hSne : (nonIdentityElems \ T).Nonempty := by
    rcases chain_mnn_cases hTsub hTne hTch with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, _, rfl⟩ |
        ⟨i, j, _, rfl⟩
    · exact ⟨.b ⟨0, by omega⟩, by simp, fun hmem ↦ by simp at hmem⟩
    · exact ⟨.a ⟨0, by omega⟩, by simp, fun hmem ↦ by simp at hmem⟩
    · rcases exists_nonlink_a hn i with ⟨k, hki, _⟩
      exact ⟨.a k, by simp, by simp [hki]⟩
    · rcases exists_nonlink_b hn j with ⟨k, hkj, _⟩
      exact ⟨.b k, by simp, by simp [hkj]⟩
  refine isConstrainedMaximalSTPair_iff.mpr
    ⟨⟨Set.disjoint_sdiff_left, Set.sdiff_subset, hTsub, hSne, hTne⟩,
      isSTDistrib_of_isChain _ hTch, fun S' hSS' hfeas' _ ↦ ?_, fun T' hTT' hfeas' _ ↦ ?_⟩
  · obtain ⟨x, hxS', hxS⟩ := Set.exists_of_ssubset hSS'
    exact hxS ⟨hfeas'.2.1 hxS', Set.disjoint_left.mp hfeas'.1 hxS'⟩
  · obtain ⟨y, hyT', hyT⟩ := Set.exists_of_ssubset hTT'
    exact Set.disjoint_left.mp hfeas'.1 ⟨hfeas'.2.2.1 hyT', hyT⟩ hyT'

private theorem isAntichain_a_a_a {n : ℕ} {i₁ i₂ i₃ : Fin n} :
    IsAntichain (· ≤ ·) ({(.a i₁ : Mnn n), .a i₂, .a i₃} : Set (Mnn n)) := by
  rintro u hu v hv huv hle
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    exact huv (congr_arg Mnn.a (Mnn.a_le_a.mp hle))

private theorem isAntichain_b_b_b {n : ℕ} {j₁ j₂ j₃ : Fin n} :
    IsAntichain (· ≤ ·) ({(.b j₁ : Mnn n), .b j₂, .b j₃} : Set (Mnn n)) := by
  rintro u hu v hv huv hle
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    exact huv (congr_arg Mnn.b (Mnn.b_le_b.mp hle))

private theorem isAntichain_a_a_b {n : ℕ} {i₁ i₂ j : Fin n} (h₁₂ : i₁ ≠ i₂)
    (h₁ : i₁.val + 1 ≠ n) (h₂ : i₂.val + 1 ≠ n) (hj : j.val ≠ 0) :
    IsAntichain (· ≤ ·) ({(.a i₁ : Mnn n), .a i₂, .b j} : Set (Mnn n)) := by
  rintro u hu v hv huv hle
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact huv rfl
  · exact h₁₂ (Mnn.a_le_a.mp hle)
  · rcases Mnn.a_le_b.mp hle with h | h <;> first | exact h₁ h | exact hj h
  · exact h₁₂.symm (Mnn.a_le_a.mp hle)
  · exact huv rfl
  · rcases Mnn.a_le_b.mp hle with h | h <;> first | exact h₂ h | exact hj h
  · exact Mnn.not_b_le_a j i₁ hle
  · exact Mnn.not_b_le_a j i₂ hle
  · exact huv rfl

private theorem isAntichain_a_b_b {n : ℕ} {i j₁ j₂ : Fin n} (h₁₂ : j₁ ≠ j₂)
    (hi : i.val + 1 ≠ n) (h₁ : j₁.val ≠ 0) (h₂ : j₂.val ≠ 0) :
    IsAntichain (· ≤ ·) ({(.a i : Mnn n), .b j₁, .b j₂} : Set (Mnn n)) := by
  rintro u hu v hv huv hle
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact huv rfl
  · rcases Mnn.a_le_b.mp hle with h | h <;> first | exact hi h | exact h₁ h
  · rcases Mnn.a_le_b.mp hle with h | h <;> first | exact hi h | exact h₂ h
  · exact Mnn.not_b_le_a j₁ i hle
  · exact huv rfl
  · exact h₁₂ (Mnn.b_le_b.mp hle)
  · exact Mnn.not_b_le_a j₂ i hle
  · exact h₁₂.symm (Mnn.b_le_b.mp hle)
  · exact huv rfl

private theorem isAntichain_b_a_b {n : ℕ} {j₁ i j₂ : Fin n} (h₁₂ : j₁ ≠ j₂)
    (hi : i.val + 1 ≠ n) (h₁ : j₁.val ≠ 0) (h₂ : j₂.val ≠ 0) :
    IsAntichain (· ≤ ·) ({(.b j₁ : Mnn n), .a i, .b j₂} : Set (Mnn n)) := by
  have hset : ({(.b j₁ : Mnn n), .a i, .b j₂} : Set (Mnn n)) = {.a i, .b j₁, .b j₂} := by
    ext; simp [or_left_comm]
  rw [hset]; exact isAntichain_a_b_b h₁₂ hi h₁ h₂

private theorem isAntichain_b_a_a {n : ℕ} {j i₁ i₂ : Fin n} (h₁₂ : i₁ ≠ i₂)
    (h₁ : i₁.val + 1 ≠ n) (h₂ : i₂.val + 1 ≠ n) (hj : j.val ≠ 0) :
    IsAntichain (· ≤ ·) ({(.b j : Mnn n), .a i₁, .a i₂} : Set (Mnn n)) := by
  have hset : ({(.b j : Mnn n), .a i₁, .a i₂} : Set (Mnn n)) = {.a i₁, .a i₂, .b j} := by
    ext; simp [or_comm]; tauto
  rw [hset]; exact isAntichain_a_a_b h₁₂ h₁ h₂ hj

private theorem not_isSTDistrib_of_breaking {n : ℕ} {S T : Set (Mnn n)} {x y z : Mnn n}
    (hxS : x ∈ S) (hyT : y ∈ T) (hzT : z ∈ T) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hanti : IsAntichain (· ≤ ·) ({x, y, z} : Set (Mnn n))) : ¬ IsSTDistrib S T := fun hdist ↦
  antichain_triple_inf_sup_ne hxy hxz hyz hanti (hdist.1 x hxS y hyT z hzT)

private theorem eq_singleton_of_nonempty_subset {α : Type*} {S : Set α} {x : α}
    (hne : S.Nonempty) (hsub : S ⊆ {x}) : S = {x} := by
  rcases hne with ⟨s₀, hs₀⟩
  have hs₀' : s₀ = x := hsub hs₀
  exact Set.Subset.antisymm hsub fun y hy ↦ (hy.symm ▸ hs₀'.symm) ▸ hs₀

/-- `S-link` (lower link): if $l = a_n$ and $x = a_i \in L_1 \setminus \{a_n\}$, then `S = {l}`
and `T = L_2 ∪ {x}` form a constrained maximal $ST$-pair of `Mnn n` (`3 ≤ n`). -/
theorem s_link_isConstrainedMaximalSTPair_a {n : ℕ} (hn : 3 ≤ n) {i l : Fin n}
    (hil : i ≠ l) (hl : l.val + 1 = n) :
    IsConstrainedMaximalSTPair ({.a l} : Set (Mnn n)) (levelB n ∪ {.a i}) := by
  have hi : i.val + 1 ≠ n := fun h ↦ hil (Fin.ext (by omega))
  have hSsub : ({.a l} : Set (Mnn n)) ⊆ nonIdentityElems := by rintro _ rfl; simp
  have hTsub : (levelB n ∪ {.a i} : Set (Mnn n)) ⊆ nonIdentityElems := by
    rintro _ (⟨j, rfl⟩ | rfl) <;> simp
  have hdisj : Disjoint ({.a l} : Set (Mnn n)) (levelB n ∪ {.a i}) := by
    rw [Set.disjoint_left]; rintro _ rfl (⟨j, hj⟩ | h)
    · cases hj
    · exact hil (Mnn.a.inj h).symm
  have hdist : IsSTDistrib ({.a l} : Set (Mnn n)) (levelB n ∪ {.a i}) := by
    rw [isSTDistrib_mnn_iff_not_breaking hSsub hTsub]
    rintro ⟨x, y, z, _, _, _, hxy, hxz, hyz, hanti, hxS, hyT, hzT⟩
    rw [Set.mem_singleton_iff] at hxS; subst hxS
    rcases hyT with ⟨j, rfl⟩ | hyeq
    · exact hanti (Or.inl rfl) (Or.inr (Or.inl rfl)) hxy (Mnn.a_le_b.mpr (Or.inl hl))
    · rw [Set.mem_singleton_iff] at hyeq; subst hyeq
      rcases hzT with ⟨k, rfl⟩ | hzeq
      · exact hanti (Or.inl rfl) (Or.inr (Or.inr rfl)) hxz (Mnn.a_le_b.mpr (Or.inl hl))
      · rw [Set.mem_singleton_iff] at hzeq; exact hyz hzeq.symm
  refine isConstrainedMaximalSTPair_iff.mpr
    ⟨⟨hdisj, hSsub, hTsub, ⟨.a l, rfl⟩, ⟨.a i, Or.inr rfl⟩⟩, hdist,
      fun S' hSS' hfeas' hdist' ↦ ?_, fun T' hTT' hfeas' hdist' ↦ ?_⟩
  · obtain ⟨y, hyS', hyS⟩ := Set.exists_of_ssubset hSS'
    have hy_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.1 hyS'
    rcases hy_ni with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · have hkl : k ≠ l := fun h ↦ hyS (by simp [h])
      have hki : k ≠ i := fun h ↦ Set.disjoint_left.mp hfeas'.1 hyS' (Or.inr (by simp [h]))
      have hk : k.val + 1 ≠ n := fun h ↦ hkl (Fin.ext (by omega))
      exact not_isSTDistrib_of_breaking hyS' (Or.inr rfl) (Or.inl ⟨⟨1, by omega⟩, rfl⟩)
        (fun h ↦ hki (Mnn.a.inj h)) (Mnn.a_ne_b k _) (Mnn.a_ne_b i _)
        (isAntichain_a_a_b hki hk hi (by dsimp; omega)) hdist'
    · exact Set.disjoint_left.mp hfeas'.1 hyS' (Or.inl ⟨j, rfl⟩)
  · obtain ⟨y, hyT', hyT⟩ := Set.exists_of_ssubset hTT'
    have hy_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.2.1 hyT'
    rcases hy_ni with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · have hkl : k ≠ l := fun h ↦ Set.disjoint_left.mp hfeas'.1 rfl (by simpa [h] using hyT')
      have hki : k ≠ i := fun h ↦ hyT (Or.inr (by simp [h]))
      exact not_isSTDistrib_of_breaking rfl (hTT'.le (Or.inr rfl)) hyT'
        (fun h ↦ hil.symm (Mnn.a.inj h)) (fun h ↦ hkl.symm (Mnn.a.inj h))
        (fun h ↦ hki.symm (Mnn.a.inj h)) isAntichain_a_a_a hdist'
    · exact hyT (Or.inl ⟨j, rfl⟩)

/-- `S-link` (upper link): if $l = b_1$ and $x = b_j \in L_2 \setminus \{b_1\}$, then `S = {l}`
and `T = L_1 ∪ {x}` form a constrained maximal $ST$-pair of `Mnn n` (`3 ≤ n`). -/
theorem s_link_isConstrainedMaximalSTPair_b {n : ℕ} (hn : 3 ≤ n) {j l : Fin n}
    (hjl : j ≠ l) (hl : l.val = 0) :
    IsConstrainedMaximalSTPair ({.b l} : Set (Mnn n)) (levelA n ∪ {.b j}) := by
  have hj : j.val ≠ 0 := fun h ↦ hjl (Fin.ext (by omega))
  have hSsub : ({.b l} : Set (Mnn n)) ⊆ nonIdentityElems := by rintro _ rfl; simp
  have hTsub : (levelA n ∪ {.b j} : Set (Mnn n)) ⊆ nonIdentityElems := by
    rintro _ (⟨i, rfl⟩ | rfl) <;> simp
  have hdisj : Disjoint ({.b l} : Set (Mnn n)) (levelA n ∪ {.b j}) := by
    rw [Set.disjoint_left]; rintro _ rfl (⟨i, hi⟩ | h)
    · cases hi
    · exact hjl (Mnn.b.inj h).symm
  have hdist : IsSTDistrib ({.b l} : Set (Mnn n)) (levelA n ∪ {.b j}) := by
    rw [isSTDistrib_mnn_iff_not_breaking hSsub hTsub]
    rintro ⟨x, y, z, _, _, _, hxy, hxz, hyz, hanti, hxS, hyT, hzT⟩
    rw [Set.mem_singleton_iff] at hxS; subst hxS
    rcases hyT with ⟨i, rfl⟩ | hyeq
    · exact hanti (Or.inr (Or.inl rfl)) (Or.inl rfl) hxy.symm (Mnn.a_le_b.mpr (Or.inr hl))
    · rw [Set.mem_singleton_iff] at hyeq; subst hyeq
      rcases hzT with ⟨i, rfl⟩ | hzeq
      · exact hanti (Or.inr (Or.inr rfl)) (Or.inl rfl) hxz.symm (Mnn.a_le_b.mpr (Or.inr hl))
      · rw [Set.mem_singleton_iff] at hzeq; exact hyz hzeq.symm
  refine isConstrainedMaximalSTPair_iff.mpr
    ⟨⟨hdisj, hSsub, hTsub, ⟨.b l, rfl⟩, ⟨.b j, Or.inr rfl⟩⟩, hdist,
      fun S' hSS' hfeas' hdist' ↦ ?_, fun T' hTT' hfeas' hdist' ↦ ?_⟩
  · obtain ⟨y, hyS', hyS⟩ := Set.exists_of_ssubset hSS'
    have hy_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.1 hyS'
    rcases hy_ni with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · exact Set.disjoint_left.mp hfeas'.1 hyS' (Or.inl ⟨i, rfl⟩)
    · have hkl : k ≠ l := fun h ↦ hyS (by simp [h])
      have hkj : k ≠ j := fun h ↦ Set.disjoint_left.mp hfeas'.1 hyS' (Or.inr (by simp [h]))
      have hk : k.val ≠ 0 := fun h ↦ hkl (Fin.ext (by omega))
      exact not_isSTDistrib_of_breaking hyS' (Or.inl ⟨⟨0, by omega⟩, rfl⟩) (Or.inr rfl)
        (Mnn.b_ne_a k _) (fun h ↦ hkj (Mnn.b.inj h)) (Mnn.a_ne_b _ j)
        (isAntichain_b_a_b hkj (by dsimp; omega) hk hj) hdist'
  · obtain ⟨y, hyT', hyT⟩ := Set.exists_of_ssubset hTT'
    have hy_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.2.1 hyT'
    rcases hy_ni with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · exact hyT (Or.inl ⟨i, rfl⟩)
    · have hkl : k ≠ l := fun h ↦ Set.disjoint_left.mp hfeas'.1 rfl (by simpa [h] using hyT')
      have hkj : k ≠ j := fun h ↦ hyT (Or.inr (by simp [h]))
      exact not_isSTDistrib_of_breaking rfl (hTT'.le (Or.inr rfl)) hyT'
        (fun h ↦ hjl.symm (Mnn.b.inj h)) (fun h ↦ hkl.symm (Mnn.b.inj h))
        (fun h ↦ hkj.symm (Mnn.b.inj h)) isAntichain_b_b_b hdist'

/-- Every Type 2 (`S-link`) pair is a constrained maximal $ST$-pair of `Mnn n` for `3 ≤ n`. -/
theorem type2SLink_isConstrainedMaximalSTPair {n : ℕ} (hn : 3 ≤ n) {S T : Set (Mnn n)}
    (h : IsType2SLink S T) : IsConstrainedMaximalSTPair S T := by
  rcases h with ⟨i, l, hil, hl, rfl, rfl⟩ | ⟨j, l, hjl, hl, rfl, rfl⟩
  exacts [s_link_isConstrainedMaximalSTPair_a hn hil hl,
    s_link_isConstrainedMaximalSTPair_b hn hjl hl]

/-- `S-2-links`: if `l₁ = a_n`, `l₂ = b_1`, `x ∈ L_1 \ {l₁}`, `y ∈ L_2 \ {l₂}`, then
`S = {l₁, l₂}` and `T = {x, y}` form a constrained maximal $ST$-pair of `Mnn n`. -/
theorem s_2_links_isConstrainedMaximalSTPair {n : ℕ} {i l₁ j l₂ : Fin n}
    (hil₁ : i ≠ l₁) (hl₁ : l₁.val + 1 = n) (hjl₂ : j ≠ l₂) (hl₂ : l₂.val = 0) :
    IsConstrainedMaximalSTPair ({.a l₁, .b l₂} : Set (Mnn n)) ({.a i, .b j} : Set (Mnn n)) := by
  have hi : i.val + 1 ≠ n := fun h ↦ hil₁ (Fin.ext (by omega))
  have hj : j.val ≠ 0 := fun h ↦ hjl₂ (Fin.ext (by omega))
  have hSsub : ({.a l₁, .b l₂} : Set (Mnn n)) ⊆ nonIdentityElems := by
    rintro _ (rfl | rfl) <;> simp
  have hTsub : ({.a i, .b j} : Set (Mnn n)) ⊆ nonIdentityElems := by
    rintro _ (rfl | rfl) <;> simp
  have hdisj : Disjoint ({.a l₁, .b l₂} : Set (Mnn n)) {.a i, .b j} := by
    rw [Set.disjoint_left]; rintro _ (rfl | rfl) (h | h)
    · exact hil₁ (Mnn.a.inj h).symm
    · cases h
    · cases h
    · exact hjl₂ (Mnn.b.inj h).symm
  have hdist : IsSTDistrib ({.a l₁, .b l₂} : Set (Mnn n)) {.a i, .b j} := by
    rw [isSTDistrib_mnn_iff_not_breaking hSsub hTsub]
    rintro ⟨x, y, z, _, _, _, hxy, hxz, hyz, hanti, hxS, hyT, hzT⟩
    have hyz_cases : (y = .a i ∧ z = .b j) ∨ (y = .b j ∧ z = .a i) := by
      rcases hyT with rfl | rfl <;> rcases hzT with rfl | rfl
      exacts [absurd rfl hyz, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl hyz]
    rcases hxS with rfl | rfl
    · rcases hyz_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hanti (Or.inl rfl) (Or.inr (Or.inr rfl)) hxz (Mnn.a_le_b.mpr (Or.inl hl₁))
      · exact hanti (Or.inl rfl) (Or.inr (Or.inl rfl)) hxy (Mnn.a_le_b.mpr (Or.inl hl₁))
    · rcases hyz_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hanti (Or.inr (Or.inl rfl)) (Or.inl rfl) hxy.symm (Mnn.a_le_b.mpr (Or.inr hl₂))
      · exact hanti (Or.inr (Or.inr rfl)) (Or.inl rfl) hxz.symm (Mnn.a_le_b.mpr (Or.inr hl₂))
  refine isConstrainedMaximalSTPair_iff.mpr
    ⟨⟨hdisj, hSsub, hTsub, ⟨.a l₁, Or.inl rfl⟩, ⟨.a i, Or.inl rfl⟩⟩, hdist,
      fun S' hSS' hfeas' hdist' ↦ ?_, fun T' hTT' hfeas' hdist' ↦ ?_⟩
  · obtain ⟨z, hzS', hzS⟩ := Set.exists_of_ssubset hSS'
    have hz_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.1 hzS'
    rcases hz_ni with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hkl₁ : k ≠ l₁ := fun h ↦ hzS (Or.inl (by simp [h]))
      have hki : k ≠ i := fun h ↦ Set.disjoint_left.mp hfeas'.1 hzS' (Or.inl (by simp [h]))
      have hk : k.val + 1 ≠ n := fun h ↦ hkl₁ (Fin.ext (by omega))
      exact not_isSTDistrib_of_breaking hzS' (Or.inl rfl) (Or.inr rfl)
        (fun h ↦ hki (Mnn.a.inj h)) (Mnn.a_ne_b k j) (Mnn.a_ne_b i j)
        (isAntichain_a_a_b hki hk hi hj) hdist'
    · have hkl₂ : k ≠ l₂ := fun h ↦ hzS (Or.inr (by simp [h]))
      have hkj : k ≠ j := fun h ↦ Set.disjoint_left.mp hfeas'.1 hzS' (Or.inr (by simp [h]))
      have hk : k.val ≠ 0 := fun h ↦ hkl₂ (Fin.ext (by omega))
      exact not_isSTDistrib_of_breaking hzS' (Or.inl rfl) (Or.inr rfl)
        (Mnn.b_ne_a k i) (fun h ↦ hkj (Mnn.b.inj h)) (Mnn.a_ne_b i j)
        (isAntichain_b_a_b hkj hi hk hj) hdist'
  · obtain ⟨z, hzT', hzT⟩ := Set.exists_of_ssubset hTT'
    have hz_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.2.1 hzT'
    rcases hz_ni with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hkl₁ : k ≠ l₁ :=
        fun h ↦ Set.disjoint_left.mp hfeas'.1 (Or.inl rfl) (by simpa [h] using hzT')
      have hki : k ≠ i := fun h ↦ hzT (Or.inl (by simp [h]))
      exact not_isSTDistrib_of_breaking (Or.inl rfl) (hTT'.le (Or.inl rfl)) hzT'
        (fun h ↦ hil₁.symm (Mnn.a.inj h)) (fun h ↦ hkl₁.symm (Mnn.a.inj h))
        (fun h ↦ hki.symm (Mnn.a.inj h)) isAntichain_a_a_a hdist'
    · have hkl₂ : k ≠ l₂ :=
        fun h ↦ Set.disjoint_left.mp hfeas'.1 (Or.inr rfl) (by simpa [h] using hzT')
      have hkj : k ≠ j := fun h ↦ hzT (Or.inr (by simp [h]))
      exact not_isSTDistrib_of_breaking (Or.inr rfl) (hTT'.le (Or.inr rfl)) hzT'
        (fun h ↦ hjl₂.symm (Mnn.b.inj h)) (fun h ↦ hkl₂.symm (Mnn.b.inj h))
        (fun h ↦ hkj.symm (Mnn.b.inj h)) isAntichain_b_b_b hdist'

/-- Every Type 3 (`S-2-links`) pair is a constrained maximal $ST$-pair of `Mnn n`. -/
theorem type3STwoLinks_isConstrainedMaximalSTPair {n : ℕ} {S T : Set (Mnn n)}
    (h : IsType3STwoLinks S T) : IsConstrainedMaximalSTPair S T := by
  rcases h with ⟨i, l₁, j, l₂, hil₁, hl₁, hjl₂, hl₂, rfl, rfl⟩
  exact s_2_links_isConstrainedMaximalSTPair hil₁ hl₁ hjl₂ hl₂

/-- `S-level` (`S = L_2`): if $l = a_n$ and $x = a_i \in L_1 \setminus \{a_n\}$, then `S = L_2`
and `T = {l, x}` form a constrained maximal $ST$-pair of `Mnn n` (`3 ≤ n`). -/
theorem s_level_isConstrainedMaximalSTPair_a {n : ℕ} (hn : 3 ≤ n) {i l : Fin n}
    (hil : i ≠ l) (hl : l.val + 1 = n) :
    IsConstrainedMaximalSTPair (levelB n) ({.a i, .a l} : Set (Mnn n)) := by
  have hi : i.val + 1 ≠ n := fun h ↦ hil (Fin.ext (by omega))
  have hSsub : levelB n ⊆ nonIdentityElems := by rintro _ ⟨j, rfl⟩; simp
  have hTsub : ({.a i, .a l} : Set (Mnn n)) ⊆ nonIdentityElems := by
    rintro _ (rfl | rfl) <;> simp
  have hdisj : Disjoint (levelB n) {.a i, .a l} := by
    rw [Set.disjoint_left]; rintro _ ⟨j, rfl⟩ (h | h) <;> cases h
  have hdist : IsSTDistrib (levelB n) {.a i, .a l} := by
    rw [isSTDistrib_mnn_iff_not_breaking hSsub hTsub]
    rintro ⟨_, y, z, _, _, _, _, _, hyz, hanti, ⟨j, rfl⟩, hyT, hzT⟩
    have hyz_cases : (y = .a i ∧ z = .a l) ∨ (y = .a l ∧ z = .a i) := by
      rcases hyT with rfl | rfl <;> rcases hzT with rfl | rfl
      exacts [absurd rfl hyz, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl hyz]
    rcases hyz_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hanti (Or.inr (Or.inr rfl)) (Or.inl rfl) (Mnn.a_ne_b l j)
        (Mnn.a_le_b.mpr (Or.inl hl))
    · exact hanti (Or.inr (Or.inl rfl)) (Or.inl rfl) (Mnn.a_ne_b l j)
        (Mnn.a_le_b.mpr (Or.inl hl))
  refine isConstrainedMaximalSTPair_iff.mpr
    ⟨⟨hdisj, hSsub, hTsub, ⟨.b ⟨0, by omega⟩, ⟨_, rfl⟩⟩, ⟨.a i, Or.inl rfl⟩⟩, hdist,
      fun S' hSS' hfeas' hdist' ↦ ?_, fun T' hTT' hfeas' hdist' ↦ ?_⟩
  · obtain ⟨y, hyS', hyS⟩ := Set.exists_of_ssubset hSS'
    have hy_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.1 hyS'
    rcases hy_ni with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · have hki : k ≠ i := fun h ↦ Set.disjoint_left.mp hfeas'.1 hyS' (Or.inl (by simp [h]))
      have hkl : k ≠ l := fun h ↦ Set.disjoint_left.mp hfeas'.1 hyS' (Or.inr (by simp [h]))
      exact not_isSTDistrib_of_breaking hyS' (Or.inl rfl) (Or.inr rfl)
        (fun h ↦ hki (Mnn.a.inj h)) (fun h ↦ hkl (Mnn.a.inj h)) (fun h ↦ hil (Mnn.a.inj h))
        isAntichain_a_a_a hdist'
    · exact hyS ⟨j, rfl⟩
  · obtain ⟨y, hyT', hyT⟩ := Set.exists_of_ssubset hTT'
    have hy_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.2.1 hyT'
    rcases hy_ni with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · have hki : k ≠ i := fun h ↦ hyT (Or.inl (by simp [h]))
      have hkl : k ≠ l := fun h ↦ hyT (Or.inr (by simp [h]))
      have hk : k.val + 1 ≠ n := fun h ↦ hkl (Fin.ext (by omega))
      exact not_isSTDistrib_of_breaking
        (⟨⟨1, by omega⟩, rfl⟩ : (.b ⟨1, by omega⟩ : Mnn n) ∈ levelB n)
        (hTT'.le (Or.inl rfl)) hyT' (Mnn.b_ne_a _ i) (Mnn.b_ne_a _ k)
        (fun h ↦ hki.symm (Mnn.a.inj h))
        (isAntichain_b_a_a hki.symm hi hk (by change (1 : ℕ) ≠ 0; omega)) hdist'
    · exact Set.disjoint_left.mp hfeas'.1 ⟨j, rfl⟩ hyT'

/-- `S-level` (`S = L_1`): if $l = b_1$ and $x = b_j \in L_2 \setminus \{b_1\}$, then `S = L_1`
and `T = {l, x}` form a constrained maximal $ST$-pair of `Mnn n` (`3 ≤ n`). -/
theorem s_level_isConstrainedMaximalSTPair_b {n : ℕ} (hn : 3 ≤ n) {j l : Fin n}
    (hjl : j ≠ l) (hl : l.val = 0) :
    IsConstrainedMaximalSTPair (levelA n) ({.b l, .b j} : Set (Mnn n)) := by
  have hj : j.val ≠ 0 := fun h ↦ hjl (Fin.ext (by omega))
  have hSsub : levelA n ⊆ nonIdentityElems := by rintro _ ⟨i, rfl⟩; simp
  have hTsub : ({.b l, .b j} : Set (Mnn n)) ⊆ nonIdentityElems := by
    rintro _ (rfl | rfl) <;> simp
  have hdisj : Disjoint (levelA n) {.b l, .b j} := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ (h | h) <;> cases h
  have hdist : IsSTDistrib (levelA n) {.b l, .b j} := by
    rw [isSTDistrib_mnn_iff_not_breaking hSsub hTsub]
    rintro ⟨_, y, z, _, _, _, _, _, hyz, hanti, ⟨i, rfl⟩, hyT, hzT⟩
    have hyz_cases : (y = .b l ∧ z = .b j) ∨ (y = .b j ∧ z = .b l) := by
      rcases hyT with rfl | rfl <;> rcases hzT with rfl | rfl
      exacts [absurd rfl hyz, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl hyz]
    rcases hyz_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hanti (Or.inl rfl) (Or.inr (Or.inl rfl)) (Mnn.a_ne_b i l)
        (Mnn.a_le_b.mpr (Or.inr hl))
    · exact hanti (Or.inl rfl) (Or.inr (Or.inr rfl)) (Mnn.a_ne_b i l)
        (Mnn.a_le_b.mpr (Or.inr hl))
  refine isConstrainedMaximalSTPair_iff.mpr
    ⟨⟨hdisj, hSsub, hTsub, ⟨.a ⟨0, by omega⟩, ⟨_, rfl⟩⟩, ⟨.b l, Or.inl rfl⟩⟩, hdist,
      fun S' hSS' hfeas' hdist' ↦ ?_, fun T' hTT' hfeas' hdist' ↦ ?_⟩
  · obtain ⟨y, hyS', hyS⟩ := Set.exists_of_ssubset hSS'
    have hy_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.1 hyS'
    rcases hy_ni with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · exact hyS ⟨i, rfl⟩
    · have hkl : k ≠ l := fun h ↦ Set.disjoint_left.mp hfeas'.1 hyS' (Or.inl (by simp [h]))
      have hkj : k ≠ j := fun h ↦ Set.disjoint_left.mp hfeas'.1 hyS' (Or.inr (by simp [h]))
      exact not_isSTDistrib_of_breaking hyS' (Or.inl rfl) (Or.inr rfl)
        (fun h ↦ hkl (Mnn.b.inj h)) (fun h ↦ hkj (Mnn.b.inj h)) (fun h ↦ hjl.symm (Mnn.b.inj h))
        isAntichain_b_b_b hdist'
  · obtain ⟨y, hyT', hyT⟩ := Set.exists_of_ssubset hTT'
    have hy_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.2.1 hyT'
    rcases hy_ni with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · exact Set.disjoint_left.mp hfeas'.1 ⟨i, rfl⟩ hyT'
    · have hkl : k ≠ l := fun h ↦ hyT (Or.inl (by simp [h]))
      have hkj : k ≠ j := fun h ↦ hyT (Or.inr (by simp [h]))
      have hk : k.val ≠ 0 := fun h ↦ hkl (Fin.ext (by omega))
      exact not_isSTDistrib_of_breaking
        (⟨⟨0, by omega⟩, rfl⟩ : (.a ⟨0, by omega⟩ : Mnn n) ∈ levelA n)
        (hTT'.le (Or.inr rfl)) hyT' (Mnn.a_ne_b _ j) (Mnn.a_ne_b _ k)
        (fun h ↦ hkj.symm (Mnn.b.inj h))
        (isAntichain_a_b_b hkj.symm (by change 0 + 1 ≠ n; omega) hj hk) hdist'

/-- Every Type 4 (`S-level`) pair is a constrained maximal $ST$-pair of `Mnn n` for `3 ≤ n`. -/
theorem type4SLevel_isConstrainedMaximalSTPair {n : ℕ} (hn : 3 ≤ n) {S T : Set (Mnn n)}
    (h : IsType4SLevel S T) : IsConstrainedMaximalSTPair S T := by
  rcases h with ⟨i, l, hil, hl, rfl, rfl⟩ | ⟨j, l, hjl, hl, rfl, rfl⟩
  exacts [s_level_isConstrainedMaximalSTPair_a hn hil hl,
    s_level_isConstrainedMaximalSTPair_b hn hjl hl]

/-- `S-level-minus-link` (`S = L_2 \ {b_1}`): if `l₁ = a_n`, `l₂ = b_1`, and
`x = a_i ∈ L_1 \ {a_n}`, then `S = L_2 \ {l₂}` and `T = {x, l₁, l₂}` form a constrained maximal
$ST$-pair of `Mnn n` (`3 ≤ n`). -/
theorem s_level_minus_link_isConstrainedMaximalSTPair_a {n : ℕ} (hn : 3 ≤ n) {i l₁ l₂ : Fin n}
    (hil₁ : i ≠ l₁) (hl₁ : l₁.val + 1 = n) (hl₂ : l₂.val = 0) :
    IsConstrainedMaximalSTPair (levelB n \ {.b l₂}) ({.a i, .a l₁, .b l₂} : Set (Mnn n)) := by
  have hi : i.val + 1 ≠ n := fun h ↦ hil₁ (Fin.ext (by omega))
  have hSsub : levelB n \ {.b l₂} ⊆ nonIdentityElems := by rintro _ ⟨⟨j, rfl⟩, _⟩; simp
  have hTsub : ({.a i, .a l₁, .b l₂} : Set (Mnn n)) ⊆ nonIdentityElems := by
    rintro _ (rfl | rfl | rfl) <;> simp
  have hdisj : Disjoint (levelB n \ {.b l₂}) {.a i, .a l₁, .b l₂} := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨j, rfl⟩, hne⟩ (h | h | h)
    · cases h
    · cases h
    · exact hne h
  have hdist : IsSTDistrib (levelB n \ {.b l₂}) {.a i, .a l₁, .b l₂} := by
    rw [isSTDistrib_mnn_iff_not_breaking hSsub hTsub]
    rintro ⟨x, y, z, _, _, _, hxy, hxz, hyz, hanti, ⟨⟨j, rfl⟩, _⟩, hyT, hzT⟩
    rcases hyT with rfl | rfl | rfl
    · rcases hzT with rfl | rfl | rfl
      · exact hyz rfl
      · exact hanti (Or.inr (Or.inr rfl)) (Or.inl rfl) hxz.symm (Mnn.a_le_b.mpr (Or.inl hl₁))
      · exact hanti (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hyz (Mnn.a_le_b.mpr (Or.inr hl₂))
    · exact hanti (Or.inr (Or.inl rfl)) (Or.inl rfl) hxy.symm (Mnn.a_le_b.mpr (Or.inl hl₁))
    · rcases hzT with rfl | rfl | rfl
      · exact hanti (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hyz.symm
          (Mnn.a_le_b.mpr (Or.inr hl₂))
      · exact hanti (Or.inr (Or.inr rfl)) (Or.inl rfl) hxz.symm (Mnn.a_le_b.mpr (Or.inl hl₁))
      · exact hyz rfl
  have hs1 : (.b ⟨1, by omega⟩ : Mnn n) ∈ levelB n \ {.b l₂} :=
    ⟨⟨⟨1, by omega⟩, rfl⟩, fun h ↦ by
      have hv : (1 : ℕ) = l₂.val := congr_arg Fin.val (Mnn.b.inj h)
      omega⟩
  refine isConstrainedMaximalSTPair_iff.mpr
    ⟨⟨hdisj, hSsub, hTsub, ⟨.b ⟨1, by omega⟩, hs1⟩, ⟨.a i, Or.inl rfl⟩⟩, hdist,
      fun S' hSS' hfeas' hdist' ↦ ?_, fun T' hTT' hfeas' hdist' ↦ ?_⟩
  · obtain ⟨y, hyS', hyS⟩ := Set.exists_of_ssubset hSS'
    have hy_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.1 hyS'
    rcases hy_ni with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · have hki : k ≠ i := fun h ↦ Set.disjoint_left.mp hfeas'.1 hyS' (Or.inl (by simp [h]))
      have hkl₁ : k ≠ l₁ :=
        fun h ↦ Set.disjoint_left.mp hfeas'.1 hyS' (Or.inr (Or.inl (by simp [h])))
      exact not_isSTDistrib_of_breaking hyS' (Or.inl rfl) (Or.inr (Or.inl rfl))
        (fun h ↦ hki (Mnn.a.inj h)) (fun h ↦ hkl₁ (Mnn.a.inj h)) (fun h ↦ hil₁ (Mnn.a.inj h))
        isAntichain_a_a_a hdist'
    · by_cases hjl₂ : j = l₂
      · exact Set.disjoint_left.mp hfeas'.1 hyS' (Or.inr (Or.inr (by simp [hjl₂])))
      · exact hyS ⟨⟨j, rfl⟩, fun h ↦ hjl₂ (Mnn.b.inj h)⟩
  · obtain ⟨y, hyT', hyT⟩ := Set.exists_of_ssubset hTT'
    have hy_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.2.1 hyT'
    rcases hy_ni with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · have hki : k ≠ i := fun h ↦ hyT (Or.inl (by simp [h]))
      have hkl₁ : k ≠ l₁ := fun h ↦ hyT (Or.inr (Or.inl (by simp [h])))
      have hk : k.val + 1 ≠ n := fun h ↦ hkl₁ (Fin.ext (by omega))
      exact not_isSTDistrib_of_breaking hs1 (hTT'.le (Or.inl rfl)) hyT' (Mnn.b_ne_a _ i)
        (Mnn.b_ne_a _ k) (fun h ↦ hki.symm (Mnn.a.inj h))
        (isAntichain_b_a_a hki.symm hi hk (by change (1 : ℕ) ≠ 0; omega)) hdist'
    · have hjl₂ : j ≠ l₂ := fun h ↦ hyT (Or.inr (Or.inr (by simp [h])))
      exact Set.disjoint_left.mp hfeas'.1 ⟨⟨j, rfl⟩, fun h ↦ hjl₂ (Mnn.b.inj h)⟩ hyT'

/-- `S-level-minus-link` (`S = L_1 \ {a_n}`): if `l₁ = a_n`, `l₂ = b_1`, and
`y = b_j ∈ L_2 \ {b_1}`, then `S = L_1 \ {l₁}` and `T = {l₁, l₂, y}` form a constrained maximal
$ST$-pair of `Mnn n` (`3 ≤ n`). -/
theorem s_level_minus_link_isConstrainedMaximalSTPair_b {n : ℕ} (hn : 3 ≤ n) {j l₁ l₂ : Fin n}
    (hjl₂ : j ≠ l₂) (hl₁ : l₁.val + 1 = n) (hl₂ : l₂.val = 0) :
    IsConstrainedMaximalSTPair (levelA n \ {.a l₁}) ({.a l₁, .b l₂, .b j} : Set (Mnn n)) := by
  have hj : j.val ≠ 0 := fun h ↦ hjl₂ (Fin.ext (by omega))
  have hSsub : levelA n \ {.a l₁} ⊆ nonIdentityElems := by rintro _ ⟨⟨i, rfl⟩, _⟩; simp
  have hTsub : ({.a l₁, .b l₂, .b j} : Set (Mnn n)) ⊆ nonIdentityElems := by
    rintro _ (rfl | rfl | rfl) <;> simp
  have hdisj : Disjoint (levelA n \ {.a l₁}) {.a l₁, .b l₂, .b j} := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨i, rfl⟩, hne⟩ (h | h | h)
    · exact hne h
    · cases h
    · cases h
  have hdist : IsSTDistrib (levelA n \ {.a l₁}) {.a l₁, .b l₂, .b j} := by
    rw [isSTDistrib_mnn_iff_not_breaking hSsub hTsub]
    rintro ⟨x, y, z, _, _, _, hxy, hxz, hyz, hanti, ⟨⟨i, rfl⟩, _⟩, hyT, hzT⟩
    rcases hyT with rfl | rfl | rfl
    · rcases hzT with rfl | rfl | rfl
      · exact hyz rfl
      · exact hanti (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hyz (Mnn.a_le_b.mpr (Or.inr hl₂))
      · exact hanti (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hyz (Mnn.a_le_b.mpr (Or.inl hl₁))
    · exact hanti (Or.inl rfl) (Or.inr (Or.inl rfl)) hxy (Mnn.a_le_b.mpr (Or.inr hl₂))
    · rcases hzT with rfl | rfl | rfl
      · exact hanti (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hyz.symm
          (Mnn.a_le_b.mpr (Or.inl hl₁))
      · exact hanti (Or.inl rfl) (Or.inr (Or.inr rfl)) hxz (Mnn.a_le_b.mpr (Or.inr hl₂))
      · exact hyz rfl
  have hs0 : (.a ⟨0, by omega⟩ : Mnn n) ∈ levelA n \ {.a l₁} :=
    ⟨⟨⟨0, by omega⟩, rfl⟩, fun h ↦ by
      have hv : (0 : ℕ) = l₁.val := congr_arg Fin.val (Mnn.a.inj h)
      omega⟩
  refine isConstrainedMaximalSTPair_iff.mpr
    ⟨⟨hdisj, hSsub, hTsub, ⟨.a ⟨0, by omega⟩, hs0⟩, ⟨.a l₁, Or.inl rfl⟩⟩, hdist,
      fun S' hSS' hfeas' hdist' ↦ ?_, fun T' hTT' hfeas' hdist' ↦ ?_⟩
  · obtain ⟨y, hyS', hyS⟩ := Set.exists_of_ssubset hSS'
    have hy_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.1 hyS'
    rcases hy_ni with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · by_cases hil₁ : i = l₁
      · exact Set.disjoint_left.mp hfeas'.1 hyS' (Or.inl (by simp [hil₁]))
      · exact hyS ⟨⟨i, rfl⟩, fun h ↦ hil₁ (Mnn.a.inj h)⟩
    · have hkl₂ : k ≠ l₂ :=
        fun h ↦ Set.disjoint_left.mp hfeas'.1 hyS' (Or.inr (Or.inl (by simp [h])))
      have hkj : k ≠ j :=
        fun h ↦ Set.disjoint_left.mp hfeas'.1 hyS' (Or.inr (Or.inr (by simp [h])))
      exact not_isSTDistrib_of_breaking hyS' (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        (fun h ↦ hkl₂ (Mnn.b.inj h)) (fun h ↦ hkj (Mnn.b.inj h)) (fun h ↦ hjl₂.symm (Mnn.b.inj h))
        isAntichain_b_b_b hdist'
  · obtain ⟨y, hyT', hyT⟩ := Set.exists_of_ssubset hTT'
    have hy_ni := nonIdentityElems_mnn_eq n ▸ hfeas'.2.2.1 hyT'
    rcases hy_ni with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · have hil₁ : i ≠ l₁ := fun h ↦ hyT (Or.inl (by simp [h]))
      exact Set.disjoint_left.mp hfeas'.1 ⟨⟨i, rfl⟩, fun h ↦ hil₁ (Mnn.a.inj h)⟩ hyT'
    · have hkl₂ : k ≠ l₂ := fun h ↦ hyT (Or.inr (Or.inl (by simp [h])))
      have hkj : k ≠ j := fun h ↦ hyT (Or.inr (Or.inr (by simp [h])))
      have hk : k.val ≠ 0 := fun h ↦ hkl₂ (Fin.ext (by omega))
      exact not_isSTDistrib_of_breaking hs0 (hTT'.le (Or.inr (Or.inr rfl))) hyT'
        (Mnn.a_ne_b _ j) (Mnn.a_ne_b _ k) (fun h ↦ hkj.symm (Mnn.b.inj h))
        (isAntichain_a_b_b hkj.symm (by change 0 + 1 ≠ n; omega) hj hk) hdist'

/-- Every Type 5 (`S-level-minus-link`) pair is a constrained maximal $ST$-pair of `Mnn n` for
`3 ≤ n`. -/
theorem type5SLevelMinusLink_isConstrainedMaximalSTPair {n : ℕ} (hn : 3 ≤ n) {S T : Set (Mnn n)}
    (h : IsType5SLevelMinusLink S T) : IsConstrainedMaximalSTPair S T := by
  rcases h with ⟨i, l₁, l₂, hil₁, hl₁, hl₂, rfl, rfl⟩ | ⟨j, l₁, l₂, hjl₂, hl₁, hl₂, rfl, rfl⟩
  exacts [s_level_minus_link_isConstrainedMaximalSTPair_a hn hil₁ hl₁ hl₂,
    s_level_minus_link_isConstrainedMaximalSTPair_b hn hjl₂ hl₁ hl₂]

/-- Counterexample on `Mnn 3` showing that in `S-link`, setting `x = l` makes `S = {a_3}` and
`T = levelB 3 ∪ {a_3}` non-disjoint (hence not maximal), and even `T' = levelB 3` fails maximality
by extending to `levelB 3 ∪ {.a 0}`. -/
theorem s_link_not_maximal_when_eq_link_mnn3 :
    ¬ Disjoint ({linkA (n := 3) (by decide)} : Set (Mnn 3))
        (levelB 3 ∪ {linkA (n := 3) (by decide)}) ∧
      ¬ IsConstrainedMaximalSTPair ({linkA (n := 3) (by decide)} : Set (Mnn 3))
        (levelB 3 ∪ {linkA (n := 3) (by decide)}) ∧
      ¬ IsConstrainedMaximalSTPair ({linkA (n := 3) (by decide)} : Set (Mnn 3)) (levelB 3) := by
  refine ⟨fun hdisj ↦ Set.disjoint_left.mp hdisj rfl (Or.inr rfl),
    fun hmax ↦ Set.disjoint_left.mp hmax.1.1 rfl (Or.inr rfl), fun hmax ↦ ?_⟩
  have hsub : levelB 3 ⊂ levelB 3 ∪ {(.a 0 : Mnn 3)} :=
    ⟨Set.subset_union_left, fun h ↦ absurd (h (Or.inr rfl)) (a_not_mem_levelB 0)⟩
  have h2 := s_link_isConstrainedMaximalSTPair_a (n := 3) (by decide) (i := 0) (l := 2)
    (by decide) rfl
  exact hmax.2.2.2 _ hsub h2.1 h2.2.1

/-- Counterexample on `Mnn 3` showing that in `S-level`, setting `x = l` yields `S = levelB 3` and
`T = {a_3}`, which is search-feasible and $ST$-distributive yet strictly contained in `{.a 0, .a 2}`
and therefore not maximal. -/
theorem s_level_not_maximal_when_eq_link_mnn3 :
    IsSearchFeasiblePair (levelB 3) ({linkA (n := 3) (by decide), linkA (n := 3) (by decide)}) ∧
      IsSTDistrib (levelB 3) ({linkA (n := 3) (by decide), linkA (n := 3) (by decide)}) ∧
      ¬ IsConstrainedMaximalSTPair (levelB 3)
        ({linkA (n := 3) (by decide), linkA (n := 3) (by decide)}) := by
  have heq : ({linkA (n := 3) (by decide), linkA (n := 3) (by decide)} : Set (Mnn 3)) =
      {(.a 2 : Mnn 3)} := by
    have hla : linkA (n := 3) (by decide) = .a 2 := rfl
    rw [hla, Set.pair_eq_singleton]
  rw [heq]
  have hfeas : IsSearchFeasiblePair (levelB 3) ({.a 2} : Set (Mnn 3)) := by
    refine ⟨Set.disjoint_left.mpr fun _ ⟨j, hj⟩ h ↦ ?_,
      by rintro _ ⟨j, rfl⟩; simp, by rintro _ rfl; simp,
      ⟨.b 0, ⟨0, rfl⟩⟩, ⟨.a 2, rfl⟩⟩
    cases hj; cases h
  have hdist : IsSTDistrib (levelB 3) ({.a 2} : Set (Mnn 3)) :=
    isSTDistrib_singleton_right _ _
  refine ⟨hfeas, hdist, fun hmax ↦ ?_⟩
  have hsub : ({.a 2} : Set (Mnn 3)) ⊂ {.a 0, .a 2} :=
    ⟨Set.singleton_subset_iff.mpr (Or.inr rfl), fun h ↦ by
      have hm := h (Or.inl rfl); simp at hm⟩
  have h4 := s_level_isConstrainedMaximalSTPair_a (n := 3) (by decide) (i := 0) (l := 2)
    (by decide) rfl
  exact hmax.2.2.2 _ hsub h4.1 h4.2.1

/-- Counterexample on `Mnn 3` showing that when `S = ∅`, `T = {.a 0, .a 1, .b 0, .b 1}` is
disjoint from `S`, contained in `nonIdentityElems`, and vacuously makes `Mnn 3` $ST$-distributive
despite containing two distinct elements from each level. -/
theorem t_restrict_counterexample_empty_mnn3 :
    (∅ : Set (Mnn 3)) ⊆ nonIdentityElems ∧
      ({.a 0, .a 1, .b 0, .b 1} : Set (Mnn 3)) ⊆ nonIdentityElems ∧
      Disjoint (∅ : Set (Mnn 3)) {.a 0, .a 1, .b 0, .b 1} ∧
      IsSTDistrib (∅ : Set (Mnn 3)) {.a 0, .a 1, .b 0, .b 1} ∧
      ∃ i₁ i₂ j₁ j₂ : Fin 3, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
        (.a i₁ : Mnn 3) ∈ ({.a 0, .a 1, .b 0, .b 1} : Set (Mnn 3)) ∧
        (.a i₂ : Mnn 3) ∈ ({.a 0, .a 1, .b 0, .b 1} : Set (Mnn 3)) ∧
        (.b j₁ : Mnn 3) ∈ ({.a 0, .a 1, .b 0, .b 1} : Set (Mnn 3)) ∧
        (.b j₂ : Mnn 3) ∈ ({.a 0, .a 1, .b 0, .b 1} : Set (Mnn 3)) :=
  ⟨Set.empty_subset _, by rintro _ (rfl | rfl | rfl | rfl) <;> simp,
    Set.disjoint_left.mpr fun _ h _ ↦ h,
    isSTDistrib_empty_left _, 0, 1, 0, 1, by decide, by decide, by simp, by simp, by simp, by simp⟩

/-! ### 2. Restriction on $T$ and Complete Classification of Maximal $ST$-Pairs -/

/-- Restriction on `T`: if `S ⊆ nonIdentityElems` is nonempty and disjoint from `T`, and `Mnn n`
is $ST$-distributive, then `T` cannot contain two distinct elements from `levelA n` and two
distinct elements from `levelB n` simultaneously. -/
theorem t_restrict {n : ℕ} {S T : Set (Mnn n)} (hS : S ⊆ nonIdentityElems)
    (hdisj : Disjoint S T) (hSne : S.Nonempty) (hdist : IsSTDistrib S T) :
    ¬ ∃ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      (.a i₁ : Mnn n) ∈ T ∧ (.a i₂ : Mnn n) ∈ T ∧
      (.b j₁ : Mnn n) ∈ T ∧ (.b j₂ : Mnn n) ∈ T := by
  rintro ⟨i₁, i₂, j₁, j₂, hi₁₂, hj₁₂, hi₁T, hi₂T, hj₁T, hj₂T⟩
  rcases hSne with ⟨s, hsS⟩
  have hs_ni := nonIdentityElems_mnn_eq n ▸ hS hsS
  rcases hs_ni with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm₁ : m ≠ i₁ := fun h ↦ Set.disjoint_left.mp hdisj hsS (h ▸ hi₁T)
    have hm₂ : m ≠ i₂ := fun h ↦ Set.disjoint_left.mp hdisj hsS (h ▸ hi₂T)
    exact not_isSTDistrib_of_breaking hsS hi₁T hi₂T (fun h ↦ hm₁ (Mnn.a.inj h))
      (fun h ↦ hm₂ (Mnn.a.inj h)) (fun h ↦ hi₁₂ (Mnn.a.inj h)) isAntichain_a_a_a hdist
  · have hm₁ : m ≠ j₁ := fun h ↦ Set.disjoint_left.mp hdisj hsS (h ▸ hj₁T)
    have hm₂ : m ≠ j₂ := fun h ↦ Set.disjoint_left.mp hdisj hsS (h ▸ hj₂T)
    exact not_isSTDistrib_of_breaking hsS hj₁T hj₂T (fun h ↦ hm₁ (Mnn.b.inj h))
      (fun h ↦ hm₂ (Mnn.b.inj h)) (fun h ↦ hj₁₂ (Mnn.b.inj h)) isAntichain_b_b_b hdist

private theorem subcase_two_elems_nonchain {n : ℕ} (hn : 3 ≤ n) {S T : Set (Mnn n)}
    (hmax : IsConstrainedMaximalSTPair S T) (hTch : ¬ IsChain (· ≤ ·) T)
    (hno2 : ¬ ((∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ (.a i₁ : Mnn n) ∈ T ∧ (.a i₂ : Mnn n) ∈ T) ∨
      (∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ (.b j₁ : Mnn n) ∈ T ∧ (.b j₂ : Mnn n) ∈ T))) :
    IsType3STwoLinks S T := by
  rcases hmax with ⟨⟨hdisj, hSsub, hTsub, hSne, hTne⟩, hdist, hmaxS, _⟩
  let l₁ : Fin n := ⟨n - 1, by omega⟩
  let l₂ : Fin n := ⟨0, by omega⟩
  have hl₁ : l₁.val + 1 = n := by dsimp [l₁]; omega
  have hl₂ : l₂.val = 0 := rfl
  rw [not_or] at hno2
  have hT_le2 : ∃ x y : Mnn n, T ⊆ {x, y} := by
    by_cases hA : ∃ i : Fin n, (.a i : Mnn n) ∈ T
    · rcases hA with ⟨i, hiT⟩
      by_cases hB : ∃ j : Fin n, (.b j : Mnn n) ∈ T
      · rcases hB with ⟨j, hjT⟩
        refine ⟨.a i, .b j, fun z hz ↦ ?_⟩
        rcases nonIdentityElems_mnn_eq n ▸ hTsub hz with ⟨k, rfl⟩ | ⟨l, rfl⟩
        · by_cases hki : k = i
          · exact Or.inl (by simp [hki])
          · exact absurd ⟨k, i, hki, hz, hiT⟩ hno2.1
        · by_cases hlj : l = j
          · exact Or.inr (by simp [hlj])
          · exact absurd ⟨l, j, hlj, hz, hjT⟩ hno2.2
      · refine ⟨.a i, .a i, fun z hz ↦ ?_⟩
        rcases nonIdentityElems_mnn_eq n ▸ hTsub hz with ⟨k, rfl⟩ | ⟨l, rfl⟩
        · by_cases hki : k = i
          · exact Or.inl (by simp [hki])
          · exact absurd ⟨k, i, hki, hz, hiT⟩ hno2.1
        · exact absurd ⟨l, hz⟩ hB
    · rcases hTne with ⟨z₀, hz₀⟩
      rcases nonIdentityElems_mnn_eq n ▸ hTsub hz₀ with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact absurd ⟨i, hz₀⟩ hA
      · refine ⟨.b j, .b j, fun z hz ↦ ?_⟩
        rcases nonIdentityElems_mnn_eq n ▸ hTsub hz with ⟨k, rfl⟩ | ⟨l, rfl⟩
        · exact absurd ⟨k, hz⟩ hA
        · by_cases hlj : l = j
          · exact Or.inl (by simp [hlj])
          · exact absurd ⟨l, j, hlj, hz, hz₀⟩ hno2.2
  rcases hT_le2 with ⟨x, y, hsub⟩
  have hcomp : ¬ (x ≤ y ∨ y ≤ x) := by
    intro hc; apply hTch; intro u hu v hv huv
    rcases hsub hu with rfl | rfl <;> rcases hsub hv with rfl | rfl
    exacts [absurd rfl huv, hc, hc.symm, absurd rfl huv]
  have hxT : x ∈ T := by
    by_contra hx; apply hTch; intro u hu v hv huv
    rcases hsub hu with rfl | rfl
    · exact absurd hu hx
    · rcases hsub hv with rfl | rfl <;> first | exact absurd hv hx | exact absurd rfl huv
  have hyT : y ∈ T := by
    by_contra hy; apply hTch; intro u hu v hv huv
    rcases hsub hu with rfl | rfl
    · rcases hsub hv with rfl | rfl <;> first | exact absurd rfl huv | exact absurd hv hy
    · exact absurd hu hy
  have hTeq : T = {x, y} := Set.Subset.antisymm hsub (by rintro z (rfl | rfl) <;> assumption)
  have finish : ∀ i j : Fin n, i ≠ l₁ → j ≠ l₂ → (.a i : Mnn n) ∈ T → (.b j : Mnn n) ∈ T →
      T = {.a i, .b j} → IsType3STwoLinks S T := by
    intro i j hil₁ hjl₂ hiT hjT hTab
    have hi : i.val + 1 ≠ n := fun h ↦ hil₁ (Fin.ext (by omega))
    have hj : j.val ≠ 0 := fun h ↦ hjl₂ (Fin.ext (by omega))
    have hSsub_links : S ⊆ {.a l₁, .b l₂} := by
      intro s hs
      rcases nonIdentityElems_mnn_eq n ▸ hSsub hs with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · by_cases hpl : p = l₁
        · exact Or.inl (by simp [hpl])
        · have hpi : p ≠ i := fun h ↦ Set.disjoint_left.mp hdisj hs (h ▸ hiT)
          exact absurd hdist (not_isSTDistrib_of_breaking hs hiT hjT
            (fun h ↦ hpi (Mnn.a.inj h)) (Mnn.a_ne_b p j) (Mnn.a_ne_b i j)
            (isAntichain_a_a_b hpi (fun h ↦ hpl (Fin.ext (by omega))) hi hj))
      · by_cases hql : q = l₂
        · exact Or.inr (by simp [hql])
        · have hqj : q ≠ j := fun h ↦ Set.disjoint_left.mp hdisj hs (h ▸ hjT)
          exact absurd hdist (not_isSTDistrib_of_breaking hs hiT hjT
            (Mnn.b_ne_a q i) (fun h ↦ hqj (Mnn.b.inj h)) (Mnn.a_ne_b i j)
            (isAntichain_b_a_b hqj hi (fun h ↦ hql (Fin.ext (by omega))) hj))
    have h3 := s_2_links_isConstrainedMaximalSTPair hil₁ hl₁ hjl₂ hl₂
    have hSeq : S = {.a l₁, .b l₂} := by
      by_contra hne
      exact hmaxS {.a l₁, .b l₂} (lt_of_le_of_ne hSsub_links hne)
        ⟨by rw [hTab]; exact h3.1.1, h3.1.2.1, hTsub, h3.1.2.2.2.1, hTne⟩ (hTab ▸ h3.2.1)
    exact ⟨i, l₁, j, l₂, hil₁, hl₁, hjl₂, hl₂, hSeq, hTab⟩
  rcases nonIdentityElems_mnn_eq n ▸ hTsub hxT with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases nonIdentityElems_mnn_eq n ▸ hTsub hyT with ⟨k, rfl⟩ | ⟨l, rfl⟩
  · exact absurd ⟨i, k, fun h ↦ hcomp (Or.inl (h ▸ le_rfl)), hxT, hyT⟩ hno2.1
  · exact finish i l (fun h ↦ hcomp (Or.inl (Mnn.a_le_b.mpr (Or.inl (by subst h; exact hl₁)))))
      (fun h ↦ hcomp (Or.inl (Mnn.a_le_b.mpr (Or.inr (by subst h; exact hl₂))))) hxT hyT hTeq
  · exact finish k j (fun h ↦ hcomp (Or.inr (Mnn.a_le_b.mpr (Or.inl (by subst h; exact hl₁)))))
      (fun h ↦ hcomp (Or.inr (Mnn.a_le_b.mpr (Or.inr (by subst h; exact hl₂))))) hyT hxT
      (hTeq.trans (Set.pair_comm (Mnn.b j) (Mnn.a k)))
  · exact absurd ⟨j, l, fun h ↦ hcomp (Or.inl (h ▸ le_rfl)), hxT, hyT⟩ hno2.2

private theorem subcase_two_a_in_T {n : ℕ} (hn : 3 ≤ n) {S T : Set (Mnn n)}
    (hmax : IsConstrainedMaximalSTPair S T)
    (hnot2 : ¬ ∃ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ (.a i₁ : Mnn n) ∈ T ∧
      (.a i₂ : Mnn n) ∈ T ∧ (.b j₁ : Mnn n) ∈ T ∧ (.b j₂ : Mnn n) ∈ T)
    {i₁ i₂ : Fin n} (hi₁₂ : i₁ ≠ i₂) (hi₁T : (.a i₁ : Mnn n) ∈ T)
    (hi₂T : (.a i₂ : Mnn n) ∈ T) :
    IsType2SLink S T ∨ IsType4SLevel S T ∨ IsType5SLevelMinusLink S T := by
  rcases hmax with ⟨⟨hdisj, hSsub, hTsub, hSne, hTne⟩, hdist, hmaxS, hmaxT⟩
  let l₁ : Fin n := ⟨n - 1, by omega⟩
  let l₂ : Fin n := ⟨0, by omega⟩
  have hl₁ : l₁.val + 1 = n := by dsimp [l₁]; omega
  have hl₂ : l₂.val = 0 := rfl
  have hSsubB : S ⊆ levelB n := by
    intro s hs; rcases nonIdentityElems_mnn_eq n ▸ hSsub hs with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm₁ : m ≠ i₁ := fun h ↦ Set.disjoint_left.mp hdisj hs (h ▸ hi₁T)
      have hm₂ : m ≠ i₂ := fun h ↦ Set.disjoint_left.mp hdisj hs (h ▸ hi₂T)
      exact absurd hdist (not_isSTDistrib_of_breaking hs hi₁T hi₂T
        (fun h ↦ hm₁ (Mnn.a.inj h)) (fun h ↦ hm₂ (Mnn.a.inj h)) (fun h ↦ hi₁₂ (Mnn.a.inj h))
        isAntichain_a_a_a)
    · exact ⟨m, rfl⟩
  have hT_atMostOneB :
      ∀ j₁ j₂ : Fin n, (.b j₁ : Mnn n) ∈ T → (.b j₂ : Mnn n) ∈ T → j₁ = j₂ :=
    fun j₁ j₂ hj₁ hj₂ ↦ by_contra fun hne ↦
      hnot2 ⟨i₁, i₂, j₁, j₂, hi₁₂, hne, hi₁T, hi₂T, hj₁, hj₂⟩
  by_cases hTB : ∃ j : Fin n, (.b j : Mnn n) ∈ T
  · rcases hTB with ⟨j₀, hj₀T⟩
    have hT_sub : T ⊆ levelA n ∪ {.b j₀} := fun z hz ↦ by
      rcases nonIdentityElems_mnn_eq n ▸ hTsub hz with ⟨k, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr (by simp [hT_atMostOneB j j₀ hz hj₀T])
    by_cases hj₀l : j₀ = l₂
    · subst hj₀l
      by_cases hl₁T : (.a l₁ : Mnn n) ∈ T
      · obtain ⟨p, hpl₁, hpT⟩ : ∃ p : Fin n, p ≠ l₁ ∧ (.a p : Mnn n) ∈ T := by
          rcases eq_or_ne i₁ l₁ with rfl | h1
          exacts [⟨i₂, hi₁₂.symm, hi₂T⟩, ⟨i₁, h1, hi₁T⟩]
        have hSsub_m : S ⊆ levelB n \ {.b l₂} := fun s hs ↦
          ⟨hSsubB hs, fun hmem ↦ Set.disjoint_left.mp hdisj hs (by simpa using hmem ▸ hj₀T)⟩
        have hp_not_other : ∀ q : Fin n, q ≠ l₁ → (.a q : Mnn n) ∈ T → q = p := by
          intro q hql₁ hqT; by_contra hqp
          rcases hSne with ⟨s₀, hs₀⟩
          rcases hSsub_m hs₀ with ⟨⟨k, rfl⟩, hk_ne⟩
          have hk0 : k.val ≠ 0 := fun h ↦ hk_ne (by
            have : k = l₂ := Fin.ext h; simp [this])
          exact not_isSTDistrib_of_breaking hs₀ hqT hpT (Mnn.b_ne_a k q) (Mnn.b_ne_a k p)
            (fun h ↦ hqp (Mnn.a.inj h)) (isAntichain_b_a_a hqp (fun h ↦ hql₁ (Fin.ext (by omega)))
              (fun h ↦ hpl₁ (Fin.ext (by omega))) hk0) hdist
        have hTeq : T = {.a p, .a l₁, .b l₂} := by
          ext x; refine ⟨fun hx ↦ ?_, ?_⟩
          · rcases hT_sub hx with ⟨q, rfl⟩ | hmem
            · by_cases hql : q = l₁
              · exact Or.inr (Or.inl (by simp [hql]))
              · exact Or.inl (by simp [hp_not_other q hql hx])
            · exact Or.inr (Or.inr hmem)
          · rintro (rfl | rfl | rfl) <;> assumption
        have h5 := s_level_minus_link_isConstrainedMaximalSTPair_a hn hpl₁ hl₁ hl₂
        have hSeq : S = levelB n \ {.b l₂} := by
          by_contra hne
          exact hmaxS _ (lt_of_le_of_ne hSsub_m hne)
            ⟨by rw [hTeq]; exact h5.1.1, h5.1.2.1, hTsub, h5.1.2.2.2.1, hTne⟩ (hTeq ▸ h5.2.1)
        exact Or.inr (Or.inr (Or.inl ⟨p, l₁, l₂, hpl₁, hl₁, hl₂, hSeq, hTeq⟩))
      · have hSsub_link : S ⊆ {.b l₂} := by
          intro s hs; rcases hSsubB hs with ⟨k, rfl⟩
          by_cases hkl : k = l₂
          · exact by simp [hkl]
          · have hi₁l : i₁ ≠ l₁ := fun h ↦ hl₁T (h ▸ hi₁T)
            have hi₂l : i₂ ≠ l₁ := fun h ↦ hl₁T (h ▸ hi₂T)
            have hi₁0 : i₁.val + 1 ≠ n := fun h ↦ hi₁l (Fin.ext (by omega))
            have hi₂0 : i₂.val + 1 ≠ n := fun h ↦ hi₂l (Fin.ext (by omega))
            exact absurd hdist (not_isSTDistrib_of_breaking hs hi₁T hi₂T
              (Mnn.b_ne_a k i₁) (Mnn.b_ne_a k i₂) (fun h ↦ hi₁₂ (Mnn.a.inj h))
              (isAntichain_b_a_a hi₁₂ hi₁0 hi₂0 (fun h ↦ hkl (Fin.ext h))))
        exfalso; rcases hSne with ⟨s₀, hs₀⟩
        exact Set.disjoint_left.mp hdisj hs₀ ((hSsub_link hs₀).symm ▸ hj₀T)
    · have hj₀0 : j₀.val ≠ 0 := fun h ↦ hj₀l (Fin.ext h)
      have hSsub_link : S ⊆ {.b l₂} := by
        intro s hs; rcases hSsubB hs with ⟨k, rfl⟩
        by_cases hkl : k = l₂
        · exact by simp [hkl]
        · have hk0 : k.val ≠ 0 := fun h ↦ hkl (Fin.ext h)
          have hkj₀ : k ≠ j₀ := fun h ↦ Set.disjoint_left.mp hdisj hs (h ▸ hj₀T)
          by_cases hi₁l : i₁ = l₁
          · subst hi₁l
            exact absurd hdist (not_isSTDistrib_of_breaking hs hi₂T hj₀T
              (Mnn.b_ne_a k i₂) (fun h ↦ hkj₀ (Mnn.b.inj h)) (Mnn.a_ne_b i₂ j₀)
              (isAntichain_b_a_b hkj₀ (fun h ↦ hi₁₂.symm (Fin.ext (by omega))) hk0 hj₀0))
          · exact absurd hdist (not_isSTDistrib_of_breaking hs hi₁T hj₀T
              (Mnn.b_ne_a k i₁) (fun h ↦ hkj₀ (Mnn.b.inj h)) (Mnn.a_ne_b i₁ j₀)
              (isAntichain_b_a_b hkj₀ (fun h ↦ hi₁l (Fin.ext (by omega))) hk0 hj₀0))
      have hSeq : S = {.b l₂} := eq_singleton_of_nonempty_subset hSne hSsub_link
      have h2 := s_link_isConstrainedMaximalSTPair_b hn hj₀l hl₂
      have hTeq : T = levelA n ∪ {.b j₀} := by
        by_contra hne
        exact hmaxT _ (lt_of_le_of_ne hT_sub hne)
          ⟨hSeq ▸ h2.1.1, hSsub, h2.1.2.2.1, hSne, h2.1.2.2.2.2⟩ (hSeq ▸ h2.2.1)
      exact Or.inl (Or.inr ⟨j₀, l₂, hj₀l, hl₂, hSeq, hTeq⟩)
  · have hTsubA : T ⊆ levelA n := fun z hz ↦ by
      rcases nonIdentityElems_mnn_eq n ▸ hTsub hz with ⟨k, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨k, rfl⟩
      · exact absurd ⟨j, hz⟩ hTB
    have h1ne : (⟨1, by omega⟩ : Fin n) ≠ l₂ := fun h ↦ by simp [l₂, Fin.ext_iff] at h
    have h2 := s_link_isConstrainedMaximalSTPair_b hn h1ne hl₂
    have hss : T ⊂ levelA n ∪ {.b ⟨1, by omega⟩} :=
      ⟨hTsubA.trans Set.subset_union_left, fun hsub ↦
        b_not_mem_levelA ⟨1, by omega⟩ (hTsubA (hsub (Or.inr rfl)))⟩
    by_cases hl₁T : (.a l₁ : Mnn n) ∈ T
    · obtain ⟨p, hpl₁, hpT⟩ : ∃ p : Fin n, p ≠ l₁ ∧ (.a p : Mnn n) ∈ T := by
        rcases eq_or_ne i₁ l₁ with rfl | h1
        exacts [⟨i₂, hi₁₂.symm, hi₂T⟩, ⟨i₁, h1, hi₁T⟩]
      have hT_sub : T ⊆ {.a p, .a l₁} := by
        intro z hz; rcases hTsubA hz with ⟨q, rfl⟩
        by_cases hql : q = l₁
        · exact Or.inr (by simp [hql])
        · by_contra hnot
          have hqp : q ≠ p := fun h ↦ hnot (Or.inl (by simp [h]))
          have hS_sub_link : S ⊆ {.b l₂} := by
            intro s hs; rcases hSsubB hs with ⟨k, rfl⟩
            by_cases hkl : k = l₂
            · exact by simp [hkl]
            · exact absurd hdist (not_isSTDistrib_of_breaking hs hpT hz
                (Mnn.b_ne_a k p) (Mnn.b_ne_a k q) (fun h ↦ hqp.symm (Mnn.a.inj h))
                (isAntichain_b_a_a hqp.symm (fun h ↦ hpl₁ (Fin.ext (by omega)))
                  (fun h ↦ hql (Fin.ext (by omega))) (fun h ↦ hkl (Fin.ext h))))
          have hSeq : S = {.b l₂} := eq_singleton_of_nonempty_subset hSne hS_sub_link
          exact hmaxT _ hss ⟨hSeq ▸ h2.1.1, hSsub, h2.1.2.2.1, hSne, h2.1.2.2.2.2⟩
            (hSeq ▸ h2.2.1)
      have hTeq : T = {.a p, .a l₁} :=
        Set.Subset.antisymm hT_sub (by rintro z (rfl | rfl) <;> assumption)
      have h4 := s_level_isConstrainedMaximalSTPair_a hn hpl₁ hl₁
      have hSeq : S = levelB n := by
        by_contra hne
        exact hmaxS (levelB n) (lt_of_le_of_ne hSsubB hne)
          ⟨by rw [hTeq]; exact h4.1.1, h4.1.2.1, hTsub, h4.1.2.2.2.1, hTne⟩ (hTeq ▸ h4.2.1)
      exact Or.inr (Or.inl (Or.inl ⟨p, l₁, hpl₁, hl₁, hSeq, hTeq⟩))
    · have hi₁l : i₁ ≠ l₁ := fun h ↦ hl₁T (h ▸ hi₁T)
      have hi₂l : i₂ ≠ l₁ := fun h ↦ hl₁T (h ▸ hi₂T)
      have hi₁0 : i₁.val + 1 ≠ n := fun h ↦ hi₁l (Fin.ext (by omega))
      have hi₂0 : i₂.val + 1 ≠ n := fun h ↦ hi₂l (Fin.ext (by omega))
      have hS_sub_link : S ⊆ {.b l₂} := by
        intro s hs; rcases hSsubB hs with ⟨k, rfl⟩
        by_cases hkl : k = l₂
        · exact by simp [hkl]
        · exact absurd hdist (not_isSTDistrib_of_breaking hs hi₁T hi₂T
            (Mnn.b_ne_a k i₁) (Mnn.b_ne_a k i₂) (fun h ↦ hi₁₂ (Mnn.a.inj h))
            (isAntichain_b_a_a hi₁₂ hi₁0 hi₂0 (fun h ↦ hkl (Fin.ext h))))
      have hSeq : S = {.b l₂} := eq_singleton_of_nonempty_subset hSne hS_sub_link
      exact False.elim (hmaxT _ hss
        ⟨hSeq ▸ h2.1.1, hSsub, h2.1.2.2.1, hSne, h2.1.2.2.2.2⟩ (hSeq ▸ h2.2.1))

private theorem isAntichain_a_b_a {n : ℕ} {i₁ j i₂ : Fin n} (h₁₂ : i₁ ≠ i₂)
    (h₁ : i₁.val + 1 ≠ n) (h₂ : i₂.val + 1 ≠ n) (hj : j.val ≠ 0) :
    IsAntichain (· ≤ ·) ({(.a i₁ : Mnn n), .b j, .a i₂} : Set (Mnn n)) := by
  have hset : ({(.a i₁ : Mnn n), .b j, .a i₂} : Set (Mnn n)) = {.a i₁, .a i₂, .b j} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hset]; exact isAntichain_a_a_b h₁₂ h₁ h₂ hj

private theorem subcase_two_b_in_T {n : ℕ} (hn : 3 ≤ n) {S T : Set (Mnn n)}
    (hmax : IsConstrainedMaximalSTPair S T)
    (hnot2 : ¬ ∃ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ (.a i₁ : Mnn n) ∈ T ∧
      (.a i₂ : Mnn n) ∈ T ∧ (.b j₁ : Mnn n) ∈ T ∧ (.b j₂ : Mnn n) ∈ T)
    {j₁ j₂ : Fin n} (hj₁₂ : j₁ ≠ j₂) (hj₁T : (.b j₁ : Mnn n) ∈ T)
    (hj₂T : (.b j₂ : Mnn n) ∈ T) :
    IsType2SLink S T ∨ IsType4SLevel S T ∨ IsType5SLevelMinusLink S T := by
  rcases hmax with ⟨⟨hdisj, hSsub, hTsub, hSne, hTne⟩, hdist, hmaxS, hmaxT⟩
  let l₁ : Fin n := ⟨n - 1, by omega⟩
  let l₂ : Fin n := ⟨0, by omega⟩
  have hl₁ : l₁.val + 1 = n := by dsimp [l₁]; omega
  have hl₂ : l₂.val = 0 := rfl
  have hSsubA : S ⊆ levelA n := by
    intro s hs; rcases nonIdentityElems_mnn_eq n ▸ hSsub hs with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m, rfl⟩
    · have hm₁ : m ≠ j₁ := fun h ↦ Set.disjoint_left.mp hdisj hs (h ▸ hj₁T)
      have hm₂ : m ≠ j₂ := fun h ↦ Set.disjoint_left.mp hdisj hs (h ▸ hj₂T)
      exact absurd hdist (not_isSTDistrib_of_breaking hs hj₁T hj₂T
        (fun h ↦ hm₁ (Mnn.b.inj h)) (fun h ↦ hm₂ (Mnn.b.inj h)) (fun h ↦ hj₁₂ (Mnn.b.inj h))
        isAntichain_b_b_b)
  have hT_atMostOneA :
      ∀ i₁ i₂ : Fin n, (.a i₁ : Mnn n) ∈ T → (.a i₂ : Mnn n) ∈ T → i₁ = i₂ :=
    fun i₁ i₂ hi₁ hi₂ ↦ by_contra fun hne ↦
      hnot2 ⟨i₁, i₂, j₁, j₂, hne, hj₁₂, hi₁, hi₂, hj₁T, hj₂T⟩
  by_cases hTA : ∃ i : Fin n, (.a i : Mnn n) ∈ T
  · rcases hTA with ⟨i₀, hi₀T⟩
    have hT_sub : T ⊆ levelB n ∪ {.a i₀} := fun z hz ↦ by
      rcases nonIdentityElems_mnn_eq n ▸ hTsub hz with ⟨i, rfl⟩ | ⟨l, rfl⟩
      · exact Or.inr (by simp [hT_atMostOneA i i₀ hz hi₀T])
      · exact Or.inl ⟨l, rfl⟩
    by_cases hi₀l : i₀ = l₁
    · subst hi₀l
      by_cases hl₂T : (.b l₂ : Mnn n) ∈ T
      · obtain ⟨p, hpl₂, hpT⟩ : ∃ p : Fin n, p ≠ l₂ ∧ (.b p : Mnn n) ∈ T := by
          rcases eq_or_ne j₁ l₂ with rfl | h1
          exacts [⟨j₂, hj₁₂.symm, hj₂T⟩, ⟨j₁, h1, hj₁T⟩]
        have hSsub_m : S ⊆ levelA n \ {.a l₁} := fun s hs ↦
          ⟨hSsubA hs, fun hmem ↦ Set.disjoint_left.mp hdisj hs (by simpa using hmem ▸ hi₀T)⟩
        have hp_not_other : ∀ q : Fin n, q ≠ l₂ → (.b q : Mnn n) ∈ T → q = p := by
          intro q hql₂ hqT; by_contra hqp
          rcases hSne with ⟨s₀, hs₀⟩
          rcases hSsub_m hs₀ with ⟨⟨k, rfl⟩, hk_ne⟩
          have hk0 : k.val + 1 ≠ n := fun h ↦ hk_ne (by
            have : k = l₁ := Fin.ext (by dsimp [l₁]; omega); simp [this])
          exact not_isSTDistrib_of_breaking hs₀ hqT hpT (Mnn.a_ne_b k q) (Mnn.a_ne_b k p)
            (fun h ↦ hqp (Mnn.b.inj h)) (isAntichain_a_b_b hqp hk0
              (fun h ↦ hql₂ (Fin.ext h)) (fun h ↦ hpl₂ (Fin.ext h))) hdist
        have hTeq : T = {.a l₁, .b l₂, .b p} := by
          ext x; refine ⟨fun hx ↦ ?_, ?_⟩
          · rcases hT_sub hx with ⟨q, rfl⟩ | hmem
            · by_cases hql : q = l₂
              · exact Or.inr (Or.inl (by simp [hql]))
              · exact Or.inr (Or.inr (by simp [hp_not_other q hql hx]))
            · exact Or.inl hmem
          · rintro (rfl | rfl | rfl) <;> assumption
        have h5 := s_level_minus_link_isConstrainedMaximalSTPair_b hn hpl₂ hl₁ hl₂
        have hSeq : S = levelA n \ {.a l₁} := by
          by_contra hne
          exact hmaxS _ (lt_of_le_of_ne hSsub_m hne)
            ⟨by rw [hTeq]; exact h5.1.1, h5.1.2.1, hTsub, h5.1.2.2.2.1, hTne⟩ (hTeq ▸ h5.2.1)
        exact Or.inr (Or.inr (Or.inr ⟨p, l₁, l₂, hpl₂, hl₁, hl₂, hSeq, hTeq⟩))
      · have hSsub_link : S ⊆ {.a l₁} := by
          intro s hs; rcases hSsubA hs with ⟨k, rfl⟩
          by_cases hkl : k = l₁
          · exact by simp [hkl]
          · have hj₁l : j₁ ≠ l₂ := fun h ↦ hl₂T (h ▸ hj₁T)
            have hj₂l : j₂ ≠ l₂ := fun h ↦ hl₂T (h ▸ hj₂T)
            exact absurd hdist (not_isSTDistrib_of_breaking hs hj₁T hj₂T
              (Mnn.a_ne_b k j₁) (Mnn.a_ne_b k j₂) (fun h ↦ hj₁₂ (Mnn.b.inj h))
              (isAntichain_a_b_b hj₁₂ (fun h ↦ hkl (Fin.ext (by omega)))
                (fun h ↦ hj₁l (Fin.ext h)) (fun h ↦ hj₂l (Fin.ext h))))
        exfalso; rcases hSne with ⟨s₀, hs₀⟩
        exact Set.disjoint_left.mp hdisj hs₀ ((hSsub_link hs₀).symm ▸ hi₀T)
    · have hi₀0 : i₀.val + 1 ≠ n := fun h ↦ hi₀l (Fin.ext (by omega))
      have hSsub_link : S ⊆ {.a l₁} := by
        intro s hs; rcases hSsubA hs with ⟨k, rfl⟩
        by_cases hkl : k = l₁
        · exact by simp [hkl]
        · have hk0 : k.val + 1 ≠ n := fun h ↦ hkl (Fin.ext (by omega))
          have hki₀ : k ≠ i₀ := fun h ↦ Set.disjoint_left.mp hdisj hs (h ▸ hi₀T)
          by_cases hj₁l : j₁ = l₂
          · subst hj₁l
            exact absurd hdist (not_isSTDistrib_of_breaking hs hj₂T hi₀T
              (Mnn.a_ne_b k j₂) (fun h ↦ hki₀ (Mnn.a.inj h)) (Mnn.b_ne_a j₂ i₀)
              (isAntichain_a_b_a hki₀ hk0 hi₀0 (fun h ↦ hj₁₂.symm (Fin.ext h))))
          · exact absurd hdist (not_isSTDistrib_of_breaking hs hj₁T hi₀T
              (Mnn.a_ne_b k j₁) (fun h ↦ hki₀ (Mnn.a.inj h)) (Mnn.b_ne_a j₁ i₀)
              (isAntichain_a_b_a hki₀ hk0 hi₀0 (fun h ↦ hj₁l (Fin.ext h))))
      have hSeq : S = {.a l₁} := eq_singleton_of_nonempty_subset hSne hSsub_link
      have h2 := s_link_isConstrainedMaximalSTPair_a hn hi₀l hl₁
      have hTeq : T = levelB n ∪ {.a i₀} := by
        by_contra hne
        exact hmaxT _ (lt_of_le_of_ne hT_sub hne)
          ⟨hSeq ▸ h2.1.1, hSsub, h2.1.2.2.1, hSne, h2.1.2.2.2.2⟩ (hSeq ▸ h2.2.1)
      exact Or.inl (Or.inl ⟨i₀, l₁, hi₀l, hl₁, hSeq, hTeq⟩)
  · have hTsubB : T ⊆ levelB n := fun z hz ↦ by
      rcases nonIdentityElems_mnn_eq n ▸ hTsub hz with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact absurd ⟨i, hz⟩ hTA
      · exact ⟨j, rfl⟩
    have h0ne : (⟨0, by omega⟩ : Fin n) ≠ l₁ := fun h ↦ by simp [l₁, Fin.ext_iff] at h; omega
    have h2 := s_link_isConstrainedMaximalSTPair_a hn h0ne hl₁
    have hss : T ⊂ levelB n ∪ {.a ⟨0, by omega⟩} :=
      ⟨hTsubB.trans Set.subset_union_left, fun hsub ↦
        a_not_mem_levelB ⟨0, by omega⟩ (hTsubB (hsub (Or.inr rfl)))⟩
    by_cases hl₂T : (.b l₂ : Mnn n) ∈ T
    · obtain ⟨p, hpl₂, hpT⟩ : ∃ p : Fin n, p ≠ l₂ ∧ (.b p : Mnn n) ∈ T := by
        rcases eq_or_ne j₁ l₂ with rfl | h1
        exacts [⟨j₂, hj₁₂.symm, hj₂T⟩, ⟨j₁, h1, hj₁T⟩]
      have hT_sub : T ⊆ {.b l₂, .b p} := by
        intro z hz; rcases hTsubB hz with ⟨q, rfl⟩
        by_cases hql : q = l₂
        · exact Or.inl (by simp [hql])
        · by_contra hnot
          have hqp : q ≠ p := fun h ↦ hnot (Or.inr (by simp [h]))
          have hS_sub_link : S ⊆ {.a l₁} := by
            intro s hs; rcases hSsubA hs with ⟨k, rfl⟩
            by_cases hkl : k = l₁
            · exact by simp [hkl]
            · exact absurd hdist (not_isSTDistrib_of_breaking hs hpT hz
                (Mnn.a_ne_b k p) (Mnn.a_ne_b k q) (fun h ↦ hqp.symm (Mnn.b.inj h))
                (isAntichain_a_b_b hqp.symm (fun h ↦ hkl (Fin.ext (by omega)))
                  (fun h ↦ hpl₂ (Fin.ext h)) (fun h ↦ hql (Fin.ext h))))
          have hSeq : S = {.a l₁} := eq_singleton_of_nonempty_subset hSne hS_sub_link
          exact hmaxT _ hss ⟨hSeq ▸ h2.1.1, hSsub, h2.1.2.2.1, hSne, h2.1.2.2.2.2⟩
            (hSeq ▸ h2.2.1)
      have hTeq : T = {.b l₂, .b p} :=
        Set.Subset.antisymm hT_sub (by rintro z (rfl | rfl) <;> assumption)
      have h4 := s_level_isConstrainedMaximalSTPair_b hn hpl₂ hl₂
      have hSeq : S = levelA n := by
        by_contra hne
        exact hmaxS (levelA n) (lt_of_le_of_ne hSsubA hne)
          ⟨by rw [hTeq]; exact h4.1.1, h4.1.2.1, hTsub, h4.1.2.2.2.1, hTne⟩ (hTeq ▸ h4.2.1)
      exact Or.inr (Or.inl (Or.inr ⟨p, l₂, hpl₂, hl₂, hSeq, hTeq⟩))
    · have hj₁l : j₁ ≠ l₂ := fun h ↦ hl₂T (h ▸ hj₁T)
      have hj₂l : j₂ ≠ l₂ := fun h ↦ hl₂T (h ▸ hj₂T)
      have hS_sub_link : S ⊆ {.a l₁} := by
        intro s hs; rcases hSsubA hs with ⟨k, rfl⟩
        by_cases hkl : k = l₁
        · exact by simp [hkl]
        · exact absurd hdist (not_isSTDistrib_of_breaking hs hj₁T hj₂T
            (Mnn.a_ne_b k j₁) (Mnn.a_ne_b k j₂) (fun h ↦ hj₁₂ (Mnn.b.inj h))
            (isAntichain_a_b_b hj₁₂ (fun h ↦ hkl (Fin.ext (by omega)))
              (fun h ↦ hj₁l (Fin.ext h)) (fun h ↦ hj₂l (Fin.ext h))))
      have hSeq : S = {.a l₁} := eq_singleton_of_nonempty_subset hSne hS_sub_link
      exact False.elim (hmaxT _ hss
        ⟨hSeq ▸ h2.1.1, hSsub, h2.1.2.2.1, hSne, h2.1.2.2.2.2⟩ (hSeq ▸ h2.2.1))

/-- Complete classification of constrained maximal $ST$-pairs of `Mnn n` for all `3 ≤ n`: `(S, T)`
is a constrained maximal $ST$-pair if and only if it is of Type 1 (`T-chain`), Type 2 (`S-link`),
Type 3 (`S-2-links`), Type 4 (`S-level`), or Type 5 (`S-level-minus-link`). -/
theorem isConstrainedMaximalSTPair_mnn_iff {n : ℕ} (hn : 3 ≤ n) {S T : Set (Mnn n)} :
    IsConstrainedMaximalSTPair S T ↔
      IsType1TChain S T ∨ IsType2SLink S T ∨ IsType3STwoLinks S T ∨
        IsType4SLevel S T ∨ IsType5SLevelMinusLink S T := by
  constructor
  · intro hmax
    have hcopy := hmax
    rcases hmax with ⟨⟨hdisj, hSsub, hTsub, hSne, hTne⟩, hdist, hmaxS, _⟩
    by_cases hTch : IsChain (· ≤ ·) T
    · refine Or.inl ⟨hTsub, hTne, hTch, ?_⟩
      by_contra hSne_eq
      have hSub : S ⊆ nonIdentityElems \ T :=
        fun x hx ↦ ⟨hSsub hx, Set.disjoint_left.mp hdisj hx⟩
      have hfeas' : IsSearchFeasiblePair (nonIdentityElems \ T) T :=
        ⟨Set.disjoint_sdiff_left, Set.sdiff_subset, hTsub, hSne.mono hSub, hTne⟩
      exact hmaxS (nonIdentityElems \ T) (lt_of_le_of_ne hSub hSne_eq) hfeas'
        (isSTDistrib_of_isChain _ hTch)
    · have hnot2 := t_restrict hSsub hdisj hSne hdist
      by_cases hasA2 :
          (∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ (.a i₁ : Mnn n) ∈ T ∧ (.a i₂ : Mnn n) ∈ T) ∨
            (∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ (.b j₁ : Mnn n) ∈ T ∧ (.b j₂ : Mnn n) ∈ T)
      · rcases hasA2 with ⟨i₁, i₂, hi₁₂, hi₁T, hi₂T⟩ | ⟨j₁, j₂, hj₁₂, hj₁T, hj₂T⟩
        · rcases subcase_two_a_in_T hn hcopy hnot2 hi₁₂ hi₁T hi₂T with h2 | h4 | h5
          exacts [Or.inr (Or.inl h2), Or.inr (Or.inr (Or.inr (Or.inl h4))),
            Or.inr (Or.inr (Or.inr (Or.inr h5)))]
        · rcases subcase_two_b_in_T hn hcopy hnot2 hj₁₂ hj₁T hj₂T with h2 | h4 | h5
          exacts [Or.inr (Or.inl h2), Or.inr (Or.inr (Or.inr (Or.inl h4))),
            Or.inr (Or.inr (Or.inr (Or.inr h5)))]
      · exact Or.inr (Or.inr (Or.inl (subcase_two_elems_nonchain hn hcopy hTch hasA2)))
  · rintro (h | h | h | h | h)
    exacts [type1TChain_isConstrainedMaximalSTPair hn h,
      type2SLink_isConstrainedMaximalSTPair hn h,
      type3STwoLinks_isConstrainedMaximalSTPair h,
      type4SLevel_isConstrainedMaximalSTPair hn h,
      type5SLevelMinusLink_isConstrainedMaximalSTPair hn h]

end Papers.arxiv_2312_03098

