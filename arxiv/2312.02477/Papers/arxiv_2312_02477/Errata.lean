module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoei Takahashi, Hikaru Manabe, Aoi
   Murakami, Ryohei Miyadera, "Josephus Nim", arXiv:2312.02477,
   https://arxiv.org/abs/2312.02477. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02477.GrundySet
public import Papers.arxiv_2312_02477.Josephus

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses (`arXiv:2312.02477`)

This module records machine-checked counterexamples for the compiled source discrepancies logged in
`README.md#formalization-notes`, together with joint intended-domain non-vacuity witnesses
across `Game.lean`, `GrundySet.lean`, and `Josephus.lean`.

## Main declarations

- `Papers.arxiv_2312_02477.gSetStartOne`,
  `Papers.arxiv_2312_02477.two_mul_zero_notMem_gSetStartOne`,
  `Papers.arxiv_2312_02477.not_mem_gSetStartOne_iff_grundyValue_eq`,
  `Papers.arxiv_2312_02477.not_lemma14_for_gSetStartOne`: literal `n ≥ 1` variant of
  Definition 1.5 (`main.tex:97`) and counterexamples showing that `(2 * s, 0)` (in particular
  `(0, 0)`) is omitted, refuting both the `n ≥ 1` Grundy-set characterization and the `n ≥ 1`
  small-first-pile domination lemma at `(0, 0)`.
- `Papers.arxiv_2312_02477.not_adj_of_fst_eq_snd_lt`,
  `Papers.arxiv_2312_02477.lemma13_case_ii_counterexample_target`: verification that in Case
  `(ii)` (`y < m`) of Lemma 1.3 (`main.tex:403–404`), `(x, m)` is never reachable from `(x, y)`,
  whereas the actual first-pile move `(x - (m - y), y)` lands in `gBlock s n ⊆ gSet s`.
- `Papers.arxiv_2312_02477.nonvacuity_josephus_nim_witness`: joint intended-domain witness
  confirming nontrivial sinks, P/N-positions, `gBlock`/`gEven`/`gOdd` members, and Section 2
  `josephusFromEnd` / `Nat.josephus` evaluations simultaneously.

## Source correspondence

- `main.tex` (`arXiv:2312.02477`):
  - Definition 1.5 (`main.tex:97`), Lemma 1.4 (`main.tex:410–420`), and Theorem 1.1
    (`main.tex:493–495`): `gSetStartOne`, `two_mul_zero_notMem_gSetStartOne`,
    `not_mem_gSetStartOne_iff_grundyValue_eq`, `not_lemma14_for_gSetStartOne`.
  - Lemma 1.3 proof Case `(ii)` (`main.tex:403–404`):
    `not_adj_of_fst_eq_snd_lt`, `lemma13_case_ii_counterexample_target`.
-/

public section

namespace Papers.arxiv_2312_02477

open Set PaperLib

/-! ### 1. Definition 1.5 `n = 1` vs `n = 0` discrepancy -/

/-- Literal `n ≥ 1` version `(⋃ n ≥ 1, gBlock s n) ∪ gEven s ∪ gOdd s` of the candidate
Grundy set, omitting the `n = 0` block `gBlock s 0`. -/
@[nolint defsWithUnderscore]
def gSetStartOne (s : ℕ) : Set (ℕ × ℕ) :=
  (⋃ n ∈ Set.Ici 1, gBlock s n) ∪ gEven s ∪ gOdd s

/-- Definitional unfolding of `gSetStartOne`. -/
theorem gSetStartOne_def (s : ℕ) :
    gSetStartOne s = (⋃ n ∈ Set.Ici 1, gBlock s n) ∪ gEven s ∪ gOdd s := by
  rfl

/-- Membership characterization for `gSetStartOne`. -/
@[simp, grind =]
theorem mem_gSetStartOne_iff {s : ℕ} {p : ℕ × ℕ} :
    p ∈ gSetStartOne s ↔ (∃ n : ℕ, 1 ≤ n ∧ p ∈ gBlock s n) ∨ p ∈ gEven s ∨ p ∈ gOdd s := by
  simp only [gSetStartOne_def, mem_union, mem_iUnion, mem_Ici, exists_prop, or_assoc]

/-- For every `s : ℕ`, `(2 * s, 0)` belongs to `gBlock s 0 ⊆ gSet s`. -/
theorem two_mul_zero_mem_gSet (s : ℕ) : (2 * s, 0) ∈ gSet s := by
  refine mem_gSet_of_mem_gBlock (n := 0) (mem_gBlock_iff.mpr ?_)
  simp

/-- For every `s : ℕ`, `(2 * s, 0)` has Grundy value `s`. -/
theorem grundyValue_two_mul_zero (s : ℕ) : grundyValue (2 * s, 0) = s :=
  (mem_gSet_iff_grundyValue_eq s (2 * s, 0)).mp (two_mul_zero_mem_gSet s)

/-- For every `s : ℕ`, `(2 * s, 0)` is excluded from `gSetStartOne s`. -/
theorem two_mul_zero_notMem_gSetStartOne (s : ℕ) : (2 * s, 0) ∉ gSetStartOne s := by
  intro hmem
  rcases mem_gSetStartOne_iff.mp hmem with ⟨n, hn, hblk⟩ | hev | hod
  · have hge := two_mul_add_one_le_of_mem_gBlock_pos hn hblk
    dsimp only at hge
    omega
  · have hgt := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inl hev)).2
    dsimp only at hgt
    omega
  · have hgt := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inr hod)).2
    dsimp only at hgt
    omega

/-- Under the literal `n ≥ 1` variant `gSetStartOne`, the Grundy-set equivalence fails at `(0, 0)`
(and in fact at `(2 * s, 0)` for every `s`). -/
theorem not_mem_gSetStartOne_iff_grundyValue_eq :
    ¬ ∀ (s : ℕ) (p : ℕ × ℕ), p ∈ gSetStartOne s ↔ grundyValue p = s := by
  intro hall
  have hmem := (hall 0 (0, 0)).mpr (by simpa using grundyValue_two_mul_zero 0)
  exact two_mul_zero_notMem_gSetStartOne 0 (by simpa using hmem)

/-- Under the literal `n ≥ 1` variant `gSetStartOne`, the small-first-pile domination property
fails at `s = 1`, `p = (0, 0)`: `(0, 0)` avoids `gSetStartOne 0` and `gSetStartOne 1` and
satisfies `0 < 2 * 1`, yet `(0, 0)` is a sink with empty move set. -/
theorem not_lemma14_for_gSetStartOne :
    (0, 0) ∉ gSetStartOne 0 ∧
      (0, 0) ∉ gSetStartOne 1 ∧
      (0 : ℕ) < 2 * 1 ∧
      moveSet (0, 0) ∩ gSetStartOne 1 = ∅ := by
  refine ⟨by simpa using two_mul_zero_notMem_gSetStartOne 0, ?_, by decide, ?_⟩
  · intro h1
    rcases mem_gSetStartOne_iff.mp h1 with ⟨n, hn, hblk⟩ | hev | hod
    · have hge := two_mul_add_one_le_of_mem_gBlock_pos hn hblk
      dsimp only at hge
      omega
    · have hgt := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inl hev)).2
      dsimp only at hgt
      omega
    · have hgt := (le_and_lt_two_mul_of_mem_gEven_union_gOdd (.inr hod)).2
      dsimp only at hgt
      omega
  · ext p
    simp only [mem_inter_iff, mem_moveSet_iff, mem_empty_iff_false, iff_false, not_and]
    rintro (⟨t, ht1, htp, _⟩ | ⟨u, hu1, hup, _⟩)
    · omega
    · omega

/-! ### 2. Lemma 1.3 Case `(ii)` proof target `(x, m)` vs `(x - (m - y), y)` -/

/-- When `y < m`, `(x, m)` is never reachable from `(x, y)` in `josephusNimDigraph`, since
pile-1 moves preserve `y` and pile-2 moves strictly decrease `y`. -/
theorem not_adj_of_fst_eq_snd_lt {x y m : ℕ} (hy : y < m) :
    ¬ josephusNimDigraph.Adj (x, y) (x, m) := by
  intro hadj
  rcases mem_moveSet_iff.mp (josephusNimDigraph_adj_iff.mp hadj) with
    ⟨t, ht1, _, _, heq⟩ | ⟨u, hu1, _, _, heq⟩
  · have h2 := congrArg Prod.snd heq
    dsimp only at h2
    omega
  · have h2 := congrArg Prod.snd heq
    dsimp only at h2
    omega

/-- Concrete Case `(ii)` instance (`s = 0`, `n = 1`, `m = 1`, `(x, y) = (2, 0)`): `(2, 0) ∉ gSet 0`
with `2 * 0 ≤ 2`, `(2, 1)` is unreachable from `(2, 0)`, whereas the actual first-pile move
`(2 - (1 - 0), 0) = (1, 0)` lands in `gBlock 0 1 ⊆ gSet 0`. -/
theorem lemma13_case_ii_counterexample_target :
    (2, 0) ∉ gSet 0 ∧
      2 * 0 ≤ (2, 0).1 ∧
      ¬ josephusNimDigraph.Adj (2, 0) (2, 1) ∧
      josephusNimDigraph.Adj (2, 0) (1, 0) ∧
      (1, 0) ∈ gBlock 0 1 ∧
      (1, 0) ∈ gSet 0 := by
  have h10_blk : (1, 0) ∈ gBlock 0 1 := by
    rw [mem_gBlock_iff]
    norm_num
  have h10_g0 : (1, 0) ∈ gSet 0 := mem_gSet_of_mem_gBlock h10_blk
  have h20_not : (2, 0) ∉ gSet 0 := by
    intro hmem
    rcases mem_gSet_iff.mp hmem with ⟨n, hblk⟩ | hev | hod
    · rw [mem_gBlock_iff] at hblk
      dsimp only at hblk
      rcases n with rfl | n
      · simp at hblk
      · rcases n with rfl | n
        · norm_num at hblk
        · have hpow : 4 ≤ 2 ^ (n + 2) := by
            calc
              4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
    · simp [gEven_zero] at hev
    · simp [gOdd_zero] at hod
  have hadj : josephusNimDigraph.Adj (2, 0) (1, 0) :=
    adj_fst_sub (x := 2) (y := 0) (t := 1) (by decide) (by decide) (by decide)
  exact ⟨h20_not, by decide, not_adj_of_fst_eq_snd_lt (by decide), hadj, h10_blk, h10_g0⟩

/-! ### 3. Joint non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness across Section 1 and Section 2:
`(0, 0)` and `(1, 0)` are terminal sinks of Grundy value `0`; `(2, 0)` is an N-position of Grundy
value `1` with winning move `(2, 0) → (1, 0)`; `(4, 1)` is a non-terminal P-position
corresponding to `Nat.josephus 5 2 = 3` (reached from `(5, 1) ∈ gBlock 1 1`); `(0, 1) ∈ gEven 1`,
`(1, 1) ∈ gOdd 1`, `(0, 2) ∈ gEven 2`, `(1, 2) ∈ gOdd 2` realize sporadic Grundy classes outside
`gBlock`; and `(4, 0) ∈ gBlock 2 0`, `(7, 2) ∈ gBlock 1 1` witness `josephusFromEnd`. -/
theorem nonvacuity_josephus_nim_witness :
    josephusNimDigraph.IsSink (0, 0) ∧
      josephusNimDigraph.IsSink (1, 0) ∧
      josephusNimDigraph.IsPPosition josephusNimDigraph_wellFounded_flip (0, 0) ∧
      grundyValue (0, 0) = 0 ∧
      josephusFromEnd 0 1 = 1 ∧
      Nat.josephus 1 2 = 1 ∧
      josephusNimDigraph.IsNPosition josephusNimDigraph_wellFounded_flip (2, 0) ∧
      grundyValue (2, 0) = 1 ∧
      josephusNimDigraph.Adj (2, 0) (1, 0) ∧
      (0, 1) ∈ gEven 1 ∧ grundyValue (0, 1) = 1 ∧
      (1, 1) ∈ gOdd 1 ∧ grundyValue (1, 1) = 1 ∧
      (0, 2) ∈ gEven 2 ∧ grundyValue (0, 2) = 2 ∧
      (1, 2) ∈ gOdd 2 ∧ grundyValue (1, 2) = 2 ∧
      (4, 0) ∈ gBlock 2 0 ∧ grundyValue (4, 0) = 2 ∧ josephusFromEnd 2 5 = 1 ∧
      (7, 2) ∈ gBlock 1 1 ∧ grundyValue (7, 2) = 1 ∧ josephusFromEnd 1 8 = 5 ∧
      ¬ josephusNimDigraph.IsSink (4, 1) ∧
      josephusNimDigraph.IsPPosition josephusNimDigraph_wellFounded_flip (4, 1) ∧
      josephusNimDigraph.Adj (5, 1) (4, 1) ∧
      Nat.josephus 5 2 = 3 := by
  have hs00 : josephusNimDigraph.IsSink (0, 0) :=
    josephusNimDigraph_isSink_iff.mpr (.inl rfl)
  have hs10 : josephusNimDigraph.IsSink (1, 0) :=
    josephusNimDigraph_isSink_iff.mpr (.inr rfl)
  have hp00 : josephusNimDigraph.IsPPosition josephusNimDigraph_wellFounded_flip (0, 0) :=
    (isPPosition_iff_exists_gBlock_zero (0, 0)).mpr ⟨0, mem_gBlock_iff.mpr (by norm_num)⟩
  have h20_blk : (2, 0) ∈ gBlock 1 0 := mem_gBlock_iff.mpr (by norm_num)
  have hn20 : josephusNimDigraph.IsNPosition josephusNimDigraph_wellFounded_flip (2, 0) :=
    (isNPosition_iff_not_mem_gSet_zero (2, 0)).mpr lemma13_case_ii_counterexample_target.1
  have h01_ev : (0, 1) ∈ gEven 1 := mem_gEven_iff.mpr ⟨0, by decide, rfl, by norm_num⟩
  have h11_od : (1, 1) ∈ gOdd 1 := mem_gOdd_iff.mpr ⟨0, by decide, rfl, by norm_num⟩
  have h02_ev : (0, 2) ∈ gEven 2 := mem_gEven_iff.mpr ⟨0, by decide, rfl, by norm_num⟩
  have h12_od : (1, 2) ∈ gOdd 2 := mem_gOdd_iff.mpr ⟨0, by decide, rfl, by norm_num⟩
  have h40_blk : (4, 0) ∈ gBlock 2 0 := mem_gBlock_iff.mpr (by norm_num)
  have h72_blk : (7, 2) ∈ gBlock 1 1 := mem_gBlock_iff.mpr (by norm_num)
  have h41_blk : (4, 1) ∈ gBlock 0 2 := mem_gBlock_iff.mpr (by norm_num)
  have hns41 : ¬ josephusNimDigraph.IsSink (4, 1) := by
    rw [josephusNimDigraph_isSink_iff]
    decide
  have hp41 : josephusNimDigraph.IsPPosition josephusNimDigraph_wellFounded_flip (4, 1) :=
    (isPPosition_iff_exists_gBlock_zero (4, 1)).mpr ⟨2, h41_blk⟩
  have hadj51 : josephusNimDigraph.Adj (5, 1) (4, 1) :=
    adj_fst_sub (x := 5) (y := 1) (t := 1) (by decide) (by decide) (by decide)
  refine ⟨hs00, hs10, hp00, grundyValue_two_mul_zero 0, ?_, Nat.josephus_one 2,
    hn20, ?_, adj_fst_sub (x := 2) (y := 0) (t := 1) (by decide) (by decide) (by decide),
    h01_ev, (mem_gSet_iff_grundyValue_eq 1 (0, 1)).mp (mem_gSet_of_mem_gEven h01_ev),
    h11_od, (mem_gSet_iff_grundyValue_eq 1 (1, 1)).mp (mem_gSet_of_mem_gOdd h11_od),
    h02_ev, (mem_gSet_iff_grundyValue_eq 2 (0, 2)).mp (mem_gSet_of_mem_gEven h02_ev),
    h12_od, (mem_gSet_iff_grundyValue_eq 2 (1, 2)).mp (mem_gSet_of_mem_gOdd h12_od),
    h40_blk, (mem_gSet_iff_grundyValue_eq 2 (4, 0)).mp (mem_gSet_of_mem_gBlock h40_blk), ?_,
    h72_blk, (mem_gSet_iff_grundyValue_eq 1 (7, 2)).mp (mem_gSet_of_mem_gBlock h72_blk), ?_,
    hns41, hp41, hadj51, ?_⟩
  · rw [josephusFromEnd_zero (by decide : 1 ≤ 1)]
    exact Nat.josephus_one 2
  · exact (mem_gSet_iff_grundyValue_eq 1 (2, 0)).mp (mem_gSet_of_mem_gBlock h20_blk)
  · simpa using josephusFromEnd_eq_of_mem_gBlock h40_blk
  · simpa using josephusFromEnd_eq_of_mem_gBlock h72_blk
  · simpa using (isPPosition_iff_josephus_eq (4, 1)).mp hp41

end Papers.arxiv_2312_02477
