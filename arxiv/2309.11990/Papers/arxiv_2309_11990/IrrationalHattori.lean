module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko,
   "On σ-compact Hattori spaces", arXiv:2309.11990 (v1),
   https://arxiv.org/abs/2309.11990v1. Original paper copyright (c) 2023 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.Topology.Instances.CantorSpace
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2309_11990.Defs

import Mathlib.Topology.Connected.TotallyDisconnected
import Papers.arxiv_2309_11990.IrrationalBaire
import Papers.arxiv_2309_11990.Subspaces

/-!
# Hattori Spaces Homeomorphic to the Irrational Numbers $\mathbb{P}$

This module formalizes Proposition 3.4 (`\cite[Proposition 3.6]{BS}`) and Corollary 3.5 from
Section 3 of Vitalij A. Chatyrko, *On $\sigma$-compact Hattori spaces* (`arXiv:2309.11990v1`):

1. **Characterization of $H(A) \simeq_t \mathbb{P}$ (Proposition 3.4)**:
   `HattoriSpace.nonempty_homeomorph_irrational_iff` proves that `HattoriSpace A` is homeomorphic
   to `{x : ℝ // Irrational x}` if and only if $\mathbb{R} \setminus A$ is dense in $\mathbb{R}$
   and countable.
2. **Characterization of $\sigma$-compact subsets when $\mathbb{R} \setminus A$ is dense and
   countable (Corollary 3.5)**:
   `HattoriSpace.isSigmaCompact_iff_exists_isBoldfaceSigma0_two_cantorSet_of_dense_countable_compl`
   proves that when $\mathbb{R} \setminus A$ is dense in $\mathbb{R}$ and countable, a subset of
   `HattoriSpace A` is $\sigma$-compact if and only if it is homeomorphic to an $F_\sigma$-subset
   (`Descriptive.IsBoldfaceSigma0 2`) of `cantorSet`.

## Main declarations

- `Papers.arxiv_2309_11990.HattoriSpace.nonempty_homeomorph_irrational_iff`.
- `Papers.arxiv_2309_11990.HattoriSpace.`
  `isSigmaCompact_iff_exists_isBoldfaceSigma0_two_cantorSet_of_dense_countable_compl`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2309.11990v1`).
- Section 3, Proposition 3.4 (`\cite[Proposition 3.6]{BS}`, lines 296–297):
  `HattoriSpace.nonempty_homeomorph_irrational_iff`.
- Section 3, Corollary 3.5 (lines 299–300):
  `HattoriSpace.isSigmaCompact_iff_exists_isBoldfaceSigma0_two_cantorSet_of_dense_countable_compl`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_11990

open Filter Function PaperLib Set Topology

namespace HattoriSpace

section BairePartition

private noncomputable def pickDenseBetween {B : Set ℝ} (hB : Dense B) (x y : ℝ) : ℝ :=
  if h : x < y then (hB.exists_between h).choose else x

private lemma pickDenseBetween_spec {B : Set ℝ} (hB : Dense B) {x y : ℝ} (hxy : x < y) :
    pickDenseBetween hB x y ∈ B ∧ x < pickDenseBetween hB x y ∧ pickDenseBetween hB x y < y := by
  simp only [pickDenseBetween, dite_eq_left hxy]
  exact (hB.exists_between hxy).choose_spec

private noncomputable def denseRayPt {B : Set ℝ} (hB : Dense B) (a b : ℝ) : ℕ → ℝ
  | 0 => a
  | m + 1 =>
    let cur := denseRayPt hB a b m
    pickDenseBetween hB (cur + (b - cur) / 4) (cur + (b - cur) / 2)

private lemma denseRayPt_zero {B : Set ℝ} (hB : Dense B) (a b : ℝ) :
    denseRayPt hB a b 0 = a := rfl

private lemma denseRayPt_succ {B : Set ℝ} (hB : Dense B) (a b : ℝ) (m : ℕ) :
    denseRayPt hB a b (m + 1) =
      pickDenseBetween hB (denseRayPt hB a b m + (b - denseRayPt hB a b m) / 4)
        (denseRayPt hB a b m + (b - denseRayPt hB a b m) / 2) := rfl

private lemma denseRayPt_bounds {B : Set ℝ} (hB : Dense B) {a b : ℝ} (hab : a < b) (m : ℕ) :
    a ≤ denseRayPt hB a b m ∧ denseRayPt hB a b m < b ∧
      0 < denseRayPt hB a b (m + 1) - denseRayPt hB a b m ∧
      denseRayPt hB a b (m + 1) - denseRayPt hB a b m ≤ (b - a) / 2 ∧
      b - denseRayPt hB a b m ≤ (3 / 4 : ℝ) ^ m * (b - a) := by
  induction m with
  | zero =>
    have hlt : a + (b - a) / 4 < a + (b - a) / 2 := by linarith
    obtain ⟨_, h1, h2⟩ := pickDenseBetween_spec hB hlt
    rw [denseRayPt_zero, denseRayPt_succ, denseRayPt_zero]
    refine ⟨le_rfl, hab, by linarith, by linarith, by simp⟩
  | succ k ih =>
    obtain ⟨hak, hkb, hkk1, _, hrem⟩ := ih
    have hlt0 : denseRayPt hB a b k + (b - denseRayPt hB a b k) / 4 <
        denseRayPt hB a b k + (b - denseRayPt hB a b k) / 2 := by linarith
    obtain ⟨_, h0_lo, h0_hi⟩ := pickDenseBetween_spec hB hlt0
    rw [← denseRayPt_succ] at h0_lo h0_hi
    have hk1b : denseRayPt hB a b (k + 1) < b := by linarith
    have hlt1 : denseRayPt hB a b (k + 1) + (b - denseRayPt hB a b (k + 1)) / 4 <
        denseRayPt hB a b (k + 1) + (b - denseRayPt hB a b (k + 1)) / 2 := by linarith
    obtain ⟨_, h1_lo, h1_hi⟩ := pickDenseBetween_spec hB hlt1
    rw [← denseRayPt_succ] at h1_lo h1_hi
    refine ⟨hak.trans (sub_pos.mp hkk1).le, hk1b, by linarith, by linarith, ?_⟩
    have h1 : b - denseRayPt hB a b (k + 1) ≤ (3 / 4 : ℝ) * (b - denseRayPt hB a b k) := by
      linarith
    rw [pow_succ']
    nlinarith

private lemma denseRayPt_mem {B : Set ℝ} (hB : Dense B) {a b : ℝ} (ha : a ∈ B) (hab : a < b)
    (m : ℕ) : denseRayPt hB a b m ∈ B := by
  induction m with
  | zero => exact ha
  | succ k _ =>
    have hk := (denseRayPt_bounds hB hab k).2.1
    rw [denseRayPt_succ]
    exact (pickDenseBetween_spec hB (by linarith)).1

private lemma exists_denseRayPt_Ico {B : Set ℝ} (hB : Dense B) {a b : ℝ} (hab : a < b)
    {x : ℝ} (hax : a ≤ x) (hxb : x < b) :
    ∃ m : ℕ, denseRayPt hB a b m ≤ x ∧ x < denseRayPt hB a b (m + 1) := by
  classical
  have hbx : 0 < b - x := sub_pos.mpr hxb
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hbx hba) (by norm_num : (3 / 4 : ℝ) < 1)
  have hex : ∃ m : ℕ, x < denseRayPt hB a b m := ⟨M, by
    have hrem := (denseRayPt_bounds hB hab M).2.2.2.2
    have h2 : (3 / 4 : ℝ) ^ M * (b - a) < b - x := (lt_div_iff₀ hba).mp hM
    linarith⟩
  let m₀ := Nat.find hex
  have hm₀_spec : x < denseRayPt hB a b m₀ := Nat.find_spec hex
  have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ not_lt.mpr hax (by simpa [h0, denseRayPt_zero] using hm₀_spec)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
  have hk_lt : k < Nat.find hex := by change k < m₀; omega
  rw [hk] at hm₀_spec
  refine ⟨k, not_lt.mp (Nat.find_min hex hk_lt), hm₀_spec⟩

private noncomputable def denseMid' {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    (p q : ℝ) (n : ℕ) : ℝ :=
  if p < bEnum n ∧ bEnum n < q then bEnum n else pickDenseBetween hB p q

private lemma denseMid'_mem {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ) (hb : ∀ n, bEnum n ∈ B)
    {p q : ℝ} (hpq : p < q) (n : ℕ) :
    denseMid' hB bEnum p q n ∈ B ∧
      p < denseMid' hB bEnum p q n ∧ denseMid' hB bEnum p q n < q := by
  unfold denseMid'
  split_ifs with h
  · exact ⟨hb n, h.1, h.2⟩
  · exact pickDenseBetween_spec hB hpq

private lemma denseMid'_mem_Ioo {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    {p q : ℝ} (hpq : p < q) (n : ℕ) :
    p < denseMid' hB bEnum p q n ∧ denseMid' hB bEnum p q n < q := by
  unfold denseMid'
  split_ifs with h
  · exact h
  · exact (pickDenseBetween_spec hB hpq).2

/-- Countable partition of `[p, q)` into half-open intervals `[u_k, v_k)` (`k : ℕ`) with
endpoints in `B`, left-most interval `[p, r_1)` pinned at `p`, and each subinterval of length
`≤ (q - p) / 2`. -/
private noncomputable def denseSubIvl {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    (p q : ℝ) (n : ℕ) : ℕ → ℝ × ℝ
  | 0 => (p, denseRayPt hB p (denseMid' hB bEnum p q n) 1)
  | k + 1 =>
    if k % 2 = 0 then
      (denseRayPt hB p (denseMid' hB bEnum p q n) (k / 2 + 1),
        denseRayPt hB p (denseMid' hB bEnum p q n) (k / 2 + 2))
    else
      (denseRayPt hB (denseMid' hB bEnum p q n) q (k / 2),
        denseRayPt hB (denseMid' hB bEnum p q n) q (k / 2 + 1))

private lemma denseSubIvl_mem {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ) (hb : ∀ n, bEnum n ∈ B)
    {p q : ℝ} (hp : p ∈ B) (hpq : p < q) (n k : ℕ) :
    (denseSubIvl hB bEnum p q n k).1 ∈ B ∧ (denseSubIvl hB bEnum p q n k).2 ∈ B := by
  obtain ⟨hmB, hpm, hmq⟩ := denseMid'_mem hB bEnum hb hpq n
  cases k with
  | zero => exact ⟨hp, denseRayPt_mem hB hp hpm 1⟩
  | succ k =>
    dsimp only [denseSubIvl]
    split_ifs
    · exact ⟨denseRayPt_mem hB hp hpm _, denseRayPt_mem hB hp hpm _⟩
    · exact ⟨denseRayPt_mem hB hmB hmq _, denseRayPt_mem hB hmB hmq _⟩

private lemma denseSubIvl_bounds {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    {p q : ℝ} (hpq : p < q) (n k : ℕ) :
    p ≤ (denseSubIvl hB bEnum p q n k).1 ∧
      (denseSubIvl hB bEnum p q n k).1 < (denseSubIvl hB bEnum p q n k).2 ∧
      (denseSubIvl hB bEnum p q n k).2 < q ∧
      (denseSubIvl hB bEnum p q n k).2 - (denseSubIvl hB bEnum p q n k).1 ≤ (q - p) / 2 := by
  obtain ⟨hpm, hmq⟩ := denseMid'_mem_Ioo hB bEnum hpq n
  cases k with
  | zero =>
    dsimp only [denseSubIvl]
    have hb0 := denseRayPt_bounds hB hpm 0
    have hb1 := denseRayPt_bounds hB hpm 1
    rw [denseRayPt_zero] at hb0
    exact ⟨le_rfl, sub_pos.mp hb0.2.2.1, hb1.2.1.trans hmq, by linarith [hb0.2.2.2.1]⟩
  | succ k =>
    dsimp only [denseSubIvl]
    split_ifs
    · have hb1 := denseRayPt_bounds hB hpm (k / 2 + 1)
      have hb2 := denseRayPt_bounds hB hpm (k / 2 + 2)
      exact ⟨hb1.1, sub_pos.mp hb1.2.2.1, hb2.2.1.trans hmq, by linarith [hb1.2.2.2.1]⟩
    · have hb0 := denseRayPt_bounds hB hmq (k / 2)
      have hb1 := denseRayPt_bounds hB hmq (k / 2 + 1)
      exact ⟨hpm.le.trans hb0.1, sub_pos.mp hb0.2.2.1, hb1.2.1, by linarith [hb0.2.2.2.1]⟩

private lemma bEnum_notMem_denseSubIvl_Ioo {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    {p q : ℝ} (hpq : p < q) (n k : ℕ) :
    bEnum n ∉ Ioo (denseSubIvl hB bEnum p q n k).1 (denseSubIvl hB bEnum p q n k).2 := by
  rintro ⟨hlo, hhi⟩
  have h_in : p < bEnum n ∧ bEnum n < q :=
    ⟨(denseSubIvl_bounds hB bEnum hpq n k).1.trans_lt hlo,
      hhi.trans (denseSubIvl_bounds hB bEnum hpq n k).2.2.1⟩
  have hmid : bEnum n = denseMid' hB bEnum p q n := by
    simp only [denseMid', h_in, and_self, ↓reduceIte]
  obtain ⟨hpm, hmq⟩ := denseMid'_mem_Ioo hB bEnum hpq n
  rw [hmid] at hlo hhi
  cases k with
  | zero =>
    dsimp only [denseSubIvl] at hhi
    have hb1 := denseRayPt_bounds hB hpm 1
    linarith [hb1.2.1]
  | succ k =>
    dsimp only [denseSubIvl] at hlo hhi
    split_ifs at hlo hhi <;> dsimp only at hlo hhi
    · have hb2 := denseRayPt_bounds hB hpm (k / 2 + 2)
      linarith [hb2.2.1]
    · have hb0 := denseRayPt_bounds hB hmq (k / 2)
      linarith [hb0.1]

private lemma denseSubIvl_pairwiseDisjoint {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    {p q : ℝ} (hpq : p < q) (n : ℕ) :
    Pairwise (Disjoint on fun k ↦
      Ico (denseSubIvl hB bEnum p q n k).1 (denseSubIvl hB bEnum p q n k).2) := by
  obtain ⟨hpm, hmq⟩ := denseMid'_mem_Ioo hB bEnum hpq n
  have hleft_mono : Monotone (denseRayPt hB p (denseMid' hB bEnum p q n)) :=
    monotone_nat_of_le_succ fun m ↦ (sub_pos.mp (denseRayPt_bounds hB hpm m).2.2.1).le
  have hright_mono : Monotone (denseRayPt hB (denseMid' hB bEnum p q n) q) :=
    monotone_nat_of_le_succ fun m ↦ (sub_pos.mp (denseRayPt_bounds hB hmq m).2.2.1).le
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm ((lt_or_gt_of_ne hij).resolve_left hlt)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  cases i with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    dsimp only [denseSubIvl] at hxi hxj
    simp only [mem_Ico] at hxi hxj
    split_ifs at hxj <;> dsimp only at hxj
    · have hle : denseRayPt hB p (denseMid' hB bEnum p q n) 1 ≤
          denseRayPt hB p (denseMid' hB bEnum p q n) (k / 2 + 1) :=
        hleft_mono (Nat.le_add_left 1 (k / 2))
      linarith [hxi.2, hxj.1]
    · have hle : denseMid' hB bEnum p q n ≤ denseRayPt hB _ q (k / 2) :=
        (denseRayPt_bounds hB hmq (k / 2)).1
      have hr1 : denseRayPt hB p _ 1 < denseMid' hB bEnum p q n :=
        (denseRayPt_bounds hB hpm 1).2.1
      linarith [hxi.2, hxj.1]
  | succ i' =>
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    dsimp only [denseSubIvl] at hxi hxj
    simp only [mem_Ico] at hxi hxj
    split_ifs at hxi hxj with hi2 hj2 hj2 <;> dsimp only at hxi hxj
    · have hne : i' / 2 ≠ j' / 2 := by omega
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hle : denseRayPt hB p (denseMid' hB bEnum p q n) (i' / 2 + 2) ≤
            denseRayPt hB p (denseMid' hB bEnum p q n) (j' / 2 + 1) :=
          hleft_mono (by omega)
        linarith [hxi.2, hxj.1]
      · have hle : denseRayPt hB p (denseMid' hB bEnum p q n) (j' / 2 + 2) ≤
            denseRayPt hB p (denseMid' hB bEnum p q n) (i' / 2 + 1) :=
          hleft_mono (by omega)
        linarith [hxi.1, hxj.2]
    · have h1 : denseRayPt hB p _ (i' / 2 + 2) < denseMid' hB bEnum p q n :=
        (denseRayPt_bounds hB hpm (i' / 2 + 2)).2.1
      have h2 : denseMid' hB bEnum p q n ≤ denseRayPt hB _ q (j' / 2) :=
        (denseRayPt_bounds hB hmq (j' / 2)).1
      linarith [hxi.2, hxj.1]
    · have h1 : denseRayPt hB p _ (j' / 2 + 2) < denseMid' hB bEnum p q n :=
        (denseRayPt_bounds hB hpm (j' / 2 + 2)).2.1
      have h2 : denseMid' hB bEnum p q n ≤ denseRayPt hB _ q (i' / 2) :=
        (denseRayPt_bounds hB hmq (i' / 2)).1
      linarith [hxi.1, hxj.2]
    · have hne : i' / 2 ≠ j' / 2 := by omega
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hle : denseRayPt hB _ q (i' / 2 + 1) ≤ denseRayPt hB _ q (j' / 2) :=
          hright_mono (by omega)
        linarith [hxi.2, hxj.1]
      · have hle : denseRayPt hB _ q (j' / 2 + 1) ≤ denseRayPt hB _ q (i' / 2) :=
          hright_mono (by omega)
        linarith [hxi.1, hxj.2]

private lemma exists_denseSubIvl_Ico {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    {p q : ℝ} (hpq : p < q) (n : ℕ) {x : ℝ} (hpx : p ≤ x) (hxq : x < q) :
    ∃ k : ℕ, (denseSubIvl hB bEnum p q n k).1 ≤ x ∧
      x < (denseSubIvl hB bEnum p q n k).2 := by
  obtain ⟨hpm, hmq⟩ := denseMid'_mem_Ioo hB bEnum hpq n
  rcases lt_or_ge x (denseMid' hB bEnum p q n) with hlt | hge
  · obtain ⟨m, hm1, hm2⟩ := exists_denseRayPt_Ico hB hpm hpx hlt
    cases m with
    | zero =>
      rw [denseRayPt_zero] at hm1
      exact ⟨0, hm1, hm2⟩
    | succ j =>
      refine ⟨2 * j + 1, ?_, ?_⟩
      · simp only [denseSubIvl, show (2 * j) % 2 = 0 by omega, ↓reduceIte,
          show (2 * j) / 2 = j by omega]
        exact hm1
      · simp only [denseSubIvl, show (2 * j) % 2 = 0 by omega, ↓reduceIte,
          show (2 * j) / 2 = j by omega]
        exact hm2
  · obtain ⟨j, hj1, hj2⟩ := exists_denseRayPt_Ico hB hmq hge hxq
    refine ⟨2 * j + 2, ?_, ?_⟩
    · simp only [denseSubIvl, show ¬ (2 * j + 1) % 2 = 0 by omega, ↓reduceIte,
        show (2 * j + 1) / 2 = j by omega]
      exact hj1
    · simp only [denseSubIvl, show ¬ (2 * j + 1) % 2 = 0 by omega, ↓reduceIte,
        show (2 * j + 1) / 2 = j by omega]
      exact hj2

private noncomputable def denseTopPos {B : Set ℝ} (hB : Dense B) : ℕ → ℝ
  | 0 => hB.nonempty.choose
  | k + 1 =>
    let lo := max (denseTopPos hB k + 1) ((k + 1 : ℕ) : ℝ)
    pickDenseBetween hB lo (lo + 1)

private noncomputable def denseTopNeg {B : Set ℝ} (hB : Dense B) : ℕ → ℝ
  | 0 => denseTopPos hB 0
  | k + 1 =>
    let hi := min (denseTopNeg hB k - 1) (-((k + 1 : ℕ) : ℝ))
    pickDenseBetween hB (hi - 1) hi

private noncomputable def denseTopGrid {B : Set ℝ} (hB : Dense B) : ℤ → ℝ
  | Int.ofNat k => denseTopPos hB k
  | Int.negSucc k => denseTopNeg hB (k + 1)

private lemma denseTopPos_mem {B : Set ℝ} (hB : Dense B) (k : ℕ) :
    denseTopPos hB k ∈ B := by
  induction k with
  | zero => exact hB.nonempty.choose_spec
  | succ k _ => exact (pickDenseBetween_spec hB (by linarith)).1

private lemma denseTopNeg_mem {B : Set ℝ} (hB : Dense B) (k : ℕ) :
    denseTopNeg hB k ∈ B := by
  induction k with
  | zero => exact denseTopPos_mem hB 0
  | succ k _ => exact (pickDenseBetween_spec hB (by linarith)).1

private lemma denseTopGrid_mem {B : Set ℝ} (hB : Dense B) (z : ℤ) :
    denseTopGrid hB z ∈ B := by
  cases z with
  | ofNat k => exact denseTopPos_mem hB k
  | negSucc k => exact denseTopNeg_mem hB (k + 1)

private lemma denseTopPos_step {B : Set ℝ} (hB : Dense B) (k : ℕ) :
    1 ≤ denseTopPos hB (k + 1) - denseTopPos hB k ∧
      ((k + 1 : ℕ) : ℝ) ≤ denseTopPos hB (k + 1) := by
  dsimp only [denseTopPos]
  set lo := max (denseTopPos hB k + 1) ((k + 1 : ℕ) : ℝ)
  have hspec := (pickDenseBetween_spec hB (show lo < lo + 1 by linarith)).2.1
  have hmax1 : denseTopPos hB k + 1 ≤ lo := le_max_left _ _
  have hmax2 : ((k + 1 : ℕ) : ℝ) ≤ lo := le_max_right _ _
  exact ⟨by linarith, by linarith⟩

private lemma denseTopNeg_step {B : Set ℝ} (hB : Dense B) (k : ℕ) :
    1 ≤ denseTopNeg hB k - denseTopNeg hB (k + 1) ∧
      denseTopNeg hB (k + 1) ≤ -((k + 1 : ℕ) : ℝ) := by
  dsimp only [denseTopNeg]
  set hi := min (denseTopNeg hB k - 1) (-((k + 1 : ℕ) : ℝ))
  have hspec := (pickDenseBetween_spec hB (show hi - 1 < hi by linarith)).2.2
  have hmin1 : hi ≤ denseTopNeg hB k - 1 := min_le_left _ _
  have hmin2 : hi ≤ -((k + 1 : ℕ) : ℝ) := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

private lemma denseTopGrid_step {B : Set ℝ} (hB : Dense B) (z : ℤ) :
    1 ≤ denseTopGrid hB (z + 1) - denseTopGrid hB z := by
  cases z with
  | ofNat k => exact (denseTopPos_step hB k).1
  | negSucc k =>
    cases k with
    | zero => exact (denseTopNeg_step hB 0).1
    | succ k => exact (denseTopNeg_step hB (k + 1)).1

private lemma strictMono_denseTopGrid {B : Set ℝ} (hB : Dense B) :
    StrictMono (denseTopGrid hB) :=
  strictMono_int_of_lt_succ fun z ↦ by linarith [denseTopGrid_step hB z]

private lemma exists_denseTopGrid_Ico {B : Set ℝ} (hB : Dense B) (x : ℝ) :
    ∃ z : ℤ, denseTopGrid hB z ≤ x ∧ x < denseTopGrid hB (z + 1) := by
  have hub : ∃ k : ℕ, x < denseTopPos hB (k + 1) := by
    obtain ⟨k, hk⟩ := exists_nat_gt x
    exact ⟨k, hk.trans_le ((by exact_mod_cast (Nat.le_succ k) : (k : ℝ) ≤ (k + 1 : ℕ)).trans
      (denseTopPos_step hB k).2)⟩
  have hlb : ∃ k : ℕ, denseTopNeg hB (k + 1) ≤ x := by
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)
    refine ⟨k, (denseTopNeg_step hB k).2.trans ?_⟩
    push_cast
    linarith
  classical
  rcases le_or_gt (denseTopGrid hB 0) x with h0 | h0
  · have hk₀ : x < denseTopPos hB (Nat.find hub + 1) := Nat.find_spec hub
    refine ⟨Int.ofNat (Nat.find hub), ?_, hk₀⟩
    cases hk₀_eq : Nat.find hub with
    | zero => exact h0
    | succ j =>
      exact not_lt.mp (Nat.find_min hub (by omega))
  · have hk₀ : denseTopNeg hB (Nat.find hlb + 1) ≤ x := Nat.find_spec hlb
    refine ⟨Int.negSucc (Nat.find hlb), hk₀, ?_⟩
    cases hk₀_eq : Nat.find hlb with
    | zero => exact h0
    | succ j =>
      exact not_le.mp (Nat.find_min hlb (by omega))

private noncomputable def hattoriBaireIvl {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    (s : ℕ → ℕ) : ℕ → {pq : ℝ × ℝ // pq.1 < pq.2}
  | 0 =>
    let z := Equiv.intEquivNat.symm (s 0)
    ⟨(denseTopGrid hB z, denseTopGrid hB (z + 1)), by linarith [denseTopGrid_step hB z]⟩
  | n + 1 =>
    let cur := hattoriBaireIvl hB bEnum s n
    let ivl := denseSubIvl hB bEnum cur.1.1 cur.1.2 n (s (n + 1))
    ⟨ivl, (denseSubIvl_bounds hB bEnum cur.2 n (s (n + 1))).2.1⟩

private lemma hattoriBaireIvl_eq_of_eq_upto {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    {s t : ℕ → ℕ} {m : ℕ} (h : ∀ i ≤ m, s i = t i) :
    hattoriBaireIvl hB bEnum s m = hattoriBaireIvl hB bEnum t m := by
  induction m with
  | zero => simp [hattoriBaireIvl, h 0 le_rfl]
  | succ n ih =>
    have ihn := ih fun i hi ↦ h i (Nat.le_succ_of_le hi)
    have hsn := h (n + 1) le_rfl
    simp only [hattoriBaireIvl, ihn, hsn]

private lemma hattoriBaireIvl_mem {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ) (hb : ∀ n, bEnum n ∈ B)
    (s : ℕ → ℕ) (m : ℕ) :
    (hattoriBaireIvl hB bEnum s m).1.1 ∈ B ∧ (hattoriBaireIvl hB bEnum s m).1.2 ∈ B := by
  induction m with
  | zero => exact ⟨denseTopGrid_mem hB _, denseTopGrid_mem hB _⟩
  | succ n ih =>
    exact denseSubIvl_mem hB bEnum hb ih.1 (hattoriBaireIvl hB bEnum s n).2 n (s (n + 1))

private lemma hattoriBaireIvl_nest {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    (s : ℕ → ℕ) (n : ℕ) :
    (hattoriBaireIvl hB bEnum s n).1.1 ≤ (hattoriBaireIvl hB bEnum s (n + 1)).1.1 ∧
      (hattoriBaireIvl hB bEnum s (n + 1)).1.2 < (hattoriBaireIvl hB bEnum s n).1.2 := by
  have hb := denseSubIvl_bounds hB bEnum (hattoriBaireIvl hB bEnum s n).2 n (s (n + 1))
  exact ⟨hb.1, hb.2.2.1⟩

private lemma hattoriBaireIvl_diam_le {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    (s : ℕ → ℕ) (m : ℕ) :
    (hattoriBaireIvl hB bEnum s m).1.2 - (hattoriBaireIvl hB bEnum s m).1.1 ≤
      ((hattoriBaireIvl hB bEnum s 0).1.2 - (hattoriBaireIvl hB bEnum s 0).1.1) *
        (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hb := (denseSubIvl_bounds hB bEnum (hattoriBaireIvl hB bEnum s n).2 n (s (n + 1))).2.2.2
    change (denseSubIvl _ _ _ _ n (s (n + 1))).2 -
      (denseSubIvl _ _ _ _ n (s (n + 1))).1 ≤ _
    rw [pow_succ]
    linarith

private lemma mono_hattoriBaireIvl_fst {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    (s : ℕ → ℕ) : Monotone (fun m ↦ (hattoriBaireIvl hB bEnum s m).1.1) :=
  monotone_nat_of_le_succ fun n ↦ (hattoriBaireIvl_nest hB bEnum s n).1

private lemma anti_hattoriBaireIvl_snd {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    (s : ℕ → ℕ) : Antitone (fun m ↦ (hattoriBaireIvl hB bEnum s m).1.2) :=
  antitone_nat_of_succ_le fun n ↦ (hattoriBaireIvl_nest hB bEnum s n).2.le

private lemma hattoriBaireIvl_fst_lt_snd {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    (s : ℕ → ℕ) (j k : ℕ) :
    (hattoriBaireIvl hB bEnum s j).1.1 < (hattoriBaireIvl hB bEnum s k).1.2 := by
  rcases le_total j k with hjk | hkj
  · exact ((mono_hattoriBaireIvl_fst hB bEnum s) hjk).trans_lt (hattoriBaireIvl hB bEnum s k).2
  · exact ((hattoriBaireIvl hB bEnum s j).2).trans_le ((anti_hattoriBaireIvl_snd hB bEnum s) hkj)

private noncomputable def hattoriBaireVal {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    (s : ℕ → ℕ) : ℝ :=
  ⨆ m : ℕ, (hattoriBaireIvl hB bEnum s m).1.1

private lemma hattoriBaireVal_mem_Ico {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    (s : ℕ → ℕ) (m : ℕ) :
    (hattoriBaireIvl hB bEnum s m).1.1 ≤ hattoriBaireVal hB bEnum s ∧
      hattoriBaireVal hB bEnum s < (hattoriBaireIvl hB bEnum s m).1.2 := by
  have hbdd : BddAbove (range fun k : ℕ ↦ (hattoriBaireIvl hB bEnum s k).1.1) :=
    ⟨(hattoriBaireIvl hB bEnum s 0).1.2, by
      rintro _ ⟨k, rfl⟩; exact (hattoriBaireIvl_fst_lt_snd hB bEnum s k 0).le⟩
  refine ⟨le_ciSup hbdd m, ?_⟩
  have hsup_le : hattoriBaireVal hB bEnum s ≤ (hattoriBaireIvl hB bEnum s (m + 1)).1.2 :=
    ciSup_le fun j ↦ (hattoriBaireIvl_fst_lt_snd hB bEnum s j (m + 1)).le
  exact hsup_le.trans_lt (hattoriBaireIvl_nest hB bEnum s m).2

private lemma hattoriBaireVal_eq_fst_of_notMem {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    (hb : B = Set.range bEnum) (s : ℕ → ℕ) (hs : hattoriBaireVal hB bEnum s ∈ B) :
    ∃ N : ℕ, ∀ m ≥ N, (hattoriBaireIvl hB bEnum s m).1.1 = hattoriBaireVal hB bEnum s := by
  have hs' : hattoriBaireVal hB bEnum s ∈ Set.range bEnum := hb ▸ hs
  obtain ⟨n, hn⟩ := hs'
  refine ⟨n + 1, fun m hm ↦ ?_⟩
  have hmem_m := hattoriBaireVal_mem_Ico hB bEnum s m
  have h_not_Ioo : hattoriBaireVal hB bEnum s ∉
      Ioo (hattoriBaireIvl hB bEnum s (n + 1)).1.1 (hattoriBaireIvl hB bEnum s (n + 1)).1.2 := by
    rw [← hn]
    exact bEnum_notMem_denseSubIvl_Ioo hB bEnum (hattoriBaireIvl hB bEnum s n).2 n (s (n + 1))
  have h_le_n1 : hattoriBaireVal hB bEnum s ≤ (hattoriBaireIvl hB bEnum s (n + 1)).1.1 := by
    by_contra hgt
    exact h_not_Ioo ⟨not_le.mp hgt, (hattoriBaireVal_mem_Ico hB bEnum s (n + 1)).2⟩
  exact le_antisymm hmem_m.1 (h_le_n1.trans (mono_hattoriBaireIvl_fst hB bEnum s hm))

private lemma eq_upto_of_hattoriBaireVal_mem_Ico {B : Set ℝ} (hB : Dense B) (bEnum : ℕ → ℝ)
    {s t : ℕ → ℕ} {m : ℕ}
    (hlo : (hattoriBaireIvl hB bEnum s m).1.1 ≤ hattoriBaireVal hB bEnum t)
    (hhi : hattoriBaireVal hB bEnum t < (hattoriBaireIvl hB bEnum s m).1.2) :
    ∀ i ≤ m, t i = s i := by
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    have ht0 := hattoriBaireVal_mem_Ico hB bEnum t 0
    simp only [hattoriBaireIvl] at hlo hhi ht0
    have hmono := strictMono_denseTopGrid hB
    have hlt1 : Equiv.intEquivNat.symm (s 0) < Equiv.intEquivNat.symm (t 0) + 1 :=
      hmono.lt_iff_lt.mp (hlo.trans_lt ht0.2)
    have hlt2 : Equiv.intEquivNat.symm (t 0) < Equiv.intEquivNat.symm (s 0) + 1 :=
      hmono.lt_iff_lt.mp (ht0.1.trans_lt hhi)
    exact Equiv.intEquivNat.symm.injective (by omega)
  | succ n ih =>
    have hlo_n := (hattoriBaireIvl_nest hB bEnum s n).1.trans hlo
    have hhi_n := hhi.trans (hattoriBaireIvl_nest hB bEnum s n).2
    intro i hi
    rcases Nat.of_le_succ hi with hin | rfl
    · exact ih hlo_n hhi_n i hin
    · have hivl_eq := hattoriBaireIvl_eq_of_eq_upto hB bEnum fun j hj ↦ ih hlo_n hhi_n j hj
      have ht_succ := hattoriBaireVal_mem_Ico hB bEnum t (n + 1)
      have hlo' : (denseSubIvl hB bEnum (hattoriBaireIvl hB bEnum t n).1.1
          (hattoriBaireIvl hB bEnum t n).1.2 n (s (n + 1))).1 ≤
          hattoriBaireVal hB bEnum t := by
        simpa only [hattoriBaireIvl, hivl_eq] using hlo
      have hhi' : hattoriBaireVal hB bEnum t <
          (denseSubIvl hB bEnum (hattoriBaireIvl hB bEnum t n).1.1
            (hattoriBaireIvl hB bEnum t n).1.2 n (s (n + 1))).2 := by
        simpa only [hattoriBaireIvl, hivl_eq] using hhi
      by_contra hne
      have hdisj := denseSubIvl_pairwiseDisjoint hB bEnum
        (hattoriBaireIvl hB bEnum t n).2 n hne
      exact Set.disjoint_left.mp hdisj ⟨ht_succ.1, ht_succ.2⟩ ⟨hlo', hhi'⟩

private lemma nonempty_homeomorph_nat_nat_hattoriSpace {A : Set ℝ}
    (hDense : Dense (Set.univ \ A)) (hCnt : (Set.univ \ A).Countable) :
    Nonempty ((ℕ → ℕ) ≃ₜ HattoriSpace A) := by
  classical
  let B : Set ℝ := Set.univ \ A
  have hB_ne : B.Nonempty := hDense.nonempty
  obtain ⟨bEnum, hbEnum_eq⟩ := hCnt.exists_eq_range hB_ne
  have hbEnum_mem : ∀ n, bEnum n ∈ B := fun n ↦ by
    change bEnum n ∈ Set.univ \ A
    rw [hbEnum_eq]
    exact Set.mem_range_self n
  let φ : (ℕ → ℕ) → HattoriSpace A := fun s ↦ ofReal (hattoriBaireVal hDense bEnum s)
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [continuousAt_def]
    intro U hU
    by_cases hsA : (φ s).toReal ∈ A
    · obtain ⟨ε, hε, hball⟩ := (hasBasis_nhds_of_mem hsA).mem_iff.mp hU
      have hdiam0 : 0 < (hattoriBaireIvl hDense bEnum s 0).1.2 -
          (hattoriBaireIvl hDense bEnum s 0).1.1 :=
        sub_pos.mpr (hattoriBaireIvl hDense bEnum s 0).2
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hdiam0) (one_half_lt_one (α := ℝ))
      filter_upwards [(PiNat.isOpen_cylinder _ s (m + 1)).mem_nhds
        (PiNat.self_mem_cylinder s (m + 1))] with t hcyl
      have hivl := hattoriBaireIvl_eq_of_eq_upto hDense bEnum fun i hi ↦
        PiNat.mem_cylinder_iff.mp hcyl i (Nat.lt_succ_of_le hi)
      have hs_mem := hattoriBaireVal_mem_Ico hDense bEnum s m
      have ht_mem := hivl ▸ hattoriBaireVal_mem_Ico hDense bEnum t m
      have hdiam := hattoriBaireIvl_diam_le hDense bEnum s m
      have h1 : ((hattoriBaireIvl hDense bEnum s 0).1.2 -
          (hattoriBaireIvl hDense bEnum s 0).1.1) * (1 / 2 : ℝ) ^ m < ε := by
        rw [mul_comm]; exact (lt_div_iff₀ hdiam0).mp hm
      refine hball ⟨?_, ?_⟩
      · change (φ s).toReal - ε < (φ t).toReal; dsimp [φ]; linarith [hs_mem.2, ht_mem.1]
      · change (φ t).toReal < (φ s).toReal + ε; dsimp [φ]; linarith [hs_mem.1, ht_mem.2]
    · obtain ⟨ε, hε, hball⟩ := (hasBasis_nhds_of_notMem hsA).mem_iff.mp hU
      obtain ⟨N, hN⟩ := hattoriBaireVal_eq_fst_of_notMem hDense bEnum hbEnum_eq s ⟨trivial, hsA⟩
      have hdiam0 : 0 < (hattoriBaireIvl hDense bEnum s 0).1.2 -
          (hattoriBaireIvl hDense bEnum s 0).1.1 :=
        sub_pos.mpr (hattoriBaireIvl hDense bEnum s 0).2
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hdiam0) (one_half_lt_one (α := ℝ))
      let M := max m N
      filter_upwards [(PiNat.isOpen_cylinder _ s (M + 1)).mem_nhds
        (PiNat.self_mem_cylinder s (M + 1))] with t hcyl
      have hivl := hattoriBaireIvl_eq_of_eq_upto hDense bEnum fun i hi ↦
        PiNat.mem_cylinder_iff.mp hcyl i (Nat.lt_succ_of_le hi)
      have hs_fst : (hattoriBaireIvl hDense bEnum s M).1.1 = hattoriBaireVal hDense bEnum s :=
        hN M (le_max_right m N)
      have ht_mem := hivl ▸ hattoriBaireVal_mem_Ico hDense bEnum t M
      have hdiam := hattoriBaireIvl_diam_le hDense bEnum s M
      have hpow_le : (1 / 2 : ℝ) ^ M ≤ (1 / 2) ^ m :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left m N)
      have hmul : ((hattoriBaireIvl hDense bEnum s 0).1.2 -
          (hattoriBaireIvl hDense bEnum s 0).1.1) * (1 / 2 : ℝ) ^ M ≤
          ((hattoriBaireIvl hDense bEnum s 0).1.2 -
            (hattoriBaireIvl hDense bEnum s 0).1.1) * (1 / 2) ^ m :=
        mul_le_mul_of_nonneg_left hpow_le hdiam0.le
      have h1 : ((hattoriBaireIvl hDense bEnum s 0).1.2 -
          (hattoriBaireIvl hDense bEnum s 0).1.1) * (1 / 2 : ℝ) ^ m < ε := by
        rw [mul_comm]; exact (lt_div_iff₀ hdiam0).mp hm
      refine hball ⟨?_, ?_⟩
      · change (φ s).toReal ≤ (φ t).toReal; dsimp [φ]; linarith [ht_mem.1, hs_fst]
      · change (φ t).toReal < (φ s).toReal + ε; dsimp [φ]; linarith [ht_mem.2, hs_fst]
  have hφ_inj : Injective φ := by
    intro s t hst
    ext m
    have hm := hattoriBaireVal_mem_Ico hDense bEnum t m
    have heq : hattoriBaireVal hDense bEnum s = hattoriBaireVal hDense bEnum t :=
      congrArg toReal hst
    rw [← heq] at hm
    exact eq_upto_of_hattoriBaireVal_mem_Ico hDense bEnum hm.1 hm.2 m le_rfl
  have hφ_surj : Surjective φ := by
    intro x
    let z₀ : ℤ := (exists_denseTopGrid_Ico hDense x.toReal).choose
    have hz₀ := (exists_denseTopGrid_Ico hDense x.toReal).choose_spec
    let step : ℕ → {pq : ℝ × ℝ // pq.1 < pq.2 ∧ pq.1 ≤ x.toReal ∧ x.toReal < pq.2} :=
      Nat.rec ⟨(denseTopGrid hDense z₀, denseTopGrid hDense (z₀ + 1)),
        by linarith [denseTopGrid_step hDense z₀], hz₀.1, hz₀.2⟩ fun n cur ↦
        let hex := exists_denseSubIvl_Ico hDense bEnum cur.2.1 n cur.2.2.1 cur.2.2.2
        ⟨denseSubIvl hDense bEnum cur.1.1 cur.1.2 n hex.choose,
          (denseSubIvl_bounds hDense bEnum cur.2.1 n hex.choose).2.1,
          hex.choose_spec.1, hex.choose_spec.2⟩
    let s : ℕ → ℕ := fun
      | 0 => Equiv.intEquivNat z₀
      | n + 1 => (exists_denseSubIvl_Ico hDense bEnum (step n).2.1 n
          (step n).2.2.1 (step n).2.2.2).choose
    have hstep_eq : ∀ m, hattoriBaireIvl hDense bEnum s m = ⟨(step m).1, (step m).2.1⟩ := by
      intro m
      induction m with
      | zero => simp [hattoriBaireIvl, s, step]
      | succ n ih =>
        ext <;> simp [hattoriBaireIvl, s, step, ih]
    refine ⟨s, HattoriSpace.ext ?_⟩
    dsimp [φ]
    by_contra hne
    have hdiam0 : 0 < (hattoriBaireIvl hDense bEnum s 0).1.2 -
        (hattoriBaireIvl hDense bEnum s 0).1.1 :=
      sub_pos.mpr (hattoriBaireIvl hDense bEnum s 0).2
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
      (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hdiam0) (one_half_lt_one (α := ℝ))
    have hs_m := hattoriBaireVal_mem_Ico hDense bEnum s m
    have hx_m : (step m).1.1 ≤ x.toReal ∧ x.toReal < (step m).1.2 := (step m).2.2
    have hfst : (step m).1.1 = (hattoriBaireIvl hDense bEnum s m).1.1 :=
      congrArg (fun p : {pq : ℝ × ℝ // pq.1 < pq.2} ↦ p.1.1) (hstep_eq m).symm
    have hsnd : (step m).1.2 = (hattoriBaireIvl hDense bEnum s m).1.2 :=
      congrArg (fun p : {pq : ℝ × ℝ // pq.1 < pq.2} ↦ p.1.2) (hstep_eq m).symm
    rw [hfst, hsnd] at hx_m
    have hdiam := hattoriBaireIvl_diam_le hDense bEnum s m
    have h1 : ((hattoriBaireIvl hDense bEnum s 0).1.2 -
        (hattoriBaireIvl hDense bEnum s 0).1.1) * (1 / 2 : ℝ) ^ m <
        |hattoriBaireVal hDense bEnum s - x.toReal| := by
      rw [mul_comm]; exact (lt_div_iff₀ hdiam0).mp hm
    exact lt_irrefl _ ((abs_lt.mpr ⟨by linarith, by linarith⟩).trans h1)
  have hφ_open : IsOpenMap φ := by
    intro U hU
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨s, hsU, rfl⟩
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hU s hsU
    let m : ℕ := I.sup id
    refine ⟨Ico (ofReal (hattoriBaireIvl hDense bEnum s m).1.1)
      (ofReal (hattoriBaireIvl hDense bEnum s m).1.2), ?_,
      isOpen_Ico_of_notMem (hattoriBaireIvl_mem hDense bEnum hbEnum_mem s m).1.2,
      hattoriBaireVal_mem_Ico hDense bEnum s m⟩
    intro z hz
    obtain ⟨t, rfl⟩ := hφ_surj z
    have hts := eq_upto_of_hattoriBaireVal_mem_Ico hDense bEnum hz.1 hz.2
    exact ⟨t, hIu fun i hi ↦ hts i (Finset.le_sup (f := id) hi) ▸ (hu i hi).2, rfl⟩
  exact ⟨(Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).toHomeomorphOfContinuousOpen hφ_cont hφ_open⟩

end BairePartition

/-! ### Proposition 3.4 and Corollary 3.5 -/

/-- **Proposition 3.4** (`\cite[Proposition 3.6]{BS}`): `HattoriSpace A` is homeomorphic to the
space `{x : ℝ // Irrational x}` of irrational real numbers if and only if $\mathbb{R} \setminus A$
is dense in $\mathbb{R}$ and countable. -/
theorem nonempty_homeomorph_irrational_iff {A : Set ℝ} :
    Nonempty (HattoriSpace A ≃ₜ {x : ℝ // Irrational x}) ↔
      Dense (Set.univ \ A) ∧ (Set.univ \ A).Countable := by
  constructor
  · rintro ⟨h⟩
    obtain ⟨eIrr⟩ := nonempty_homeomorph_irrational_nat_nat
    let ePi : HattoriSpace A ≃ₜ (ℕ → ℕ) := h.trans eIrr
    have hTot : TotallyDisconnectedSpace (HattoriSpace A) :=
      ⟨fun s _ hs ↦ ePi.injective.subsingleton_image_iff.mp
        (isTotallyDisconnected_of_totallyDisconnectedSpace (ePi '' s) _ Set.Subset.rfl
          (hs.image ePi ePi.continuous.continuousOn))⟩
    have hDense : Dense (Set.univ \ A) := by
      rw [dense_iff_inter_open]
      intro U hU hUne
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      obtain ⟨x₀, hx₀⟩ := hUne
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
      have hsubA : Ioo (x₀ - ε) (x₀ + ε) ⊆ A := by
        intro r hr
        by_contra hrA
        have hrU : r ∈ U := hball (by rwa [Real.ball_eq_Ioo])
        exact Set.eq_empty_iff_forall_notMem.mp hdisj r ⟨hrU, Set.mem_univ _, hrA⟩
      let eSub := subspaceHomeomorphRealOfSubset (A := A) hsubA
      have hcontOn : ContinuousOn (ofReal (A := A)) (Ioo (x₀ - ε) (x₀ + ε)) :=
        continuousOn_iff_continuous_domRestrict.mpr
          (continuous_subtype_val.comp eSub.symm.continuous)
      have hconn_hat : IsPreconnected (ofReal (A := A) '' Ioo (x₀ - ε) (x₀ + ε)) :=
        (isConnected_Ioo (by linarith)).2.image _ hcontOn
      have hsubsing := hTot.isTotallyDisconnected_univ _ (Set.subset_univ _) hconn_hat
      have hx₁ : ofReal (A := A) x₀ ∈ ofReal (A := A) '' Ioo (x₀ - ε) (x₀ + ε) :=
        ⟨x₀, ⟨by linarith, by linarith⟩, rfl⟩
      have hx₂ : ofReal (A := A) (x₀ + ε / 2) ∈ ofReal (A := A) '' Ioo (x₀ - ε) (x₀ + ε) :=
        ⟨x₀ + ε / 2, ⟨by linarith, by linarith⟩, rfl⟩
      have heq := congrArg toReal (hsubsing hx₁ hx₂)
      simp at heq
      linarith
    let B : Set (Set (HattoriSpace A)) :=
      (fun V ↦ h ⁻¹' V) '' TopologicalSpace.countableBasis {x : ℝ // Irrational x}
    have hB_cnt : B.Countable :=
      (TopologicalSpace.countable_countableBasis {x : ℝ // Irrational x}).image _
    have hB_basis : TopologicalSpace.IsTopologicalBasis B :=
      h.isInducing.isTopologicalBasis
        (TopologicalSpace.isBasis_countableBasis {x : ℝ // Irrational x})
    have hchoose : ∀ x ∈ Set.univ \ A, ∃ U ∈ B, ofReal (A := A) x ∈ U ∧
        U ⊆ Ico (ofReal (A := A) x) (ofReal (x + 1)) := by
      intro x hx
      exact hB_basis.mem_nhds_iff.mp ((isOpen_Ico_of_notMem hx.2).mem_nhds
        ⟨le_rfl, ofReal_lt_ofReal.mpr (by linarith)⟩)
    classical
    let f : ↥(Set.univ \ A) → ↥B :=
      fun x ↦ ⟨(hchoose x.1 x.2).choose, (hchoose x.1 x.2).choose_spec.1⟩
    have hf_inj : Injective f := by
      intro x y hxy
      have hU_eq : (f x).1 = (f y).1 := congrArg Subtype.val hxy
      have hxU := (hchoose x.1 x.2).choose_spec.2.1
      have hyU := (hchoose y.1 y.2).choose_spec.2.1
      have hx_sub := (hchoose x.1 x.2).choose_spec.2.2
      have hy_sub := (hchoose y.1 y.2).choose_spec.2.2
      have hxU' : ofReal (A := A) x.1 ∈ (f y).1 := by rwa [← hU_eq]
      have hyU' : ofReal (A := A) y.1 ∈ (f x).1 := by rwa [hU_eq]
      have h1 : y.1 ≤ x.1 := (hy_sub hxU').1
      have h2 : x.1 ≤ y.1 := (hx_sub hyU').1
      exact Subtype.ext (le_antisymm h2 h1)
    have : Countable ↥B := hB_cnt.to_subtype
    exact ⟨hDense, Set.countable_coe_iff.mp hf_inj.countable⟩
  · rintro ⟨hDense, hCnt⟩
    obtain ⟨e1⟩ := nonempty_homeomorph_nat_nat_hattoriSpace hDense hCnt
    obtain ⟨e2⟩ := nonempty_homeomorph_nat_nat_irrational
    exact ⟨e1.symm.trans e2⟩

/-- **Corollary 3.5**: If $\mathbb{R} \setminus A$ is dense in $\mathbb{R}$ and countable, then a
subset $S$ of `HattoriSpace A` is $\sigma$-compact if and only if $S$ is homeomorphic to an
$F_\sigma$-subset (`Descriptive.IsBoldfaceSigma0 2`) of `cantorSet`. -/
theorem isSigmaCompact_iff_exists_isBoldfaceSigma0_two_cantorSet_of_dense_countable_compl
    {A : Set ℝ} (hDense : Dense (Set.univ \ A)) (hCnt : (Set.univ \ A).Countable)
    {S : Set (HattoriSpace A)} :
    IsSigmaCompact S ↔
      ∃ T : Set cantorSet, Descriptive.IsBoldfaceSigma0 2 T ∧ Nonempty (↥S ≃ₜ ↥T) := by
  obtain ⟨h⟩ := nonempty_homeomorph_irrational_iff.mpr ⟨hDense, hCnt⟩
  have himg : IsSigmaCompact S ↔ IsSigmaCompact (h '' S) := by
    rw [isSigmaCompact_iff_isSigmaCompact_univ,
      (h.isEmbedding.comp Topology.IsEmbedding.subtypeVal).isSigmaCompact_iff]
    have heq : ((h ∘ Subtype.val) '' (Set.univ : Set ↥S)) = h '' S := by
      ext y; simp
    rw [heq]
  rw [himg, isSigmaCompact_irrational_iff_exists_isBoldfaceSigma0_two_cantorSet]
  refine exists_congr fun T ↦ and_congr_right fun _ ↦ ?_
  let eST : ↥S ≃ₜ ↥(h '' S) :=
    ((Homeomorph.Set.univ S).symm.trans
      ((h.isEmbedding.comp Topology.IsEmbedding.subtypeVal).homeomorphImage Set.univ)).trans
      (Homeomorph.setCongr (by ext y; simp))
  exact ⟨fun ⟨e⟩ ↦ ⟨eST.trans e⟩, fun ⟨e⟩ ↦ ⟨eST.symm.trans e⟩⟩

end HattoriSpace

end Papers.arxiv_2309_11990
