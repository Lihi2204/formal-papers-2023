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

public import PaperLib.Topology.Order.SorgenfreyLine
public import Papers.arxiv_2309_11990.Defs
public import Papers.arxiv_2309_11990.ScatteredGluing

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Two-Sided Singleton Gluing and Global Tiling for Scattered Hattori Spaces

This module provides two-sided singleton gluing across an isolated point `c ∈ A`
(`goodIco_of_singleton_split`) and global `ℤ`-tiling into a Sorgenfrey homeomorphism
(`homeomorph_sorgenfreyLine_of_forall_goodIco`) for Vitalij A. Chatyrko,
*On $\sigma$-compact Hattori spaces* (`arXiv:2309.11990v1`), Section 3.

## Main declarations

- `Papers.arxiv_2309_11990.HattoriSpace.goodIco_of_singleton_split`: two-sided singleton gluing
  across `c ∈ A ∩ (u, v)`.
- `Papers.arxiv_2309_11990.HattoriSpace.homeomorph_sorgenfreyLine_of_forall_goodIco`:
  constructs `Nonempty (HattoriSpace A ≃ₜ TopologicalSpace.SorgenfreyLine)` from `GoodIco A a b`
  for all `a < b` with `a, b ∉ A`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2309.11990v1`).
- Section 3, supporting singleton and global interval gluing for Proposition 3.2
  (`\cite[Theorem 6]{K}` and `\cite[Theorem 2.8]{BS}`, lines 290–291).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_11990

open Filter Function Set Topology

namespace HattoriSpace

private noncomputable def pickDenseBetween {B : Set ℝ} (hB : Dense B) (x y : ℝ) : ℝ :=
  if h : x < y then (hB.exists_between h).choose else x

private lemma pickDenseBetween_spec {B : Set ℝ} (hB : Dense B) {x y : ℝ} (hxy : x < y) :
    pickDenseBetween hB x y ∈ B ∧ x < pickDenseBetween hB x y ∧ pickDenseBetween hB x y < y := by
  simp only [pickDenseBetween, dite_eq_left hxy]
  exact (hB.exists_between hxy).choose_spec

private noncomputable def leftApproachSeq {B : Set ℝ} (hB : Dense B) (u c : ℝ) : ℕ → ℝ
  | 0 => u
  | n + 1 =>
    let cur := leftApproachSeq hB u c n
    pickDenseBetween hB (cur + (c - cur) / 2) c

private lemma leftApproachSeq_zero {B : Set ℝ} (hB : Dense B) (u c : ℝ) :
    leftApproachSeq hB u c 0 = u := rfl

private lemma leftApproachSeq_succ {B : Set ℝ} (hB : Dense B) (u c : ℝ) (n : ℕ) :
    leftApproachSeq hB u c (n + 1) =
      pickDenseBetween hB (leftApproachSeq hB u c n + (c - leftApproachSeq hB u c n) / 2) c :=
  rfl

private lemma leftApproachSeq_spec {B : Set ℝ} (hB : Dense B) {u c : ℝ} (hu : u ∈ B)
    (huc : u < c) (n : ℕ) :
    leftApproachSeq hB u c n ∈ B ∧
      leftApproachSeq hB u c n < c ∧
      leftApproachSeq hB u c n < leftApproachSeq hB u c (n + 1) ∧
      c - leftApproachSeq hB u c n ≤ (1 / 2 : ℝ) ^ n * (c - u) := by
  induction n with
  | zero =>
    have hlt : u + (c - u) / 2 < c := by linarith
    obtain ⟨_, h1, h2⟩ := pickDenseBetween_spec hB hlt
    rw [leftApproachSeq_zero, leftApproachSeq_succ, leftApproachSeq_zero]
    exact ⟨hu, huc, by linarith, by simp⟩
  | succ k ih =>
    obtain ⟨hkB, hkc, hkk1, hbd⟩ := ih
    have hk1_lt : leftApproachSeq hB u c (k + 1) < c := by
      rw [leftApproachSeq_succ]
      exact (pickDenseBetween_spec hB (by linarith)).2.2
    have hk1_B : leftApproachSeq hB u c (k + 1) ∈ B := by
      rw [leftApproachSeq_succ]
      exact (pickDenseBetween_spec hB (by linarith)).1
    have h1 : leftApproachSeq hB u c k + (c - leftApproachSeq hB u c k) / 2 <
        leftApproachSeq hB u c (k + 1) := by
      rw [leftApproachSeq_succ]
      exact (pickDenseBetween_spec hB (by linarith)).2.1
    have hsucc_lt : leftApproachSeq hB u c (k + 1) < leftApproachSeq hB u c (k + 2) := by
      rw [leftApproachSeq_succ (n := k + 1)]
      have h2 := (pickDenseBetween_spec hB (by linarith :
        leftApproachSeq hB u c (k + 1) + (c - leftApproachSeq hB u c (k + 1)) / 2 < c)).2.1
      linarith
    refine ⟨hk1_B, hk1_lt, hsucc_lt, ?_⟩
    rw [pow_succ']
    linarith

private lemma strictMono_leftApproachSeq {B : Set ℝ} (hB : Dense B) {u c : ℝ} (hu : u ∈ B)
    (huc : u < c) : StrictMono (leftApproachSeq hB u c) :=
  strictMono_nat_of_lt_succ fun n ↦ (leftApproachSeq_spec hB hu huc n).2.2.1

private lemma exists_leftApproachSeq_Ico {B : Set ℝ} (hB : Dense B) {u c : ℝ} (hu : u ∈ B)
    (huc : u < c) {x : ℝ} (hux : u ≤ x) (hxc : x < c) :
    ∃ n : ℕ, leftApproachSeq hB u c n ≤ x ∧ x < leftApproachSeq hB u c (n + 1) := by
  classical
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hxc) (sub_pos.mpr huc))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hex : ∃ n : ℕ, x < leftApproachSeq hB u c n := ⟨M, by
    have hbd := (leftApproachSeq_spec hB hu huc M).2.2.2
    have hlt : (1 / 2 : ℝ) ^ M * (c - u) < c - x := (lt_div_iff₀ (sub_pos.mpr huc)).mp hM
    linarith⟩
  let n₀ := Nat.find hex
  have hn₀ : x < leftApproachSeq hB u c n₀ := Nat.find_spec hex
  have hne : n₀ ≠ 0 := fun h0 ↦ not_lt.mpr hux (by simpa [h0, leftApproachSeq_zero] using hn₀)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hk_lt : k < n₀ := by omega
  rw [hk] at hn₀
  exact ⟨k, not_lt.mp (Nat.find_min hex hk_lt), hn₀⟩

private noncomputable def rightApproachSeq {B : Set ℝ} (hB : Dense B) (c v : ℝ) : ℕ → ℝ
  | 0 => v
  | n + 1 =>
    let cur := rightApproachSeq hB c v n
    pickDenseBetween hB c (c + (cur - c) / 2)

private lemma rightApproachSeq_zero {B : Set ℝ} (hB : Dense B) (c v : ℝ) :
    rightApproachSeq hB c v 0 = v := rfl

private lemma rightApproachSeq_succ {B : Set ℝ} (hB : Dense B) (c v : ℝ) (n : ℕ) :
    rightApproachSeq hB c v (n + 1) =
      pickDenseBetween hB c (c + (rightApproachSeq hB c v n - c) / 2) := rfl

private lemma rightApproachSeq_spec {B : Set ℝ} (hB : Dense B) {c v : ℝ} (hv : v ∈ B)
    (hcv : c < v) (n : ℕ) :
    rightApproachSeq hB c v n ∈ B ∧
      c < rightApproachSeq hB c v n ∧
      rightApproachSeq hB c v (n + 1) < rightApproachSeq hB c v n ∧
      rightApproachSeq hB c v n - c ≤ (1 / 2 : ℝ) ^ n * (v - c) := by
  induction n with
  | zero =>
    have hlt : c < c + (v - c) / 2 := by linarith
    obtain ⟨_, h1, h2⟩ := pickDenseBetween_spec hB hlt
    rw [rightApproachSeq_zero, rightApproachSeq_succ, rightApproachSeq_zero]
    exact ⟨hv, hcv, by linarith, by simp⟩
  | succ k ih =>
    obtain ⟨hkB, hck, hk1k, hbd⟩ := ih
    have hck1 : c < rightApproachSeq hB c v (k + 1) := by
      rw [rightApproachSeq_succ]
      exact (pickDenseBetween_spec hB (by linarith)).2.1
    have hk1B : rightApproachSeq hB c v (k + 1) ∈ B := by
      rw [rightApproachSeq_succ]
      exact (pickDenseBetween_spec hB (by linarith)).1
    have h2 : rightApproachSeq hB c v (k + 1) < c + (rightApproachSeq hB c v k - c) / 2 := by
      rw [rightApproachSeq_succ]
      exact (pickDenseBetween_spec hB (by linarith)).2.2
    have hlt_succ : rightApproachSeq hB c v (k + 2) < rightApproachSeq hB c v (k + 1) := by
      rw [rightApproachSeq_succ (n := k + 1)]
      have h2' := (pickDenseBetween_spec hB (by linarith :
        c < c + (rightApproachSeq hB c v (k + 1) - c) / 2)).2.2
      linarith
    refine ⟨hk1B, hck1, hlt_succ, ?_⟩
    rw [pow_succ']
    linarith

private lemma strictAnti_rightApproachSeq {B : Set ℝ} (hB : Dense B) {c v : ℝ} (hv : v ∈ B)
    (hcv : c < v) : StrictAnti (rightApproachSeq hB c v) :=
  strictAnti_nat_of_succ_lt fun n ↦ (rightApproachSeq_spec hB hv hcv n).2.2.1

private lemma exists_rightApproachSeq_Ico {B : Set ℝ} (hB : Dense B) {c v : ℝ} (hv : v ∈ B)
    (hcv : c < v) {x : ℝ} (hcx : c < x) (hxv : x < v) :
    ∃ n : ℕ, rightApproachSeq hB c v (n + 1) ≤ x ∧ x < rightApproachSeq hB c v n := by
  classical
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hcx) (sub_pos.mpr hcv))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hex : ∃ n : ℕ, rightApproachSeq hB c v n ≤ x := ⟨M, by
    have hbd := (rightApproachSeq_spec hB hv hcv M).2.2.2
    have hlt : (1 / 2 : ℝ) ^ M * (v - c) < x - c := (lt_div_iff₀ (sub_pos.mpr hcv)).mp hM
    linarith⟩
  let n₀ := Nat.find hex
  have hn₀ : rightApproachSeq hB c v n₀ ≤ x := Nat.find_spec hex
  have hne : n₀ ≠ 0 := fun h0 ↦ not_lt.mpr hn₀ (by simpa [h0, rightApproachSeq_zero] using hxv)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hk_lt : k < n₀ := by omega
  rw [hk] at hn₀
  exact ⟨k, hn₀, not_le.mp (Nat.find_min hex hk_lt)⟩

/-- Two-sided singleton gluing across `c ∈ A ∩ (u, v)`: if `[u, c)` and `(c, v]` are tiled by
intervals `GoodIco` with endpoints outside `A`, then `GoodIco A u v`. -/
lemma goodIco_of_singleton_split {A : Set ℝ} (hDense : Dense (Set.univ \ A))
    {u c v : ℝ} (huc : u < c) (hcv : c < v) (hu : u ∉ A) (hc : c ∈ A) (hv : v ∉ A)
    (hLeft : ∀ a b : ℝ, u ≤ a → a < b → b < c → a ∉ A → b ∉ A → GoodIco A a b)
    (hRight : ∀ a b : ℝ, c < a → a < b → b ≤ v → a ∉ A → b ∉ A → GoodIco A a b) :
    GoodIco A u v := by
  classical
  let B : Set ℝ := Set.univ \ A
  have huB : u ∈ B := ⟨trivial, hu⟩
  have hvB : v ∈ B := ⟨trivial, hv⟩
  let uSeq := leftApproachSeq hDense u c
  let vSeq := rightApproachSeq hDense c v
  let wSeq : ℕ → ℝ := fun k ↦ u + (v - u) * (1 / 2 : ℝ) ^ k
  have huv : u < v := huc.trans hcv
  have hwSeq_anti : StrictAnti wSeq := fun a b hab ↦ by
    dsimp [wSeq]
    have hpow : (1 / 2 : ℝ) ^ b < (1 / 2 : ℝ) ^ a :=
      pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) hab
    nlinarith [sub_pos.mpr huv]
  have hwSeq_gt : ∀ k, u < wSeq k := fun k ↦ by
    dsimp [wSeq]
    have : 0 < (1 / 2 : ℝ) ^ k := by positivity
    nlinarith [sub_pos.mpr huv]
  have hwSeq_le : ∀ k, wSeq k ≤ v := fun k ↦ by
    dsimp [wSeq]
    have hpow : (1 / 2 : ℝ) ^ k ≤ (1 : ℝ) := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith [sub_pos.mpr huv]
  have hwSeq_zero : wSeq 0 = v := by dsimp [wSeq]; simp
  let eL : ∀ n : ℕ, ↥(Ico (ofReal (A := A) (uSeq n)) (ofReal (uSeq (n + 1)))) ≃ₜ
      ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n + 1)))
        (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n)))) := fun n ↦
    let hn_lt := (leftApproachSeq_spec hDense huB huc n).2.2.1
    let hn_B := (leftApproachSeq_spec hDense huB huc n).1.2
    let hn1_B := (leftApproachSeq_spec hDense huB huc (n + 1)).1.2
    let hn_le := (strictMono_leftApproachSeq hDense huB huc).monotone (Nat.zero_le n)
    let hn1_c := (leftApproachSeq_spec hDense huB huc (n + 1)).2.1
    let g1 := (hLeft (uSeq n) (uSeq (n + 1)) hn_le hn_lt hn1_c hn_B hn1_B).some
    let g2 := sorgenfreyIcoHomeomorph hn_lt (hwSeq_anti (by omega : 2 * n < 2 * n + 1))
    g1.trans g2
  let eR : ∀ n : ℕ, ↥(Ico (ofReal (A := A) (vSeq (n + 1))) (ofReal (vSeq n))) ≃ₜ
      ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n + 2)))
        (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n + 1)))) := fun n ↦
    let hn_lt := (rightApproachSeq_spec hDense hvB hcv n).2.2.1
    let hn_B := (rightApproachSeq_spec hDense hvB hcv n).1.2
    let hn1_B := (rightApproachSeq_spec hDense hvB hcv (n + 1)).1.2
    let hcv1 := (rightApproachSeq_spec hDense hvB hcv (n + 1)).2.1
    let hn_v := (strictAnti_rightApproachSeq hDense hvB hcv).antitone (Nat.zero_le n)
    let g1 := (hRight (vSeq (n + 1)) (vSeq n) hcv1 hn_lt hn_v hn1_B hn_B).some
    let g2 := sorgenfreyIcoHomeomorph hn_lt (hwSeq_anti (by omega : 2 * n + 1 < 2 * n + 2))
    g1.trans g2
  let toFun : ↥(Ico (ofReal (A := A) u) (ofReal v)) →
      ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal u)
        (TopologicalSpace.SorgenfreyLine.ofReal v)) := fun x ↦
    if hlt : x.1.toReal < c then
      let n := (exists_leftApproachSeq_Ico hDense huB huc (mem_hattori_Ico_iff.mp x.2).1 hlt).choose
      let hn :=
        (exists_leftApproachSeq_Ico hDense huB huc (mem_hattori_Ico_iff.mp x.2).1 hlt).choose_spec
      let y := eL n ⟨x.1, mem_hattori_Ico_iff.mpr hn⟩
      ⟨y.1, mem_sorgenfrey_Ico_iff.mpr (by
        have hy := mem_sorgenfrey_Ico_iff.mp y.2
        exact ⟨(hwSeq_gt _).le.trans hy.1, hy.2.trans_le (hwSeq_le _)⟩)⟩
    else if hgt : c < x.1.toReal then
      let n :=
        (exists_rightApproachSeq_Ico hDense hvB hcv hgt (mem_hattori_Ico_iff.mp x.2).2).choose
      let hn :=
        (exists_rightApproachSeq_Ico hDense hvB hcv hgt (mem_hattori_Ico_iff.mp x.2).2).choose_spec
      let y := eR n ⟨x.1, mem_hattori_Ico_iff.mpr hn⟩
      ⟨y.1, mem_sorgenfrey_Ico_iff.mpr (by
        have hy := mem_sorgenfrey_Ico_iff.mp y.2
        exact ⟨(hwSeq_gt _).le.trans hy.1, hy.2.trans_le (hwSeq_le _)⟩)⟩
    else
      ⟨TopologicalSpace.SorgenfreyLine.ofReal u,
        mem_sorgenfrey_Ico_iff.mpr (by
          rw [TopologicalSpace.SorgenfreyLine.toReal_ofReal]; exact ⟨le_rfl, huv⟩)⟩
  have hw_part : ∀ (r : ℝ), u < r → r < v →
      ∃ k : ℕ, wSeq (k + 1) ≤ r ∧ r < wSeq k := by
    intro r hur hrv
    have hpos : 0 < (r - u) / (v - u) := div_pos (sub_pos.mpr hur) (sub_pos.mpr huv)
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    have hex : ∃ k : ℕ, wSeq k ≤ r := ⟨M, by
      dsimp [wSeq]
      have h1 : (v - u) * (1 / 2 : ℝ) ^ M < r - u := by
        rw [mul_comm]
        exact (lt_div_iff₀ (sub_pos.mpr huv)).mp hM
      linarith⟩
    let k₀ := Nat.find hex
    have hk₀ : wSeq k₀ ≤ r := Nat.find_spec hex
    have hne : k₀ ≠ 0 := fun h0 ↦ not_lt.mpr hk₀ (by simpa [h0, hwSeq_zero] using hrv)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hk_lt : k < k₀ := by omega
    rw [hk] at hk₀
    exact ⟨k, hk₀, not_le.mp (Nat.find_min hex hk_lt)⟩
  let invFun : ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal u)
        (TopologicalSpace.SorgenfreyLine.ofReal v)) →
      ↥(Ico (ofReal (A := A) u) (ofReal v)) := fun y ↦
    if hu_eq : u = y.1.toReal then
      ⟨ofReal c, mem_hattori_Ico_iff.mpr (by rw [toReal_ofReal]; exact ⟨huc.le, hcv⟩)⟩
    else
      let hur : u < y.1.toReal :=
        lt_of_le_of_ne (mem_sorgenfrey_Ico_iff.mp y.2).1 hu_eq
      let k := (hw_part y.1.toReal hur (mem_sorgenfrey_Ico_iff.mp y.2).2).choose
      let hk := (hw_part y.1.toReal hur (mem_sorgenfrey_Ico_iff.mp y.2).2).choose_spec
      if heven : k % 2 = 0 then
        let n := k / 2
        have hk_eq : k = 2 * n := by omega
        let x := (eL n).symm ⟨y.1, mem_sorgenfrey_Ico_iff.mpr (by rw [← hk_eq]; exact hk)⟩
        ⟨x.1, mem_hattori_Ico_iff.mpr (by
          have hx := mem_hattori_Ico_iff.mp x.2
          have h1 : u ≤ uSeq n :=
            (strictMono_leftApproachSeq hDense huB huc).monotone (Nat.zero_le n)
          have h2 : uSeq (n + 1) < c := (leftApproachSeq_spec hDense huB huc (n + 1)).2.1
          exact ⟨h1.trans hx.1, hx.2.trans (h2.trans hcv)⟩)⟩
      else
        let n := k / 2
        have hk_eq : k = 2 * n + 1 := by omega
        let x := (eR n).symm ⟨y.1, mem_sorgenfrey_Ico_iff.mpr (by
          refine ⟨?_, ?_⟩
          · rw [show 2 * n + 2 = k + 1 by omega]; exact hk.1
          · rw [← hk_eq]; exact hk.2)⟩
        ⟨x.1, mem_hattori_Ico_iff.mpr (by
          have hx := mem_hattori_Ico_iff.mp x.2
          have h1 : c < vSeq (n + 1) := (rightApproachSeq_spec hDense hvB hcv (n + 1)).2.1
          have h2 : vSeq n ≤ v :=
            (strictAnti_rightApproachSeq hDense hvB hcv).antitone (Nat.zero_le n)
          exact ⟨(huc.trans h1).le.trans hx.1, hx.2.trans_le h2⟩)⟩
  have hto_L : ∀ (x : ↥(Ico (ofReal (A := A) u) (ofReal v))) (n : ℕ)
      (hx : x.1.toReal ∈ Ico (uSeq n) (uSeq (n + 1))),
      (toFun x).1 = (eL n ⟨x.1, mem_hattori_Ico_iff.mpr hx⟩).1 := by
    intro x n hx
    have hlt : x.1.toReal < c := hx.2.trans (leftApproachSeq_spec hDense huB huc (n + 1)).2.1
    have hlo : u ≤ x.1.toReal :=
      ((strictMono_leftApproachSeq hDense huB huc).monotone (Nat.zero_le n)).trans hx.1
    have hex : ∃ n, uSeq n ≤ x.1.toReal ∧ x.1.toReal < uSeq (n + 1) := ⟨n, hx⟩
    dsimp only [toFun]
    rw [dite_eq_left hlt]
    set m := hex.choose
    have hm := hex.choose_spec
    have hmn : m = n := by
      have hmono := strictMono_leftApproachSeq hDense huB huc
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hle := hmono.monotone (Nat.succ_le_of_lt h1)
        linarith [hm.2, hx.1]
      · have hle := hmono.monotone (Nat.succ_le_of_lt h2)
        linarith [hx.2, hm.1]
    subst hmn
    rfl
  have hto_R : ∀ (x : ↥(Ico (ofReal (A := A) u) (ofReal v))) (n : ℕ)
      (hx : x.1.toReal ∈ Ico (vSeq (n + 1)) (vSeq n)),
      (toFun x).1 = (eR n ⟨x.1, mem_hattori_Ico_iff.mpr hx⟩).1 := by
    intro x n hx
    have hgt : c < x.1.toReal :=
      (rightApproachSeq_spec hDense hvB hcv (n + 1)).2.1.trans_le hx.1
    have hnot : ¬ x.1.toReal < c := not_lt.mpr hgt.le
    have hhi : x.1.toReal < v :=
      hx.2.trans_le ((strictAnti_rightApproachSeq hDense hvB hcv).antitone (Nat.zero_le n))
    have hex : ∃ n, vSeq (n + 1) ≤ x.1.toReal ∧ x.1.toReal < vSeq n := ⟨n, hx⟩
    dsimp only [toFun]
    rw [dite_eq_right hnot, dite_eq_left hgt]
    set m := hex.choose
    have hm := hex.choose_spec
    have hmn : m = n := by
      have hanti := strictAnti_rightApproachSeq hDense hvB hcv
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hle := hanti.antitone (Nat.succ_le_of_lt h1)
        linarith [hm.1, hx.2]
      · have hle := hanti.antitone (Nat.succ_le_of_lt h2)
        linarith [hx.1, hm.2]
    subst hmn
    rfl
  have hto_c : ∀ (x : ↥(Ico (ofReal (A := A) u) (ofReal v))),
      x.1.toReal = c → (toFun x).1 = TopologicalSpace.SorgenfreyLine.ofReal u := by
    intro x hxc
    dsimp only [toFun]
    rw [dite_eq_right (by linarith), dite_eq_right (by linarith)]
  have hinv_L : ∀ (y : ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal u)
        (TopologicalSpace.SorgenfreyLine.ofReal v))) (n : ℕ)
      (hy : y.1.toReal ∈ Ico (wSeq (2 * n + 1)) (wSeq (2 * n))),
      (invFun y).1 = ((eL n).symm ⟨y.1, mem_sorgenfrey_Ico_iff.mpr hy⟩).1 := by
    intro y n hy
    have hune : u ≠ y.1.toReal := ((hwSeq_gt (2 * n + 1)).trans_le hy.1).ne
    have hur : u < y.1.toReal := (hwSeq_gt (2 * n + 1)).trans_le hy.1
    have hrv : y.1.toReal < v := hy.2.trans_le (hwSeq_le (2 * n))
    have huniq_k : ∀ k₁ k₂, wSeq (k₁ + 1) ≤ y.1.toReal → y.1.toReal < wSeq k₁ →
        wSeq (k₂ + 1) ≤ y.1.toReal → y.1.toReal < wSeq k₂ → k₁ = k₂ := by
      intro k₁ k₂ h1a h1b h2a h2b
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : wSeq k₂ ≤ wSeq (k₁ + 1) := hwSeq_anti.antitone (Nat.succ_le_of_lt hlt)
        linarith
      · have hle : wSeq k₁ ≤ wSeq (k₂ + 1) := hwSeq_anti.antitone (Nat.succ_le_of_lt hgt)
        linarith
    dsimp only [invFun]
    rw [dite_eq_right hune]
    set k := (hw_part y.1.toReal hur hrv).choose
    have hk := (hw_part y.1.toReal hur hrv).choose_spec
    have hk_eq : k = 2 * n := huniq_k k (2 * n) hk.1 hk.2 hy.1 hy.2
    have heven : k % 2 = 0 := by omega
    rw [dite_eq_left heven]
    have hn_eq : k / 2 = n := by omega
    subst hn_eq
    rfl
  have hinv_R : ∀ (y : ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal u)
        (TopologicalSpace.SorgenfreyLine.ofReal v))) (n : ℕ)
      (hy : y.1.toReal ∈ Ico (wSeq (2 * n + 2)) (wSeq (2 * n + 1))),
      (invFun y).1 = ((eR n).symm ⟨y.1, mem_sorgenfrey_Ico_iff.mpr hy⟩).1 := by
    intro y n hy
    have hune : u ≠ y.1.toReal := ((hwSeq_gt (2 * n + 2)).trans_le hy.1).ne
    have hur : u < y.1.toReal := (hwSeq_gt (2 * n + 2)).trans_le hy.1
    have hrv : y.1.toReal < v := hy.2.trans_le (hwSeq_le (2 * n + 1))
    have huniq_k : ∀ k₁ k₂, wSeq (k₁ + 1) ≤ y.1.toReal → y.1.toReal < wSeq k₁ →
        wSeq (k₂ + 1) ≤ y.1.toReal → y.1.toReal < wSeq k₂ → k₁ = k₂ := by
      intro k₁ k₂ h1a h1b h2a h2b
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : wSeq k₂ ≤ wSeq (k₁ + 1) := hwSeq_anti.antitone (Nat.succ_le_of_lt hlt)
        linarith
      · have hle : wSeq k₁ ≤ wSeq (k₂ + 1) := hwSeq_anti.antitone (Nat.succ_le_of_lt hgt)
        linarith
    dsimp only [invFun]
    rw [dite_eq_right hune]
    set k := (hw_part y.1.toReal hur hrv).choose
    have hk := (hw_part y.1.toReal hur hrv).choose_spec
    have hk_eq : k = 2 * n + 1 := huniq_k k (2 * n + 1) hk.1 hk.2 hy.1 hy.2
    have hodd : ¬ k % 2 = 0 := by omega
    rw [dite_eq_right hodd]
    have hn_eq : k / 2 = n := by omega
    subst hn_eq
    rfl
  have hinv_u : ∀ (y : ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal u)
        (TopologicalSpace.SorgenfreyLine.ofReal v))),
      u = y.1.toReal → (invFun y).1 = ofReal c := by
    intro y hyu
    dsimp only [invFun]
    exact congrArg Subtype.val (dite_eq_left hyu)
  have hleft : LeftInverse invFun toFun := by
    intro x
    ext
    rcases lt_trichotomy x.1.toReal c with hlt | heq | hgt
    · have hex := exists_leftApproachSeq_Ico hDense huB huc (mem_hattori_Ico_iff.mp x.2).1 hlt
      obtain ⟨n, hn⟩ := hex
      have hy : (toFun x).1.toReal ∈ Ico (wSeq (2 * n + 1)) (wSeq (2 * n)) := by
        rw [hto_L x n hn]
        exact mem_sorgenfrey_Ico_iff.mp (eL n ⟨x.1, mem_hattori_Ico_iff.mpr hn⟩).2
      rw [hinv_L (toFun x) n hy]
      have hsub : (⟨(toFun x).1, mem_sorgenfrey_Ico_iff.mpr hy⟩ :
          ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n + 1)))
            (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n))))) =
          eL n ⟨x.1, mem_hattori_Ico_iff.mpr hn⟩ := Subtype.ext (hto_L x n hn)
      rw [hsub, (eL n).symm_apply_apply]
    · have htu : (toFun x).1 = TopologicalSpace.SorgenfreyLine.ofReal u := hto_c x heq
      rw [hinv_u (toFun x) (by simp [htu]), toReal_ofReal, heq]
    · have hex := exists_rightApproachSeq_Ico hDense hvB hcv hgt (mem_hattori_Ico_iff.mp x.2).2
      obtain ⟨n, hn⟩ := hex
      have hy : (toFun x).1.toReal ∈ Ico (wSeq (2 * n + 2)) (wSeq (2 * n + 1)) := by
        rw [hto_R x n hn]
        exact mem_sorgenfrey_Ico_iff.mp (eR n ⟨x.1, mem_hattori_Ico_iff.mpr hn⟩).2
      rw [hinv_R (toFun x) n hy]
      have hsub : (⟨(toFun x).1, mem_sorgenfrey_Ico_iff.mpr hy⟩ :
          ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n + 2)))
            (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n + 1))))) =
          eR n ⟨x.1, mem_hattori_Ico_iff.mpr hn⟩ := Subtype.ext (hto_R x n hn)
      rw [hsub, (eR n).symm_apply_apply]
  have hright : RightInverse invFun toFun := by
    intro y
    ext
    rcases eq_or_lt_of_le (mem_sorgenfrey_Ico_iff.mp y.2).1 with heq | hgt
    · have hinv_y : (invFun y).1.toReal = c := by rw [hinv_u y heq, toReal_ofReal]
      rw [hto_c (invFun y) hinv_y, TopologicalSpace.SorgenfreyLine.toReal_ofReal, ← heq]
    · obtain ⟨k, hk⟩ := hw_part y.1.toReal hgt (mem_sorgenfrey_Ico_iff.mp y.2).2
      rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · have hx : (invFun y).1.toReal ∈ Ico (uSeq n) (uSeq (n + 1)) := by
          rw [hinv_L y n hk]
          exact mem_hattori_Ico_iff.mp ((eL n).symm ⟨y.1, mem_sorgenfrey_Ico_iff.mpr hk⟩).2
        rw [hto_L (invFun y) n hx]
        have hsub : (⟨(invFun y).1, mem_hattori_Ico_iff.mpr hx⟩ :
            ↥(Ico (ofReal (A := A) (uSeq n)) (ofReal (uSeq (n + 1))))) =
            (eL n).symm ⟨y.1, mem_sorgenfrey_Ico_iff.mpr hk⟩ := Subtype.ext (hinv_L y n hk)
        rw [hsub, (eL n).apply_symm_apply]
      · have hx : (invFun y).1.toReal ∈ Ico (vSeq (n + 1)) (vSeq n) := by
          rw [hinv_R y n hk]
          exact mem_hattori_Ico_iff.mp ((eR n).symm ⟨y.1, mem_sorgenfrey_Ico_iff.mpr hk⟩).2
        rw [hto_R (invFun y) n hx]
        have hsub : (⟨(invFun y).1, mem_hattori_Ico_iff.mpr hx⟩ :
            ↥(Ico (ofReal (A := A) (vSeq (n + 1))) (ofReal (vSeq n)))) =
            (eR n).symm ⟨y.1, mem_sorgenfrey_Ico_iff.mpr hk⟩ := Subtype.ext (hinv_R y n hk)
        rw [hsub, (eR n).apply_symm_apply]
  have hcont_to : Continuous toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy x.1.toReal c with hlt | heq | hgt
    · obtain ⟨n, hn⟩ := exists_leftApproachSeq_Ico hDense huB huc
        (mem_hattori_Ico_iff.mp x.2).1 hlt
      let V : Set ↥(Ico (ofReal (A := A) u) (ofReal v)) :=
        Subtype.val ⁻¹' Ico (ofReal (A := A) (uSeq n)) (ofReal (uSeq (n + 1)))
      have hV_open : IsOpen V :=
        (isOpen_Ico_of_notMem (leftApproachSeq_spec hDense huB huc n).1.2).preimage
          continuous_subtype_val
      have hxV : x ∈ V := mem_hattori_Ico_iff.mpr hn
      let incl : ↥V → ↥(Ico (ofReal (A := A) (uSeq n)) (ofReal (uSeq (n + 1)))) :=
        fun z ↦ ⟨z.1.1, z.2⟩
      have hincl : Continuous incl :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      let g : ↥V → ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal u)
          (TopologicalSpace.SorgenfreyLine.ofReal v)) := fun z ↦
        ⟨(eL n (incl z)).1, mem_sorgenfrey_Ico_iff.mpr (by
          have hy := mem_sorgenfrey_Ico_iff.mp (eL n (incl z)).2
          exact ⟨(hwSeq_gt _).le.trans hy.1, hy.2.trans_le (hwSeq_le _)⟩)⟩
      have hg_cont : Continuous g :=
        (continuous_subtype_val.comp ((eL n).continuous.comp hincl)).subtype_mk _
      exact continuousAt_of_isOpen_subtype hV_open hg_cont
        (fun z hz ↦ Subtype.ext (hto_L z n (mem_hattori_Ico_iff.mp hz))) hxV
    · rw [continuousAt_def]
      intro U hU
      have hto_x : toFun x = ⟨TopologicalSpace.SorgenfreyLine.ofReal u,
          mem_sorgenfrey_Ico_iff.mpr (by
            rw [TopologicalSpace.SorgenfreyLine.toReal_ofReal]; exact ⟨le_rfl, huv⟩)⟩ :=
        Subtype.ext (hto_c x heq)
      change U ∈ 𝓝 (toFun x) at hU
      rw [hto_x, nhds_subtype_eq_comap] at hU
      obtain ⟨W, hW, hWU⟩ := mem_comap.mp hU
      obtain ⟨w, hw, hballW⟩ := TopologicalSpace.SorgenfreyLine.mem_nhds_iff_exists_Ico.mp hW
      rw [← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_ofReal] at hw
      have hpos : 0 < (w.toReal - u) / (v - u) := div_pos (sub_pos.mpr hw) (sub_pos.mpr huv)
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
      have hwM : wSeq (2 * M) < w.toReal := by
        dsimp [wSeq]
        have hpow : (1 / 2 : ℝ) ^ (2 * M) ≤ (1 / 2 : ℝ) ^ M :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        have h1 : (v - u) * (1 / 2 : ℝ) ^ M < w.toReal - u := by
          rw [mul_comm]
          exact (lt_div_iff₀ (sub_pos.mpr huv)).mp hM
        nlinarith [sub_pos.mpr huv]
      have hV_nhds : Subtype.val ⁻¹' Ioo (ofReal (A := A) (uSeq M)) (ofReal (vSeq M)) ∈ 𝓝 x := by
        rw [nhds_subtype_eq_comap]
        exact Filter.mem_comap.mpr ⟨Ioo (ofReal (A := A) (uSeq M)) (ofReal (vSeq M)),
          (isOpen_Ioo _ _).mem_nhds ⟨by
            change uSeq M < x.1.toReal
            rw [heq]
            exact (leftApproachSeq_spec hDense huB huc M).2.1,
            by
            change x.1.toReal < vSeq M
            rw [heq]
            exact (rightApproachSeq_spec hDense hvB hcv M).2.1⟩,
          Set.Subset.rfl⟩
      filter_upwards [hV_nhds] with z hz
      apply hWU
      apply hballW
      rw [mem_Ico, ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
        ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_ofReal]
      have hz_lt : uSeq M < z.1.toReal := hz.1
      have hz_gt : z.1.toReal < vSeq M := hz.2
      rcases lt_trichotomy z.1.toReal c with hlt | hz_eq | hgt
      · obtain ⟨n, hn⟩ := exists_leftApproachSeq_Ico hDense huB huc
          (mem_hattori_Ico_iff.mp z.2).1 hlt
        have hnM : M ≤ n := by
          by_contra hlt_n
          have hle := (strictMono_leftApproachSeq hDense huB huc).monotone (Nat.succ_le_of_lt
            (not_le.mp hlt_n))
          linarith [hn.2]
        rw [hto_L z n hn]
        have hy := mem_sorgenfrey_Ico_iff.mp (eL n ⟨z.1, mem_hattori_Ico_iff.mpr hn⟩).2
        have hle_w : wSeq (2 * n) ≤ wSeq (2 * M) :=
          hwSeq_anti.antitone (by omega : 2 * M ≤ 2 * n)
        exact ⟨(hwSeq_gt _).le.trans hy.1, hy.2.trans_le (hle_w.trans hwM.le)⟩
      · rw [hto_c z hz_eq, TopologicalSpace.SorgenfreyLine.toReal_ofReal]
        exact ⟨le_rfl, hw⟩
      · obtain ⟨n, hn⟩ := exists_rightApproachSeq_Ico hDense hvB hcv
          hgt (mem_hattori_Ico_iff.mp z.2).2
        have hnM : M ≤ n := by
          by_contra hlt_n
          have hle := (strictAnti_rightApproachSeq hDense hvB hcv).antitone (Nat.succ_le_of_lt
            (not_le.mp hlt_n))
          linarith [hn.1]
        rw [hto_R z n hn]
        have hy := mem_sorgenfrey_Ico_iff.mp (eR n ⟨z.1, mem_hattori_Ico_iff.mpr hn⟩).2
        have hle_w : wSeq (2 * n + 1) ≤ wSeq (2 * M) :=
          hwSeq_anti.antitone (by omega : 2 * M ≤ 2 * n + 1)
        exact ⟨(hwSeq_gt _).le.trans hy.1, hy.2.trans_le (hle_w.trans hwM.le)⟩
    · obtain ⟨n, hn⟩ := exists_rightApproachSeq_Ico hDense hvB hcv
        hgt (mem_hattori_Ico_iff.mp x.2).2
      let V : Set ↥(Ico (ofReal (A := A) u) (ofReal v)) :=
        Subtype.val ⁻¹' Ico (ofReal (A := A) (vSeq (n + 1))) (ofReal (vSeq n))
      have hV_open : IsOpen V :=
        (isOpen_Ico_of_notMem (rightApproachSeq_spec hDense hvB hcv (n + 1)).1.2).preimage
          continuous_subtype_val
      have hxV : x ∈ V := mem_hattori_Ico_iff.mpr hn
      let incl : ↥V → ↥(Ico (ofReal (A := A) (vSeq (n + 1))) (ofReal (vSeq n))) :=
        fun z ↦ ⟨z.1.1, z.2⟩
      have hincl : Continuous incl :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      let g : ↥V → ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal u)
          (TopologicalSpace.SorgenfreyLine.ofReal v)) := fun z ↦
        ⟨(eR n (incl z)).1, mem_sorgenfrey_Ico_iff.mpr (by
          have hy := mem_sorgenfrey_Ico_iff.mp (eR n (incl z)).2
          exact ⟨(hwSeq_gt _).le.trans hy.1, hy.2.trans_le (hwSeq_le _)⟩)⟩
      have hg_cont : Continuous g :=
        (continuous_subtype_val.comp ((eR n).continuous.comp hincl)).subtype_mk _
      exact continuousAt_of_isOpen_subtype hV_open hg_cont
        (fun z hz ↦ Subtype.ext (hto_R z n (mem_hattori_Ico_iff.mp hz))) hxV
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    intro y
    rcases eq_or_lt_of_le (mem_sorgenfrey_Ico_iff.mp y.2).1 with heq | hgt
    · rw [continuousAt_def]
      intro U hU
      have hinv_y : invFun y =
          ⟨ofReal c, mem_hattori_Ico_iff.mpr (by rw [toReal_ofReal]; exact ⟨huc.le, hcv⟩)⟩ :=
        Subtype.ext (hinv_u y heq)
      change U ∈ 𝓝 (invFun y) at hU
      rw [hinv_y, nhds_subtype_eq_comap] at hU
      obtain ⟨W, hW, hWU⟩ := mem_comap.mp hU
      have hcA : (ofReal (A := A) c).toReal ∈ A := by rwa [toReal_ofReal]
      obtain ⟨ε, hε, hballW⟩ := (hasBasis_nhds_of_mem hcA).mem_iff.mp hW
      obtain ⟨M₁, hM₁⟩ := exists_pow_lt_of_lt_one (div_pos hε (sub_pos.mpr huc))
        (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨M₂, hM₂⟩ := exists_pow_lt_of_lt_one (div_pos hε (sub_pos.mpr hcv))
        (by norm_num : (1 / 2 : ℝ) < 1)
      let M := max M₁ M₂
      have huM_gt : c - ε < uSeq M := by
        have hbd := (leftApproachSeq_spec hDense huB huc M).2.2.2
        have hpow : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ M₁ :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left _ _)
        have hlt : (1 / 2 : ℝ) ^ M₁ * (c - u) < ε :=
          (lt_div_iff₀ (sub_pos.mpr huc)).mp hM₁
        nlinarith [sub_pos.mpr huc]
      have hvM_lt : vSeq M < c + ε := by
        have hbd := (rightApproachSeq_spec hDense hvB hcv M).2.2.2
        have hpow : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ M₂ :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ _)
        have hlt : (1 / 2 : ℝ) ^ M₂ * (v - c) < ε :=
          (lt_div_iff₀ (sub_pos.mpr hcv)).mp hM₂
        nlinarith [sub_pos.mpr hcv]
      have hV_nhds : Subtype.val ⁻¹' Ico (TopologicalSpace.SorgenfreyLine.ofReal u)
          (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * M))) ∈ 𝓝 y := by
        rw [nhds_subtype_eq_comap]
        refine Filter.mem_comap.mpr ⟨Ico (TopologicalSpace.SorgenfreyLine.ofReal u)
            (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * M))),
          (TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _).mem_nhds ?_, Set.Subset.rfl⟩
        rw [mem_Ico, ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
          ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
          TopologicalSpace.SorgenfreyLine.toReal_ofReal,
          TopologicalSpace.SorgenfreyLine.toReal_ofReal]
        exact ⟨heq.le, heq ▸ hwSeq_gt (2 * M)⟩
      filter_upwards [hV_nhds] with z hz
      have hz_ico := (mem_sorgenfrey_Ico_iff).mp hz
      apply hWU
      apply hballW
      rw [mem_Ioo, ← toReal_lt_toReal, ← toReal_lt_toReal, toReal_ofReal, toReal_ofReal,
        toReal_ofReal]
      rcases eq_or_lt_of_le (mem_sorgenfrey_Ico_iff.mp z.2).1 with hzu | hzu
      · rw [hinv_u z hzu, toReal_ofReal]
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨k, hk⟩ := hw_part z.1.toReal hzu (mem_sorgenfrey_Ico_iff.mp z.2).2
        have hk_ge : 2 * M ≤ k := by
          by_contra hlt_k
          have hle : wSeq (2 * M) ≤ wSeq (k + 1) :=
            hwSeq_anti.antitone (Nat.succ_le_of_lt (not_le.mp hlt_k))
          linarith [hk.1, hz_ico.2]
        rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
        · have hnM : M ≤ n := by omega
          have hxu := mem_hattori_Ico_iff.mp ((eL n).symm ⟨z.1, mem_sorgenfrey_Ico_iff.mpr hk⟩).2
          rw [hinv_L z n hk]
          have hle_u : uSeq M ≤ uSeq n :=
            (strictMono_leftApproachSeq hDense huB huc).monotone hnM
          have hlt_c : uSeq (n + 1) < c :=
            (leftApproachSeq_spec hDense huB huc (n + 1)).2.1
          exact ⟨huM_gt.trans_le (hle_u.trans hxu.1), hxu.2.trans (hlt_c.trans (by linarith))⟩
        · have hnM : M ≤ n := by omega
          have hxv := mem_hattori_Ico_iff.mp ((eR n).symm ⟨z.1, mem_sorgenfrey_Ico_iff.mpr hk⟩).2
          rw [hinv_R z n hk]
          have hgt_c : c < vSeq (n + 1) :=
            (rightApproachSeq_spec hDense hvB hcv (n + 1)).2.1
          have hle_v : vSeq n ≤ vSeq M :=
            (strictAnti_rightApproachSeq hDense hvB hcv).antitone hnM
          exact ⟨(by linarith : c - ε < c).trans hgt_c |>.trans_le hxv.1,
            hxv.2.trans_le (hle_v.trans_lt hvM_lt).le⟩
    · obtain ⟨k, hk⟩ := hw_part y.1.toReal hgt (mem_sorgenfrey_Ico_iff.mp y.2).2
      rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · let V : Set ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal u)
            (TopologicalSpace.SorgenfreyLine.ofReal v)) :=
          Subtype.val ⁻¹' Ico (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n + 1)))
            (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n)))
        have hV_open : IsOpen V :=
          (TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _).preimage continuous_subtype_val
        have hyV : y ∈ V := mem_sorgenfrey_Ico_iff.mpr hk
        let incl : ↥V → ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n + 1)))
            (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n)))) := fun z ↦ ⟨z.1.1, z.2⟩
        have hincl : Continuous incl :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        let g : ↥V → ↥(Ico (ofReal (A := A) u) (ofReal v)) := fun z ↦
          ⟨((eL n).symm (incl z)).1, mem_hattori_Ico_iff.mpr (by
            have hx := mem_hattori_Ico_iff.mp ((eL n).symm (incl z)).2
            have h1 : u ≤ uSeq n :=
              (strictMono_leftApproachSeq hDense huB huc).monotone (Nat.zero_le n)
            have h2 : uSeq (n + 1) < c := (leftApproachSeq_spec hDense huB huc (n + 1)).2.1
            exact ⟨h1.trans hx.1, hx.2.trans (h2.trans hcv)⟩)⟩
        have hg_cont : Continuous g :=
          (continuous_subtype_val.comp ((eL n).symm.continuous.comp hincl)).subtype_mk _
        exact continuousAt_of_isOpen_subtype hV_open hg_cont
          (fun z hz ↦ Subtype.ext (hinv_L z n (mem_sorgenfrey_Ico_iff.mp hz))) hyV
      · let V : Set ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal u)
            (TopologicalSpace.SorgenfreyLine.ofReal v)) :=
          Subtype.val ⁻¹' Ico (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n + 2)))
            (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n + 1)))
        have hV_open : IsOpen V :=
          (TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _).preimage continuous_subtype_val
        have hyV : y ∈ V := mem_sorgenfrey_Ico_iff.mpr hk
        let incl : ↥V → ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n + 2)))
            (TopologicalSpace.SorgenfreyLine.ofReal (wSeq (2 * n + 1)))) := fun z ↦ ⟨z.1.1, z.2⟩
        have hincl : Continuous incl :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        let g : ↥V → ↥(Ico (ofReal (A := A) u) (ofReal v)) := fun z ↦
          ⟨((eR n).symm (incl z)).1, mem_hattori_Ico_iff.mpr (by
            have hx := mem_hattori_Ico_iff.mp ((eR n).symm (incl z)).2
            have h1 : c < vSeq (n + 1) := (rightApproachSeq_spec hDense hvB hcv (n + 1)).2.1
            have h2 : vSeq n ≤ v :=
              (strictAnti_rightApproachSeq hDense hvB hcv).antitone (Nat.zero_le n)
            exact ⟨(huc.trans h1).le.trans hx.1, hx.2.trans_le h2⟩)⟩
        have hg_cont : Continuous g :=
          (continuous_subtype_val.comp ((eR n).symm.continuous.comp hincl)).subtype_mk _
        exact continuousAt_of_isOpen_subtype hV_open hg_cont
          (fun z hz ↦ Subtype.ext (hinv_R z n (mem_sorgenfrey_Ico_iff.mp hz))) hyV
  exact ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv }⟩

/-- Constructs `HattoriSpace A ≃ₜ TopologicalSpace.SorgenfreyLine` from `GoodIco A a b` on all
intervals `[a, b)` with `a, b ∉ A`. -/
lemma homeomorph_sorgenfreyLine_of_forall_goodIco {A : Set ℝ} (hDense : Dense (Set.univ \ A))
    (hGood : ∀ a b : ℝ, a < b → a ∉ A → b ∉ A → GoodIco A a b) :
    Nonempty (HattoriSpace A ≃ₜ TopologicalSpace.SorgenfreyLine) := by
  classical
  let z : ℤ → ℝ := fun k ↦
    (hDense.exists_between (by exact_mod_cast lt_add_one k : (k : ℝ) < (k + 1 : ℤ))).choose
  have hz_spec : ∀ k : ℤ, z k ∉ A ∧ (k : ℝ) < z k ∧ z k < (k + 1 : ℤ) := fun k ↦ by
    have h :=
      (hDense.exists_between (by exact_mod_cast lt_add_one k : (k : ℝ) < (k + 1 : ℤ))).choose_spec
    exact ⟨h.1.2, h.2⟩
  have hz_lt : ∀ k : ℤ, z k < z (k + 1) := fun k ↦
    (hz_spec k).2.2.trans (hz_spec (k + 1)).2.1
  have hz_mono : StrictMono z := strictMono_int_of_lt_succ hz_lt
  have hcov : ∀ x : ℝ, ∃ k : ℤ, z k ≤ x ∧ x < z (k + 1) := by
    intro x
    rcases le_or_gt (z ⌊x⌋) x with hle | hlt
    · refine ⟨⌊x⌋, hle, ?_⟩
      have h1 : x < ((⌊x⌋ : ℤ) + 1 : ℝ) := Int.lt_floor_add_one x
      exact h1.trans (by exact_mod_cast (hz_spec (⌊x⌋ + 1)).2.1)
    · refine ⟨⌊x⌋ - 1, ?_, ?_⟩
      · have h1 : ((⌊x⌋ - 1 : ℤ) + 1 : ℤ) = ⌊x⌋ := by omega
        have h2 := (hz_spec (⌊x⌋ - 1)).2.2
        rw [h1] at h2
        exact h2.le.trans (Int.floor_le x)
      · rwa [sub_add_cancel]
  let hPiece : ∀ k : ℤ, ↥(Ico (ofReal (A := A) (z k)) (ofReal (z (k + 1)))) ≃ₜ
      ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal (z k))
        (TopologicalSpace.SorgenfreyLine.ofReal (z (k + 1)))) := fun k ↦
    (hGood (z k) (z (k + 1)) (hz_lt k) (hz_spec k).1 (hz_spec (k + 1)).1).some
  let toFun : HattoriSpace A → TopologicalSpace.SorgenfreyLine := fun x ↦
    let k := (hcov x.toReal).choose
    (hPiece k ⟨x, mem_hattori_Ico_iff.mpr (hcov x.toReal).choose_spec⟩).1
  let invFun : TopologicalSpace.SorgenfreyLine → HattoriSpace A := fun y ↦
    let k := (hcov y.toReal).choose
    ((hPiece k).symm ⟨y, mem_sorgenfrey_Ico_iff.mpr (hcov y.toReal).choose_spec⟩).1
  have huniq : ∀ {r : ℝ} {k₁ k₂ : ℤ}, r ∈ Ico (z k₁) (z (k₁ + 1)) →
      r ∈ Ico (z k₂) (z (k₂ + 1)) → k₁ = k₂ := by
    intro r k₁ k₂ h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hz_mono.monotone (Int.add_one_le_iff.mpr hlt)
      linarith [h1.2, h2.1]
    · have := hz_mono.monotone (Int.add_one_le_iff.mpr hgt)
      linarith [h2.2, h1.1]
  have hto_eq : ∀ (x : HattoriSpace A) (k : ℤ) (hx : x.toReal ∈ Ico (z k) (z (k + 1))),
      toFun x = (hPiece k ⟨x, mem_hattori_Ico_iff.mpr hx⟩).1 := by
    intro x k hx
    dsimp only [toFun]
    set k' := (hcov x.toReal).choose
    have hk' := (hcov x.toReal).choose_spec
    have heq : k' = k := huniq hk' hx
    subst heq
    rfl
  have hinv_eq : ∀ (y : TopologicalSpace.SorgenfreyLine) (k : ℤ)
      (hy : y.toReal ∈ Ico (z k) (z (k + 1))),
      invFun y = ((hPiece k).symm ⟨y, mem_sorgenfrey_Ico_iff.mpr hy⟩).1 := by
    intro y k hy
    dsimp only [invFun]
    set k' := (hcov y.toReal).choose
    have hk' := (hcov y.toReal).choose_spec
    have heq : k' = k := huniq hk' hy
    subst heq
    rfl
  have hleft : LeftInverse invFun toFun := by
    intro x
    obtain ⟨k, hk⟩ := hcov x.toReal
    have hy : (toFun x).toReal ∈ Ico (z k) (z (k + 1)) := by
      rw [hto_eq x k hk]
      exact mem_sorgenfrey_Ico_iff.mp (hPiece k ⟨x, mem_hattori_Ico_iff.mpr hk⟩).2
    rw [hinv_eq (toFun x) k hy]
    have hsub : (⟨toFun x, mem_sorgenfrey_Ico_iff.mpr hy⟩ :
        ↥(Ico (TopologicalSpace.SorgenfreyLine.ofReal (z k))
          (TopologicalSpace.SorgenfreyLine.ofReal (z (k + 1))))) =
        hPiece k ⟨x, mem_hattori_Ico_iff.mpr hk⟩ := Subtype.ext (hto_eq x k hk)
    rw [hsub, (hPiece k).symm_apply_apply]
  have hright : RightInverse invFun toFun := by
    intro y
    obtain ⟨k, hk⟩ := hcov y.toReal
    have hx : (invFun y).toReal ∈ Ico (z k) (z (k + 1)) := by
      rw [hinv_eq y k hk]
      exact mem_hattori_Ico_iff.mp ((hPiece k).symm ⟨y, mem_sorgenfrey_Ico_iff.mpr hk⟩).2
    rw [hto_eq (invFun y) k hx]
    have hsub : (⟨invFun y, mem_hattori_Ico_iff.mpr hx⟩ :
        ↥(Ico (ofReal (A := A) (z k)) (ofReal (z (k + 1))))) =
        (hPiece k).symm ⟨y, mem_sorgenfrey_Ico_iff.mpr hk⟩ := Subtype.ext (hinv_eq y k hk)
    rw [hsub, (hPiece k).apply_symm_apply]
  have hcont_to : Continuous toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨k, hk⟩ := hcov x.toReal
    let V : Set (HattoriSpace A) := Ico (ofReal (z k)) (ofReal (z (k + 1)))
    have hV_open : IsOpen V := isOpen_Ico_of_notMem (hz_spec k).1
    have hxV : x ∈ V := mem_hattori_Ico_iff.mpr hk
    exact continuousAt_of_isOpen_subtype hV_open
      (continuous_subtype_val.comp (hPiece k).continuous)
      (fun w hw ↦ hto_eq w k (mem_hattori_Ico_iff.mp hw)) hxV
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨k, hk⟩ := hcov y.toReal
    let V : Set TopologicalSpace.SorgenfreyLine :=
      Ico (TopologicalSpace.SorgenfreyLine.ofReal (z k))
        (TopologicalSpace.SorgenfreyLine.ofReal (z (k + 1)))
    have hV_open : IsOpen V := TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _
    have hyV : y ∈ V := mem_sorgenfrey_Ico_iff.mpr hk
    exact continuousAt_of_isOpen_subtype hV_open
      (continuous_subtype_val.comp (hPiece k).symm.continuous)
      (fun w hw ↦ hinv_eq w k (mem_sorgenfrey_Ico_iff.mp hw)) hyV
  exact ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv }⟩

end HattoriSpace

end Papers.arxiv_2309_11990
