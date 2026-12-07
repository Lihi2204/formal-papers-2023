module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhu Prasad Tripathy, Bijan Kumar Patel,
   "Common terms of generalized Pell and Narayana's cows sequences", arXiv:2307.03919,
   https://arxiv.org/abs/2307.03919v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Int.KPell
public import Papers.arxiv_2307_03919.Narayana

import Mathlib.Tactic
import Papers.arxiv_2307_03919.KPellTheory

/-!
# Small-Index Classification and Finite Search for $P_n^{(k)} = N_m$

This module classifies all solutions of the Diophantine equation $P_n^{(k)} = N_m$
(`Int.kPellStdSeq k n = (narayana m : ℤ)`) for small indices $n \le 4$ across all $k \ge 2$,
verifies the exceptional solution $P_6^{(4)} = N_{13} = 88$, establishes strict monotonicity of
$n \mapsto P_n^{(k)}$ on positive indices, and performs a kernel-verified finite search showing
that $(k, n, m) = (4, 6, 13)$ is the unique solution with $2 \le k \le 360$, $n \ge k + 2$, and
$m \le 329$.

## Main declarations

* `Papers.arxiv_2307_03919.kPellStdSeq_zero_ne_narayana`,
  `Papers.arxiv_2307_03919.kPellStdSeq_one_eq_narayana_iff`,
  `Papers.arxiv_2307_03919.kPellStdSeq_two_eq_narayana_iff`,
  `Papers.arxiv_2307_03919.kPellStdSeq_three_ne_narayana`,
  `Papers.arxiv_2307_03919.kPellStdSeq_four_eq_narayana_iff`,
  `Papers.arxiv_2307_03919.kPellStdSeq_le_four_iff`: complete classification of solutions with
  $n \le 4$ for all $k \ge 2$.
* `Papers.arxiv_2307_03919.kPellStdSeq_four_six`,
  `Papers.arxiv_2307_03919.narayana_thirteen`,
  `Papers.arxiv_2307_03919.kPellStdSeq_eq_narayana_of_four_six`: verification of the
  exceptional solution $P_6^{(4)} = N_{13} = 88$.
* `Papers.arxiv_2307_03919.kPellStdSeq_strictMono_pos`: strict monotonicity of
  `Int.kPellStdSeq k` on positive natural indices for $k \ge 2$.
* `Papers.arxiv_2307_03919.small_k_finite_search`: exhaustive finite search ruling out all
  solutions except $(4, 6, 13)$ in the range $2 \le k \le 360$, $k + 2 \le n$, $m \le 329$.

## Source correspondence

* `main.tex` (`arXiv:2307.03919v1`):
  - Section 1 (Theorem 1.1, lines 67–73) and Section 3 (line 235): small-index solutions for
    $n \le 4$ and exceptional solution $P_6^{(4)} = N_{13}$.
  - Section 3.3 (lines 371–376): brute-force comparison of $P_n^{(k)}$ and $N_m$ for
    $2 \le k \le 360$, $n \ge k + 2$, and $m \le 329$.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_03919

public section

/-! ### 1. Small-`n` classification (`n ≤ 4`, all `k ≥ 2`) -/

private lemma narayana_five : narayana 5 = 4 := rfl
private lemma narayana_six : narayana 6 = 6 := rfl
private lemma narayana_seven : narayana 7 = 9 := rfl
private lemma narayana_eight : narayana 8 = 13 := rfl
private lemma narayana_nine : narayana 9 = 19 := rfl
private lemma narayana_twelve : narayana 12 = 60 := rfl
private lemma narayana_fourteen : narayana 14 = 129 := rfl

private lemma kPellStdSeq_three_eq {k : ℕ} (hk : 2 ≤ k) : Int.kPellStdSeq k 3 = 5 := by
  simpa [show Nat.fib 5 = 5 from rfl] using kPellStdSeq_eq_fib hk (n := 3) (by omega) (by omega)

private lemma kPellStdSeq_two_four : Int.kPellStdSeq 2 4 = 12 := by
  have hstep := (Int.isKPellSequence_kPellStdSeq 2).apply_add_one (by norm_num) (n := 3) (by omega)
  have h3 : Int.kPellStdSeq 2 3 = 5 := kPellStdSeq_three_eq (by omega)
  have h2 : Int.kPellStdSeq 2 2 = 2 := Int.kPellStdSeq_two 2
  have h1 : Int.kPellStdSeq 2 1 = 1 := Int.kPellStdSeq_one 2
  norm_num at hstep; omega

private lemma kPellStdSeq_four_of_three_le {k : ℕ} (hk : 3 ≤ k) : Int.kPellStdSeq k 4 = 13 := by
  simpa [show Nat.fib 7 = 13 from rfl] using
    kPellStdSeq_eq_fib (by omega : 2 ≤ k) (n := 4) (by omega) (by omega)

/-- For all `k, m : ℕ`, `Int.kPellStdSeq k 0 ≠ (narayana m : ℤ)` since `P_0^{(k)} = 0` whereas
`narayana m > 0`. -/
theorem kPellStdSeq_zero_ne_narayana (k m : ℕ) : Int.kPellStdSeq k 0 ≠ (narayana m : ℤ) := by
  rw [Int.kPellStdSeq_zero]; have := narayana_pos m; omega

/-- For all `k, m : ℕ`, `Int.kPellStdSeq k 1 = (narayana m : ℤ)` holds if and only if
`m = 0 ∨ m = 1 ∨ m = 2`. -/
theorem kPellStdSeq_one_eq_narayana_iff (k m : ℕ) :
    Int.kPellStdSeq k 1 = (narayana m : ℤ) ↔ m = 0 ∨ m = 1 ∨ m = 2 := by
  rw [Int.kPellStdSeq_one]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  by_contra hnot
  have hmono := narayana_mono (by omega : 3 ≤ m)
  rw [narayana_three] at hmono; omega

/-- For all `k, m : ℕ`, `Int.kPellStdSeq k 2 = (narayana m : ℤ)` holds if and only if `m = 3`. -/
theorem kPellStdSeq_two_eq_narayana_iff (k m : ℕ) :
    Int.kPellStdSeq k 2 = (narayana m : ℤ) ↔ m = 3 := by
  rw [Int.kPellStdSeq_two]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [narayana_three]; rfl⟩
  by_cases h2 : m ≤ 2
  · have hmono := narayana_mono h2; rw [narayana_two] at hmono; omega
  · by_cases h4 : 4 ≤ m
    · have hmono := narayana_mono h4; rw [narayana_four] at hmono; omega
    · omega

/-- For every `k ≥ 2` and `m : ℕ`, `Int.kPellStdSeq k 3 ≠ (narayana m : ℤ)` since
`P_3^{(k)} = 5` lies strictly between `N_5 = 4` and `N_6 = 6`. -/
theorem kPellStdSeq_three_ne_narayana {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Int.kPellStdSeq k 3 ≠ (narayana m : ℤ) := by
  rw [kPellStdSeq_three_eq hk]; intro h
  by_cases h5 : m ≤ 5
  · have hmono := narayana_mono h5; rw [narayana_five] at hmono; omega
  · have hmono := narayana_mono (by omega : 6 ≤ m); rw [narayana_six] at hmono; omega

/-- For every `k ≥ 2` and `m : ℕ`, `Int.kPellStdSeq k 4 = (narayana m : ℤ)` holds if and only if
`3 ≤ k ∧ m = 8`. -/
theorem kPellStdSeq_four_eq_narayana_iff {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Int.kPellStdSeq k 4 = (narayana m : ℤ) ↔ 3 ≤ k ∧ m = 8 := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [kPellStdSeq_two_four]
    refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
    by_cases h7 : m ≤ 7
    · have hmono := narayana_mono h7; rw [narayana_seven] at hmono; omega
    · have hmono := narayana_mono (by omega : 8 ≤ m); rw [narayana_eight] at hmono; omega
  · have hk3' : 3 ≤ k := by omega
    rw [kPellStdSeq_four_of_three_le hk3']
    refine ⟨fun h ↦ ⟨hk3', ?_⟩, fun ⟨_, hm⟩ ↦ by subst hm; rw [narayana_eight]; rfl⟩
    by_cases h7 : m ≤ 7
    · have hmono := narayana_mono h7; rw [narayana_seven] at hmono; omega
    · by_cases h9 : 9 ≤ m
      · have hmono := narayana_mono h9; rw [narayana_nine] at hmono; omega
      · omega

/-- Complete classification of solutions to `Int.kPellStdSeq k n = (narayana m : ℤ)` for `k ≥ 2`
and `n ≤ 4`. -/
theorem kPellStdSeq_le_four_iff {k n m : ℕ} (hk : 2 ≤ k) (hn : n ≤ 4) :
    Int.kPellStdSeq k n = (narayana m : ℤ) ↔
      (n = 1 ∧ (m = 0 ∨ m = 1 ∨ m = 2)) ∨ (n = 2 ∧ m = 3) ∨ (n = 4 ∧ 3 ≤ k ∧ m = 8) := by
  interval_cases n
  · simpa using iff_false_intro (kPellStdSeq_zero_ne_narayana k m)
  · simpa using kPellStdSeq_one_eq_narayana_iff k m
  · simpa using kPellStdSeq_two_eq_narayana_iff k m
  · simpa using iff_false_intro (kPellStdSeq_three_ne_narayana hk m)
  · simpa using kPellStdSeq_four_eq_narayana_iff hk m

/-! ### 2. Exceptional solution witness `P_6^{(4)} = N_{13} = 88` -/

/-- Exact value `Int.kPellStdSeq 4 6 = 88`. -/
theorem kPellStdSeq_four_six : Int.kPellStdSeq 4 6 = 88 := by
  have hstep := (Int.isKPellSequence_kPellStdSeq 4).apply_add_one (by norm_num) (n := 5) (by omega)
  have h5 : Int.kPellStdSeq 4 5 = 34 := by
    simpa [show Nat.fib 9 = 34 from rfl] using
      kPellStdSeq_eq_fib (k := 4) (n := 5) (by omega) (by omega) (by omega)
  have h4 : Int.kPellStdSeq 4 4 = 13 := kPellStdSeq_four_of_three_le (by omega)
  have h1 : Int.kPellStdSeq 4 1 = 1 := Int.kPellStdSeq_one 4
  norm_num at hstep; omega

/-- Exact value `narayana 13 = 88`. -/
theorem narayana_thirteen : narayana 13 = 88 := rfl

/-- Exceptional common term `Int.kPellStdSeq 4 6 = (narayana 13 : ℤ)`. -/
theorem kPellStdSeq_eq_narayana_of_four_six : Int.kPellStdSeq 4 6 = (narayana 13 : ℤ) := by
  rw [kPellStdSeq_four_six, narayana_thirteen]; rfl

/-! ### 3. Positivity and strict monotonicity of `Int.kPellStdSeq` -/

private lemma kPellStdSeq_pos_and_lt_succ {k : ℕ} (hk : 2 ≤ k) :
    ∀ n : ℕ, 1 ≤ n →
      0 < Int.kPellStdSeq k n ∧
        (∀ j : ℕ, 1 ≤ j → j < n → Int.kPellStdSeq k j < Int.kPellStdSeq k n) ∧
        Int.kPellStdSeq k n < Int.kPellStdSeq k (n + 1 : ℕ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact ⟨by simp [Int.kPellStdSeq_one], fun _ hj hlt ↦ by omega,
        by simp [Int.kPellStdSeq_one, Int.kPellStdSeq_two]⟩
    · have ih_prev := ih (n - 1) (by omega) (by omega)
      have hlt_prev : Int.kPellStdSeq k (n - 1 : ℕ) < Int.kPellStdSeq k n := by
        simpa [show ((n - 1 + 1 : ℕ) : ℤ) = (n : ℤ) by omega] using ih_prev.2.2
      have hpos : 0 < Int.kPellStdSeq k n := ih_prev.1.trans hlt_prev
      have hall : ∀ j : ℕ, 1 ≤ j → j < n → Int.kPellStdSeq k j < Int.kPellStdSeq k n := by
        intro j hj hjn
        rcases eq_or_lt_of_le (by omega : j ≤ n - 1) with rfl | hjlt
        · exact hlt_prev
        · exact (ih_prev.2.1 j hj hjlt).trans hlt_prev
      refine ⟨hpos, hall, ?_⟩
      have hstep :=
        (Int.isKPellSequence_kPellStdSeq k).apply_add_one hk (n := (n : ℤ)) (by omega)
      have hnk_lt : Int.kPellStdSeq k ((n : ℤ) - (k : ℤ)) < Int.kPellStdSeq k n := by
        by_cases hle : (n : ℤ) - (k : ℤ) ≤ 0
        · rw [Int.kPellStdSeq_of_nonpos k hle]; exact hpos
        · rw [← show ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) by omega]
          exact hall (n - k) (by omega) (by omega)
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, hstep,
        ← show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega]
      linarith

/-- Strict monotonicity of `Int.kPellStdSeq k` on positive natural indices for `k ≥ 2`:
if `1 ≤ n₁ < n₂`, then `Int.kPellStdSeq k n₁ < Int.kPellStdSeq k n₂`. -/
theorem kPellStdSeq_strictMono_pos {k : ℕ} (hk : 2 ≤ k) {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁)
    (hlt : n₁ < n₂) : Int.kPellStdSeq k n₁ < Int.kPellStdSeq k n₂ :=
  (kPellStdSeq_pos_and_lt_succ hk n₂ (by omega)).2.1 n₁ h1 hlt

private lemma kPellStdSeq_toNat_cast {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ((Int.kPellStdSeq k n).toNat : ℤ) = Int.kPellStdSeq k n := by
  apply Int.toNat_of_nonneg
  rcases eq_or_ne n 0 with rfl | hne
  · simp
  · exact (kPellStdSeq_pos_and_lt_succ hk n (by omega)).1.le

private lemma kPellStdSeq_toNat_add_one {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    (Int.kPellStdSeq k (n + 1 : ℕ)).toNat =
      3 * (Int.kPellStdSeq k n).toNat - (Int.kPellStdSeq k (n - 1 : ℕ)).toNat -
        (Int.kPellStdSeq k (n - k : ℕ)).toNat := by
  have hstep := (Int.isKPellSequence_kPellStdSeq k).apply_add_one hk (n := (n : ℤ)) (by omega)
  rw [← show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega,
    ← show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega,
    ← show ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) by omega] at hstep
  have := kPellStdSeq_toNat_cast hk (n + 1)
  have := kPellStdSeq_toNat_cast hk n
  have := kPellStdSeq_toNat_cast hk (n - 1)
  have := kPellStdSeq_toNat_cast hk (n - k)
  omega

/-! ### 4. Kernel-verified finite search via precomputed Narayana triples -/

private lemma fib_two_mul_add_three {k : ℕ} (hk : 1 ≤ k) :
    Nat.fib (2 * k + 3) = 3 * Nat.fib (2 * k + 1) - Nat.fib (2 * k - 1) := by
  have h1 := Nat.fib_add_two (n := 2 * k - 1)
  have h2 := Nat.fib_add_two (n := 2 * k)
  have h3 := Nat.fib_add_two (n := 2 * k + 1)
  rw [show 2 * k - 1 + 2 = 2 * k + 1 by omega, show 2 * k - 1 + 1 = 2 * k by omega] at h1
  rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega] at h3
  omega

private def forceNat {α : Type*} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | Nat.zero => f Nat.zero
  | Nat.succ k => f (Nat.succ k)

private lemma forceNat_eq {α : Type*} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private def withQueuePop {α : Type*} (front back : List ℕ) (x : ℕ)
    (f : ℕ → List ℕ → List ℕ → α) : α :=
  match front with
  | old :: front' => f old front' (x :: back)
  | [] =>
    match back.reverse with
    | old :: front' => f old front' [x]
    | [] => f 0 [] [x]

private lemma withQueuePop_eq {α : Type*} {front back : List ℕ} {x h : ℕ} {tl : List ℕ}
    (hq : front ++ back.reverse = h :: tl) (f : ℕ → List ℕ → List ℕ → α) :
    ∃ front' back' : List ℕ,
      front' ++ back'.reverse = tl ++ [x] ∧ withQueuePop front back x f = f h front' back' := by
  cases front with
  | cons old front' =>
    rcases List.cons.inj hq with ⟨rfl, rfl⟩
    exact ⟨front', x :: back, by simp [List.reverse_cons, List.append_assoc], rfl⟩
  | nil =>
    rw [List.nil_append] at hq
    exact ⟨tl, [x], by simp, by simp [withQueuePop, hq]⟩

private def buildNarTriples : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _, _ => []
  | blocks + 1, a, b, c =>
    forceNat (Nat.add c a) fun d ↦
      forceNat (Nat.add d b) fun e ↦
        forceNat (Nat.add e c) fun f ↦
          (a, b, c) :: buildNarTriples blocks d e f

private def dropTriplesLt (bound : ℕ) : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [] => []
  | (a, b, c) :: rest =>
    match Nat.ble bound c with
    | false => dropTriplesLt bound rest
    | true => (a, b, c) :: rest

private def memNarTriples (x : ℕ) : List (ℕ × ℕ × ℕ) → Prop
  | [] => False
  | (a, b, c) :: rest => x = a ∨ x = b ∨ x = c ∨ memNarTriples x rest

private def sortedNarTriples : ℕ → List (ℕ × ℕ × ℕ) → Prop
  | _, [] => True
  | prev, (a, b, c) :: rest => prev ≤ a ∧ a ≤ b ∧ b ≤ c ∧ sortedNarTriples c rest

private lemma memNarTriples_le_of_sorted {x prev : ℕ} {tl : List (ℕ × ℕ × ℕ)}
    (hs : sortedNarTriples prev tl) (hm : memNarTriples x tl) : prev ≤ x := by
  induction tl generalizing prev with
  | nil => cases hm
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c⟩
    rcases hs with ⟨hpa, hab, hbc, hrest⟩
    rcases hm with rfl | rfl | rfl | hm'
    · exact hpa
    · omega
    · omega
    · have := ih hrest hm'; omega

private lemma buildNarTriples_spec :
    ∀ (blocks m : ℕ),
      sortedNarTriples (narayana m)
        (buildNarTriples blocks (narayana m) (narayana (m + 1)) (narayana (m + 2))) ∧
      ∀ j : ℕ, m ≤ j → j < m + 3 * blocks →
        memNarTriples (narayana j)
          (buildNarTriples blocks (narayana m) (narayana (m + 1)) (narayana (m + 2))) := by
  intro blocks
  induction blocks with
  | zero => exact fun _ ↦ ⟨trivial, fun _ h1 h2 ↦ by omega⟩
  | succ blocks ih =>
    intro m
    have hd : Nat.add (narayana (m + 2)) (narayana m) = narayana (m + 3) :=
      (narayana_add_three m).symm
    have he : Nat.add (narayana (m + 3)) (narayana (m + 1)) = narayana (m + 4) :=
      (narayana_add_three (m + 1)).symm
    have hf : Nat.add (narayana (m + 4)) (narayana (m + 2)) = narayana (m + 5) :=
      (narayana_add_three (m + 2)).symm
    simp only [buildNarTriples, forceNat_eq, hd, he, hf]
    obtain ⟨hsort_ih, hmem_ih⟩ := ih (m + 3)
    refine ⟨⟨le_rfl, narayana_mono (by omega), narayana_mono (by omega), ?_⟩, fun j hj1 hj2 ↦ ?_⟩
    · clear hmem_ih
      cases htl : buildNarTriples blocks (narayana (m + 3)) (narayana (m + 4))
          (narayana (m + 5)) with
      | nil => trivial
      | cons hd' r' =>
        rcases hd' with ⟨a', b', c'⟩; rw [htl] at hsort_ih
        exact ⟨(narayana_mono (by omega : m + 2 ≤ m + 3)).trans hsort_ih.1,
          hsort_ih.2.1, hsort_ih.2.2.1, hsort_ih.2.2.2⟩
    · rcases eq_or_lt_of_le hj1 with rfl | h1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le (by omega : m + 1 ≤ j) with rfl | h2
        · exact Or.inr (Or.inl rfl)
        · rcases eq_or_lt_of_le (by omega : m + 2 ≤ j) with rfl | h3
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (hmem_ih j (by omega) (by omega))))

private lemma dropTriplesLt_spec {bound prev : ℕ} {tl : List (ℕ × ℕ × ℕ)}
    (hs : sortedNarTriples prev tl) :
    sortedNarTriples prev (dropTriplesLt bound tl) ∧
      ∀ x : ℕ, bound ≤ x → memNarTriples x tl → memNarTriples x (dropTriplesLt bound tl) := by
  induction tl generalizing prev with
  | nil => exact ⟨trivial, fun _ _ hm ↦ hm⟩
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c⟩
    rcases hs with ⟨hpa, hab, hbc, hrest⟩
    have hsort_prev_rest : sortedNarTriples prev rest := by
      cases rest with
      | nil => trivial
      | cons hd' r' =>
        rcases hd' with ⟨a', b', c'⟩
        exact ⟨(by omega : prev ≤ c).trans hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩
    simp only [dropTriplesLt]
    cases hcmp : Nat.ble bound c with
    | false =>
      have hc_lt : c < bound := by
        have : ¬ bound ≤ c := by rw [← Nat.ble_eq, hcmp]; decide
        omega
      obtain ⟨hs', hm'⟩ := ih hsort_prev_rest
      refine ⟨hs', fun x hbx hmx ↦ hm' x hbx ?_⟩
      rcases hmx with rfl | rfl | rfl | hmr
      · omega
      · omega
      · omega
      · exact hmr
    | true => exact ⟨⟨hpa, hab, hbc, hrest⟩, fun _ _ hm ↦ hm⟩

private def kPellWindow (k n : ℕ) : List ℕ :=
  (List.range k).map fun i ↦ (Int.kPellStdSeq k (n - k + i : ℕ)).toNat

private lemma kPellWindow_cons_append {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    ∃ tl : List ℕ,
      kPellWindow k n = (Int.kPellStdSeq k (n - k : ℕ)).toNat :: tl ∧
        kPellWindow k (n + 1) = tl ++ [(Int.kPellStdSeq k n).toNat] := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨(List.range k').map fun i ↦
    (Int.kPellStdSeq (k' + 1) (n - (k' + 1) + (i + 1) : ℕ)).toNat, ?_, ?_⟩
  · simp only [kPellWindow, List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]; rfl
  · simp only [kPellWindow, List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · exact List.map_congr_left fun i _ ↦ by congr 2; omega
    · congr 3; omega

private lemma kPellWindow_succ_self {k : ℕ} (hk : 2 ≤ k) :
    kPellWindow k (k + 1) = (List.range k).map fun i ↦ Nat.fib (2 * i + 1) := by
  simp only [kPellWindow]
  refine List.map_congr_left fun i hi ↦ ?_
  have hik : i < k := List.mem_range.mp hi
  rw [show k + 1 - k + i = i + 1 by omega, kPellStdSeq_eq_fib hk (by omega) (by omega),
    Int.toNat_natCast, show 2 * (i + 1) - 1 = 2 * i + 1 by omega]

private def checkTripleHit (k n pCurr a b c : ℕ) : Bool :=
  match match Nat.ble pCurr b with
        | false => Nat.beq pCurr c
        | true => Nat.beq pCurr b || Nat.beq pCurr a with
  | false => true
  | true => Nat.beq k 4 && Nat.beq n 6

private def searchFromNTriples (k n pPrev pCurr : ℕ) (front back : List ℕ)
    (nar : List (ℕ × ℕ × ℕ)) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    match nar with
    | [] => true
    | (a, b, c) :: rest =>
      match Nat.ble pCurr c with
      | false => searchFromNTriples k n pPrev pCurr front back rest fuel
      | true =>
        match checkTripleHit k n pCurr a b c with
        | false => false
        | true =>
          withQueuePop front back pCurr fun old front' back' ↦
            forceNat (Nat.sub (Nat.sub (Nat.mul 3 pCurr) pPrev) old) fun pNext ↦
              searchFromNTriples k (Nat.succ n) pCurr pNext front' back' ((a, b, c) :: rest) fuel

private lemma searchFromNTriples_sound {k n' m : ℕ} (hk : 2 ≤ k)
    (hsol : Int.kPellStdSeq k n' = (narayana m : ℤ)) :
    ∀ (fuel n pPrev pCurr : ℕ) (front back : List ℕ) (prev : ℕ) (nar : List (ℕ × ℕ × ℕ)),
      k + 2 ≤ n → n ≤ n' →
      pPrev = (Int.kPellStdSeq k (n - 1 : ℕ)).toNat →
      pCurr = (Int.kPellStdSeq k n).toNat →
      front ++ back.reverse = kPellWindow k n →
      sortedNarTriples prev nar →
      memNarTriples (narayana m) nar →
      searchFromNTriples k n pPrev pCurr front back nar fuel = true →
      k = 4 ∧ n' = 6 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck; simp [searchFromNTriples] at hcheck
  | succ fuel ih =>
    intro n pPrev pCurr front back prev nar hnk hle hprev hcurr hq hsort hmem hcheck
    cases nar with
    | nil => cases hmem
    | cons hd rest =>
      rcases hd with ⟨a, b, c⟩
      rcases hsort with ⟨_, hab, hbc, hrest⟩
      have hpCurr_le : pCurr ≤ narayana m := by
        have hP_le : Int.kPellStdSeq k n ≤ Int.kPellStdSeq k n' := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exact (kPellStdSeq_strictMono_pos hk (by omega) hlt).le
        have := kPellStdSeq_toNat_cast hk n; omega
      simp only [searchFromNTriples] at hcheck
      cases hcmp : Nat.ble pCurr c with
      | false =>
        rw [hcmp] at hcheck
        have hc_lt : c < pCurr := by
          have : ¬ pCurr ≤ c := by rw [← Nat.ble_eq, hcmp]; decide
          omega
        have hmem_rest : memNarTriples (narayana m) rest := by
          rcases hmem with ha | hb | hc | hr
          · omega
          · omega
          · omega
          · exact hr
        exact ih n pPrev pCurr front back c rest hnk hle hprev hcurr hq hrest hmem_rest hcheck
      | true =>
        rw [hcmp] at hcheck
        cases hhit : checkTripleHit k n pCurr a b c with
        | false => rw [hhit] at hcheck; simp at hcheck
        | true =>
          rw [hhit] at hcheck
          rcases eq_or_lt_of_le hle with rfl | hn_lt
          · have hp_eq : pCurr = narayana m := by
              have := kPellStdSeq_toNat_cast hk n; omega
            have hdisj : (match Nat.ble pCurr b with
                | false => Nat.beq pCurr c
                | true => Nat.beq pCurr b || Nat.beq pCurr a) = true := by
              rcases hmem with ha | hb | hc | hr
              · rw [Nat.ble_eq.mpr (by omega : pCurr ≤ b)]; simp [hp_eq.trans ha]
              · rw [Nat.ble_eq.mpr (by omega : pCurr ≤ b)]; simp [hp_eq.trans hb]
              · cases hpb : Nat.ble pCurr b with
                | false => simp [hp_eq.trans hc]
                | true => have := Nat.ble_eq.mp hpb; simp [show pCurr = b by omega]
              · have hc_le := memNarTriples_le_of_sorted hrest hr
                have hc_ge := Nat.ble_eq.mp hcmp
                cases hpb : Nat.ble pCurr b with
                | false => simp [show pCurr = c by omega]
                | true => have := Nat.ble_eq.mp hpb; simp [show pCurr = b by omega]
            dsimp only [checkTripleHit] at hhit
            rw [hdisj, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hhit
            exact hhit
          · obtain ⟨winTl, hwin, hwin_next⟩ :=
              kPellWindow_cons_append (k := k) (n := n) (by omega) (by omega)
            obtain ⟨front', back', hqNext, hpop⟩ := withQueuePop_eq (hq.trans hwin)
              (fun old front' back' ↦
                forceNat (Nat.sub (Nat.sub (Nat.mul 3 pCurr) pPrev) old) fun pNext ↦
                  searchFromNTriples k (Nat.succ n) pCurr pNext front' back'
                    ((a, b, c) :: rest) fuel)
            rw [hpop, forceNat_eq] at hcheck
            have hpNext : Nat.sub (Nat.sub (Nat.mul 3 pCurr) pPrev)
                (Int.kPellStdSeq k (n - k : ℕ)).toNat =
                (Int.kPellStdSeq k (n + 1 : ℕ)).toNat := by
              change 3 * pCurr - pPrev - (Int.kPellStdSeq k (n - k : ℕ)).toNat = _
              rw [hcurr, hprev, ← kPellStdSeq_toNat_add_one hk (n := n) (by omega)]
            exact ih (n + 1) pCurr
              (Nat.sub (Nat.sub (Nat.mul 3 pCurr) pPrev) (Int.kPellStdSeq k (n - k : ℕ)).toNat)
              front' back' a ((a, b, c) :: rest) (by omega) (by omega)
              (by simpa using hcurr) hpNext (by rw [hqNext, hcurr, hwin_next])
              ⟨le_rfl, hab, hbc, hrest⟩ hmem hcheck

private def searchKTriples (k fPrev fCurr : ℕ) (revPrefix : List ℕ)
    (nar : List (ℕ × ℕ × ℕ)) : ℕ → Bool
  | 0 => false
  | steps + 1 =>
    match Nat.ble k 360 with
    | false => true
    | true =>
      match dropTriplesLt fCurr nar with
      | [] => true
      | (a, b, c) :: rest =>
        match revPrefix.reverse with
        | old :: front1 =>
          forceNat (Nat.sub (Nat.sub (Nat.mul 3 fCurr) fPrev) old) fun pNext ↦
            match searchFromNTriples k (Nat.succ (Nat.succ k)) fCurr pNext front1 [fCurr]
                ((a, b, c) :: rest) 250 with
            | false => false
            | true =>
              forceNat (Nat.sub (Nat.mul 3 fCurr) fPrev) fun fNext ↦
                searchKTriples (Nat.succ k) fCurr fNext (fCurr :: revPrefix)
                  ((a, b, c) :: rest) steps
        | [] => false

private lemma searchKTriples_sound {k' n' m : ℕ} (hk'360 : k' ≤ 360) (hk'n : k' + 2 ≤ n')
    (hsol : Int.kPellStdSeq k' n' = (narayana m : ℤ)) :
    ∀ (steps k fPrev fCurr : ℕ) (revPrefix : List ℕ) (prev : ℕ) (nar : List (ℕ × ℕ × ℕ)),
      2 ≤ k → k ≤ k' →
      fPrev = Nat.fib (2 * k - 1) →
      fCurr = Nat.fib (2 * k + 1) →
      revPrefix.reverse = (List.range k).map (fun i ↦ Nat.fib (2 * i + 1)) →
      sortedNarTriples prev nar →
      memNarTriples (narayana m) nar →
      searchKTriples k fPrev fCurr revPrefix nar steps = true →
      k' = 4 ∧ n' = 6 := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck; simp [searchKTriples] at hcheck
  | succ steps ih =>
    intro k fPrev fCurr revPrefix prev nar hk2 hk1 hfPrev hfCurr hrev hsort hmem hcheck
    have hk'2 : 2 ≤ k' := by omega
    have hbleK : Nat.ble k 360 = true := Nat.ble_eq.mpr (by omega)
    have hfCurr_le : fCurr ≤ narayana m := by
      have hfib_le : Nat.fib (2 * k + 1) ≤ Nat.fib (2 * k' + 1) := Nat.fib_mono (by omega)
      have hPk' : Int.kPellStdSeq k' (k' + 1 : ℕ) = (Nat.fib (2 * k' + 1) : ℤ) := by
        simpa [show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega] using
          kPellStdSeq_eq_fib hk'2 (n := k' + 1) (by omega) le_rfl
      have hPlt :=
        kPellStdSeq_strictMono_pos hk'2 (by omega : 1 ≤ k' + 1) (by omega : k' + 1 < n')
      omega
    obtain ⟨hsort', hmem_fn⟩ := dropTriplesLt_spec (bound := fCurr) hsort
    have hmem' : memNarTriples (narayana m) (dropTriplesLt fCurr nar) :=
      hmem_fn (narayana m) hfCurr_le hmem
    simp only [searchKTriples, hbleK] at hcheck
    generalize hnar' : dropTriplesLt fCurr nar = nar' at hsort' hmem' hcheck
    cases nar' with
    | nil => cases hmem'
    | cons hd rest =>
      rcases hd with ⟨a, b, c⟩
      obtain ⟨winTl, hwin, hwin_next⟩ :=
        kPellWindow_cons_append (k := k) (n := k + 1) (by omega) (by omega)
      have hrev_win : revPrefix.reverse =
          (Int.kPellStdSeq k (k + 1 - k : ℕ)).toNat :: winTl := by
        rw [hrev, ← kPellWindow_succ_self hk2, hwin]
      rw [hrev_win] at hcheck
      simp only [forceNat_eq] at hcheck
      cases hN : searchFromNTriples k (Nat.succ (Nat.succ k)) fCurr
          (Nat.sub (Nat.sub (Nat.mul 3 fCurr) fPrev) (Int.kPellStdSeq k (k + 1 - k : ℕ)).toNat)
          winTl [fCurr] ((a, b, c) :: rest) 250 with
      | false => rw [hN] at hcheck; simp at hcheck
      | true =>
        rw [hN] at hcheck
        rcases eq_or_lt_of_le hk1 with rfl | hk_lt
        · have hfPrev_eq : fPrev = (Int.kPellStdSeq k k).toNat := by
            rw [hfPrev, kPellStdSeq_eq_fib hk2 (by omega) (by omega), Int.toNat_natCast]
          have hfCurr_eq : fCurr = (Int.kPellStdSeq k (k + 1 : ℕ)).toNat := by
            rw [hfCurr, kPellStdSeq_eq_fib hk2 (by omega) le_rfl, Int.toNat_natCast,
              show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
          have hpNext : Nat.sub (Nat.sub (Nat.mul 3 fCurr) fPrev)
              (Int.kPellStdSeq k (k + 1 - k : ℕ)).toNat =
              (Int.kPellStdSeq k (k + 2 : ℕ)).toNat := by
            have hrec := kPellStdSeq_toNat_add_one hk2 (n := k + 1) (by omega)
            rw [show (k + 1 + 1 : ℕ) = k + 2 from rfl, show k + 1 - 1 = k by omega] at hrec
            change 3 * fCurr - fPrev - (Int.kPellStdSeq k (k + 1 - k : ℕ)).toNat = _
            rw [hfCurr_eq, hfPrev_eq, ← hrec]
          exact searchFromNTriples_sound hk2 hsol 250 (k + 2) fCurr
            (Nat.sub (Nat.sub (Nat.mul 3 fCurr) fPrev) (Int.kPellStdSeq k (k + 1 - k : ℕ)).toNat)
            winTl [fCurr] prev ((a, b, c) :: rest) le_rfl hk'n
            (by simpa [show k + 2 - 1 = k + 1 by omega] using hfCurr_eq)
            hpNext (by rw [List.reverse_singleton, hwin_next, hfCurr_eq]) hsort' hmem' hN
        · refine ih (k + 1) fCurr (Nat.sub (Nat.mul 3 fCurr) fPrev) (fCurr :: revPrefix)
            prev ((a, b, c) :: rest) (by omega) (by omega) ?_ ?_ ?_ hsort' hmem' hcheck
          · rw [hfCurr, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
          · change 3 * fCurr - fPrev = _
            rw [hfCurr, hfPrev, show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
              fib_two_mul_add_three (by omega : 1 ≤ k)]
          · rw [List.reverse_cons, hrev, List.range_succ, List.map_append, List.map_singleton,
              hfCurr]

private def runTripleSearch : Bool :=
  searchKTriples 2 2 5 [2, 1] (buildNarTriples 110 1 1 1) 360

private theorem runTripleSearch_ok : runTripleSearch = true := by
  decide +kernel

/-- Exhaustive kernel-verified finite search for small `k`: if `2 ≤ k ≤ 360`, `k + 2 ≤ n`,
`m ≤ 329`, and `Int.kPellStdSeq k n = (narayana m : ℤ)`, then `(k, n, m) = (4, 6, 13)`. -/
theorem small_k_finite_search {k n m : ℕ} (hk2 : 2 ≤ k) (hk360 : k ≤ 360)
    (hnk : k + 2 ≤ n) (hm329 : m ≤ 329)
    (hsol : Int.kPellStdSeq k n = (narayana m : ℤ)) :
    k = 4 ∧ n = 6 ∧ m = 13 := by
  obtain ⟨hsort, hmem_all⟩ := buildNarTriples_spec 110 0
  have hmem : memNarTriples (narayana m) (buildNarTriples 110 1 1 1) :=
    hmem_all m (by omega) (by omega)
  obtain ⟨rfl, rfl⟩ := searchKTriples_sound hk360 hnk hsol 360 2 2 5 [2, 1] 1
    (buildNarTriples 110 1 1 1) (by omega) hk2 (by decide) (by decide) (by decide)
    hsort hmem runTripleSearch_ok
  refine ⟨rfl, rfl, ?_⟩
  have h46 : Int.kPellStdSeq 4 (6 : ℕ) = 88 := kPellStdSeq_four_six
  rw [h46] at hsol
  by_cases h12 : m ≤ 12
  · have hmono := narayana_mono h12; rw [narayana_twelve] at hmono; omega
  · by_cases h14 : 14 ≤ m
    · have hmono := narayana_mono h14; rw [narayana_fourteen] at hmono; omega
    · omega

end

end Papers.arxiv_2307_03919
