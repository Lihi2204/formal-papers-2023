module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Sonja Linghui Shan, "A
   General Approach to Proving Properties of Fibonacci Representations via Automata Theory",
   arXiv:2309.02765, https://arxiv.org/abs/2309.02765, DOI:
   https://doi.org/10.4204/EPTCS.386.18. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02765.HajnalSystems
public import Mathlib.Computability.DFA

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Alpert Far-Difference Fibonacci Representation (Section 5)

Formalizes Alpert's far-difference representation for all integers from Section 5
(`\label{allint}`, `main.tex:540-610`):
- `IsAlpertTerms`, `alpertLang`, negation symmetry `alpertLang_neg_mem`, perfection for all `ℤ`
  (`isSignedPerfectInt_alpert`), example `[-38]_A = \bar{1}000\bar{1}001`, and the exact
  8-state total / 7 non-dead DFA `alpertDFA` (Figure 5, `main.tex:572`).

## Main definitions

- `Papers.arxiv_2309_02765.IsAlpertTerms`, `Papers.arxiv_2309_02765.alpertLang`,
  `Papers.arxiv_2309_02765.alpertDFA`.

## Main results

- `Papers.arxiv_2309_02765.alpertLang_isRegular`,
  `Papers.arxiv_2309_02765.alpertLang_neg_mem`,
  `Papers.arxiv_2309_02765.isSignedPerfectInt_alpert`,
  `Papers.arxiv_2309_02765.alpert_example_neg38`.
-/

public section

namespace Papers.arxiv_2309_02765

private theorem nat_lt_fib_add_two_s (n : ℕ) : n < Nat.fib (n + 2) := by
  induction n with
  | zero => simp [Nat.fib]
  | succ k ih =>
    have h : k + 1 + 2 = (k + 1) + 2 := rfl
    rw [h, Nat.fib_add_two]
    have h2 : k + 1 + 1 = k + 2 := rfl
    rw [h2]
    have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    omega

private theorem negateTerms_negateTerms_s (ts : List (ℕ × Bool)) :
    negateTerms (negateTerms ts) = ts := by
  induction ts with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i, b⟩
    change (i, !!b) :: negateTerms (negateTerms ps) = (i, b) :: ps
    simp [ih]

/-! ## Alpert's Far-Difference Representation (`main.tex:547-610`) -/

/-- Alpert's far-difference condition on a list of active signed terms (`main.tex:553-559`):
at least 3 zeros (index gap `≥ 4`) between adjacent terms of the same sign, and at least 2 zeros
(index gap `≥ 3`) between adjacent terms of opposite signs. -/
@[expose]
def IsAlpertTerms : List (ℕ × Bool) → Prop
  | [] => True
  | [_] => True
  | (a, sa) :: (b, sb) :: rest =>
      (if sa = sb then b + 4 ≤ a else b + 3 ≤ a) ∧ IsAlpertTerms ((b, sb) :: rest)

/-- Language of Alpert's far-difference representations (`main.tex:547-574`). -/
@[expose]
def alpertLang : Language SignedDigit :=
  {x | IsAlpertTerms (activeSignedTerms x)}

private theorem isAlpertTerms_negateTerms (ts : List (ℕ × Bool)) :
    IsAlpertTerms (negateTerms ts) ↔ IsAlpertTerms ts := by
  match ts with
  | [] => simp [IsAlpertTerms]
  | [_] => simp [IsAlpertTerms]
  | (a, sa) :: (b, sb) :: rest =>
    simp only [negateTerms_cons, IsAlpertTerms]
    have ih := isAlpertTerms_negateTerms ((b, sb) :: rest)
    simp only [negateTerms_cons] at ih
    cases sa <;> cases sb <;> simp only [Bool.not_true, Bool.not_false] at ih ⊢ <;> simp [ih]

/-- Negating every digit preserves `alpertLang` (`main.tex:562-564`). -/
theorem alpertLang_neg_mem {x : List SignedDigit} (hx : x ∈ alpertLang) :
    x.map SignedDigit.negate ∈ alpertLang := by
  change IsAlpertTerms (activeSignedTerms (x.map SignedDigit.negate))
  rw [activeSignedTerms_map_negate, isAlpertTerms_negateTerms]
  exact hx

private theorem isAlpertTerms_pairwise_gt : ∀ ts : List (ℕ × Bool),
    IsAlpertTerms ts → ts.Pairwise (fun p q ↦ q.1 < p.1)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | (a, sa) :: (b, sb) :: rest, h => by
    simp only [IsAlpertTerms] at h
    have hab : b < a := by split_ifs at h <;> omega
    have ih := isAlpertTerms_pairwise_gt ((b, sb) :: rest) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun q hq ↦ ?_, List.pairwise_cons.mpr ih⟩
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hm
    · exact hab
    · have := ih.1 q hm; omega

/-- Maximum value `S(k) = F_k + F_{k-4} + F_{k-8} + ...` of an Alpert far-difference
representation with maximum index `≤ k`. -/
private def alpertMax : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | k + 4 => Nat.fib (k + 4) + alpertMax k

private theorem alpertMax_eq_fib_add (k : ℕ) (hk : 2 ≤ k) :
    alpertMax k = Nat.fib k + alpertMax (k - 4) := by
  match k with
  | 2 => rfl
  | 3 => rfl
  | m + 4 => simp [alpertMax]

private theorem alpertMax_add_sub_two (k : ℕ) (hk : 2 ≤ k) :
    alpertMax k + alpertMax (k - 2) + 1 = Nat.fib (k + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => omega
    | 2 => simp [alpertMax, Nat.fib]
    | 3 => simp [alpertMax, Nat.fib]
    | 4 => simp [alpertMax, Nat.fib]
    | 5 => simp [alpertMax, Nat.fib]
    | m + 6 =>
      have h1 : alpertMax (m + 2) + alpertMax m + 1 = Nat.fib (m + 3) := by
        simpa [show m + 2 - 2 = m by omega] using ih (m + 2) (by omega) (by omega)
      have heq1 : alpertMax (m + 6) = Nat.fib (m + 6) + alpertMax (m + 2) := rfl
      have heq2 : alpertMax (m + 6 - 2) = Nat.fib (m + 4) + alpertMax m := rfl
      have hf1 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := by
        have : m + 5 = (m + 3) + 2 := by omega
        rw [this, Nat.fib_add_two]
      have hf2 : Nat.fib (m + 7) = Nat.fib (m + 5) + Nat.fib (m + 6) := by
        have : m + 7 = (m + 5) + 2 := by omega
        rw [this, Nat.fib_add_two]
      have hf3 : Nat.fib (m + 6 + 1) = Nat.fib (m + 7) := rfl
      omega

private theorem alpertMax_le_succ : ∀ b : ℕ, alpertMax b ≤ alpertMax (b + 1) := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    match b with
    | 0 => simp [alpertMax]
    | 1 => simp [alpertMax]
    | 2 => simp [alpertMax]
    | 3 => simp [alpertMax, Nat.fib]
    | m + 4 =>
      have h1 : alpertMax (m + 4) = Nat.fib (m + 4) + alpertMax m := rfl
      have h2 : alpertMax (m + 4 + 1) = Nat.fib (m + 5) + alpertMax (m + 1) := rfl
      have hfm : Nat.fib (m + 4) ≤ Nat.fib (m + 5) := Nat.fib_mono (by omega)
      have hsm : alpertMax m ≤ alpertMax (m + 1) := ih m (by omega)
      omega

private theorem alpertMax_mono {a b : ℕ} (h : a ≤ b) : alpertMax a ≤ alpertMax b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]
  | succ m ih =>
    by_cases heq : a = m + 1
    · subst heq; exact le_rfl
    · exact le_trans (ih (by omega)) (alpertMax_le_succ m)

private theorem alpert_gap_partition (k : ℕ) (hk : 2 ≤ k) :
    (alpertMax k : ℤ) + 1 = (Nat.fib (k + 1) : ℤ) - (alpertMax (k - 2) : ℤ) := by
  have h := alpertMax_add_sub_two k hk
  omega

private theorem alpert_lo_pos (k : ℕ) (hk : 2 ≤ k) :
    0 < (Nat.fib k : ℤ) - (alpertMax (k - 3) : ℤ) := by
  by_cases hk3 : k ≤ 3
  · interval_cases k <;> simp [alpertMax, Nat.fib]
  · have hpart := alpert_gap_partition (k - 1) (by omega)
    have h1 : k - 1 + 1 = k := by omega
    have h2 : k - 1 - 2 = k - 3 := by omega
    rw [h1, h2] at hpart
    omega

private theorem alpert_range : ∀ (n : ℕ) (ts : List (ℕ × Bool)), ts.length = n →
    IsAlpertTerms ts → (∀ p ∈ ts, 2 ≤ p.1) →
    (∀ k rest, ts = (k, true) :: rest →
      (Nat.fib k : ℤ) - (alpertMax (k - 3) : ℤ) ≤ signedTermsVal ts ∧
      signedTermsVal ts ≤ (alpertMax k : ℤ)) ∧
    (∀ k rest, ts = (k, false) :: rest →
      -(alpertMax k : ℤ) ≤ signedTermsVal ts ∧
      signedTermsVal ts ≤ -((Nat.fib k : ℤ) - (alpertMax (k - 3) : ℤ))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ts hlen halp hge
    constructor
    · intro k rest heq
      subst heq
      have hk2 : 2 ≤ k := hge (k, true) (by simp)
      have hSk : alpertMax k = Nat.fib k + alpertMax (k - 4) := alpertMax_eq_fib_add k hk2
      cases rest with
      | nil =>
        simp only [signedTermsVal_cons_true, signedTermsVal_nil, add_zero]
        omega
      | cons q r' =>
        rcases q with ⟨j, sj⟩
        have hih := ih ((j, sj) :: r').length (by simp only [List.length_cons] at hlen ⊢; omega)
          ((j, sj) :: r') rfl halp.2 (fun p hp ↦ hge p (by simp [hp]))
        have hgap := halp.1
        have hj2 : 2 ≤ j := hge (j, sj) (by simp)
        have hpos_j := alpert_lo_pos j hj2
        cases sj with
        | true =>
          simp only [↓reduceIte] at hgap
          have ⟨hlo, hhi⟩ := hih.1 j r' rfl
          have hmono : alpertMax j ≤ alpertMax (k - 4) := alpertMax_mono (by omega)
          rw [signedTermsVal_cons_true]; omega
        | false =>
          simp only [Bool.true_eq_false, ↓reduceIte] at hgap
          have ⟨hlo, hhi⟩ := hih.2 j r' rfl
          have hmono : alpertMax j ≤ alpertMax (k - 3) := alpertMax_mono (by omega)
          rw [signedTermsVal_cons_true]; omega
    · intro k rest heq
      subst heq
      have hk2 : 2 ≤ k := hge (k, false) (by simp)
      have hSk : alpertMax k = Nat.fib k + alpertMax (k - 4) := alpertMax_eq_fib_add k hk2
      cases rest with
      | nil =>
        simp only [signedTermsVal_cons_false, signedTermsVal_nil, add_zero]
        omega
      | cons q r' =>
        rcases q with ⟨j, sj⟩
        have hih := ih ((j, sj) :: r').length (by simp only [List.length_cons] at hlen ⊢; omega)
          ((j, sj) :: r') rfl halp.2 (fun p hp ↦ hge p (by simp [hp]))
        have hgap := halp.1
        have hj2 : 2 ≤ j := hge (j, sj) (by simp)
        have hpos_j := alpert_lo_pos j hj2
        cases sj with
        | true =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hgap
          have ⟨hlo, hhi⟩ := hih.1 j r' rfl
          have hmono : alpertMax j ≤ alpertMax (k - 3) := alpertMax_mono (by omega)
          rw [signedTermsVal_cons_false]; omega
        | false =>
          simp only [↓reduceIte] at hgap
          have ⟨hlo, hhi⟩ := hih.2 j r' rfl
          have hmono : alpertMax j ≤ alpertMax (k - 4) := alpertMax_mono (by omega)
          rw [signedTermsVal_cons_false]; omega

private theorem alpertTerms_unique : ∀ (n : ℕ) (t1 t2 : List (ℕ × Bool)),
    t1.length + t2.length = n →
    IsAlpertTerms t1 → IsAlpertTerms t2 →
    (∀ p ∈ t1, 2 ≤ p.1) → (∀ p ∈ t2, 2 ≤ p.1) →
    signedTermsVal t1 = signedTermsVal t2 → t1 = t2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t1 t2 hlen h1 h2 hge1 hge2 hval
    have hsign : ∀ t, IsAlpertTerms t → (∀ p ∈ t, 2 ≤ p.1) →
        (∀ k r, t = (k, true) :: r → 0 < signedTermsVal t) ∧
        (∀ k r, t = (k, false) :: r → signedTermsVal t < 0) := by
      intro t ht hg
      have hrg := alpert_range _ t rfl ht hg
      refine ⟨fun k r heq ↦ ?_, fun k r heq ↦ ?_⟩
      · have hlo := (hrg.1 k r heq).1
        have hpos := alpert_lo_pos k (hg (k, true) (by rw [heq]; simp))
        omega
      · have hhi := (hrg.2 k r heq).2
        have hpos := alpert_lo_pos k (hg (k, false) (by rw [heq]; simp))
        omega
    have hdisj : ∀ k1 k2 : ℕ, 2 ≤ k1 → k1 < k2 →
        (alpertMax k1 : ℤ) < (Nat.fib k2 : ℤ) - (alpertMax (k2 - 3) : ℤ) := by
      intro k1 k2 hk1 hlt
      have hpart := alpert_gap_partition (k2 - 1) (by omega)
      have h1 : k2 - 1 + 1 = k2 := by omega
      have h2 : k2 - 1 - 2 = k2 - 3 := by omega
      rw [h1, h2] at hpart
      have hmono : alpertMax k1 ≤ alpertMax (k2 - 1) := alpertMax_mono (by omega)
      omega
    cases t1 with
    | nil =>
      cases t2 with
      | nil => rfl
      | cons p2 r2 =>
        rcases p2 with ⟨k2, s2⟩
        cases s2
        · have := (hsign _ h2 hge2).2 k2 r2 rfl; simp only [signedTermsVal_nil] at hval; omega
        · have := (hsign _ h2 hge2).1 k2 r2 rfl; simp only [signedTermsVal_nil] at hval; omega
    | cons p1 r1 =>
      rcases p1 with ⟨k1, s1⟩
      cases t2 with
      | nil =>
        cases s1
        · have := (hsign _ h1 hge1).2 k1 r1 rfl; simp only [signedTermsVal_nil] at hval; omega
        · have := (hsign _ h1 hge1).1 k1 r1 rfl; simp only [signedTermsVal_nil] at hval; omega
      | cons p2 r2 =>
        rcases p2 with ⟨k2, s2⟩
        have hk1 : 2 ≤ k1 := hge1 (k1, s1) (by simp)
        have hk2 : 2 ≤ k2 := hge2 (k2, s2) (by simp)
        have htail_alp : ∀ p r, IsAlpertTerms (p :: r) → IsAlpertTerms r := by
          intro p r h; cases r with | nil => exact trivial | cons _ _ => exact h.2
        cases s1 <;> cases s2
        · have hk_eq : k1 = k2 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h1lo := ((alpert_range _ _ rfl h1 hge1).2 k1 r1 rfl).1
              have h2hi := ((alpert_range _ _ rfl h2 hge2).2 k2 r2 rfl).2
              have := hdisj k1 k2 hk1 hlt; omega
            · have h2lo := ((alpert_range _ _ rfl h2 hge2).2 k2 r2 rfl).1
              have h1hi := ((alpert_range _ _ rfl h1 hge1).2 k1 r1 rfl).2
              have := hdisj k2 k1 hk2 hgt; omega
          subst hk_eq
          have hr_eq := ih (r1.length + r2.length) (by simp at hlen; omega) r1 r2 rfl
            (htail_alp _ _ h1) (htail_alp _ _ h2)
            (fun p hp ↦ hge1 p (by simp [hp])) (fun p hp ↦ hge2 p (by simp [hp]))
            (by rw [signedTermsVal_cons_false, signedTermsVal_cons_false] at hval; omega)
          rw [hr_eq]
        · have := (hsign _ h1 hge1).2 k1 r1 rfl; have := (hsign _ h2 hge2).1 k2 r2 rfl; omega
        · have := (hsign _ h1 hge1).1 k1 r1 rfl; have := (hsign _ h2 hge2).2 k2 r2 rfl; omega
        · have hk_eq : k1 = k2 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h1hi := ((alpert_range _ _ rfl h1 hge1).1 k1 r1 rfl).2
              have h2lo := ((alpert_range _ _ rfl h2 hge2).1 k2 r2 rfl).1
              have := hdisj k1 k2 hk1 hlt; omega
            · have h2hi := ((alpert_range _ _ rfl h2 hge2).1 k2 r2 rfl).2
              have h1lo := ((alpert_range _ _ rfl h1 hge1).1 k1 r1 rfl).1
              have := hdisj k2 k1 hk2 hgt; omega
          subst hk_eq
          have hr_eq := ih (r1.length + r2.length) (by simp at hlen; omega) r1 r2 rfl
            (htail_alp _ _ h1) (htail_alp _ _ h2)
            (fun p hp ↦ hge1 p (by simp [hp])) (fun p hp ↦ hge2 p (by simp [hp]))
            (by rw [signedTermsVal_cons_true, signedTermsVal_cons_true] at hval; omega)
          rw [hr_eq]

private theorem alpertTerms_exists_pos : ∀ n : ℕ, ∀ z : ℤ, z.natAbs = n →
    ∃ ts : List (ℕ × Bool), IsAlpertTerms ts ∧ (∀ p ∈ ts, 2 ≤ p.1) ∧ signedTermsVal ts = z := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hna
    by_cases hz0 : z = 0
    · exact ⟨[], trivial, by simp, by simp [hz0]⟩
    suffices hpos : ∀ m : ℕ, m = n → 0 < m →
        ∃ ts : List (ℕ × Bool), IsAlpertTerms ts ∧ (∀ p ∈ ts, 2 ≤ p.1) ∧ signedTermsVal ts = m by
      by_cases hz : 0 < z
      · lift z to ℕ using (by omega)
        exact hpos z (by omega) (by omega)
      · have hneg : 0 < -z := by omega
        lift (-z) to ℕ using (by omega) with m hm
        obtain ⟨ts, halp, hge, hval⟩ := hpos m (by omega) (by omega)
        refine ⟨negateTerms ts, (isAlpertTerms_negateTerms ts).mpr halp, ?_, ?_⟩
        · intro p hp
          rw [mem_negateTerms] at hp
          obtain ⟨y, hy, rfl⟩ := hp
          exact hge y hy
        · rw [signedTermsVal_negateTerms, hval]; omega
    intro m hm hm_pos
    have hex : ∃ k : ℕ, m ≤ alpertMax k := by
      refine ⟨m + 2, ?_⟩
      have h1 : m < Nat.fib (m + 2) := nat_lt_fib_add_two_s m
      have h2 : alpertMax (m + 2) = Nat.fib (m + 2) + alpertMax (m + 2 - 4) :=
        alpertMax_eq_fib_add (m + 2) (by omega)
      omega
    classical
    let k := Nat.find hex
    have hk_le : m ≤ alpertMax k := Nat.find_spec hex
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k ≤ 1 := by omega
      have : alpertMax k = 0 := by interval_cases k <;> rfl
      omega
    have hk_lo : (Nat.fib k : ℤ) - (alpertMax (k - 3) : ℤ) ≤ (m : ℤ) := by
      by_cases hk2' : k = 2
      · simp [hk2', alpertMax, Nat.fib]; omega
      · have hmin := Nat.find_min hex (show k - 1 < k by omega)
        have hpart := alpert_gap_partition (k - 1) (by omega)
        have h1 : k - 1 + 1 = k := by omega
        have h2 : k - 1 - 2 = k - 3 := by omega
        rw [h1, h2] at hpart
        omega
    let d : ℤ := (m : ℤ) - (Nat.fib k : ℤ)
    by_cases hd0 : d = 0
    · exact ⟨[(k, true)], trivial,
        fun p hp ↦ by simp only [List.mem_singleton] at hp; rw [hp]; omega,
        by simp only [signedTermsVal_cons_true, signedTermsVal_nil, add_zero]; omega⟩
    · have hSk := alpertMax_eq_fib_add k hk2
      have hd_lt : d.natAbs < n := by
        by_cases hdp : 0 < d
        · have : 1 ≤ Nat.fib k := Nat.fib_pos.mpr (by omega)
          omega
        · have hdn : 0 < -d := by omega
          have hle_s : (-d) ≤ (alpertMax (k - 3) : ℤ) := by omega
          have h2s : 2 * alpertMax (k - 3) < Nat.fib k := by
            by_cases hk5 : k ≤ 4
            · interval_cases k <;> simp [alpertMax, Nat.fib]
            · have hsum := alpertMax_add_sub_two (k - 3) (by omega)
              have h1 : k - 3 + 1 = k - 2 := by omega
              rw [h1] at hsum
              have hfk : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
                have hk' : k = (k - 2) + 2 := by omega
                have hk1 : k - 1 = (k - 2) + 1 := by omega
                conv_lhs => rw [hk', Nat.fib_add_two, ← hk1]
              have hmono : Nat.fib (k - 2) ≤ Nat.fib (k - 1) := Nat.fib_mono (by omega)
              omega
          omega
      obtain ⟨ts, hts_alp, hts_ge, hts_val⟩ := ih d.natAbs hd_lt d rfl
      cases ts with
      | nil => simp at hts_val; exact (hd0 hts_val.symm).elim
      | cons q r' =>
        rcases q with ⟨j, sj⟩
        have hj2 : 2 ≤ j := hts_ge (j, sj) (by simp)
        refine ⟨(k, true) :: (j, sj) :: r', ?_, ?_, ?_⟩
        · refine ⟨?_, hts_alp⟩
          cases sj with
          | true =>
            simp only [↓reduceIte]
            have hlo_j := ((alpert_range _ _ rfl hts_alp hts_ge).1 j r' rfl).1
            have hpos_j := alpert_lo_pos j hj2
            have hd_hi : d ≤ (alpertMax (k - 4) : ℤ) := by omega
            have hk4_ge2 : 2 ≤ k - 4 := by
              by_contra hlt
              have hle1 : k - 4 ≤ 1 := by omega
              have hs0 : alpertMax (k - 4) = 0 :=
                Nat.eq_zero_of_le_zero (by simpa [alpertMax] using alpertMax_mono hle1)
              omega
            have hj_le : j ≤ k - 4 := by
              by_contra hgt
              have hpart := alpert_gap_partition (j - 1) (by omega)
              have h1 : j - 1 + 1 = j := by omega
              have h2 : j - 1 - 2 = j - 3 := by omega
              rw [h1, h2] at hpart
              have hmono : alpertMax (k - 4) ≤ alpertMax (j - 1) := alpertMax_mono (by omega)
              omega
            omega
          | false =>
            simp only [Bool.true_eq_false, ↓reduceIte]
            have hhi_j := ((alpert_range _ _ rfl hts_alp hts_ge).2 j r' rfl).2
            have hpos_j := alpert_lo_pos j hj2
            have hd_lo : -(alpertMax (k - 3) : ℤ) ≤ d := by omega
            have hk3_ge2 : 2 ≤ k - 3 := by
              by_contra hlt
              have hle1 : k - 3 ≤ 1 := by omega
              have hs0 : alpertMax (k - 3) = 0 :=
                Nat.eq_zero_of_le_zero (by simpa [alpertMax] using alpertMax_mono hle1)
              omega
            have hj_le : j ≤ k - 3 := by
              by_contra hgt
              have hpart := alpert_gap_partition (j - 1) (by omega)
              have h1 : j - 1 + 1 = j := by omega
              have h2 : j - 1 - 2 = j - 3 := by omega
              rw [h1, h2] at hpart
              have hmono : alpertMax (k - 3) ≤ alpertMax (j - 1) := alpertMax_mono (by omega)
              omega
            omega
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hm'
          · exact hk2
          · exact hts_ge p (List.mem_cons.mpr hm')
        · rw [signedTermsVal_cons_true, hts_val]; omega

/-- Alpert's far-difference representation is perfect (complete and unambiguous) for all `ℤ`
(`main.tex:547-610`). -/
theorem isSignedPerfectInt_alpert : IsSignedPerfectInt alpertLang := by
  constructor
  · intro z
    obtain ⟨ts, halp, hge, hval⟩ := alpertTerms_exists_pos z.natAbs z rfl
    have hpw := isAlpertTerms_pairwise_gt ts halp
    refine ⟨wordOfSignedTerms ts, ?_, ?_⟩
    · change IsAlpertTerms (activeSignedTerms (wordOfSignedTerms ts))
      rw [activeSignedTerms_wordOfSignedTerms hge hpw]
      exact halp
    · rw [← signedTermsVal_activeSignedTerms, activeSignedTerms_wordOfSignedTerms hge hpw]
      exact hval
  · intro x hx y hy hval
    apply equalUpToLeadingZerosSigned_of_activeSignedTerms_eq
    exact alpertTerms_unique _ _ _ rfl hx hy
      (fun p hp ↦ (mem_activeSignedTerms_bounds hp).1)
      (fun p hp ↦ (mem_activeSignedTerms_bounds hp).1)
      (by rw [signedTermsVal_activeSignedTerms, signedTermsVal_activeSignedTerms]; exact hval)

/-- Paper example `[-38]_A = \bar{1}000\bar{1}001` (`main.tex:561`). -/
theorem alpert_example_neg38 :
    [.neg, .zero, .zero, .zero, .neg, .zero, .zero, .pos] ∈ alpertLang ∧
    fibValSigned [.neg, .zero, .zero, .zero, .neg, .zero, .zero, .pos] = -38 := by
  refine ⟨?_, by decide⟩
  change IsAlpertTerms (activeSignedTerms [.neg, .zero, .zero, .zero, .neg, .zero, .zero, .pos])
  simp [IsAlpertTerms]

/-! ### Exact 8-state (7 non-dead) DFA for Alpert's far-difference condition -/

private theorem isAlpertTerms_map_succ (ts : List (ℕ × Bool)) :
    IsAlpertTerms (ts.map (fun p ↦ (p.1 + 1, p.2))) ↔ IsAlpertTerms ts := by
  match ts with
  | [] => simp [IsAlpertTerms]
  | [_] => simp [IsAlpertTerms]
  | (a, sa) :: (b, sb) :: rest =>
    simp only [List.map_cons, IsAlpertTerms]
    have ih := isAlpertTerms_map_succ ((b, sb) :: rest)
    simp only [List.map_cons] at ih
    rw [ih]
    split_ifs <;> exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩

private theorem isAlpertTerms_append_singleton (ts : List (ℕ × Bool)) (q : ℕ × Bool) :
    IsAlpertTerms (ts ++ [q]) ↔
      IsAlpertTerms ts ∧
      ∀ p, ts.getLast? = some p → if p.2 = q.2 then q.1 + 4 ≤ p.1 else q.1 + 3 ≤ p.1 := by
  match ts with
  | [] => simp [IsAlpertTerms]
  | [(a, sa)] => simp [IsAlpertTerms]
  | (a, sa) :: (b, sb) :: rest =>
    simp only [List.cons_append, IsAlpertTerms, List.getLast?_cons_cons]
    have ih := isAlpertTerms_append_singleton ((b, sb) :: rest) q
    simp only [List.cons_append] at ih
    rw [ih]
    tauto

/-- Exact 8-state total DFA (7 non-dead states `0..6` + 1 dead state `7`) for Alpert's
far-difference condition (Figure 5, `main.tex:572-582`):
- `0`: `0*` or `≥ 3` trailing zeros since last nonzero
- `1, 2, 3`: last nonzero `+1` with `0, 1, 2` trailing zeros
- `4, 5, 6`: last nonzero `-1` with `0, 1, 2` trailing zeros
- `7`: dead state. -/
@[expose]
def alpertDFA : DFA SignedDigit (Fin 8) where
  step q d :=
    match q.val, d with
    | 0, .zero => 0
    | 0, .pos => 1
    | 0, .neg => 4
    | 1, .zero => 2
    | 1, _ => 7
    | 2, .zero => 3
    | 2, _ => 7
    | 3, .zero => 0
    | 3, .neg => 4
    | 3, .pos => 7
    | 4, .zero => 5
    | 4, _ => 7
    | 5, .zero => 6
    | 5, _ => 7
    | 6, .zero => 0
    | 6, .pos => 1
    | 6, .neg => 7
    | _, _ => 7
  start := 0
  accept := {q | q.val ≠ 7}

private def alpertTailState (ts : List (ℕ × Bool)) : Fin 8 :=
  match ts.getLast? with
  | none => 0
  | some (i, true) =>
      if i - 2 = 0 then 1 else if i - 2 = 1 then 2 else if i - 2 = 2 then 3 else 0
  | some (i, false) =>
      if i - 2 = 0 then 4 else if i - 2 = 1 then 5 else if i - 2 = 2 then 6 else 0

private theorem alpertDFA_eval_spec (x : List SignedDigit) :
    (IsAlpertTerms (activeSignedTerms x) →
      alpertDFA.eval x = alpertTailState (activeSignedTerms x)) ∧
    (¬ IsAlpertTerms (activeSignedTerms x) → alpertDFA.eval x = 7) := by
  induction x using List.reverseRecOn with
  | nil => simp [alpertDFA, alpertTailState, IsAlpertTerms]
  | append_singleton xs d ih =>
    have hstep : alpertDFA.eval (xs ++ [d]) = alpertDFA.step (alpertDFA.eval xs) d := by
      simp [DFA.eval]
    rw [hstep]
    cases d with
    | zero =>
      rw [activeSignedTerms_append_zero, isAlpertTerms_map_succ]
      constructor
      · intro h
        rw [ih.1 h]
        unfold alpertTailState
        rw [List.getLast?_map]
        cases hl : (activeSignedTerms xs).getLast? with
        | none => rfl
        | some p =>
          rcases p with ⟨i, s⟩
          have hi2 : 2 ≤ i := (mem_activeSignedTerms_bounds (List.mem_of_getLast? hl)).1
          cases s <;> (simp only [Option.map_some]; split_ifs <;> first | decide | omega)
      · intro h; rw [ih.2 h]; rfl
    | pos =>
      rw [activeSignedTerms_append_pos, isAlpertTerms_append_singleton, isAlpertTerms_map_succ]
      constructor
      · intro ⟨h, hlast⟩
        rw [ih.1 h]
        unfold alpertTailState
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
        cases hl : (activeSignedTerms xs).getLast? with
        | none => rfl
        | some p =>
          rcases p with ⟨i, s⟩
          have hi2 : 2 ≤ i := (mem_activeSignedTerms_bounds (List.mem_of_getLast? hl)).1
          have hc := hlast (i + 1, s) (by rw [List.getLast?_map, hl]; rfl)
          cases s <;>
            (simp only [↓reduceIte, Bool.false_eq_true] at hc
             dsimp only; split_ifs <;> first | decide | omega)
      · intro hnot
        by_cases h : IsAlpertTerms (activeSignedTerms xs)
        · rw [ih.1 h]
          unfold alpertTailState
          cases hl : (activeSignedTerms xs).getLast? with
          | none =>
            exfalso; apply hnot
            refine ⟨h, fun p hp ↦ by rw [List.getLast?_map, hl] at hp; simp at hp⟩
          | some p =>
            rcases p with ⟨i, s⟩
            have hi2 : 2 ≤ i := (mem_activeSignedTerms_bounds (List.mem_of_getLast? hl)).1
            have hfail : ¬ (if s = true then 6 ≤ i + 1 else 5 ≤ i + 1) := by
              intro hc; apply hnot
              refine ⟨h, fun q hq ↦ ?_⟩
              rw [List.getLast?_map, hl] at hq
              simp only [Option.map_some, Option.some.injEq] at hq
              subst hq; exact hc
            cases s <;>
              (simp only [↓reduceIte, Bool.false_eq_true] at hfail
               dsimp only; split_ifs <;> first | decide | omega)
        · rw [ih.2 h]; rfl
    | neg =>
      rw [activeSignedTerms_append_neg, isAlpertTerms_append_singleton, isAlpertTerms_map_succ]
      constructor
      · intro ⟨h, hlast⟩
        rw [ih.1 h]
        unfold alpertTailState
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
        cases hl : (activeSignedTerms xs).getLast? with
        | none => rfl
        | some p =>
          rcases p with ⟨i, s⟩
          have hi2 : 2 ≤ i := (mem_activeSignedTerms_bounds (List.mem_of_getLast? hl)).1
          have hc := hlast (i + 1, s) (by rw [List.getLast?_map, hl]; rfl)
          cases s <;>
            (simp only [↓reduceIte, Bool.true_eq_false] at hc
             dsimp only; split_ifs <;> first | decide | omega)
      · intro hnot
        by_cases h : IsAlpertTerms (activeSignedTerms xs)
        · rw [ih.1 h]
          unfold alpertTailState
          cases hl : (activeSignedTerms xs).getLast? with
          | none =>
            exfalso; apply hnot
            refine ⟨h, fun p hp ↦ by rw [List.getLast?_map, hl] at hp; simp at hp⟩
          | some p =>
            rcases p with ⟨i, s⟩
            have hi2 : 2 ≤ i := (mem_activeSignedTerms_bounds (List.mem_of_getLast? hl)).1
            have hfail : ¬ (if s = false then 6 ≤ i + 1 else 5 ≤ i + 1) := by
              intro hc; apply hnot
              refine ⟨h, fun q hq ↦ ?_⟩
              rw [List.getLast?_map, hl] at hq
              simp only [Option.map_some, Option.some.injEq] at hq
              subst hq; exact hc
            cases s <;>
              (simp only [↓reduceIte, Bool.true_eq_false] at hfail
               dsimp only; split_ifs <;> first | decide | omega)
        · rw [ih.2 h]; rfl

/-- `alpertDFA` accepts precisely `alpertLang`. -/
theorem alpertDFA_accepts : alpertDFA.accepts = alpertLang := by
  ext x
  change (alpertDFA.eval x).val ≠ 7 ↔ IsAlpertTerms (activeSignedTerms x)
  have hspec := alpertDFA_eval_spec x
  by_cases h : IsAlpertTerms (activeSignedTerms x)
  · rw [hspec.1 h]
    simp only [h, iff_true]
    unfold alpertTailState
    cases (activeSignedTerms x).getLast? with
    | none => decide
    | some p =>
      rcases p with ⟨i, s⟩
      cases s <;> dsimp only <;> split_ifs <;> decide
  · rw [hspec.2 h]; simp [h]

/-- Alpert's far-difference language is regular (`main.tex:572`). -/
theorem alpertLang_isRegular : alpertLang.IsRegular :=
  ⟨Fin 8, inferInstance, alpertDFA, alpertDFA_accepts⟩


end Papers.arxiv_2309_02765
