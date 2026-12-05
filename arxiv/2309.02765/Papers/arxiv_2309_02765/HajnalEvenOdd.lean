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

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Hajnal's Even and Odd Fibonacci Representations (Section 4 & Remark 6)

Formalizes Hajnal's even and odd representations from Section 4 (`main.tex:427-488, 513-537`) and
their signed-integer extensions from the `main.tex:564` footnote:
- **Hajnal's even representation** (`hajnalEvenLang`, exact 6-state total / 5 non-dead DFA
  `hajnalEvenDFA`, regularity, completeness, unambiguity, example `[14]_E = 10\bar{1}0001`, and
  the signed-integer extension `hajnalEvenIntLang` plus witness that digitwise negation does not
  preserve condition 3).
- **Hajnal's strict odd representation** (`IsHajnalOddStrict`, condition 3 applied to the full
  string `e_t ... e_2 ε` with `ε ∈ {-1, 0}`: completeness, unambiguity, regularity via
  `hajnalOddStrictDFA`, example `[14]_O = 100010\bar{1}`, and the signed-integer extension
  `IsHajnalOddIntStrict`).
- **Walnut `odd` core language** (`hajnalOddCoreLang`, exact 6-state total / 5 non-dead DFA
  `hajnalOddCoreDFA`), verifying `oddRep1` (completeness with `ε ∈ {-1, 0}`), `oddRep2`
  (unambiguity of the core language), **Remark 6** (`oddRep3`, completeness with `ε ∈ {1, 0}`),
  and the public counterexample `hajnalOddRelaxed_not_unambiguous` at `n = 2`.

## Main definitions

- `Papers.arxiv_2309_02765.NoAdjNeg`, `Papers.arxiv_2309_02765.hajnalEvenLang`,
  `Papers.arxiv_2309_02765.hajnalEvenIntLang`, `Papers.arxiv_2309_02765.hajnalEvenDFA`.
- `Papers.arxiv_2309_02765.hajnalOddVal`, `Papers.arxiv_2309_02765.IsHajnalOddStrict`,
  `Papers.arxiv_2309_02765.IsHajnalOddIntStrict`, `Papers.arxiv_2309_02765.hajnalOddStrictLang`,
  `Papers.arxiv_2309_02765.hajnalOddStrictDFA`.
- `Papers.arxiv_2309_02765.hajnalOddCoreLang`, `Papers.arxiv_2309_02765.hajnalOddCoreDFA`.

## Main results

- `Papers.arxiv_2309_02765.hajnalEvenLang_isRegular`,
  `Papers.arxiv_2309_02765.isSignedPerfectNat_hajnalEven`,
  `Papers.arxiv_2309_02765.isSignedPerfectInt_hajnalEvenInt`,
  `Papers.arxiv_2309_02765.hajnalEvenIntLang_not_neg_closed`.
- `Papers.arxiv_2309_02765.hajnalOddStrict_complete`,
  `Papers.arxiv_2309_02765.hajnalOddStrict_unambiguous`,
  `Papers.arxiv_2309_02765.hajnalOddStrictLang_isRegular`,
  `Papers.arxiv_2309_02765.hajnalOddIntStrict_complete`,
  `Papers.arxiv_2309_02765.hajnalOddIntStrict_unambiguous`.
- `Papers.arxiv_2309_02765.hajnalOddCoreLang_isRegular`,
  `Papers.arxiv_2309_02765.hajnalOddCore_unambiguous`,
  `Papers.arxiv_2309_02765.hajnalOddRelaxed_complete_neg`,
  `Papers.arxiv_2309_02765.hajnalOddRelaxed_complete_pos` (**Remark 6**),
  `Papers.arxiv_2309_02765.hajnalOddRelaxed_not_unambiguous`.
-/

public section

namespace Papers.arxiv_2309_02765

/-! ## Unified Parity Engine for Hajnal's Even and Odd Systems -/

private theorem fib_sub_add_fib' (k : ℕ) (hk : 2 ≤ k) :
    Nat.fib (k - 2) + Nat.fib (k - 1) = Nat.fib k := by
  have h1 : k = (k - 2) + 2 := by omega
  have h2 : k - 1 = (k - 2) + 1 := by omega
  conv_rhs => rw [h1, Nat.fib_add_two]
  rw [h2]

private theorem nat_lt_fib_add_two' (n : ℕ) : n < Nat.fib (n + 2) := by
  induction n with
  | zero => simp [Nat.fib]
  | succ k ih =>
    have h : k + 1 + 2 = (k + 1) + 2 := rfl
    rw [h, Nat.fib_add_two]
    have h2 : k + 1 + 1 = k + 2 := rfl
    rw [h2]
    have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    omega

/-- No two adjacent signed terms are both negative (`-1`). -/
@[expose]
def NoAdjNeg : List (ℕ × Bool) → Prop
  | [] => True
  | [_] => True
  | (_, sa) :: (b, sb) :: rest => (sa = true ∨ sb = true) ∧ NoAdjNeg ((b, sb) :: rest)

private theorem noAdjNeg_map_succ (ts : List (ℕ × Bool)) :
    NoAdjNeg (ts.map (fun p ↦ (p.1 + 1, p.2))) ↔ NoAdjNeg ts := by
  match ts with
  | [] => simp [NoAdjNeg]
  | [_] => simp [NoAdjNeg]
  | (a, sa) :: (b, sb) :: rest =>
    simp only [List.map_cons, NoAdjNeg]
    have ih := noAdjNeg_map_succ ((b, sb) :: rest)
    simp only [List.map_cons] at ih
    rw [ih]

private theorem noAdjNeg_append_singleton (ts : List (ℕ × Bool)) (q : ℕ × Bool) :
    NoAdjNeg (ts ++ [q]) ↔
      NoAdjNeg ts ∧ ∀ p, ts.getLast? = some p → p.2 = true ∨ q.2 = true := by
  match ts with
  | [] => simp [NoAdjNeg]
  | [(a, sa)] => simp [NoAdjNeg]
  | (a, sa) :: (b, sb) :: rest =>
    simp only [List.cons_append, NoAdjNeg, List.getLast?_cons_cons]
    have ih := noAdjNeg_append_singleton ((b, sb) :: rest) q
    simp only [List.cons_append] at ih
    rw [ih]
    tauto

/-- Unified term-list predicate for Hajnal's even (`r = 0`) and strict odd (`r = 1`) systems
without the positive-MSB condition (`main.tex:427-467, 564`). Note `p.1 = 1 → p.2 = false`
encodes `ε ∈ {-1, 0}` for `r = 1` and holds vacuously for `r = 0`. -/
private def IsHajnalParityChain (r : ℕ) (ts : List (ℕ × Bool)) : Prop :=
  ts.Pairwise (fun p q ↦ q.1 < p.1) ∧
  (∀ p ∈ ts, 2 - r ≤ p.1 ∧ p.1 % 2 = r ∧ (p.1 = 1 → p.2 = false)) ∧
  NoAdjNeg ts

private def IsHajnalParityTerms (r : ℕ) (ts : List (ℕ × Bool)) : Prop :=
  IsHajnalParityChain r ts ∧ ∀ p, ts.head? = some p → p.2 = true

private theorem isHajnalParityChain_tail {r : ℕ} {p : ℕ × Bool} {rest : List (ℕ × Bool)}
    (h : IsHajnalParityChain r (p :: rest)) : IsHajnalParityChain r rest := by
  refine ⟨(List.pairwise_cons.mp h.1).2, fun q hq ↦ h.2.1 q (by simp [hq]), ?_⟩
  cases rest with
  | nil => exact trivial
  | cons _ _ => exact h.2.2.2

private theorem hajnalParity_range (r : ℕ) (hr : r = 0 ∨ r = 1) :
    ∀ (n : ℕ) (ts : List (ℕ × Bool)), ts.length = n →
    IsHajnalParityChain r ts →
    (∀ k rest, ts = (k, true) :: rest →
      (Nat.fib (k - 1) : ℤ) ≤ signedTermsVal ts ∧
      signedTermsVal ts ≤ (Nat.fib (k + 1) : ℤ) - 1) ∧
    (∀ k rest, ts = (k, false) :: rest →
      (k = 1 → rest = [] ∧ signedTermsVal ts = -1) ∧
      (2 ≤ k → -(Nat.fib k : ℤ) ≤ signedTermsVal ts ∧
        signedTermsVal ts ≤ -(Nat.fib (k - 2) : ℤ) - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ts hlen hch
    have hpos_part : ∀ k rest, ts = (k, true) :: rest →
        (Nat.fib (k - 1) : ℤ) ≤ signedTermsVal ts ∧
        signedTermsVal ts ≤ (Nat.fib (k + 1) : ℤ) - 1 := by
      intro k rest heq
      subst heq
      have ⟨hk_ge, hk_mod, hk_ne1⟩ := hch.2.1 (k, true) (by simp)
      have hk2 : 2 ≤ k := by
        have : k ≠ 1 := fun h1 ↦ by simp [h1] at hk_ne1
        omega
      have hpw_k := (List.pairwise_cons.mp hch.1).1
      have hch_rest : IsHajnalParityChain r rest := isHajnalParityChain_tail hch
      have hfib_succ : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
        have h1 : k + 1 = (k - 1) + 2 := by omega
        have h2 : k = (k - 1) + 1 := by omega
        rw [h1, Nat.fib_add_two, ← h2]
      have hfib_k : Nat.fib (k - 2) + Nat.fib (k - 1) = Nat.fib k := fib_sub_add_fib' k hk2
      cases rest with
      | nil =>
        have h1 : Nat.fib (k - 1) ≤ Nat.fib k := Nat.fib_mono (by omega)
        have h2 : 1 ≤ Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
        simp only [signedTermsVal_cons_true, signedTermsVal_nil, add_zero]
        omega
      | cons q r' =>
        rcases q with ⟨j, sj⟩
        have hj_lt : j < k := hpw_k (j, sj) (by simp)
        have ⟨hj_ge, hj_mod, _⟩ := hch.2.1 (j, sj) (by simp)
        have hj_le : j + 2 ≤ k := by omega
        have hih := ih ((j, sj) :: r').length (by simp only [List.length_cons] at hlen ⊢; omega)
          ((j, sj) :: r') rfl hch_rest
        cases sj with
        | true =>
          have ⟨hlo, hhi⟩ := hih.1 j r' rfl
          have hpos_j : 1 ≤ Nat.fib (j - 1) := by
            have hj2 : 2 ≤ j := by
              have hne := (hch.2.1 (j, true) (by simp)).2.2
              have : j ≠ 1 := fun h1 ↦ by simp [h1] at hne
              omega
            exact Nat.fib_pos.mpr (by omega)
          have hmono : Nat.fib (j + 1) ≤ Nat.fib (k - 1) := Nat.fib_mono (by omega)
          have hmono2 : Nat.fib (k - 1) ≤ Nat.fib k := Nat.fib_mono (by omega)
          rw [signedTermsVal_cons_true]
          omega
        | false =>
          have hneg := hih.2 j r' rfl
          by_cases hj1 : j = 1
          · have ⟨hr_nil, hval_r⟩ := hneg.1 hj1
            rw [signedTermsVal_cons_true, hval_r]
            have hpos2 : 1 ≤ Nat.fib (k - 2) := Nat.fib_pos.mpr (by omega)
            have hpos1 : 1 ≤ Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
            omega
          · have ⟨hlo, hhi⟩ := hneg.2 (by omega)
            have hmono : Nat.fib j ≤ Nat.fib (k - 2) := Nat.fib_mono (by omega)
            have hpos1 : 1 ≤ Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
            rw [signedTermsVal_cons_true]
            omega
    refine ⟨hpos_part, ?_⟩
    intro k rest heq
    subst heq
    have hpw_k := (List.pairwise_cons.mp hch.1).1
    have hch_rest : IsHajnalParityChain r rest := isHajnalParityChain_tail hch
    refine ⟨fun hk1 ↦ ?_, fun hk2 ↦ ?_⟩
    · have hr_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons q _ =>
          have hlt := hpw_k q (by simp)
          have hge := (hch.2.1 q (by simp)).1
          omega
      subst hr_nil
      exact ⟨rfl, by simp [hk1, Nat.fib]⟩
    · have hfib_k : Nat.fib (k - 2) + Nat.fib (k - 1) = Nat.fib k := fib_sub_add_fib' k hk2
      cases rest with
      | nil =>
        have hmono : Nat.fib (k - 2) + 1 ≤ Nat.fib k := by
          have hpos1 : 1 ≤ Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
          omega
        simp only [signedTermsVal_cons_false, signedTermsVal_nil, add_zero]
        omega
      | cons q r' =>
        rcases q with ⟨j, sj⟩
        have hsj : sj = true := by
          have := hch.2.2.1
          cases sj <;> simp_all
        subst hsj
        have hj_lt : j < k := hpw_k (j, true) (by simp)
        have ⟨_, hk_mod, _⟩ := hch.2.1 (k, false) (by simp)
        have ⟨_, hj_mod, hj_ne1⟩ := hch.2.1 (j, true) (by simp)
        have hj_le : j + 2 ≤ k := by omega
        have hj2 : 2 ≤ j := by
          have : j ≠ 1 := fun h1 ↦ by simp [h1] at hj_ne1
          omega
        have hih := (ih ((j, true) :: r').length
          (by simp only [List.length_cons] at hlen ⊢; omega) ((j, true) :: r')
          rfl hch_rest).1 j r' rfl
        have hpos_j : 1 ≤ Nat.fib (j - 1) := Nat.fib_pos.mpr (by omega)
        have hmono : Nat.fib (j + 1) ≤ Nat.fib (k - 1) := Nat.fib_mono (by omega)
        rw [signedTermsVal_cons_false]
        omega

private theorem hajnalParity_unique (r : ℕ) (hr : r = 0 ∨ r = 1) :
    ∀ (n : ℕ) (t1 t2 : List (ℕ × Bool)), t1.length + t2.length = n →
    IsHajnalParityChain r t1 → IsHajnalParityChain r t2 →
    signedTermsVal t1 = signedTermsVal t2 → t1 = t2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t1 t2 hlen h1 h2 hval
    have hsign : ∀ t : List (ℕ × Bool), IsHajnalParityChain r t →
        (∀ k rest, t = (k, true) :: rest → 0 < signedTermsVal t) ∧
        (∀ k rest, t = (k, false) :: rest → signedTermsVal t < 0) := by
      intro t ht
      have hrg := hajnalParity_range r hr _ t rfl ht
      refine ⟨fun k rest heq ↦ ?_, fun k rest heq ↦ ?_⟩
      · have hlo := (hrg.1 k rest heq).1
        have hk2 : 2 ≤ k := by
          have ⟨hge, _, hne1⟩ := ht.2.1 (k, true) (by rw [heq]; simp)
          have : k ≠ 1 := fun h1 ↦ by simp [h1] at hne1
          omega
        have : 1 ≤ Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
        omega
      · have hneg := hrg.2 k rest heq
        by_cases hk1 : k = 1
        · rw [(hneg.1 hk1).2]; omega
        · have hge := (ht.2.1 (k, false) (by rw [heq]; simp)).1
          have hhi := (hneg.2 (by omega)).2
          omega
    cases t1 with
    | nil =>
      cases t2 with
      | nil => rfl
      | cons p2 r2 =>
        rcases p2 with ⟨k2, s2⟩
        cases s2
        · have := (hsign _ h2).2 k2 r2 rfl; simp only [signedTermsVal_nil] at hval; omega
        · have := (hsign _ h2).1 k2 r2 rfl; simp only [signedTermsVal_nil] at hval; omega
    | cons p1 r1 =>
      rcases p1 with ⟨k1, s1⟩
      cases t2 with
      | nil =>
        cases s1
        · have := (hsign _ h1).2 k1 r1 rfl; simp only [signedTermsVal_nil] at hval; omega
        · have := (hsign _ h1).1 k1 r1 rfl; simp only [signedTermsVal_nil] at hval; omega
      | cons p2 r2 =>
        rcases p2 with ⟨k2, s2⟩
        cases s1 <;> cases s2
        · have hk_eq : k1 = k2 := by
            have hm1 := (h1.2.1 (k1, false) (by simp)).2.1
            have hm2 := (h2.2.1 (k2, false) (by simp)).2.1
            have hg1 := (h1.2.1 (k1, false) (by simp)).1
            have hg2 := (h2.2.1 (k2, false) (by simp)).1
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hk2_ge3 : 3 ≤ k2 := by omega
              have hhi2 := ((hajnalParity_range r hr _ _ rfl h2).2 k2 r2 rfl).2 (by omega)
              have hlo1 : -(Nat.fib k1 : ℤ) ≤ signedTermsVal ((k1, false) :: r1) := by
                by_cases hk1 : k1 = 1
                · rw [((hajnalParity_range r hr _ _ rfl h1).2 k1 r1 rfl).1 hk1 |>.2, hk1]
                  simp [Nat.fib]
                · exact (((hajnalParity_range r hr _ _ rfl h1).2 k1 r1 rfl).2 (by omega)).1
              have hmono : Nat.fib k1 ≤ Nat.fib (k2 - 2) := Nat.fib_mono (by omega)
              omega
            · have hk1_ge3 : 3 ≤ k1 := by omega
              have hhi1 := ((hajnalParity_range r hr _ _ rfl h1).2 k1 r1 rfl).2 (by omega)
              have hlo2 : -(Nat.fib k2 : ℤ) ≤ signedTermsVal ((k2, false) :: r2) := by
                by_cases hk2 : k2 = 1
                · rw [((hajnalParity_range r hr _ _ rfl h2).2 k2 r2 rfl).1 hk2 |>.2, hk2]
                  simp [Nat.fib]
                · exact (((hajnalParity_range r hr _ _ rfl h2).2 k2 r2 rfl).2 (by omega)).1
              have hmono : Nat.fib k2 ≤ Nat.fib (k1 - 2) := Nat.fib_mono (by omega)
              omega
          subst hk_eq
          have hrv : signedTermsVal r1 = signedTermsVal r2 := by
            simp only [signedTermsVal_cons_false] at hval; omega
          have hr_eq := ih (r1.length + r2.length) (by simp at hlen; omega) r1 r2 rfl
            (isHajnalParityChain_tail h1) (isHajnalParityChain_tail h2) hrv
          rw [hr_eq]
        · have := (hsign _ h1).2 k1 r1 rfl; have := (hsign _ h2).1 k2 r2 rfl; omega
        · have := (hsign _ h1).1 k1 r1 rfl; have := (hsign _ h2).2 k2 r2 rfl; omega
        · have hk_eq : k1 = k2 := by
            have hm1 := (h1.2.1 (k1, true) (by simp)).2.1
            have hm2 := (h2.2.1 (k2, true) (by simp)).2.1
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hhi1 := ((hajnalParity_range r hr _ _ rfl h1).1 k1 r1 rfl).2
              have hlo2 := ((hajnalParity_range r hr _ _ rfl h2).1 k2 r2 rfl).1
              have hmono : Nat.fib (k1 + 1) ≤ Nat.fib (k2 - 1) := Nat.fib_mono (by omega)
              omega
            · have hhi2 := ((hajnalParity_range r hr _ _ rfl h2).1 k2 r2 rfl).2
              have hlo1 := ((hajnalParity_range r hr _ _ rfl h1).1 k1 r1 rfl).1
              have hmono : Nat.fib (k2 + 1) ≤ Nat.fib (k1 - 1) := Nat.fib_mono (by omega)
              omega
          subst hk_eq
          have hrv : signedTermsVal r1 = signedTermsVal r2 := by
            simp only [signedTermsVal_cons_true] at hval; omega
          have hr_eq := ih (r1.length + r2.length) (by simp at hlen; omega) r1 r2 rfl
            (isHajnalParityChain_tail h1) (isHajnalParityChain_tail h2) hrv
          rw [hr_eq]

private theorem hajnalParity_terms_max_index (r : ℕ) (hr : r = 0 ∨ r = 1)
    {ts : List (ℕ × Bool)} (hts : IsHajnalParityTerms r ts)
    {k : ℕ} (hk_mod : k % 2 = r) (hval : signedTermsVal ts < (Nat.fib (k + 1) : ℤ)) :
    ∀ p ∈ ts, p.1 ≤ k := by
  cases ts with
  | nil => simp
  | cons q rest =>
    rcases q with ⟨m, sm⟩
    have hsm : sm = true := hts.2 (m, sm) rfl
    subst hsm
    have hlo := ((hajnalParity_range r hr _ _ rfl hts.1).1 m rest rfl).1
    have hm_mod := (hts.1.2.1 (m, true) (by simp)).2.1
    have hm_le : m ≤ k := by
      by_contra hgt
      have hge : k + 2 ≤ m := by omega
      have hmono : Nat.fib (k + 1) ≤ Nat.fib (m - 1) := Nat.fib_mono (by omega)
      omega
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact hm_le
    · have hlt := (List.pairwise_cons.mp hts.1.1).1 p hmem
      omega

private theorem hajnalParity_exists_nat (r : ℕ) (hr : r = 0 ∨ r = 1) :
    ∀ n : ℕ, ∃ ts : List (ℕ × Bool), IsHajnalParityTerms r ts ∧ signedTermsVal ts = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · exact ⟨[], ⟨⟨List.Pairwise.nil, by simp, trivial⟩, by simp⟩, by simp [hn0]⟩
    have hex : ∃ m : ℕ, n < Nat.fib (2 * m + 3 + r) :=
      ⟨n, lt_of_lt_of_le (nat_lt_fib_add_two' n) (Nat.fib_mono (by omega))⟩
    classical
    let m := Nat.find hex
    have hm_lt : n < Nat.fib (2 * m + 3 + r) := Nat.find_spec hex
    let k := 2 * m + 2 + r
    have hk_mod : k % 2 = r := by omega
    have hk2 : 2 ≤ k := by omega
    have hlo_n : Nat.fib (k - 1) ≤ n := by
      cases hm : m with
      | zero =>
        have : Nat.fib (k - 1) = 1 := by
          rcases hr with rfl | rfl <;> simp [k, hm, Nat.fib]
        omega
      | succ m' =>
        have hmin := Nat.find_min hex (show m' < m by omega)
        have heq : 2 * m' + 3 + r = k - 1 := by omega
        rw [heq] at hmin
        omega
    have hhi_n : n < Nat.fib (k + 1) := by
      have heq : 2 * m + 3 + r = k + 1 := by omega
      rw [← heq]
      exact hm_lt
    by_cases hcmp : n = Nat.fib k
    · refine ⟨[(k, true)], ⟨⟨by simp, ?_, trivial⟩, by simp⟩, by simp [hcmp]⟩
      intro p hp; simp only [List.mem_singleton] at hp; subst hp
      refine ⟨by omega, hk_mod, fun h1 ↦ by omega⟩
    · by_cases hgt : Nat.fib k < n
      · let d := n - Nat.fib k
        have hfib_succ : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
          have h1 : k + 1 = (k - 1) + 2 := by omega
          have h2 : k = (k - 1) + 1 := by omega
          rw [h1, Nat.fib_add_two, ← h2]
        have hd_lt_n : d < n := by
          have : 1 ≤ Nat.fib k := Nat.fib_pos.mpr (by omega)
          omega
        obtain ⟨ts, hts, hts_val⟩ := ih d hd_lt_n
        have hts_max : ∀ p ∈ ts, p.1 ≤ k - 2 := by
          apply hajnalParity_terms_max_index r hr hts (k := k - 2) (by omega)
          have h1 : k - 2 + 1 = k - 1 := by omega
          rw [h1, hts_val]
          omega
        refine ⟨(k, true) :: ts, ⟨⟨?_, ?_, ?_⟩, by simp⟩, ?_⟩
        · rw [List.pairwise_cons]
          exact ⟨fun p hp ↦ by have := hts_max p hp; omega, hts.1.1⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hmem
          · exact ⟨by omega, hk_mod, fun h1 ↦ by omega⟩
          · exact hts.1.2.1 p hmem
        · cases ts with
          | nil => exact trivial
          | cons q qs => exact ⟨.inl rfl, hts.1.2.2⟩
        · simp only [signedTermsVal_cons_true, hts_val]; omega
      · have hn_lt : n < Nat.fib k := by omega
        have hfib_k : Nat.fib (k - 2) + Nat.fib (k - 1) = Nat.fib k := fib_sub_add_fib' k hk2
        let gap := Nat.fib k - n
        have hgap_pos : 1 ≤ gap := by omega
        have hgap_le : gap ≤ Nat.fib (k - 2) := by omega
        have hk_ge3 : 3 ≤ k := by
          by_contra hlt
          have hk2' : k = 2 := by omega
          simp [hk2', Nat.fib] at hlo_n hn_lt
          omega
        have hex_j : ∃ t : ℕ, gap ≤ Nat.fib (2 * t + (2 - r)) := by
          refine ⟨(k - 2 - (2 - r)) / 2, ?_⟩
          have heq : 2 * ((k - 2 - (2 - r)) / 2) + (2 - r) = k - 2 := by omega
          rw [heq]; exact hgap_le
        let t := Nat.find hex_j
        let j := 2 * t + (2 - r)
        have hj_ge_gap : gap ≤ Nat.fib j := Nat.find_spec hex_j
        have hj_le : j ≤ k - 2 := by
          have hle_t : t ≤ (k - 2 - (2 - r)) / 2 := by
            apply Nat.find_min' hex_j
            have heq : 2 * ((k - 2 - (2 - r)) / 2) + (2 - r) = k - 2 := by omega
            rw [heq]; exact hgap_le
          omega
        have hj_mod : j % 2 = r := by omega
        by_cases hj1 : j = 1
        · have hgap1 : gap = 1 := by
            have : Nat.fib j = 1 := by rw [hj1]; simp [Nat.fib]
            omega
          refine ⟨[(k, true), (1, false)], ⟨⟨?_, ?_, ?_⟩, by simp⟩, ?_⟩
          · simp; omega
          · intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact ⟨by omega, hk_mod, fun h1 ↦ by omega⟩
            · exact ⟨by omega, by omega, fun _ ↦ rfl⟩
          · simp [NoAdjNeg]
          · have hf1 : Nat.fib 1 = 1 := rfl
            simp only [signedTermsVal_cons_true, signedTermsVal_cons_false, signedTermsVal_nil,
              add_zero, hf1]
            omega
        · have hj2 : 2 ≤ j := by omega
          have hfib_j : Nat.fib (j - 2) + Nat.fib (j - 1) = Nat.fib j := fib_sub_add_fib' j hj2
          have hgap_gt : Nat.fib (j - 2) < gap := by
            cases ht : t with
            | zero =>
              have hj_eq : j = 2 := by omega
              simp [hj_eq, Nat.fib]; omega
            | succ t' =>
              have hmin := Nat.find_min hex_j (show t' < t by omega)
              have heq : 2 * t' + (2 - r) = j - 2 := by omega
              rw [heq] at hmin
              omega
          let u := Nat.fib j - gap
          have hu_lt_fib : u < Nat.fib (j - 1) := by omega
          have hu_lt_n : u < n := by
            have hlt_fib : Nat.fib j < Nat.fib k := by
              have h1 : Nat.fib j ≤ Nat.fib (k - 2) := Nat.fib_mono hj_le
              have hpos1 : 1 ≤ Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
              omega
            omega
          obtain ⟨ts, hts, hts_val⟩ := ih u hu_lt_n
          have hts_max : ∀ p ∈ ts, p.1 ≤ j - 2 := by
            by_cases hj2' : j = 2
            · have hu0 : u = 0 := by simp [hj2', Nat.fib] at hu_lt_fib; omega
              have hts_nil : ts = [] :=
                hajnalParity_unique r hr _ ts [] rfl hts.1
                  ⟨List.Pairwise.nil, by simp, trivial⟩ (by rw [hts_val, hu0]; rfl)
              simp [hts_nil]
            · apply hajnalParity_terms_max_index r hr hts (k := j - 2) (by omega)
              have h1 : j - 2 + 1 = j - 1 := by omega
              rw [h1, hts_val]; omega
          refine ⟨(k, true) :: (j, false) :: ts, ⟨⟨?_, ?_, ?_⟩, by simp⟩, ?_⟩
          · rw [List.pairwise_cons, List.pairwise_cons]
            refine ⟨?_, fun p hp ↦ by have := hts_max p hp; omega, hts.1.1⟩
            intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hmem
            · omega
            · have := hts_max p hmem; omega
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | hmem
            · exact ⟨by omega, hk_mod, fun h1 ↦ by omega⟩
            · exact ⟨by omega, hj_mod, fun _ ↦ rfl⟩
            · exact hts.1.2.1 p hmem
          · refine ⟨.inl rfl, ?_⟩
            cases ts with
            | nil => exact trivial
            | cons q qs => exact ⟨.inr (hts.2 q rfl), hts.1.2.2⟩
          · simp only [signedTermsVal_cons_true, signedTermsVal_cons_false, hts_val]
            omega

private theorem hajnalParity_exists_int (r : ℕ) (hr : r = 0 ∨ r = 1) (z : ℤ) :
    ∃ ts : List (ℕ × Bool), IsHajnalParityChain r ts ∧ signedTermsVal ts = z := by
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    obtain ⟨ts, hts, hval⟩ := hajnalParity_exists_nat r hr z
    exact ⟨ts, hts.1, hval⟩
  · have hpos : 0 ≤ -z := by omega
    lift (-z) to ℕ using hpos with g hg
    have hg_pos : 1 ≤ g := by omega
    have hex_j : ∃ t : ℕ, g ≤ Nat.fib (2 * t + (2 - r)) :=
      ⟨g, le_of_lt (lt_of_lt_of_le (nat_lt_fib_add_two' g) (Nat.fib_mono (by omega)))⟩
    classical
    let t := Nat.find hex_j
    let j := 2 * t + (2 - r)
    have hj_ge_g : g ≤ Nat.fib j := Nat.find_spec hex_j
    have hj_mod : j % 2 = r := by omega
    by_cases hj1 : j = 1
    · have hg1 : g = 1 := by
        have : Nat.fib j = 1 := by rw [hj1]; simp [Nat.fib]
        omega
      refine ⟨[(1, false)], ⟨by simp, ?_, trivial⟩, by simp [Nat.fib]; omega⟩
      intro p hp; simp only [List.mem_singleton] at hp; subst hp
      exact ⟨by omega, by omega, fun _ ↦ rfl⟩
    · have hj2 : 2 ≤ j := by omega
      have hfib_j : Nat.fib (j - 2) + Nat.fib (j - 1) = Nat.fib j := fib_sub_add_fib' j hj2
      have hg_gt : Nat.fib (j - 2) < g := by
        cases ht : t with
        | zero =>
          have hj_eq : j = 2 := by omega
          simp [hj_eq, Nat.fib]; omega
        | succ t' =>
          have hmin := Nat.find_min hex_j (show t' < t by omega)
          have heq : 2 * t' + (2 - r) = j - 2 := by omega
          rw [heq] at hmin
          omega
      let u := Nat.fib j - g
      have hu_lt_fib : u < Nat.fib (j - 1) := by omega
      obtain ⟨ts, hts, hts_val⟩ := hajnalParity_exists_nat r hr u
      have hts_max : ∀ p ∈ ts, p.1 ≤ j - 2 := by
        by_cases hj2' : j = 2
        · have hu0 : u = 0 := by simp [hj2', Nat.fib] at hu_lt_fib; omega
          have hts_nil : ts = [] :=
            hajnalParity_unique r hr _ ts [] rfl hts.1
              ⟨List.Pairwise.nil, by simp, trivial⟩ (by rw [hts_val, hu0]; rfl)
          simp [hts_nil]
        · apply hajnalParity_terms_max_index r hr hts (k := j - 2) (by omega)
          have h1 : j - 2 + 1 = j - 1 := by omega
          rw [h1, hts_val]; omega
      refine ⟨(j, false) :: ts, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [List.pairwise_cons]
        exact ⟨fun p hp ↦ by have := hts_max p hp; omega, hts.1.1⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact ⟨by omega, hj_mod, fun _ ↦ rfl⟩
        · exact hts.1.2.1 p hmem
      · cases ts with
        | nil => exact trivial
        | cons q qs => exact ⟨.inr (hts.2 q rfl), hts.1.2.2⟩
      · simp only [signedTermsVal_cons_false, hts_val]; omega

/-! ## Hajnal's Even Representation (`main.tex:427-451, 513-519`) -/

/-- Valid term list for Hajnal's even representation without the positive-MSB condition. -/
@[expose]
def IsHajnalEvenChain (ts : List (ℕ × Bool)) : Prop :=
  ts.Pairwise (fun p q ↦ q.1 < p.1) ∧ (∀ p ∈ ts, 2 ≤ p.1 ∧ p.1 % 2 = 0) ∧ NoAdjNeg ts

/-- Valid term list for Hajnal's even representation (conditions 1–3, `main.tex:427-436`). -/
@[expose]
def IsHajnalEvenTerms (ts : List (ℕ × Bool)) : Prop :=
  IsHajnalEvenChain ts ∧ ∀ p, ts.head? = some p → p.2 = true

/-- Language of Hajnal's even representations (`main.tex:427-445`). -/
@[expose]
def hajnalEvenLang : Language SignedDigit :=
  {x | IsHajnalEvenTerms (activeSignedTerms x)}

/-- Language of Hajnal's even representations for all `ℤ`, dropping condition 1
(`main.tex:564` footnote). -/
@[expose]
def hajnalEvenIntLang : Language SignedDigit :=
  {x | IsHajnalEvenChain (activeSignedTerms x)}

private theorem isHajnalEvenChain_iff_parity (ts : List (ℕ × Bool)) :
    IsHajnalEvenChain ts ↔ IsHajnalParityChain 0 ts := by
  constructor
  · intro ⟨h1, h2, h3⟩
    exact ⟨h1, fun p hp ↦ ⟨(h2 p hp).1, (h2 p hp).2, fun h' ↦ by have := (h2 p hp).1; omega⟩, h3⟩
  · intro ⟨h1, h2, h3⟩
    exact ⟨h1, fun p hp ↦ ⟨(h2 p hp).1, (h2 p hp).2.1⟩, h3⟩

/-- Hajnal's even representation is perfect (complete and unambiguous) for `ℕ`
(`main.tex:427-445, 513-519`). -/
theorem isSignedPerfectNat_hajnalEven : IsSignedPerfectNat hajnalEvenLang := by
  constructor
  · intro n
    obtain ⟨ts, hts, hval⟩ := hajnalParity_exists_nat 0 (.inl rfl) n
    have hge : ∀ p ∈ ts, 2 ≤ p.1 := fun p hp ↦ (hts.1.2.1 p hp).1
    refine ⟨wordOfSignedTerms ts, ?_, ?_⟩
    · change IsHajnalEvenTerms (activeSignedTerms (wordOfSignedTerms ts))
      rw [activeSignedTerms_wordOfSignedTerms hge hts.1.1]
      exact ⟨(isHajnalEvenChain_iff_parity ts).mpr hts.1, hts.2⟩
    · rw [← signedTermsVal_activeSignedTerms, activeSignedTerms_wordOfSignedTerms hge hts.1.1]
      exact hval
  · intro x hx y hy hval
    apply equalUpToLeadingZerosSigned_of_activeSignedTerms_eq
    exact hajnalParity_unique 0 (.inl rfl) _ _ _ rfl
      ((isHajnalEvenChain_iff_parity _).mp hx.1)
      ((isHajnalEvenChain_iff_parity _).mp hy.1)
      (by rw [signedTermsVal_activeSignedTerms, signedTermsVal_activeSignedTerms]; exact hval)

/-- Dropping the positive-MSB condition makes Hajnal's even system perfect for all `ℤ`
(`main.tex:564` footnote). -/
theorem isSignedPerfectInt_hajnalEvenInt : IsSignedPerfectInt hajnalEvenIntLang := by
  constructor
  · intro z
    obtain ⟨ts, hts, hval⟩ := hajnalParity_exists_int 0 (.inl rfl) z
    have hge : ∀ p ∈ ts, 2 ≤ p.1 := fun p hp ↦ (hts.2.1 p hp).1
    refine ⟨wordOfSignedTerms ts, ?_, ?_⟩
    · change IsHajnalEvenChain (activeSignedTerms (wordOfSignedTerms ts))
      rw [activeSignedTerms_wordOfSignedTerms hge hts.1]
      exact (isHajnalEvenChain_iff_parity ts).mpr hts
    · rw [← signedTermsVal_activeSignedTerms, activeSignedTerms_wordOfSignedTerms hge hts.1]
      exact hval
  · intro x hx y hy hval
    apply equalUpToLeadingZerosSigned_of_activeSignedTerms_eq
    exact hajnalParity_unique 0 (.inl rfl) _ _ _ rfl
      ((isHajnalEvenChain_iff_parity _).mp hx)
      ((isHajnalEvenChain_iff_parity _).mp hy)
      (by rw [signedTermsVal_activeSignedTerms, signedTermsVal_activeSignedTerms]; exact hval)

/-- Paper example `[14]_E = 10\bar{1}0001` (`main.tex:438`). -/
theorem hajnalEven_example_14 :
    [.pos, .zero, .neg, .zero, .zero, .zero, .pos] ∈ hajnalEvenLang ∧
    fibValSigned [.pos, .zero, .neg, .zero, .zero, .zero, .pos] = 14 := by
  refine ⟨?_, by decide⟩
  refine ⟨⟨by decide, by decide, ?_⟩, by simp⟩
  simp [NoAdjNeg]

/-- Although `hajnalEvenIntLang` is perfect for all `ℤ`, digitwise negation does NOT preserve it
(contrast `main.tex:564` footnote): `[4]_E = 101` belongs to `hajnalEvenIntLang`, while its
digitwise negation `\bar{1}0\bar{1}` has two adjacent `-1` terms. -/
theorem hajnalEvenIntLang_not_neg_closed :
    ∃ x ∈ hajnalEvenIntLang, x.map SignedDigit.negate ∉ hajnalEvenIntLang := by
  refine ⟨[.pos, .zero, .pos], ?_, ?_⟩
  · exact ⟨by decide, by decide, by simp [NoAdjNeg]⟩
  · intro h
    have hno := h.2.2
    simp [NoAdjNeg] at hno

/-- Exact 6-state total DFA (5 non-dead states `0..4` + 1 dead state `5`) for Hajnal's even
representation (`main.tex:444-451`, Figure 3).
- `0`: `0*` (accept)
- `1`: last nonzero `+1`, all active indices currently even (accept)
- `2`: last nonzero `+1`, all active indices currently odd (reject)
- `3`: last nonzero `-1`, all active indices currently even (accept)
- `4`: last nonzero `-1`, all active indices currently odd (reject)
- `5`: dead (reject). -/
@[expose]
def hajnalEvenDFA : DFA SignedDigit (Fin 6) where
  step q d :=
    match q.val, d with
    | 0, .zero => 0
    | 0, .pos => 1
    | 0, .neg => 5
    | 1, .zero => 2
    | 1, _ => 5
    | 2, .zero => 1
    | 2, .pos => 1
    | 2, .neg => 3
    | 3, .zero => 4
    | 3, _ => 5
    | 4, .zero => 3
    | 4, .pos => 1
    | 4, .neg => 5
    | _, _ => 5
  start := 0
  accept := {q | q = 0 ∨ q = 1 ∨ q = 3}

/-- Parity-agnostic valid prefix condition for Hajnal's even/odd DFAs: all active terms have the
same parity `p ∈ {0, 1}`, positive MSB, and no two adjacent `-1`s. -/
@[expose]
def SameParityValid (p : ℕ) (ts : List (ℕ × Bool)) : Prop :=
  (∀ q ∈ ts, q.1 % 2 = p) ∧ NoAdjNeg ts ∧ ∀ q, ts.head? = some q → q.2 = true

private theorem sameParityValid_map_succ (p : ℕ) (hp : p = 0 ∨ p = 1) (ts : List (ℕ × Bool)) :
    SameParityValid (1 - p) (ts.map (fun q ↦ (q.1 + 1, q.2))) ↔ SameParityValid p ts := by
  simp only [SameParityValid, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, noAdjNeg_map_succ]
  constructor
  · intro ⟨h1, h2, h3⟩
    refine ⟨fun q hq ↦ by have := h1 q hq; omega, h2, fun q hq ↦ ?_⟩
    exact h3 (q.1 + 1, q.2) (by rw [List.head?_map, hq]; rfl)
  · intro ⟨h1, h2, h3⟩
    refine ⟨fun q hq ↦ by have := h1 q hq; omega, h2, fun q hq ↦ ?_⟩
    rw [List.head?_map, Option.map_eq_some_iff] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    exact h3 q0 hq0

private theorem hajnalEvenDFA_eval_spec (x : List SignedDigit) :
    (activeSignedTerms x = [] → hajnalEvenDFA.eval x = 0) ∧
    (∀ i, SameParityValid 0 (activeSignedTerms x) →
      (activeSignedTerms x).getLast? = some (i, true) → hajnalEvenDFA.eval x = 1) ∧
    (∀ i, SameParityValid 1 (activeSignedTerms x) →
      (activeSignedTerms x).getLast? = some (i, true) → hajnalEvenDFA.eval x = 2) ∧
    (∀ i, SameParityValid 0 (activeSignedTerms x) →
      (activeSignedTerms x).getLast? = some (i, false) → hajnalEvenDFA.eval x = 3) ∧
    (∀ i, SameParityValid 1 (activeSignedTerms x) →
      (activeSignedTerms x).getLast? = some (i, false) → hajnalEvenDFA.eval x = 4) ∧
    (¬ SameParityValid 0 (activeSignedTerms x) → ¬ SameParityValid 1 (activeSignedTerms x) →
      hajnalEvenDFA.eval x = 5) := by
  induction x using List.reverseRecOn with
  | nil => simp [hajnalEvenDFA, SameParityValid, NoAdjNeg]
  | append_singleton xs d ih =>
    have hstep : hajnalEvenDFA.eval (xs ++ [d]) = hajnalEvenDFA.step (hajnalEvenDFA.eval xs) d := by
      simp [DFA.eval]
    rw [hstep]
    cases d with
    | zero =>
      rw [activeSignedTerms_append_zero]
      have h01 := sameParityValid_map_succ 1 (.inr rfl) (activeSignedTerms xs)
      have h10 := sameParityValid_map_succ 0 (.inl rfl) (activeSignedTerms xs)
      simp only [Nat.sub_self, Nat.sub_zero] at h01 h10
      refine ⟨fun h ↦ ?_, fun i hv hl ↦ ?_, fun i hv hl ↦ ?_, fun i hv hl ↦ ?_,
        fun i hv hl ↦ ?_, fun hn0 hn1 ↦ ?_⟩
      · rw [ih.1 (List.map_eq_nil_iff.mp h)]; rfl
      · rw [List.getLast?_map, Option.map_eq_some_iff] at hl
        obtain ⟨⟨i0, s0⟩, hl0, hp⟩ := hl
        simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
        rw [ih.2.2.1 i0 (h01.mp hv) hl0]; rfl
      · rw [List.getLast?_map, Option.map_eq_some_iff] at hl
        obtain ⟨⟨i0, s0⟩, hl0, hp⟩ := hl
        simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
        rw [ih.2.1 i0 (h10.mp hv) hl0]; rfl
      · rw [List.getLast?_map, Option.map_eq_some_iff] at hl
        obtain ⟨⟨i0, s0⟩, hl0, hp⟩ := hl
        simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
        rw [ih.2.2.2.2.1 i0 (h01.mp hv) hl0]; rfl
      · rw [List.getLast?_map, Option.map_eq_some_iff] at hl
        obtain ⟨⟨i0, s0⟩, hl0, hp⟩ := hl
        simp only [Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
        rw [ih.2.2.2.1 i0 (h10.mp hv) hl0]; rfl
      · rw [ih.2.2.2.2.2 (fun h ↦ hn1 (h10.mpr h)) (fun h ↦ hn0 (h01.mpr h))]; rfl
    | pos =>
      rw [activeSignedTerms_append_pos]
      have hlast_ne : ∀ ts : List (ℕ × Bool), (ts ++ [(2, true)]).getLast? = some (2, true) := by
        intro ts; rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      have hnot1 : ¬ SameParityValid 1
          ((activeSignedTerms xs).map (fun p ↦ (p.1 + 1, p.2)) ++ [(2, true)]) := by
        intro hv; have := hv.1 (2, true) (by simp); omega
      refine ⟨fun h ↦ by simp at h, fun i hv _ ↦ ?_, fun i hv _ ↦ (hnot1 hv).elim,
        fun i _ hl ↦ by rw [hlast_ne] at hl; simp at hl,
        fun i hv _ ↦ (hnot1 hv).elim, fun hn0 _ ↦ ?_⟩
      · by_cases hxs : activeSignedTerms xs = []
        · rw [ih.1 hxs]; rfl
        · obtain ⟨⟨i0, s0⟩, hl0⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hxs)
          have hmap_ne : (activeSignedTerms xs).map (fun p ↦ (p.1 + 1, p.2)) ≠ [] := by
            simp [hxs]
          have hv_xs : SameParityValid 1 (activeSignedTerms xs) := by
            refine ⟨fun q hq ↦ ?_, ?_, ?_⟩
            · have := hv.1 (q.1 + 1, q.2) (List.mem_append_left _ (List.mem_map_of_mem hq))
              omega
            · exact (noAdjNeg_map_succ _).mp ((noAdjNeg_append_singleton _ _).mp hv.2.1).1
            · intro q hq
              have hhead : ((activeSignedTerms xs).map (fun (p : ℕ × Bool) ↦ (p.1 + 1, p.2)) ++
                  [(2, true)]).head? = some (q.1 + 1, q.2) := by
                rw [List.head?_append_of_ne_nil _ hmap_ne, List.head?_map, hq]; rfl
              exact hv.2.2 (q.1 + 1, q.2) hhead
          cases s0
          · rw [ih.2.2.2.2.1 i0 hv_xs hl0]; rfl
          · rw [ih.2.2.1 i0 hv_xs hl0]; rfl
      · by_cases hxs : activeSignedTerms xs = []
        · exfalso; apply hn0; rw [hxs]; simp [SameParityValid, NoAdjNeg]
        · by_cases hv1 : SameParityValid 1 (activeSignedTerms xs)
          · exfalso; apply hn0
            have hmap_ne : (activeSignedTerms xs).map (fun p ↦ (p.1 + 1, p.2)) ≠ [] := by
              simp [hxs]
            have h01 := (sameParityValid_map_succ 1 (.inr rfl) (activeSignedTerms xs)).mpr hv1
            simp only [Nat.sub_self] at h01
            refine ⟨fun q hq ↦ ?_, (noAdjNeg_append_singleton _ _).mpr ⟨h01.2.1, by simp⟩, ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with hm | rfl
              · exact h01.1 q hm
              · rfl
            · intro q hq
              rw [List.head?_append_of_ne_nil _ hmap_ne] at hq
              exact h01.2.2 q hq
          · by_cases hv0 : SameParityValid 0 (activeSignedTerms xs)
            · obtain ⟨⟨i0, s0⟩, hl0⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hxs)
              cases s0
              · rw [ih.2.2.2.1 i0 hv0 hl0]; rfl
              · rw [ih.2.1 i0 hv0 hl0]; rfl
            · rw [ih.2.2.2.2.2 hv0 hv1]; rfl
    | neg =>
      rw [activeSignedTerms_append_neg]
      have hlast_ne : ∀ ts : List (ℕ × Bool), (ts ++ [(2, false)]).getLast? = some (2, false) := by
        intro ts; rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      have hnot1 : ¬ SameParityValid 1
          ((activeSignedTerms xs).map (fun p ↦ (p.1 + 1, p.2)) ++ [(2, false)]) := by
        intro hv; have := hv.1 (2, false) (by simp); omega
      refine ⟨fun h ↦ by simp at h, fun i _ hl ↦ by rw [hlast_ne] at hl; simp at hl,
        fun i hv _ ↦ (hnot1 hv).elim, fun i hv _ ↦ ?_,
        fun i hv _ ↦ (hnot1 hv).elim, fun hn0 _ ↦ ?_⟩
      · by_cases hxs : activeSignedTerms xs = []
        · exfalso; have := hv.2.2 (2, false) (by simp [hxs]); simp at this
        · obtain ⟨⟨i0, s0⟩, hl0⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hxs)
          have hmap_ne : (activeSignedTerms xs).map (fun p ↦ (p.1 + 1, p.2)) ≠ [] := by
            simp [hxs]
          have hno_pair := ((noAdjNeg_append_singleton _ _).mp hv.2.1).2 (i0 + 1, s0)
            (by rw [List.getLast?_map, hl0]; rfl)
          have hs0 : s0 = true := by cases s0 <;> simp_all
          subst hs0
          have hv_xs : SameParityValid 1 (activeSignedTerms xs) := by
            refine ⟨fun q hq ↦ ?_, ?_, ?_⟩
            · have := hv.1 (q.1 + 1, q.2) (List.mem_append_left _ (List.mem_map_of_mem hq))
              omega
            · exact (noAdjNeg_map_succ _).mp ((noAdjNeg_append_singleton _ _).mp hv.2.1).1
            · intro q hq
              have hhead : ((activeSignedTerms xs).map (fun (p : ℕ × Bool) ↦ (p.1 + 1, p.2)) ++
                  [(2, false)]).head? = some (q.1 + 1, q.2) := by
                rw [List.head?_append_of_ne_nil _ hmap_ne, List.head?_map, hq]; rfl
              exact hv.2.2 (q.1 + 1, q.2) hhead
          rw [ih.2.2.1 i0 hv_xs hl0]; rfl
      · by_cases hxs : activeSignedTerms xs = []
        · rw [ih.1 hxs]; rfl
        · by_cases hv1 : SameParityValid 1 (activeSignedTerms xs)
          · obtain ⟨⟨i0, s0⟩, hl0⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hxs)
            cases s0 with
            | false => rw [ih.2.2.2.2.1 i0 hv1 hl0]; rfl
            | true =>
              exfalso; apply hn0
              have hmap_ne : (activeSignedTerms xs).map (fun p ↦ (p.1 + 1, p.2)) ≠ [] := by
                simp [hxs]
              have h01 := (sameParityValid_map_succ 1 (.inr rfl) (activeSignedTerms xs)).mpr hv1
              simp only [Nat.sub_self] at h01
              refine ⟨fun q hq ↦ ?_, (noAdjNeg_append_singleton _ _).mpr ⟨h01.2.1, ?_⟩, ?_⟩
              · simp only [List.mem_append, List.mem_singleton] at hq
                rcases hq with hm | rfl
                · exact h01.1 q hm
                · rfl
              · intro p hp
                rw [List.getLast?_map, hl0] at hp
                simp only [Option.map_some, Option.some.injEq] at hp
                subst hp; exact .inl rfl
              · intro q hq
                rw [List.head?_append_of_ne_nil _ hmap_ne] at hq
                exact h01.2.2 q hq
          · by_cases hv0 : SameParityValid 0 (activeSignedTerms xs)
            · obtain ⟨⟨i0, s0⟩, hl0⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hxs)
              cases s0
              · rw [ih.2.2.2.1 i0 hv0 hl0]; rfl
              · rw [ih.2.1 i0 hv0 hl0]; rfl
            · rw [ih.2.2.2.2.2 hv0 hv1]; rfl

/-- `hajnalEvenDFA` accepts precisely `hajnalEvenLang`. -/
theorem hajnalEvenDFA_accepts : hajnalEvenDFA.accepts = hajnalEvenLang := by
  ext x
  change (hajnalEvenDFA.eval x = 0 ∨ hajnalEvenDFA.eval x = 1 ∨ hajnalEvenDFA.eval x = 3) ↔
    IsHajnalEvenTerms (activeSignedTerms x)
  have hspec := hajnalEvenDFA_eval_spec x
  have hiff : IsHajnalEvenTerms (activeSignedTerms x) ↔
      SameParityValid 0 (activeSignedTerms x) := by
    constructor
    · intro ⟨⟨_, h2, h3⟩, h4⟩; exact ⟨fun q hq ↦ (h2 q hq).2, h3, h4⟩
    · intro ⟨h1, h2, h3⟩
      exact ⟨⟨activeSignedTerms_pairwise_gt x,
        fun q hq ↦ ⟨(mem_activeSignedTerms_bounds hq).1, h1 q hq⟩, h2⟩, h3⟩
  rw [hiff]
  by_cases hnil : activeSignedTerms x = []
  · rw [hspec.1 hnil, hnil]; simp [SameParityValid, NoAdjNeg]
  · by_cases hv0 : SameParityValid 0 (activeSignedTerms x)
    · obtain ⟨⟨i, s⟩, hl⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hnil)
      cases s
      · rw [hspec.2.2.2.1 i hv0 hl]; simp [hv0]
      · rw [hspec.2.1 i hv0 hl]; simp [hv0]
    · by_cases hv1 : SameParityValid 1 (activeSignedTerms x)
      · obtain ⟨⟨i, s⟩, hl⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hnil)
        cases s
        · rw [hspec.2.2.2.2.1 i hv1 hl]; simp [hv0]
        · rw [hspec.2.2.1 i hv1 hl]; simp [hv0]
      · rw [hspec.2.2.2.2.2 hv0 hv1]; simp [hv0]

/-- Hajnal's even language is regular (`main.tex:389, 444`). -/
theorem hajnalEvenLang_isRegular : hajnalEvenLang.IsRegular :=
  ⟨Fin 6, inferInstance, hajnalEvenDFA, hajnalEvenDFA_accepts⟩

/-! ## Hajnal's Odd Representation, Walnut `odd`, and Remark 6 (`main.tex:454-488, 520-537`) -/

/-- Value of a Hajnal odd representation `e_t ... e_2 ε` (`main.tex:454-457`). -/
@[expose]
def hajnalOddVal (x : List SignedDigit) (eps : SignedDigit) : ℤ :=
  fibValSigned x + eps.toInt

/-- Active signed terms of `e_t ... e_2 ε` (indices `≥ 3` from `x` plus `(1, false)` if
`eps = .neg`). -/
@[expose]
def oddSignedTerms (x : List SignedDigit) (eps : SignedDigit) : List (ℕ × Bool) :=
  activeSignedTerms x ++ if eps = .neg then [(1, false)] else []

private theorem signedTermsVal_oddSignedTerms (x : List SignedDigit) {eps : SignedDigit}
    (heps : eps = .zero ∨ eps = .neg) :
    signedTermsVal (oddSignedTerms x eps) = hajnalOddVal x eps := by
  have haux : ∀ ts : List (ℕ × Bool),
      signedTermsVal (ts ++ [(1, false)]) = signedTermsVal ts - 1 := by
    intro ts
    induction ts with
    | nil => simp [Nat.fib]
    | cons p ps ih =>
      rcases p with ⟨i, b⟩
      cases b <;> simp [ih] <;> ring
  rcases heps with rfl | rfl
  · simp [oddSignedTerms, hajnalOddVal, signedTermsVal_activeSignedTerms]
  · simp [oddSignedTerms, hajnalOddVal, haux, signedTermsVal_activeSignedTerms]; ring

/-- Strict Hajnal odd conditions without condition 1 (positive MSB), for all integers `ℤ`
(`main.tex:454-467, 564` footnote). -/
@[expose]
def IsHajnalOddIntStrict (x : List SignedDigit) (eps : SignedDigit) : Prop :=
  (eps = .zero ∨ eps = .neg) ∧
  (∀ p ∈ oddSignedTerms x eps, p.1 % 2 = 1) ∧
  NoAdjNeg (oddSignedTerms x eps)

/-- Strict Hajnal odd representation conditions (conditions 1–3 of `main.tex:458-467` applied to
the full string `e_t ... e_2 ε` including `ε ∈ {-1, 0}`). -/
@[expose]
def IsHajnalOddStrict (x : List SignedDigit) (eps : SignedDigit) : Prop :=
  IsHajnalOddIntStrict x eps ∧ ∀ p, (oddSignedTerms x eps).head? = some p → p.2 = true

private theorem isHajnalOddIntStrict_iff_parity (x : List SignedDigit) {eps : SignedDigit}
    (heps : eps = .zero ∨ eps = .neg) :
    IsHajnalOddIntStrict x eps ↔ IsHajnalParityChain 1 (oddSignedTerms x eps) := by
  have hpw : (oddSignedTerms x eps).Pairwise (fun p q ↦ q.1 < p.1) := by
    rcases heps with rfl | rfl
    · simpa [oddSignedTerms] using activeSignedTerms_pairwise_gt x
    · simp only [oddSignedTerms, ↓reduceIte, List.pairwise_append, List.pairwise_singleton,
        List.mem_singleton, forall_eq, true_and]
      exact ⟨activeSignedTerms_pairwise_gt x,
        fun p hp ↦ by have := (mem_activeSignedTerms_bounds hp).1; omega⟩
  have h1 : ∀ p ∈ oddSignedTerms x eps, 1 ≤ p.1 ∧ (p.1 = 1 → p.2 = false) := by
    intro p hp
    rcases heps with rfl | rfl
    · simp only [oddSignedTerms, reduceCtorEq, ↓reduceIte, List.append_nil] at hp
      have := (mem_activeSignedTerms_bounds hp).1
      exact ⟨by omega, fun h' ↦ by omega⟩
    · simp only [oddSignedTerms, ↓reduceIte, List.mem_append, List.mem_singleton] at hp
      rcases hp with hm | rfl
      · have := (mem_activeSignedTerms_bounds hm).1
        exact ⟨by omega, fun h' ↦ by omega⟩
      · exact ⟨le_rfl, fun _ ↦ rfl⟩
  constructor
  · intro ⟨_, hmod, hno⟩
    exact ⟨hpw, fun p hp ↦ ⟨(h1 p hp).1, hmod p hp, (h1 p hp).2⟩, hno⟩
  · intro ⟨_, hdom, hno⟩
    exact ⟨heps, fun p hp ↦ (hdom p hp).2.1, hno⟩

private theorem oddSignedTerms_split {ts : List (ℕ × Bool)}
    (hts : IsHajnalParityChain 1 ts) :
    ∃ x eps, (eps = .zero ∨ eps = .neg) ∧ oddSignedTerms x eps = ts := by
  have hsplit : ∀ l : List (ℕ × Bool),
      l.Pairwise (fun p q ↦ q.1 < p.1) →
      (∀ p ∈ l, 1 ≤ p.1 ∧ (p.1 = 1 → p.2 = false)) →
      ∃ l2 : List (ℕ × Bool), ∃ eps : SignedDigit,
        (eps = .zero ∨ eps = .neg) ∧
        (∀ p ∈ l2, 2 ≤ p.1) ∧
        l2.Pairwise (fun p q ↦ q.1 < p.1) ∧
        l = l2 ++ if eps = .neg then [(1, false)] else [] := by
    intro l
    induction l with
    | nil =>
      intro _ _; exact ⟨[], .zero, .inl rfl, by simp, List.Pairwise.nil, by simp⟩
    | cons p ps ih =>
      intro hpw hdom
      rcases p with ⟨i, b⟩
      by_cases hi1 : i = 1
      · subst hi1
        have hb : b = false := (hdom (1, b) (by simp)).2 rfl
        subst hb
        have hps_nil : ps = [] := by
          cases ps with
          | nil => rfl
          | cons q _ =>
            have hlt := (List.pairwise_cons.mp hpw).1 q (by simp)
            have hge := (hdom q (by simp)).1
            omega
        subst hps_nil
        exact ⟨[], .neg, .inr rfl, by simp, List.Pairwise.nil, by simp⟩
      · have hi2 : 2 ≤ i := by have := (hdom (i, b) (by simp)).1; omega
        obtain ⟨l2, eps, heps, hl2_ge, hl2_pw, hps_eq⟩ :=
          ih (List.pairwise_cons.mp hpw).2 (fun q hq ↦ hdom q (by simp [hq]))
        refine ⟨(i, b) :: l2, eps, heps, ?_, ?_, by rw [hps_eq]; simp⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hm
          · exact hi2
          · exact hl2_ge q hm
        · rw [List.pairwise_cons]
          refine ⟨fun q hq ↦ ?_, hl2_pw⟩
          have hq_ps : q ∈ ps := by rw [hps_eq]; simp [hq]
          exact (List.pairwise_cons.mp hpw).1 q hq_ps
  obtain ⟨l2, eps, heps, hl2_ge, hl2_pw, hts_eq⟩ :=
    hsplit ts hts.1 (fun p hp ↦ ⟨(hts.2.1 p hp).1, (hts.2.1 p hp).2.2⟩)
  refine ⟨wordOfSignedTerms l2, eps, heps, ?_⟩
  simp only [oddSignedTerms, activeSignedTerms_wordOfSignedTerms hl2_ge hl2_pw]
  exact hts_eq.symm

/-- Completeness of strict Hajnal odd representation for `ℕ` (`main.tex:454-467`). -/
theorem hajnalOddStrict_complete (n : ℕ) :
    ∃ x eps, IsHajnalOddStrict x eps ∧ hajnalOddVal x eps = (n : ℤ) := by
  obtain ⟨ts, hts, hval⟩ := hajnalParity_exists_nat 1 (.inr rfl) n
  obtain ⟨x, eps, heps, hodd⟩ := oddSignedTerms_split hts.1
  refine ⟨x, eps, ⟨(isHajnalOddIntStrict_iff_parity x heps).mpr (hodd.symm ▸ hts.1), ?_⟩, ?_⟩
  · rw [hodd]; exact hts.2
  · rw [← signedTermsVal_oddSignedTerms x heps, hodd]; exact hval

/-- Unambiguity of strict Hajnal odd representation (including the signed-integer extension). -/
theorem hajnalOddIntStrict_unambiguous {x y : List SignedDigit} {ex ey : SignedDigit}
    (hx : IsHajnalOddIntStrict x ex) (hy : IsHajnalOddIntStrict y ey)
    (hval : hajnalOddVal x ex = hajnalOddVal y ey) :
    EqualUpToLeadingZerosSigned x y ∧ ex = ey := by
  have hodd_eq : oddSignedTerms x ex = oddSignedTerms y ey :=
    hajnalParity_unique 1 (.inr rfl) _ _ _ rfl
      ((isHajnalOddIntStrict_iff_parity x hx.1).mp hx)
      ((isHajnalOddIntStrict_iff_parity y hy.1).mp hy)
      (by rw [signedTermsVal_oddSignedTerms x hx.1, signedTermsVal_oddSignedTerms y hy.1]
          exact hval)
  have heps_eq : ex = ey := by
    rcases hx.1 with rfl | rfl <;> rcases hy.1 with rfl | rfl
    · rfl
    · exfalso
      have hmem : (1, false) ∈ activeSignedTerms x := by
        have h : (1, false) ∈ oddSignedTerms x .zero := by rw [hodd_eq]; simp [oddSignedTerms]
        simpa [oddSignedTerms] using h
      have := (mem_activeSignedTerms_bounds hmem).1; omega
    · exfalso
      have hmem : (1, false) ∈ activeSignedTerms y := by
        have h : (1, false) ∈ oddSignedTerms y .zero := by rw [← hodd_eq]; simp [oddSignedTerms]
        simpa [oddSignedTerms] using h
      have := (mem_activeSignedTerms_bounds hmem).1; omega
    · rfl
  subst heps_eq
  refine ⟨equalUpToLeadingZerosSigned_of_activeSignedTerms_eq ?_, rfl⟩
  rcases hx.1 with rfl | rfl
  · simpa [oddSignedTerms] using hodd_eq
  · simp only [oddSignedTerms, ↓reduceIte, List.append_cancel_right_eq] at hodd_eq
    exact hodd_eq

/-- Unambiguity of strict Hajnal odd representation for `ℕ` (`main.tex:454-467`). -/
theorem hajnalOddStrict_unambiguous {x y : List SignedDigit} {ex ey : SignedDigit}
    (hx : IsHajnalOddStrict x ex) (hy : IsHajnalOddStrict y ey)
    (hval : hajnalOddVal x ex = hajnalOddVal y ey) :
    EqualUpToLeadingZerosSigned x y ∧ ex = ey :=
  hajnalOddIntStrict_unambiguous hx.1 hy.1 hval

/-- Completeness of strict Hajnal odd representation without condition 1 for all `ℤ`
(`main.tex:564` footnote). -/
theorem hajnalOddIntStrict_complete (z : ℤ) :
    ∃ x eps, IsHajnalOddIntStrict x eps ∧ hajnalOddVal x eps = z := by
  obtain ⟨ts, hts, hval⟩ := hajnalParity_exists_int 1 (.inr rfl) z
  obtain ⟨x, eps, heps, hodd⟩ := oddSignedTerms_split hts
  refine ⟨x, eps, (isHajnalOddIntStrict_iff_parity x heps).mpr (hodd.symm ▸ hts), ?_⟩
  rw [← signedTermsVal_oddSignedTerms x heps, hodd]; exact hval

/-- Paper example `[14]_O = 100010\bar{1}` (`main.tex:469-470`). -/
theorem hajnalOddStrict_example_14 :
    IsHajnalOddStrict [.pos, .zero, .zero, .zero, .pos, .zero] .neg ∧
    hajnalOddVal [.pos, .zero, .zero, .zero, .pos, .zero] .neg = 14 := by
  refine ⟨⟨⟨.inr rfl, by decide, ?_⟩, by simp [oddSignedTerms]⟩, by decide⟩
  simp [oddSignedTerms, NoAdjNeg]

/-! ### Walnut `odd` Core Language, Remark 6, and Relaxed-Odd Ambiguity Counterexample -/

/-- Language `odd` defined in Walnut (`main.tex:475-478`): signed-digit strings `e_t ... e_2`
with positive MSB, only odd-indexed positions nonzero, and no two adjacent `-1`s. -/
@[expose]
def hajnalOddCoreLang : Language SignedDigit :=
  {x | SameParityValid 1 (activeSignedTerms x)}

/-- Exact 6-state total DFA (5 non-dead states `0..4` + 1 dead state `5`) for Walnut's `odd`
core language (`main.tex:475-486`, Figure 4). -/
@[expose]
def hajnalOddCoreDFA : DFA SignedDigit (Fin 6) where
  step := hajnalEvenDFA.step
  start := 0
  accept := {q | q = 0 ∨ q = 2 ∨ q = 4}

/-- `hajnalOddCoreDFA` accepts precisely `hajnalOddCoreLang`. -/
theorem hajnalOddCoreDFA_accepts : hajnalOddCoreDFA.accepts = hajnalOddCoreLang := by
  ext x
  change (hajnalEvenDFA.eval x = 0 ∨ hajnalEvenDFA.eval x = 2 ∨ hajnalEvenDFA.eval x = 4) ↔
    SameParityValid 1 (activeSignedTerms x)
  have hspec := hajnalEvenDFA_eval_spec x
  by_cases hnil : activeSignedTerms x = []
  · rw [hspec.1 hnil, hnil]; simp [SameParityValid, NoAdjNeg]
  · by_cases hv1 : SameParityValid 1 (activeSignedTerms x)
    · obtain ⟨⟨i, s⟩, hl⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hnil)
      cases s
      · rw [hspec.2.2.2.2.1 i hv1 hl]; simp [hv1]
      · rw [hspec.2.2.1 i hv1 hl]; simp [hv1]
    · by_cases hv0 : SameParityValid 0 (activeSignedTerms x)
      · obtain ⟨⟨i, s⟩, hl⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hnil)
        cases s
        · rw [hspec.2.2.2.1 i hv0 hl]; simp [hv1]
        · rw [hspec.2.1 i hv0 hl]; simp [hv1]
      · rw [hspec.2.2.2.2.2 hv0 hv1]; simp [hv1]

/-- Walnut's `odd` core language is regular (`main.tex:389, 480`). -/
theorem hajnalOddCoreLang_isRegular : hajnalOddCoreLang.IsRegular :=
  ⟨Fin 6, inferInstance, hajnalOddCoreDFA, hajnalOddCoreDFA_accepts⟩

/-- Full-string language `{x ++ [eps] | IsHajnalOddStrict x eps}` for strict Hajnal odd
representations (`main.tex:454-467`). -/
@[expose]
def hajnalOddStrictLang : Language SignedDigit :=
  {w | ∃ x eps, w = x ++ [eps] ∧ IsHajnalOddStrict x eps}

/-- Exact 12-state DFA recognizing `hajnalOddStrictLang` (tracks `(q_prev, lastCharWasValidEps)`
via `Fin 6 × Bool`, where `q_prev` is `hajnalEvenDFA.eval` of all digits read so far and the
Boolean flag records whether the step into the current state appended a valid final `eps`). -/
@[expose]
def hajnalOddStrictDFA : DFA SignedDigit (Fin 6 × Bool) where
  step st d :=
    let q := st.1
    let acc := (d = .zero ∧ (q = 0 ∨ q = 2 ∨ q = 4)) ∨ (d = .neg ∧ q = 2)
    (hajnalEvenDFA.step q d, decide acc)
  start := (0, false)
  accept := {st | st.2 = true}

private theorem hajnalOddStrictDFA_eval_fst (w : List SignedDigit) :
    (hajnalOddStrictDFA.eval w).1 = hajnalEvenDFA.eval w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs d ih =>
    have h1 : hajnalOddStrictDFA.eval (xs ++ [d]) =
        hajnalOddStrictDFA.step (hajnalOddStrictDFA.eval xs) d := by simp [DFA.eval]
    have h2 : hajnalEvenDFA.eval (xs ++ [d]) =
        hajnalEvenDFA.step (hajnalEvenDFA.eval xs) d := by simp [DFA.eval]
    rw [h1, h2]
    exact congrArg (fun q ↦ hajnalEvenDFA.step q d) ih

/-- `hajnalOddStrictDFA` accepts precisely `hajnalOddStrictLang`. -/
theorem hajnalOddStrictDFA_accepts : hajnalOddStrictDFA.accepts = hajnalOddStrictLang := by
  ext w
  cases w using List.reverseRecOn with
  | nil =>
    change false = true ↔ ∃ x eps, [] = x ++ [eps] ∧ IsHajnalOddStrict x eps
    simp
  | append_singleton x eps =>
    have hstep : hajnalOddStrictDFA.eval (x ++ [eps]) =
        hajnalOddStrictDFA.step (hajnalOddStrictDFA.eval x) eps := by
      simp [DFA.eval]
    change (hajnalOddStrictDFA.eval (x ++ [eps])).2 = true ↔
      ∃ x' eps', x ++ [eps] = x' ++ [eps'] ∧ IsHajnalOddStrict x' eps'
    rw [hstep]
    have hstep2 : (hajnalOddStrictDFA.step (hajnalOddStrictDFA.eval x) eps).2 =
        decide ((eps = .zero ∧ ((hajnalOddStrictDFA.eval x).1 = 0 ∨
          (hajnalOddStrictDFA.eval x).1 = 2 ∨ (hajnalOddStrictDFA.eval x).1 = 4)) ∨
          (eps = .neg ∧ (hajnalOddStrictDFA.eval x).1 = 2)) := rfl
    rw [hstep2, hajnalOddStrictDFA_eval_fst, decide_eq_true_eq]
    have hun : (∃ x' eps', x ++ [eps] = x' ++ [eps'] ∧ IsHajnalOddStrict x' eps') ↔
        IsHajnalOddStrict x eps := by
      constructor
      · rintro ⟨x', eps', heq, hs⟩
        have hlen : x.length = x'.length := by simpa using congrArg List.length heq
        have ⟨hx_eq, he_eq⟩ := List.append_inj heq hlen
        simp only [List.cons.injEq, and_true] at he_eq
        subst hx_eq; subst he_eq; exact hs
      · exact fun h ↦ ⟨x, eps, rfl, h⟩
    rw [hun]
    have hspec := hajnalEvenDFA_eval_spec x
    have hcore : (hajnalEvenDFA.eval x = 0 ∨ hajnalEvenDFA.eval x = 2 ∨ hajnalEvenDFA.eval x = 4) ↔
        SameParityValid 1 (activeSignedTerms x) :=
      Iff.of_eq (congrArg (x ∈ ·) hajnalOddCoreDFA_accepts)
    constructor
    · rintro (⟨rfl, hq⟩ | ⟨rfl, hq⟩)
      · have hcv := hcore.mp hq
        refine ⟨⟨.inl rfl, ?_, ?_⟩, ?_⟩
        · simpa [oddSignedTerms] using hcv.1
        · simpa [oddSignedTerms] using hcv.2.1
        · simpa [oddSignedTerms] using hcv.2.2
      · have hcv := hcore.mp (.inr (.inl hq))
        have hne : activeSignedTerms x ≠ [] := by
          intro hnil; rw [hspec.1 hnil] at hq; exact absurd hq (by decide)
        obtain ⟨⟨i, s⟩, hl⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
        have hs : s = true := by
          cases s
          · rw [hspec.2.2.2.2.1 i hcv hl] at hq; exact absurd hq (by decide)
          · rfl
        subst hs
        refine ⟨⟨.inr rfl, ?_, ?_⟩, ?_⟩
        · intro p hp
          simp only [oddSignedTerms, ↓reduceIte, List.mem_append, List.mem_singleton] at hp
          rcases hp with hm | rfl
          · exact hcv.1 p hm
          · rfl
        · simp only [oddSignedTerms, ↓reduceIte, noAdjNeg_append_singleton]
          refine ⟨hcv.2.1, fun p hp ↦ ?_⟩
          rw [hl] at hp; simp only [Option.some.injEq] at hp; subst hp; exact .inl rfl
        · intro p hp
          simp only [oddSignedTerms, ↓reduceIte, List.head?_append_of_ne_nil _ hne] at hp
          exact hcv.2.2 p hp
    · intro ⟨⟨heps, hmod, hno⟩, hmsb⟩
      rcases heps with rfl | rfl
      · left; refine ⟨rfl, hcore.mpr ⟨?_, ?_, ?_⟩⟩
        · simpa [oddSignedTerms] using hmod
        · simpa [oddSignedTerms] using hno
        · simpa [oddSignedTerms] using hmsb
      · right; refine ⟨rfl, ?_⟩
        have hne : activeSignedTerms x ≠ [] := by
          intro hnil
          have := hmsb (1, false) (by simp [oddSignedTerms, hnil])
          simp at this
        have hcv : SameParityValid 1 (activeSignedTerms x) := by
          refine ⟨fun p hp ↦ hmod p (by simp [oddSignedTerms, hp]), ?_, ?_⟩
          · exact ((noAdjNeg_append_singleton _ _).mp (by simpa [oddSignedTerms] using hno)).1
          · intro p hp
            exact hmsb p (by simp [oddSignedTerms, List.head?_append_of_ne_nil _ hne, hp])
        obtain ⟨⟨i, s⟩, hl⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
        have hs : s = true := by
          have hpair := ((noAdjNeg_append_singleton _ _).mp
            (by simpa [oddSignedTerms] using hno)).2 (i, s) hl
          cases s <;> simp_all
        subst hs
        exact hspec.2.2.1 i hcv hl

/-- Strict Hajnal odd language is regular (`main.tex:389, 454-467`). -/
theorem hajnalOddStrictLang_isRegular : hajnalOddStrictLang.IsRegular :=
  ⟨Fin 6 × Bool, inferInstance, hajnalOddStrictDFA, hajnalOddStrictDFA_accepts⟩

/-- Walnut check `oddRep2` (`main.tex:523-525`): the `odd` core language itself is unambiguous. -/
theorem hajnalOddCore_unambiguous : IsSignedUnambiguous hajnalOddCoreLang := by
  intro x hx y hy hval
  have hsx : IsHajnalOddStrict x .zero :=
    ⟨⟨.inl rfl, by simpa [oddSignedTerms] using hx.1, by simpa [oddSignedTerms] using hx.2.1⟩,
      by simpa [oddSignedTerms] using hx.2.2⟩
  have hsy : IsHajnalOddStrict y .zero :=
    ⟨⟨.inl rfl, by simpa [oddSignedTerms] using hy.1, by simpa [oddSignedTerms] using hy.2.1⟩,
      by simpa [oddSignedTerms] using hy.2.2⟩
  exact (hajnalOddStrict_unambiguous hsx hsy (by simp [hajnalOddVal, hval])).1

/-- Walnut check `oddRep1` (`main.tex:520-521`): every `n : ℕ` equals `[s]_F` or `[t]_F - 1`
for some `s, t ∈ hajnalOddCoreLang`. -/
theorem hajnalOddRelaxed_complete_neg (n : ℕ) :
    (∃ s ∈ hajnalOddCoreLang, fibValSigned s = (n : ℤ)) ∨
    (∃ t ∈ hajnalOddCoreLang, fibValSigned t = (n : ℤ) + 1) := by
  obtain ⟨x, eps, ⟨⟨heps, hmod, hno⟩, hmsb⟩, hval⟩ := hajnalOddStrict_complete n
  rcases heps with rfl | rfl
  · left
    refine ⟨x, ⟨by simpa [oddSignedTerms] using hmod, by simpa [oddSignedTerms] using hno,
      by simpa [oddSignedTerms] using hmsb⟩, ?_⟩
    simpa [hajnalOddVal] using hval
  · right
    have hne : activeSignedTerms x ≠ [] := by
      intro hnil
      have := hmsb (1, false) (by simp [oddSignedTerms, hnil])
      simp at this
    refine ⟨x, ⟨fun p hp ↦ hmod p (by simp [oddSignedTerms, hp]),
      ((noAdjNeg_append_singleton _ _).mp (by simpa [oddSignedTerms] using hno)).1,
      fun p hp ↦ hmsb p (by simp [oddSignedTerms, List.head?_append_of_ne_nil _ hne, hp])⟩, ?_⟩
    simp only [hajnalOddVal, SignedDigit.toInt_neg] at hval
    omega

/-- **Remark 6** (`oddRep3`, `main.tex:529-537`): Hajnal's odd core language is ALSO complete
with `ε ∈ {1, 0}` instead of `ε ∈ {-1, 0}`: every `n : ℕ` equals `[s]_F` or `[t]_F + 1` for some
`s, t ∈ hajnalOddCoreLang`. -/
theorem hajnalOddRelaxed_complete_pos (n : ℕ) :
    (∃ s ∈ hajnalOddCoreLang, fibValSigned s = (n : ℤ)) ∨
    (∃ t ∈ hajnalOddCoreLang, fibValSigned t = (n : ℤ) - 1) := by
  obtain ⟨x, eps, ⟨⟨heps, hmod, hno⟩, hmsb⟩, hval⟩ := hajnalOddStrict_complete n
  rcases heps with rfl | rfl
  · left
    refine ⟨x, ⟨by simpa [oddSignedTerms] using hmod, by simpa [oddSignedTerms] using hno,
      by simpa [oddSignedTerms] using hmsb⟩, ?_⟩
    simpa [hajnalOddVal] using hval
  · right
    have hne : activeSignedTerms x ≠ [] := by
      intro hnil
      have := hmsb (1, false) (by simp [oddSignedTerms, hnil])
      simp at this
    have hcv : SameParityValid 1 (activeSignedTerms x) :=
      ⟨fun p hp ↦ hmod p (by simp [oddSignedTerms, hp]),
       ((noAdjNeg_append_singleton _ _).mp (by simpa [oddSignedTerms] using hno)).1,
       fun p hp ↦ hmsb p (by simp [oddSignedTerms, List.head?_append_of_ne_nil _ hne, hp])⟩
    obtain ⟨ts0, ⟨i, s⟩, hts_eq⟩ : ∃ ts0 p, activeSignedTerms x = ts0 ++ [p] := by
      refine ⟨(activeSignedTerms x).dropLast, (activeSignedTerms x).getLast hne, ?_⟩
      exact (List.dropLast_append_getLast hne).symm
    have hs : s = true := by
      have hlast : (activeSignedTerms x).getLast? = some (i, s) := by
        rw [hts_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      have hpair := ((noAdjNeg_append_singleton _ _).mp
        (by simpa [oddSignedTerms] using hno)).2 (i, s) hlast
      cases s <;> simp_all
    subst hs
    have hi_ge : 2 ≤ i := (mem_activeSignedTerms_bounds (p := (i, true)) (by rw [hts_eq]; simp)).1
    have hi_odd : i % 2 = 1 := hcv.1 (i, true) (by rw [hts_eq]; simp)
    have hval_x : fibValSigned x = (n : ℤ) + 1 := by
      simp only [hajnalOddVal, SignedDigit.toInt_neg] at hval; omega
    have hpw_x := activeSignedTerms_pairwise_gt x
    have hval_split : ∀ l : List (ℕ × Bool), ∀ p : ℕ × Bool,
        signedTermsVal (l ++ [p]) = signedTermsVal l + signedTermsVal [p] := by
      intro l p
      induction l with
      | nil => simp
      | cons q qs ih =>
        rcases q with ⟨a, b⟩
        cases b <;> simp [ih] <;> ring
    by_cases hi3 : i = 3
    · subst hi3
      have hts0_pw : ts0.Pairwise (fun p q ↦ q.1 < p.1) := by
        rw [hts_eq, List.pairwise_append] at hpw_x; exact hpw_x.1
      have hts0_ge : ∀ p ∈ ts0, 2 ≤ p.1 := fun p hp ↦
        (mem_activeSignedTerms_bounds (by rw [hts_eq]; simp [hp])).1
      refine ⟨wordOfSignedTerms ts0, ?_, ?_⟩
      · change SameParityValid 1 (activeSignedTerms (wordOfSignedTerms ts0))
        rw [activeSignedTerms_wordOfSignedTerms hts0_ge hts0_pw]
        refine ⟨fun p hp ↦ hcv.1 p (by rw [hts_eq]; simp [hp]), ?_, ?_⟩
        · exact ((noAdjNeg_append_singleton _ _).mp (by rw [← hts_eq]; exact hcv.2.1)).1
        · intro p hp
          have hne0 : ts0 ≠ [] := by intro h; rw [h] at hp; simp at hp
          exact hcv.2.2 p (by rw [hts_eq, List.head?_append_of_ne_nil _ hne0]; exact hp)
      · rw [← signedTermsVal_activeSignedTerms, activeSignedTerms_wordOfSignedTerms hts0_ge hts0_pw]
        have hx' := signedTermsVal_activeSignedTerms x
        rw [hts_eq, hval_split, hval_x] at hx'
        simp [Nat.fib] at hx'
        omega
    · have hi5 : 5 ≤ i := by omega
      let ts1 := activeSignedTerms x ++ [(3, false)]
      have hts1_pw : ts1.Pairwise (fun p q ↦ q.1 < p.1) := by
        simp only [ts1, List.pairwise_append, List.pairwise_singleton, List.mem_singleton,
          forall_eq, true_and]
        refine ⟨hpw_x, fun p hp ↦ ?_⟩
        rw [hts_eq, List.mem_append, List.mem_singleton] at hp
        rcases hp with hm | rfl
        · rw [hts_eq, List.pairwise_append] at hpw_x
          have := hpw_x.2.2 p hm (i, true) (by simp); omega
        · omega
      have hts1_ge : ∀ p ∈ ts1, 2 ≤ p.1 := by
        intro p hp
        simp only [ts1, List.mem_append, List.mem_singleton] at hp
        rcases hp with hm | rfl
        · exact (mem_activeSignedTerms_bounds hm).1
        · omega
      refine ⟨wordOfSignedTerms ts1, ?_, ?_⟩
      · change SameParityValid 1 (activeSignedTerms (wordOfSignedTerms ts1))
        rw [activeSignedTerms_wordOfSignedTerms hts1_ge hts1_pw]
        refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
        · simp only [ts1, List.mem_append, List.mem_singleton] at hp
          rcases hp with hm | rfl
          · exact hcv.1 p hm
          · rfl
        · rw [noAdjNeg_append_singleton]
          refine ⟨hcv.2.1, fun p hp ↦ ?_⟩
          have hlast : (activeSignedTerms x).getLast? = some (i, true) := by
            rw [hts_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
          rw [hlast] at hp; simp only [Option.some.injEq] at hp; subst hp; exact .inl rfl
        · intro p hp
          simp only [ts1, List.head?_append_of_ne_nil _ hne] at hp
          exact hcv.2.2 p hp
      · rw [← signedTermsVal_activeSignedTerms, activeSignedTerms_wordOfSignedTerms hts1_ge hts1_pw]
        simp only [ts1, hval_split, signedTermsVal_activeSignedTerms, hval_x]
        simp [Nat.fib]
        omega

/-- Public counterexample showing that relaxing condition 3 of Hajnal's odd representation to
omit `ε` (`main.tex:473`) makes the paired `(s, ε)` system ambiguous (`n = 2`):
`([1, 0], 0)` gives `F_3 + 0 = 2`, while `([1, 0, -1, 0], -1)` gives `F_5 - F_3 - 1 = 2`, with
both strings in `hajnalOddCoreLang` and both `ε ∈ {-1, 0}`. -/
theorem hajnalOddRelaxed_not_unambiguous :
    ∃ x, x ∈ hajnalOddCoreLang ∧ ∃ y, y ∈ hajnalOddCoreLang ∧ ∃ ex ey : SignedDigit,
      (ex = .zero ∨ ex = .neg) ∧ (ey = .zero ∨ ey = .neg) ∧
      hajnalOddVal x ex = hajnalOddVal y ey ∧
      ¬ (EqualUpToLeadingZerosSigned x y ∧ ex = ey) := by
  refine ⟨[.pos, .zero], ?_, [.pos, .zero, .neg, .zero], ?_, .zero, .neg,
    .inl rfl, .inr rfl, by decide, by decide⟩
  · exact ⟨by decide, by simp [NoAdjNeg], by simp⟩
  · exact ⟨by decide, by simp [NoAdjNeg], by simp⟩

end Papers.arxiv_2309_02765
