module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v2, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Bernoulli Sampling in the Bit-Cost Model (Algorithm 3)

Formalization of Algorithm 3 (`berna`) and its exact distribution, expected bit complexity, and
per-attempt acceptance probability from Bassino, Nicaud, and Weil, *Random Generation of Subgroups
of the Modular Group with a Fixed Isomorphism Type* (`arXiv:2310.18923`).
-/

namespace Papers.arxiv_2310_18923

public section

open scoped ENNReal NNReal

/-! ### Algorithm 3 (`berna`) — Exact Bernoulli Sampler in the Bit-Cost Model -/

/-- Outcome of one call to Algorithm 3 (`berna`): either `failure` ($x \ge s + t$) or `ok b`
(`true` if $x < s$, `false` if $s \le x < s + t$). -/
inductive BernaResult : Type | failure | ok (b : Bool) deriving DecidableEq, Repr

instance instFintypeBernaResult : Fintype BernaResult where
  elems := {.failure, .ok true, .ok false}
  complete := fun r ↦ by cases r with | failure => simp | ok b => cases b <;> simp

/-- Big-endian (MSB-first) binary evaluation of a bit vector `bits : Fin N → Bool`. -/
def bitsToNat {N : ℕ} (bits : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, if bits i then 2 ^ (N - 1 - i.1) else 0
theorem bitsToNat_def {N : ℕ} (bits : Fin N → Bool) :
    bitsToNat bits = ∑ i : Fin N, if bits i then 2 ^ (N - 1 - i.1) else 0 := by rfl

private lemma bitsToNat_succ {N : ℕ} (bits : Fin (N + 1) → Bool) :
    bitsToNat bits = (if bits 0 then 2 ^ N else 0) + bitsToNat (fun i : Fin N ↦ bits i.succ) := by
  rw [bitsToNat_def, bitsToNat_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [show N - (i.1 + 1) = N - 1 - i.1 by omega]

theorem bitsToNat_lt {N : ℕ} (bits : Fin N → Bool) : bitsToNat bits < 2 ^ N := by
  induction N with
  | zero => simp [bitsToNat_def]
  | succ N ih =>
    rw [bitsToNat_succ, pow_succ']; have := ih (fun i : Fin N ↦ bits i.succ); split_ifs <;> omega

private lemma bitsToNat_testBit {N : ℕ} (bits : Fin N → Bool) (i : Fin N) :
    (bitsToNat bits).testBit (N - 1 - i.1) = bits i := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    rw [bitsToNat_succ]; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
      have hlt := bitsToNat_lt (fun k : Fin N ↦ bits k.succ)
      rw [Nat.testBit_eq_decide_div_mod_eq]; cases bits 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; rw [Nat.div_eq_of_lt hlt]; rfl
      · simp only [↓reduceIte]
        rw [Nat.add_div_left _ (Nat.two_pow_pos N), Nat.div_eq_of_lt hlt]; rfl
    · rw [show N + 1 - 1 - j.succ.1 = N - 1 - j.1 by simp; omega]; cases bits 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih _ j
      · simp only [↓reduceIte]; have hj := j.2
        rcases dvd_pow_self 2 (by omega : N - (N - 1 - j.1) ≠ 0) with ⟨q, hq⟩
        have hpow : 2 ^ N = 2 ^ (N - 1 - j.1) * 2 ^ (N - (N - 1 - j.1)) := by
          rw [← pow_add]; congr 1; omega
        rw [Nat.testBit_eq_decide_div_mod_eq, hpow, Nat.mul_add_div (Nat.two_pow_pos _), hq,
          Nat.mul_add_mod, ← Nat.testBit_eq_decide_div_mod_eq]; exact ih _ j

/-- Bijection between MSB-first `N`-bit vectors and `Fin (2 ^ N)`. -/
def bitsToNatEquiv (N : ℕ) : (Fin N → Bool) ≃ Fin (2 ^ N) where
  toFun bits := ⟨bitsToNat bits, bitsToNat_lt bits⟩
  invFun x i := x.1.testBit (N - 1 - i.1)
  left_inv bits := funext fun i ↦ bitsToNat_testBit bits i
  right_inv x := by
    ext; apply Nat.eq_of_testBit_eq; intro k; by_cases hk : k < N
    · simpa [show N - 1 - (⟨N - 1 - k, by omega⟩ : Fin N).1 = k by dsimp; omega] using
        bitsToNat_testBit (fun i : Fin N ↦ x.1.testBit (N - 1 - i.1)) ⟨N - 1 - k, by omega⟩
    · rw [Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le x.2 (Nat.pow_le_pow_right (by omega) (by omega)))]

private def bernaLoop (s t N : ℕ) (bits : Fin N → Bool) :
    (i : ℕ) → Option Bool → Option Bool → BernaResult × ℕ
  | i, smallerST, smallerS =>
    if hi : i < N then
      let bit := bits ⟨i, hi⟩
      let zi := (s + t).testBit (N - 1 - i); let si := s.testBit (N - 1 - i)
      if smallerST.isNone && bit && !zi then (.failure, i + 1)
      else
        let smallerST' := if smallerST.isNone && !bit && zi then some true else smallerST
        let smallerS' := if smallerS.isNone then
          if bit && !si then some false else if !bit && si then some true else none else smallerS
        match smallerST', smallerS' with
        | some _, some b => (.ok b, i + 1)
        | _, _ => bernaLoop s t N bits (i + 1) smallerST' smallerS'
    else match smallerST with | none => (.failure, N) | some _ => (.ok false, N)
termination_by i _ _ => N - i

/-- **Algorithm 3 (`berna`)**: single attempt producing `.ok true`, `.ok false`, or `.failure`
from an `N`-bit stream `bits`. -/
def bernoulliAttempt (s t N : ℕ) (bits : Fin N → Bool) : BernaResult :=
  (bernaLoop s t N bits 0 none none).1

/-- Number of random bits consumed by a single call to Algorithm 3 (`berna`). -/
def bernoulliAttemptSteps (s t N : ℕ) (bits : Fin N → Bool) : ℕ :=
  (bernaLoop s t N bits 0 none none).2

private lemma testBit_mod_two_pow_of_lt (a N k : ℕ) (hk : k < N) :
    (a % 2 ^ N).testBit k = a.testBit k := by
  have h2 : a = 2 ^ k * (2 ^ (N - k) * (a / 2 ^ N)) + a % 2 ^ N := by
    rw [← mul_assoc, ← pow_add, show k + (N - k) = N by omega, Nat.div_add_mod]
  rcases dvd_pow_self 2 (by omega : N - k ≠ 0) with ⟨q, hq⟩
  conv_rhs => rw [h2, Nat.testBit_eq_decide_div_mod_eq, Nat.mul_add_div (Nat.two_pow_pos k), hq,
    mul_assoc, Nat.mul_add_mod, ← Nat.testBit_eq_decide_div_mod_eq]

private lemma div_pow_succ_step (a N i : ℕ) (hi : i < N) :
    a / 2 ^ (N - (i + 1)) = 2 * (a / 2 ^ (N - i)) + if a.testBit (N - 1 - i) then 1 else 0 := by
  rw [show N - 1 - i = N - (i + 1) by omega, show N - i = (N - (i + 1)) + 1 by omega, pow_succ,
    ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.div_add_mod (a / 2 ^ (N - (i + 1))) 2
  have := Nat.mod_lt (a / 2 ^ (N - (i + 1))) (by omega : 0 < 2)
  by_cases h : (a / 2 ^ (N - (i + 1))) % 2 = 1 <;> simp [h] <;> omega

private lemma lt_of_div_lt {a b d : ℕ} (h : a / d < b / d) : a < b := by
  by_contra hge; exact Nat.not_lt.mpr (Nat.div_le_div_right (Nat.not_lt.mp hge)) h

private def optCmp (x y : ℕ) : Option Bool → Prop
  | none => x = y | some true => x < y | some false => y < x

private lemma optCmp_step {x y : ℕ} {bx by_ : Bool} {st : Option Bool} (h : optCmp x y st) :
    optCmp (2 * x + if bx then 1 else 0) (2 * y + if by_ then 1 else 0)
      (if st.isNone then
        if bx && !by_ then some false else if !bx && by_ then some true else none
      else st) := by
  cases st with
  | some b => cases b <;> dsimp [optCmp] at h ⊢ <;> cases bx <;> cases by_ <;> simp <;> omega
  | none => dsimp [optCmp] at h; cases bx <;> cases by_ <;> simp [optCmp, h]

private def bernaPost (s t N i : ℕ) (bits : Fin N → Bool) (out : BernaResult × ℕ) : Prop :=
  (out.1 = .ok true → bitsToNat bits < s % 2 ^ N) ∧
  (out.1 = .ok false → s % 2 ^ N ≤ bitsToNat bits ∧ bitsToNat bits < (s + t) % 2 ^ N) ∧
  (out.1 = .failure → (s + t) % 2 ^ N ≤ bitsToNat bits) ∧ out.2 ≤ N ∧
  ∀ k : ℕ, i ≤ k → k < out.2 →
    bitsToNat bits / 2 ^ (N - k) = (s + t) % 2 ^ N / 2 ^ (N - k) ∨
      bitsToNat bits / 2 ^ (N - k) = s % 2 ^ N / 2 ^ (N - k)

private lemma bernaLoop_spec (s t N : ℕ) (bits : Fin N → Bool) :
    ∀ (rem i : ℕ), N - i = rem → i ≤ N → ∀ (smallerST smallerS : Option Bool),
      smallerST ≠ some false →
      optCmp (bitsToNat bits / 2 ^ (N - i)) ((s + t) % 2 ^ N / 2 ^ (N - i)) smallerST →
      optCmp (bitsToNat bits / 2 ^ (N - i)) (s % 2 ^ N / 2 ^ (N - i)) smallerS →
      (smallerST = none ∨ smallerS = none) →
      bernaPost s t N i bits (bernaLoop s t N bits i smallerST smallerS) := by
  intro rem; induction rem with
  | zero =>
    intro i hrem _ smallerST smallerS hneF hST hS hor; obtain rfl : i = N := by omega
    unfold bernaLoop
    simp only [lt_irrefl, ↓reduceDIte, Nat.sub_self, pow_zero, Nat.div_one] at hST hS ⊢
    cases smallerST with
    | none =>
      simp only [optCmp] at hST ⊢; exact ⟨by simp, by simp, fun _ ↦ by omega, le_rfl, by omega⟩
    | some b =>
      obtain rfl : b = true := by cases b <;> simp_all
      obtain rfl : smallerS = none := hor.resolve_left (by simp)
      simp only [optCmp] at hST hS ⊢
      exact ⟨by simp, fun _ ↦ ⟨by omega, hST⟩, by simp, le_rfl, by omega⟩
  | succ rem ih =>
    intro i hrem _ smallerST smallerS hneF hST hS hor; have hilt : i < N := by omega
    have hpre : bitsToNat bits / 2 ^ (N - i) = (s + t) % 2 ^ N / 2 ^ (N - i) ∨
        bitsToNat bits / 2 ^ (N - i) = s % 2 ^ N / 2 ^ (N - i) := by
      rcases hor with rfl | rfl; exacts [Or.inl hST, Or.inr hS]
    unfold bernaLoop; simp only [hilt, ↓reduceDIte]
    have hxstep := div_pow_succ_step (bitsToNat bits) N i hilt
    have hzstep := div_pow_succ_step ((s + t) % 2 ^ N) N i hilt
    have hsstep := div_pow_succ_step (s % 2 ^ N) N i hilt
    rw [bitsToNat_testBit bits ⟨i, hilt⟩] at hxstep
    rw [testBit_mod_two_pow_of_lt (s + t) N (N - 1 - i) (by omega)] at hzstep
    rw [testBit_mod_two_pow_of_lt s N (N - 1 - i) (by omega)] at hsstep
    set bit := bits ⟨i, hilt⟩
    set zi := (s + t).testBit (N - 1 - i); set si := s.testBit (N - 1 - i)
    by_cases hfail : (smallerST.isNone && bit && !zi) = true
    · simp only [hfail, ↓reduceIte]
      obtain rfl : smallerST = none := by cases smallerST <;> simp at hfail ⊢
      have hbitT : bit = true := by cases h : bit <;> simp [h] at hfail ⊢
      have hziF : zi = false := by cases h : zi <;> simp [hbitT, h] at hfail ⊢
      exact ⟨by simp, by simp,
        fun _ ↦ Nat.le_of_lt (lt_of_div_lt (by rw [hxstep, hzstep, hbitT, hziF, hST]; simp)),
        hilt, fun k hik hlt ↦ (show k = i by omega) ▸ hpre⟩
    · simp only [hfail, Bool.false_eq_true, ↓reduceIte]
      set smallerST' := if smallerST.isNone && !bit && zi then some true else smallerST
      set smallerS' := if smallerS.isNone then
        if bit && !si then some false else if !bit && si then some true else none else smallerS
      have hST' : optCmp (bitsToNat bits / 2 ^ (N - (i + 1)))
          ((s + t) % 2 ^ N / 2 ^ (N - (i + 1))) smallerST' := by
        rw [hxstep, hzstep]; have hstep := optCmp_step (bx := bit) (by_ := zi) hST
        cases smallerST with
        | some _ => simpa [smallerST'] using hstep
        | none =>
          cases hb : bit <;> cases hz : zi
          · simpa only [smallerST', hb, hz, Option.isNone_none, Bool.not_false, Bool.and_true,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte] using hstep
          · simpa only [smallerST', hb, hz, Option.isNone_none, Bool.not_false, Bool.and_true,
              Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using hstep
          · exact absurd (by simp [hb, hz]) hfail
          · simpa only [smallerST', hb, hz, Option.isNone_none, Bool.not_true, Bool.and_false,
              Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hstep
      have hneF' : smallerST' ≠ some false := by
        cases smallerST with
        | some _ => simp [smallerST', hneF]
        | none => cases bit <;> cases zi <;> simp [smallerST']
      have hS' : optCmp (bitsToNat bits / 2 ^ (N - (i + 1)))
          (s % 2 ^ N / 2 ^ (N - (i + 1))) smallerS' := by
        rw [hxstep, hsstep]; exact optCmp_step (bx := bit) (by_ := si) hS
      have hrec : ∀ {s1 s2}, s1 ≠ some false →
          optCmp (bitsToNat bits / 2 ^ (N - (i + 1))) ((s + t) % 2 ^ N / 2 ^ (N - (i + 1))) s1 →
          optCmp (bitsToNat bits / 2 ^ (N - (i + 1))) (s % 2 ^ N / 2 ^ (N - (i + 1))) s2 →
          (s1 = none ∨ s2 = none) →
          bernaPost s t N i bits (bernaLoop s t N bits (i + 1) s1 s2) := fun h1 h2 h3 h4 ↦ by
        have r := ih (i + 1) (by omega) (by omega) _ _ h1 h2 h3 h4
        exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1,
          fun k hik hlt ↦ if hki : k = i then hki ▸ hpre else r.2.2.2.2 k (by omega) hlt⟩
      cases hst_eq : smallerST' with
      | none => rw [hst_eq] at hST' hneF'; exact hrec hneF' hST' hS' (Or.inl rfl)
      | some bST =>
        cases hs_eq : smallerS' with
        | none =>
          rw [hst_eq] at hST' hneF'; rw [hs_eq] at hS'; exact hrec hneF' hST' hS' (Or.inr rfl)
        | some bS =>
          rw [hst_eq] at hST' hneF'; rw [hs_eq] at hS'
          obtain rfl : bST = true := by cases bST <;> simp_all
          have hltST := lt_of_div_lt hST'
          cases bS with
          | true => exact ⟨fun _ ↦ lt_of_div_lt hS', by simp, by simp,
              hilt, fun k hik hlt ↦ (show k = i by dsimp only at hlt; omega) ▸ hpre⟩
          | false => exact ⟨by simp, fun _ ↦ ⟨Nat.le_of_lt (lt_of_div_lt hS'), hltST⟩, by simp,
              hilt, fun k hik hlt ↦ (show k = i by dsimp only at hlt; omega) ▸ hpre⟩

private lemma bernaLoop_init (s t N : ℕ) (bits : Fin N → Bool) :
    bernaPost s t N 0 bits (bernaLoop s t N bits 0 none none) := by
  have hdiv : ∀ m : ℕ, bitsToNat bits / 2 ^ N = m % 2 ^ N / 2 ^ N := fun m ↦ by
    rw [Nat.div_eq_of_lt (bitsToNat_lt bits), Nat.div_eq_of_lt (Nat.mod_lt m (Nat.two_pow_pos N))]
  exact bernaLoop_spec s t N bits N 0 (Nat.sub_zero N) (Nat.zero_le N) none none (by simp)
    (by rw [Nat.sub_zero]; exact hdiv (s + t))
    (by rw [Nat.sub_zero]; exact hdiv s) (Or.inl rfl)

theorem bernoulliAttempt_eq_ok_true_iff {s t N : ℕ} (hN : s + t < 2 ^ N) (bits : Fin N → Bool) :
    bernoulliAttempt s t N bits = .ok true ↔ bitsToNat bits < s := by
  have h := bernaLoop_init s t N bits
  rw [bernaPost, Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt (by omega : s < 2 ^ N)] at h
  refine ⟨h.1, fun hlt ↦ ?_⟩; cases hr : bernoulliAttempt s t N bits with
  | failure => have := h.2.2.1 hr; omega
  | ok b => cases b with | true => rfl | false => have := h.2.1 hr; omega

theorem bernoulliAttempt_eq_ok_false_iff {s t N : ℕ} (hN : s + t < 2 ^ N) (bits : Fin N → Bool) :
    bernoulliAttempt s t N bits = .ok false ↔ s ≤ bitsToNat bits ∧ bitsToNat bits < s + t := by
  have h := bernaLoop_init s t N bits
  rw [bernaPost, Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt (by omega : s < 2 ^ N)] at h
  refine ⟨h.2.1, fun ⟨hge, hlt⟩ ↦ ?_⟩; cases hr : bernoulliAttempt s t N bits with
  | failure => have := h.2.2.1 hr; omega
  | ok b => cases b with | true => have := h.1 hr; omega | false => rfl

theorem bernoulliAttempt_eq_failure_iff {s t N : ℕ} (hN : s + t < 2 ^ N) (bits : Fin N → Bool) :
    bernoulliAttempt s t N bits = .failure ↔ s + t ≤ bitsToNat bits := by
  have h := bernaLoop_init s t N bits
  rw [bernaPost, Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt (by omega : s < 2 ^ N)] at h
  refine ⟨h.2.2.1, fun hge ↦ ?_⟩; cases hr : bernoulliAttempt s t N bits with
  | failure => rfl
  | ok b => cases b with | true => have := h.1 hr; omega | false => have := h.2.1 hr; omega

/-- Distribution of one attempt of Algorithm 3 (`berna`) under `N` uniform independent bits. -/
noncomputable def bernoulliAttemptPMF (s t N : ℕ) : PMF BernaResult :=
  (PMF.uniformFintype (Fin N → Bool)).map (bernoulliAttempt s t N)
theorem bernoulliAttemptPMF_def (s t N : ℕ) :
    bernoulliAttemptPMF s t N =
      (PMF.uniformFintype (Fin N → Bool)).map (bernoulliAttempt s t N) := by rfl

private lemma bernoulliAttemptPMF_eq_range_card {s t N : ℕ} {r : BernaResult} (P : ℕ → Prop)
    [DecidablePred P]
    (hiff : ∀ bits : Fin N → Bool, bernoulliAttempt s t N bits = r ↔ P (bitsToNat bits)) :
    bernoulliAttemptPMF s t N r =
      (((Finset.range (2 ^ N)).filter P).card : ℝ≥0∞) / (2 ^ N : ℝ≥0∞) := by
  have hcard : (Finset.univ.filter fun bits : Fin N → Bool ↦ bernoulliAttempt s t N bits = r).card =
      ((Finset.range (2 ^ N)).filter P).card :=
    Finset.card_bij (fun bits _ ↦ bitsToNat bits)
      (fun bits hb ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (bitsToNat_lt bits), (hiff bits).mp (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ _ _ hEq ↦ (bitsToNatEquiv N).injective (Fin.ext hEq))
      (fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at hk
        have heq : bitsToNat ((bitsToNatEquiv N).symm ⟨k, hk.1⟩) = k :=
          congr_arg Fin.val ((bitsToNatEquiv N).apply_symm_apply ⟨k, hk.1⟩)
        exact ⟨(bitsToNatEquiv N).symm ⟨k, hk.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr (heq.symm ▸ hk.2)⟩, heq⟩)
  rw [bernoulliAttemptPMF_def, PMF.map_apply, tsum_fintype, ← hcard]
  trans ∑ _ ∈ Finset.univ.filter (fun bits : Fin N → Bool ↦ bernoulliAttempt s t N bits = r),
      ((2 ^ N : ℕ) : ℝ≥0∞)⁻¹
  · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : bernoulliAttempt s t N x = r <;>
      simp [h, Ne.symm, PMF.uniformFintype_apply, Fintype.card_bool, Fintype.card_fin]
  · rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; norm_cast

theorem bernoulliAttemptPMF_ok_true {s t N : ℕ} (hN : s + t < 2 ^ N) :
    bernoulliAttemptPMF s t N (.ok true) = (s : ℝ≥0∞) / (2 ^ N : ℝ≥0∞) := by
  rw [bernoulliAttemptPMF_eq_range_card (· < s) (bernoulliAttempt_eq_ok_true_iff hN),
    show (Finset.range (2 ^ N)).filter (· < s) = Finset.range s from by
      ext; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]

theorem bernoulliAttemptPMF_ok_false {s t N : ℕ} (hN : s + t < 2 ^ N) :
    bernoulliAttemptPMF s t N (.ok false) = (t : ℝ≥0∞) / (2 ^ N : ℝ≥0∞) := by
  rw [bernoulliAttemptPMF_eq_range_card (fun k ↦ s ≤ k ∧ k < s + t)
      (bernoulliAttempt_eq_ok_false_iff hN),
    show (Finset.range (2 ^ N)).filter (fun k ↦ s ≤ k ∧ k < s + t) = Finset.Ico s (s + t) from by
      ext; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
    Nat.card_Ico, Nat.add_sub_cancel_left]

theorem bernoulliAttemptPMF_failure {s t N : ℕ} (hN : s + t < 2 ^ N) :
    bernoulliAttemptPMF s t N .failure = ((2 ^ N - (s + t) : ℕ) : ℝ≥0∞) / (2 ^ N : ℝ≥0∞) := by
  rw [bernoulliAttemptPMF_eq_range_card (s + t ≤ ·) (bernoulliAttempt_eq_failure_iff hN),
    show (Finset.range (2 ^ N)).filter (s + t ≤ ·) = Finset.Ico (s + t) (2 ^ N) from by
      ext; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega, Nat.card_Ico]

private lemma berna_nonFailure_witness {s t N : ℕ} (hst : 0 < s + t) (hN : s + t < 2 ^ N) :
    ∃ r ∈ { r : BernaResult | r ≠ .failure }, r ∈ (bernoulliAttemptPMF s t N).support := by
  have htop : (2 ^ N : ℝ≥0∞) ≠ ⊤ := by finiteness
  by_cases hs : 0 < s
  · refine ⟨.ok true, by simp, ?_⟩; rw [PMF.mem_support_iff, bernoulliAttemptPMF_ok_true hN]
    exact ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (by omega), htop⟩
  · refine ⟨.ok false, by simp, ?_⟩; rw [PMF.mem_support_iff, bernoulliAttemptPMF_ok_false hN]
    exact ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (by omega), htop⟩

/-- Output distribution of repeated Algorithm 3 (`berna`) conditioned on non-failure. -/
noncomputable def bernaCondPMF (s t N : ℕ) (hst : 0 < s + t) (hN : s + t < 2 ^ N) : PMF Bool :=
  ((bernoulliAttemptPMF s t N).filter { r : BernaResult | r ≠ .failure }
    (berna_nonFailure_witness hst hN)).map (fun r ↦ match r with | .ok b => b | .failure => false)

/-- Conditioned on non-failure, Algorithm 3 (`berna`) outputs `true` with probability
$s / (s + t)$ and `false` with probability $t / (s + t)$. -/
theorem bernaCondPMF_apply {s t N : ℕ} (hst : 0 < s + t) (hN : s + t < 2 ^ N) (b : Bool) :
    bernaCondPMF s t N hst hN b =
      if b then (s : ℝ≥0∞) / ((s + t : ℕ) : ℝ≥0∞) else (t : ℝ≥0∞) / ((s + t : ℕ) : ℝ≥0∞) := by
  let S : Set BernaResult := { r | r ≠ .failure }
  have hsumB : ∀ f : BernaResult → ℝ≥0∞, ∑ r : BernaResult, f r =
      f .failure + (f (.ok true) + f (.ok false)) := fun f ↦ by
    change ∑ r ∈ ({.failure, .ok true, .ok false} : Finset BernaResult), f r = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hZ : (∑' r, S.indicator (bernoulliAttemptPMF s t N) r) =
      ((s + t : ℕ) : ℝ≥0∞) / (2 ^ N : ℝ≥0∞) := by
    rw [tsum_fintype, hsumB, Set.indicator_of_notMem (by simp [S]), zero_add,
      Set.indicator_of_mem (by simp [S]), Set.indicator_of_mem (by simp [S]),
      bernoulliAttemptPMF_ok_true hN, bernoulliAttemptPMF_ok_false hN,
      ← ENNReal.add_div, Nat.cast_add]
  have h2N_ne0 : (2 ^ N : ℝ≥0∞) ≠ 0 := by positivity
  have h2N_top : (2 ^ N : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hmap : bernaCondPMF s t N hst hN b =
      ((bernoulliAttemptPMF s t N).filter S (berna_nonFailure_witness hst hN)) (.ok b) := by
    change (((bernoulliAttemptPMF s t N).filter S (berna_nonFailure_witness hst hN)).map _) b = _
    rw [PMF.map_apply, tsum_fintype, hsumB]
    have hfail0 :
        ((bernoulliAttemptPMF s t N).filter S (berna_nonFailure_witness hst hN)) .failure = 0 :=
      PMF.filter_apply_eq_zero_of_notMem (berna_nonFailure_witness hst hN) (by simp)
    cases b with
    | true => simp only [↓reduceIte, Bool.true_eq_false, zero_add, add_zero]
    | false => simp only [↓reduceIte, Bool.false_eq_true, hfail0, zero_add]
  rw [hmap, PMF.filter_apply, Set.indicator_of_mem (by simp [S]), hZ,
    ENNReal.inv_div (Or.inl h2N_top) (Or.inl h2N_ne0)]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, bernoulliAttemptPMF_ok_true hN,
    bernoulliAttemptPMF_ok_false hN] <;>
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc (2 ^ N : ℝ≥0∞)⁻¹,
      ENNReal.inv_mul_cancel h2N_ne0 h2N_top, one_mul, ← div_eq_mul_inv]

/-- Conditioned on non-failure, Algorithm 3 (`berna`) equals the canonical Bernoulli distribution
of parameter $s / (s + t)$. -/
theorem bernaCondPMF_eq_bernoulli {s t N : ℕ} (hst : 0 < s + t) (hN : s + t < 2 ^ N) :
    bernaCondPMF s t N hst hN =
      (ProbabilityTheory.bernoulliMeasure true false
        ⟨(s : ℝ) / ((s + t : ℕ) : ℝ),
          ⟨div_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg _),
           div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right s t)
             (Nat.cast_nonneg _)⟩⟩).toPMF := by
  let p : unitInterval := ⟨(s : ℝ) / ((s + t : ℕ) : ℝ),
    ⟨div_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg _),
     div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right s t) (Nat.cast_nonneg _)⟩⟩
  have hcoe : ∀ (q : unitInterval) (k : ℕ), (q : ℝ) = (k : ℝ) / ((s + t : ℕ) : ℝ) →
      (unitInterval.toNNReal q : ℝ≥0∞) = (k : ℝ≥0∞) / ((s + t : ℕ) : ℝ≥0∞) := fun q k hq ↦ by
    rw [show (unitInterval.toNNReal q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) from
        (ENNReal.ofReal_eq_coe_nnreal q.2.1).symm,
      hq, ENNReal.ofReal_div_of_pos (by exact_mod_cast hst),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  ext b; rw [bernaCondPMF_apply hst hN b, MeasureTheory.Measure.toPMF_apply]
  cases b with
  | true =>
    simp only [↓reduceIte]; rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p
      (MeasurableSet.singleton true) rfl (by simp)]; exact (hcoe p s rfl).symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem p
      (MeasurableSet.singleton false) (by simp) rfl]
    exact (hcoe (unitInterval.symm p) t (by
      rw [unitInterval.coe_symm_eq]; dsimp [p]
      rw [one_sub_div (Nat.cast_ne_zero.mpr (by omega)), Nat.cast_add]; ring)).symm

private lemma card_bits_div_eq_le (N d q : ℕ) (hd : 0 < d) :
    (Finset.univ.filter fun bits : Fin N → Bool ↦ bitsToNat bits / d = q).card ≤ d := by
  refine (Finset.card_le_card_of_injOn (t := Finset.Ico (q * d) ((q + 1) * d)) bitsToNat
    (fun bits hb ↦ by
      have hq : bitsToNat bits / d = q := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      have hdm := Nat.div_add_mod (bitsToNat bits) d; rw [hq, mul_comm d q] at hdm
      have := Nat.mod_lt (bitsToNat bits) hd
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by rw [add_mul, one_mul]; omega⟩))
    (fun _ _ _ _ hEq ↦ (bitsToNatEquiv N).injective (Fin.ext hEq))).trans ?_
  rw [Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]

/-- Total bit count summed over all `2^N` bit vectors for Algorithm 3 (`berna`) is at most
`3 * 2 ^ N`. -/
theorem sum_bernoulliAttemptSteps_le (s t N : ℕ) :
    ∑ bits : Fin N → Bool, bernoulliAttemptSteps s t N bits ≤ 3 * 2 ^ N := by
  have hprops := bernaLoop_init s t N
  have hlayer : (∑ bits : Fin N → Bool, bernoulliAttemptSteps s t N bits) =
      ∑ k ∈ Finset.range N, (Finset.univ.filter fun bits : Fin N → Bool ↦
        k < bernoulliAttemptSteps s t N bits).card := by
    calc (∑ bits : Fin N → Bool, bernoulliAttemptSteps s t N bits)
        = ∑ bits : Fin N → Bool, ∑ k ∈ Finset.range N,
            if k < bernoulliAttemptSteps s t N bits then 1 else 0 :=
          Finset.sum_congr rfl fun bits _ ↦ by
            have hle : bernoulliAttemptSteps s t N bits ≤ N := (hprops bits).2.2.2.1
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
              show (Finset.range N).filter (· < bernoulliAttemptSteps s t N bits) =
                Finset.range (bernoulliAttemptSteps s t N bits) from by
                  ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
      _ = ∑ k ∈ Finset.range N, ∑ bits : Fin N → Bool,
            if k < bernoulliAttemptSteps s t N bits then 1 else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hlayer]; cases N with
  | zero => simp
  | succ N =>
    rw [show Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) from by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    have h0 : (Finset.univ.filter fun bits : Fin (N + 1) → Bool ↦
        0 < bernoulliAttemptSteps s t (N + 1) bits).card ≤ 2 ^ (N + 1) :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hk_le : ∀ k ∈ Finset.Ico 1 (N + 1),
        (Finset.univ.filter fun bits : Fin (N + 1) → Bool ↦
          k < bernoulliAttemptSteps s t (N + 1) bits).card ≤ 2 * 2 ^ (N + 1 - k) := by
      intro k hk; rw [Finset.mem_Ico] at hk; let d := 2 ^ (N + 1 - k)
      let A := Finset.univ.filter fun bits : Fin (N + 1) → Bool ↦
        bitsToNat bits / d = (s + t) % 2 ^ (N + 1) / d
      let B := Finset.univ.filter fun bits : Fin (N + 1) → Bool ↦
        bitsToNat bits / d = s % 2 ^ (N + 1) / d
      have hsub : (Finset.univ.filter fun bits : Fin (N + 1) → Bool ↦
          k < bernoulliAttemptSteps s t (N + 1) bits) ⊆ A ∪ B := fun bits hbits ↦
        Finset.mem_union.mpr <|
          ((hprops bits).2.2.2.2 k (Nat.zero_le k) (Finset.mem_filter.mp hbits).2).elim
            (fun h ↦ Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            (fun h ↦ Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      calc _ ≤ (A ∪ B).card := Finset.card_le_card hsub
        _ ≤ A.card + B.card := Finset.card_union_le A B
        _ ≤ d + d := Nat.add_le_add (card_bits_div_eq_le _ d _ (Nat.two_pow_pos _))
            (card_bits_div_eq_le _ d _ (Nat.two_pow_pos _))
        _ = 2 * 2 ^ (N + 1 - k) := by ring
    have hsum_tail : ∀ m : ℕ, ∑ k ∈ Finset.Ico 1 (m + 1), 2 ^ (m + 1 - k) + 2 = 2 ^ (m + 1) := by
      intro m; induction m with
      | zero => simp
      | succ M ih =>
        have hstep : ∑ k ∈ Finset.Ico 1 (M + 1), 2 ^ (M + 1 + 1 - k) =
            2 * ∑ k ∈ Finset.Ico 1 (M + 1), 2 ^ (M + 1 - k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk; rw [show M + 1 + 1 - k = (M + 1 - k) + 1 by omega, pow_succ']
        rw [show Finset.Ico 1 (M + 1 + 1) = insert (M + 1) (Finset.Ico 1 (M + 1)) from by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), Nat.add_sub_cancel_left, pow_one, hstep, pow_succ']; omega
    have htail : (∑ k ∈ Finset.Ico 1 (N + 1), (Finset.univ.filter fun bits : Fin (N + 1) → Bool ↦
        k < bernoulliAttemptSteps s t (N + 1) bits).card) ≤ 2 * 2 ^ (N + 1) :=
      (Finset.sum_le_sum hk_le).trans <| (Finset.mul_sum ..).symm.trans_le
        (Nat.mul_le_mul_left 2 (by have := hsum_tail N; omega))
    omega

/-- Average number of random bits read by one call to Algorithm 3 (`berna`) is at most `3`. -/
theorem expected_bernoulliAttemptSteps_le (s t N : ℕ) :
    (∑ bits : Fin N → Bool, (bernoulliAttemptSteps s t N bits : ℝ)) / (2 ^ N : ℝ) ≤ 3 := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ N : ℝ))]
  exact_mod_cast sum_bernoulliAttemptSteps_le s t N

/-- When $s + t$ has bit-length $N$ (i.e., $2^{N-1} \le s + t$), each call to Algorithm 3
(`berna`) succeeds with probability at least $1 / 2$. -/
theorem berna_nonFailure_prob_ge_half {s t N : ℕ} (hN1 : 1 ≤ N) (hlo : 2 ^ (N - 1) ≤ s + t) :
    (1 / 2 : ℝ) ≤ ((s + t : ℕ) : ℝ) / (2 ^ N : ℝ) := by
  have hpow : (2 ^ N : ℝ) = 2 * (2 ^ (N - 1) : ℝ) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega]; rw [pow_succ']
  have hloR : (2 ^ (N - 1) : ℝ) ≤ ((s + t : ℕ) : ℝ) := by exact_mod_cast hlo
  rw [hpow, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith

end
end Papers.arxiv_2310_18923
