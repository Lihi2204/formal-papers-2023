module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, Rachel Yun Zhang, "A New
   Upper Bound on the Maximal Error Resilience of Interactive Error-Correcting Codes",
   arXiv:2305.04376, https://arxiv.org/abs/2305.04376. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Interactive Error-Correcting Codes

This module defines non-adaptive two-party binary interactive protocols, online adversarial
bit-flip attacks, interactive error-correcting codes (`iECC`), and the protocol-splitting
machinery used in the impossibility proof of Gupta and Zhang (`arXiv:2305.04376`, Section 3.1
and Section 4).

## Main definitions

* `Papers.arxiv_2305_04376.Party`: the two communicating parties (Alice and Bob).
* `Papers.arxiv_2305_04376.InteractiveProtocol`: a fixed-length, fixed-order deterministic
  interactive binary protocol.
* `Papers.arxiv_2305_04376.OnlineAdversary`: an online adversary that chooses the delivered
  bit at each round based on the prior `(sent, received)` history and the current sent bit.
* `Papers.arxiv_2305_04376.IECC`: an interactive error-correcting code for `k`-bit inputs
  with a (possibly randomized) decoder `PMF (Fin k → Bool)`.
* `Papers.arxiv_2305_04376.IsResilientGtHalf` and `Papers.arxiv_2305_04376.IsErrorResilient`:
  error resilience with decoding probability `> 1 / 2` and probability `1`, respectively.
* `Papers.arxiv_2305_04376.AttackSucceedsWithBits`: existence of two distinct inputs with
  identical Bob views under online adversarial attacks within a corruption budget.

## Main results

* `Papers.arxiv_2305_04376.not_isResilientGtHalf_of_attackSucceedsWithBits`: a successful
  attack within budget `α * n` refutes resilience with probability `> 1 / 2`.
* `Papers.arxiv_2305_04376.aliceCount_ge_of_isResilientGtHalf`: any protocol resilient with
  probability `> 1 / 2` against `α ≥ 0` errors must have Alice send at least `k` bits.
* `Papers.arxiv_2305_04376.corruptions_concatAdversary`: exact additivity of corruptions
  across a two-section split of an interactive protocol.
-/

public section

namespace Papers.arxiv_2305_04376

open Finset

/-! ### Parties, majority, and triple Hamming diameter -/

/-- The two parties in a non-adaptive interactive protocol. -/
inductive Party where
  /-- The sender holding the private input `x`. -/
  | alice
  /-- The receiver attempting to decode `x`. -/
  | bob
  deriving DecidableEq, Repr

instance instFintypeParty : Fintype Party where
  elems := {.alice, .bob}
  complete p := by cases p <;> simp

/-- Majority of three bits. -/
def maj3 (a b c : Bool) : Bool :=
  (a && b) || (b && c) || (c && a)

/-- When the first two bits agree, `maj3` returns their common value. -/
@[simp]
theorem maj3_eq_left {a b c : Bool} (h : a = b) : maj3 a b c = a := by
  subst h; cases a <;> cases c <;> rfl

/-- When the last two bits agree, `maj3` returns their common value. -/
@[simp]
theorem maj3_eq_right {a b c : Bool} (h : b = c) : maj3 a b c = b := by
  subst h; cases a <;> cases b <;> rfl

/-- When the first and third bits agree, `maj3` returns their common value. -/
@[simp]
theorem maj3_eq_outer {a b c : Bool} (h : a = c) : maj3 a b c = a := by
  subst h; cases a <;> cases b <;> rfl

/-- Among three bits, at most one disagrees with their majority `maj3`. -/
theorem maj3_ne_count_le_one (a b c : Bool) :
    (if a ≠ maj3 a b c then 1 else 0) + (if b ≠ maj3 a b c then 1 else 0) +
      (if c ≠ maj3 a b c then 1 else 0) ≤ 1 := by
  cases a <;> cases b <;> cases c <;> decide

/-- Exact majority-disagreement identity for three bits: the disagreements of `a` and `b`
with `maj3 a b c` sum to their pairwise disagreement `a ≠ b`. -/
theorem maj3_ne_add_ne (a b c : Bool) :
    (if a ≠ maj3 a b c then 1 else 0) + (if b ≠ maj3 a b c then 1 else 0) =
      if a ≠ b then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> decide

/-- `maj3` is symmetric in its second and third arguments. -/
theorem maj3_comm_right (a b c : Bool) : maj3 a b c = maj3 a c b := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `maj3` is invariant under cyclic permutation of its arguments. -/
theorem maj3_cycle (a b c : Bool) : maj3 a b c = maj3 b c a := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Diameter of three binary strings: the maximum pairwise Hamming distance. -/
def diam3 {ℓ : ℕ} (s₁ s₂ s₃ : Fin ℓ → Bool) : ℕ :=
  max (hammingDist s₁ s₂) (max (hammingDist s₂ s₃) (hammingDist s₃ s₁))

/-- Characterization of `diam3 s₁ s₂ s₃ ≤ d` as all three pairwise Hamming distances `≤ d`. -/
theorem diam3_le_iff {ℓ : ℕ} {s₁ s₂ s₃ : Fin ℓ → Bool} {d : ℕ} :
    diam3 s₁ s₂ s₃ ≤ d ↔
      hammingDist s₁ s₂ ≤ d ∧ hammingDist s₂ s₃ ≤ d ∧ hammingDist s₃ s₁ ≤ d := by
  simp only [diam3, max_le_iff]

/-- Real-valued characterization of `diam3 s₁ s₂ s₃ ≤ d`. -/
theorem diam3_cast_le_iff {ℓ : ℕ} {s₁ s₂ s₃ : Fin ℓ → Bool} {d : ℝ} :
    (diam3 s₁ s₂ s₃ : ℝ) ≤ d ↔
      (hammingDist s₁ s₂ : ℝ) ≤ d ∧ (hammingDist s₂ s₃ : ℝ) ≤ d ∧
        (hammingDist s₃ s₁ : ℝ) ≤ d := by
  simp only [diam3, Nat.cast_max, max_le_iff]

/-- `hammingDist s₁ s₂ ≤ diam3 s₁ s₂ s₃`. -/
theorem hammingDist_le_diam3_12 {ℓ : ℕ} (s₁ s₂ s₃ : Fin ℓ → Bool) :
    hammingDist s₁ s₂ ≤ diam3 s₁ s₂ s₃ :=
  le_max_left _ _

/-- `hammingDist s₂ s₃ ≤ diam3 s₁ s₂ s₃`. -/
theorem hammingDist_le_diam3_23 {ℓ : ℕ} (s₁ s₂ s₃ : Fin ℓ → Bool) :
    hammingDist s₂ s₃ ≤ diam3 s₁ s₂ s₃ :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- `hammingDist s₃ s₁ ≤ diam3 s₁ s₂ s₃`. -/
theorem hammingDist_le_diam3_31 {ℓ : ℕ} (s₁ s₂ s₃ : Fin ℓ → Bool) :
    hammingDist s₃ s₁ ≤ diam3 s₁ s₂ s₃ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-! ### Speaker schedule counts -/

/-- Number of rounds in which Alice speaks. -/
def aliceCount {n : ℕ} (speaker : Fin n → Party) : ℕ :=
  #{t : Fin n | speaker t = .alice}

/-- Number of rounds in which Bob speaks. -/
def bobCount {n : ℕ} (speaker : Fin n → Party) : ℕ :=
  #{t : Fin n | speaker t = .bob}

/-- Alice's speaking count as a filtered cardinality. -/
theorem aliceCount_eq_card {n : ℕ} (speaker : Fin n → Party) :
    aliceCount speaker = #{t : Fin n | speaker t = .alice} := by rfl

/-- Bob's speaking count as a filtered cardinality. -/
theorem bobCount_eq_card {n : ℕ} (speaker : Fin n → Party) :
    bobCount speaker = #{t : Fin n | speaker t = .bob} := by rfl

/-- If Alice speaks in at least one round, then `0 < aliceCount speaker`. -/
theorem aliceCount_pos_of_speaker {n : ℕ} {speaker : Fin n → Party} {t : Fin n}
    (ht : speaker t = .alice) : 0 < aliceCount speaker :=
  Finset.card_pos.mpr ⟨t, by simp [ht]⟩

/-- Alice's and Bob's speaking counts sum to the protocol length `n`. -/
theorem aliceCount_add_bobCount {n : ℕ} (speaker : Fin n → Party) :
    aliceCount speaker + bobCount speaker = n := by
  have hdisj : Disjoint (univ.filter fun t : Fin n ↦ speaker t = .alice)
      (univ.filter fun t : Fin n ↦ speaker t = .bob) := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2
    rw [h1] at h2
    exact Party.noConfusion h2
  have hunion : (univ.filter fun t : Fin n ↦ speaker t = .alice) ∪
      (univ.filter fun t : Fin n ↦ speaker t = .bob) = univ := by
    ext t
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    cases speaker t <;> simp
  rw [aliceCount, bobCount, ← Finset.card_union_of_disjoint hdisj, hunion, card_univ,
    Fintype.card_fin]

/-! ### Interactive protocols and online adversaries -/

/-- A non-adaptive fixed-length, fixed-order deterministic interactive protocol between Alice
(holding an input in `X`) and Bob over `n` single-bit rounds (`arXiv:2305.04376`, Section 3.1).
At each round `t`, Alice's speaking function only receives the bits she received on earlier
Bob rounds (masked to `false` on Alice rounds), and Bob's speaking function only receives the
bits he received on earlier Alice rounds (masked to `false` on Bob rounds). -/
@[ext]
structure InteractiveProtocol (X : Type*) (n : ℕ) where
  /-- Fixed speaking schedule designating which party transmits in round `t`. -/
  speaker : Fin n → Party
  /-- Alice's next-bit function given private input `x`, round `t`, and her received bits on
  earlier Bob rounds. -/
  aliceSend : X → (t : Fin n) → (Fin t → Bool) → Bool
  /-- Bob's next-bit function given round `t` and his received bits on earlier Alice rounds. -/
  bobSend : (t : Fin n) → (Fin t → Bool) → Bool

/-- An online adversarial attack on an `n`-round interactive protocol. At each round `t`,
given the history `(sent, received)` of all earlier rounds `< t` and the bit `sent` just
transmitted by the speaker, the adversary selects the bit delivered to the listener. -/
@[ext]
structure OnlineAdversary (n : ℕ) where
  /-- Delivered bit in round `t` as a function of earlier `(sent, received)` history and the
  bit sent in round `t`. -/
  corrupt : (t : Fin n) → (Fin t → Bool × Bool) → Bool → Bool

/-- The passive (zero-corruption) online adversary that delivers every bit unmodified. -/
def OnlineAdversary.noCorruption (n : ℕ) : OnlineAdversary n :=
  ⟨fun _ _ s ↦ s⟩

/-- The online adversary that overwrites every delivered bit in round `t` to `T t`. -/
def OnlineAdversary.ofTarget {n : ℕ} (T : Fin n → Bool) : OnlineAdversary n :=
  ⟨fun t _ _ ↦ T t⟩

/-- Execute the first `m ≤ n` rounds of protocol `P` on Alice's input `x` under online
adversary `adv`, recording `(sent, received)` in each round. -/
def runPrefix {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) : (m : ℕ) → m ≤ n → (Fin m → Bool × Bool)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
    let prev := runPrefix P adv x m (Nat.le_of_succ_le hm)
    let t : Fin n := ⟨m, hm⟩
    let sent : Bool :=
      match P.speaker t with
      | .alice => P.aliceSend x t fun r ↦
          if P.speaker ⟨r.1, Nat.lt_trans r.2 hm⟩ = .bob then (prev r).2 else false
      | .bob => P.bobSend t fun r ↦
          if P.speaker ⟨r.1, Nat.lt_trans r.2 hm⟩ = .alice then (prev r).2 else false
    let recv : Bool := adv.corrupt t prev sent
    Fin.snoc prev (sent, recv)

/-- Full execution of protocol `P` on input `x` under online adversary `adv`, returning the
pair `(sent, received)` for every round `t : Fin n`. -/
def run {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) : Fin n → Bool × Bool :=
  runPrefix P adv x n le_rfl

/-- Prefix consistency of `runPrefix`: earlier rounds are unaffected by later rounds. -/
theorem runPrefix_eq_of_le {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ n)
    (r : Fin m₁) :
    runPrefix P adv x m₂ hm₂ ⟨r.1, Nat.lt_of_lt_of_le r.2 h12⟩ =
      runPrefix P adv x m₁ (Nat.le_trans h12 hm₂) r := by
  induction m₂ with
  | zero =>
    have hm1 : m₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst hm1
    exact Fin.elim0 r
  | succ k ih =>
    by_cases hlt : m₁ ≤ k
    · have hr : r.1 < k := Nat.lt_of_lt_of_le r.2 hlt
      have hsnoc : runPrefix P adv x (k + 1) hm₂ ⟨r.1, Nat.lt_of_lt_of_le r.2 h12⟩ =
          runPrefix P adv x k (Nat.le_of_succ_le hm₂) ⟨r.1, hr⟩ := by
        simp only [runPrefix]
        exact Fin.snoc_castSucc _ _ ⟨r.1, hr⟩
      rw [hsnoc]
      exact ih hlt (Nat.le_of_succ_le hm₂)
    · have heq : m₁ = k + 1 := by omega
      subst heq
      rfl

/-- `runPrefix` agrees with `run` on all indices `< m`. -/
theorem runPrefix_eq_run {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) {m : ℕ} (hm : m ≤ n) (r : Fin m) :
    runPrefix P adv x m hm r = run P adv x ⟨r.1, Nat.lt_of_lt_of_le r.2 hm⟩ :=
  (runPrefix_eq_of_le P adv x hm le_rfl r).symm

/-- Sent bit at an Alice round during execution `run`. -/
theorem run_fst_alice {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) {t : Fin n} (ht : P.speaker t = .alice) :
    (run P adv x t).1 =
      P.aliceSend x t fun r ↦
        if P.speaker ⟨r.1, Nat.lt_trans r.2 t.2⟩ = .bob then
          (run P adv x ⟨r.1, Nat.lt_trans r.2 t.2⟩).2
        else false := by
  have h1 : run P adv x t = runPrefix P adv x (t.1 + 1) t.2 (Fin.last t.1) :=
    runPrefix_eq_of_le P adv x t.2 le_rfl (Fin.last t.1)
  rw [h1]
  simp only [runPrefix, Fin.snoc_last, ht]
  congr 1
  funext r
  rw [runPrefix_eq_run P adv x (Nat.le_of_succ_le t.2) r]

/-- Sent bit at a Bob round during execution `run`. -/
theorem run_fst_bob {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) {t : Fin n} (ht : P.speaker t = .bob) :
    (run P adv x t).1 =
      P.bobSend t fun r ↦
        if P.speaker ⟨r.1, Nat.lt_trans r.2 t.2⟩ = .alice then
          (run P adv x ⟨r.1, Nat.lt_trans r.2 t.2⟩).2
        else false := by
  have h1 : run P adv x t = runPrefix P adv x (t.1 + 1) t.2 (Fin.last t.1) :=
    runPrefix_eq_of_le P adv x t.2 le_rfl (Fin.last t.1)
  rw [h1]
  simp only [runPrefix, Fin.snoc_last, ht]
  congr 1
  funext r
  rw [runPrefix_eq_run P adv x (Nat.le_of_succ_le t.2) r]

/-- Received bit at round `t` during execution `run`. -/
theorem run_snd {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) (t : Fin n) :
    (run P adv x t).2 =
      adv.corrupt t (fun r ↦ run P adv x ⟨r.1, Nat.lt_trans r.2 t.2⟩) (run P adv x t).1 := by
  have h1 : run P adv x t = runPrefix P adv x (t.1 + 1) t.2 (Fin.last t.1) :=
    runPrefix_eq_of_le P adv x t.2 le_rfl (Fin.last t.1)
  conv_lhs => rw [h1]
  conv_rhs => rw [h1]
  simp only [runPrefix, Fin.snoc_last]
  congr 1
  funext r
  exact runPrefix_eq_run P adv x (Nat.le_of_succ_le t.2) r

/-- The transcript of received bits across all `n` rounds (`arXiv:2305.04376`, Section 4). -/
def transcript {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) : Fin n → Bool :=
  fun t ↦ (run P adv x t).2

/-- The sequence of sent bits across all `n` rounds. -/
def sentBits {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) : Fin n → Bool :=
  fun t ↦ (run P adv x t).1

/-- Number of bits corrupted (flipped) by `adv` during execution of `P` on input `x`. -/
def corruptions {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) : ℕ :=
  hammingDist (sentBits P adv x) (transcript P adv x)

/-- Corruptions equals the Hamming distance between sent bits and received transcript. -/
theorem corruptions_eq_hammingDist {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) :
    corruptions P adv x = hammingDist (sentBits P adv x) (transcript P adv x) := by rfl

/-- If two protocol executions produce identical `(sent, received)` pairs at every round,
they incur the same number of corruptions. -/
theorem corruptions_eq_of_run_eq {X₁ X₂ : Type*} {n : ℕ}
    {P₁ : InteractiveProtocol X₁ n} {P₂ : InteractiveProtocol X₂ n}
    {adv₁ adv₂ : OnlineAdversary n} {x₁ : X₁} {x₂ : X₂}
    (h : ∀ t : Fin n, run P₁ adv₁ x₁ t = run P₂ adv₂ x₂ t) :
    corruptions P₁ adv₁ x₁ = corruptions P₂ adv₂ x₂ := by
  have h1 : sentBits P₁ adv₁ x₁ = sentBits P₂ adv₂ x₂ :=
    funext fun t ↦ congrArg Prod.fst (h t)
  have h2 : transcript P₁ adv₁ x₁ = transcript P₂ adv₂ x₂ :=
    funext fun t ↦ congrArg Prod.snd (h t)
  simp only [corruptions, h1, h2]

/-- Bob's received view of the execution: the bits delivered to Bob on Alice's rounds
(and `false` on Bob's own rounds). -/
def bobView {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) : Fin n → Bool :=
  fun t ↦ if P.speaker t = .alice then (run P adv x t).2 else false

/-- Value of `bobView` on an Alice round. -/
theorem bobView_alice {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) {t : Fin n} (ht : P.speaker t = .alice) :
    bobView P adv x t = (run P adv x t).2 := by
  simp only [bobView, ht, ↓reduceIte]

/-- `sentBits` evaluates to `(run P adv x t).1`. -/
theorem sentBits_apply {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) (t : Fin n) :
    sentBits P adv x t = (run P adv x t).1 := by rfl

/-- `transcript` evaluates to `(run P adv x t).2`. -/
theorem transcript_apply {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) (t : Fin n) :
    transcript P adv x t = (run P adv x t).2 := by rfl

/-- Alice's received view of the execution: the bits delivered to Alice on Bob's rounds
(and `false` on Alice's own rounds). -/
def aliceView {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (adv : OnlineAdversary n) (x : X) : Fin n → Bool :=
  fun t ↦ if P.speaker t = .bob then (run P adv x t).2 else false

/-- If two executions produce the same `bobView`, then Bob sends the exact same bits in every
Bob round. -/
theorem bobSent_eq_of_bobView_eq {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    {adv₁ adv₂ : OnlineAdversary n} {x₁ x₂ : X}
    (hv : bobView P adv₁ x₁ = bobView P adv₂ x₂) {t : Fin n} (ht : P.speaker t = .bob) :
    (run P adv₁ x₁ t).1 = (run P adv₂ x₂ t).1 := by
  rw [run_fst_bob P adv₁ x₁ ht, run_fst_bob P adv₂ x₂ ht]
  congr 1
  funext r
  have h := congrFun hv ⟨r.1, Nat.lt_trans r.2 t.2⟩
  simpa only [bobView] using h

/-- Under `OnlineAdversary.ofTarget T`, the transcript of received bits is identically `T`. -/
@[simp]
theorem transcript_ofTarget {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (T : Fin n → Bool) (x : X) :
    transcript P (OnlineAdversary.ofTarget T) x = T := by
  funext t
  simp only [transcript, run_snd, OnlineAdversary.ofTarget]

/-- Under `OnlineAdversary.noCorruption`, zero bits are corrupted. -/
@[simp]
theorem corruptions_noCorruption {X : Type*} {n : ℕ} (P : InteractiveProtocol X n) (x : X) :
    corruptions P (OnlineAdversary.noCorruption n) x = 0 := by
  have heq : sentBits P (OnlineAdversary.noCorruption n) x =
      transcript P (OnlineAdversary.noCorruption n) x := by
    funext t
    simp only [sentBits, transcript, run_snd, OnlineAdversary.noCorruption]
  simp only [corruptions, heq, hammingDist_self]

/-- The uncorrupted transcript produced by `P` when Alice has input `x`. -/
def uncorruptedTranscript {X : Type*} {n : ℕ} (P : InteractiveProtocol X n) (x : X) :
    Fin n → Bool :=
  transcript P (OnlineAdversary.noCorruption n) x

/-- Under `OnlineAdversary.noCorruption`, the transcript equals `uncorruptedTranscript`. -/
theorem transcript_noCorruption {X : Type*} {n : ℕ} (P : InteractiveProtocol X n) (x : X) :
    transcript P (OnlineAdversary.noCorruption n) x = uncorruptedTranscript P x := by rfl

/-- In an uncorrupted execution, sent bits equal the uncorrupted transcript. -/
theorem sentBits_noCorruption {X : Type*} {n : ℕ} (P : InteractiveProtocol X n) (x : X) :
    sentBits P (OnlineAdversary.noCorruption n) x = uncorruptedTranscript P x := by
  funext t
  simp only [sentBits, uncorruptedTranscript, transcript, run_snd, OnlineAdversary.noCorruption]

/-- What Alice sends at round `t` given input `x` and a transcript `T` (which only enters on
earlier Bob rounds). -/
def aliceResponse {X : Type*} {n : ℕ} (P : InteractiveProtocol X n) (x : X)
    (T : Fin n → Bool) (t : Fin n) : Bool :=
  P.aliceSend x t fun r ↦
    if P.speaker ⟨r.1, Nat.lt_trans r.2 t.2⟩ = .bob then
      T ⟨r.1, Nat.lt_trans r.2 t.2⟩
    else false

/-- Explicit formula for `aliceResponse`. -/
theorem aliceResponse_eq {X : Type*} {n : ℕ} (P : InteractiveProtocol X n) (x : X)
    (T : Fin n → Bool) (t : Fin n) :
    aliceResponse P x T t =
      P.aliceSend x t fun r ↦
        if P.speaker ⟨r.1, Nat.lt_trans r.2 t.2⟩ = .bob then
          T ⟨r.1, Nat.lt_trans r.2 t.2⟩
        else false := by rfl

/-- What Bob sends at round `t` given a transcript `T` (which only enters on earlier Alice
rounds). -/
def bobResponse {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (T : Fin n → Bool) (t : Fin n) : Bool :=
  P.bobSend t fun r ↦
    if P.speaker ⟨r.1, Nat.lt_trans r.2 t.2⟩ = .alice then
      T ⟨r.1, Nat.lt_trans r.2 t.2⟩
    else false

/-- Explicit formula for `bobResponse`. -/
theorem bobResponse_eq {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (T : Fin n → Bool) (t : Fin n) :
    bobResponse P T t =
      P.bobSend t fun r ↦
        if P.speaker ⟨r.1, Nat.lt_trans r.2 t.2⟩ = .alice then
          T ⟨r.1, Nat.lt_trans r.2 t.2⟩
        else false := by rfl

/-- `aliceResponse P x T t` depends only on `T` at strictly earlier rounds `< t`. -/
theorem aliceResponse_congr {X : Type*} {n : ℕ} (P : InteractiveProtocol X n) (x : X)
    {T₁ T₂ : Fin n → Bool} {t : Fin n}
    (h : ∀ r : Fin n, r.1 < t.1 → P.speaker r = .bob → T₁ r = T₂ r) :
    aliceResponse P x T₁ t = aliceResponse P x T₂ t := by
  simp only [aliceResponse]
  congr 1; funext r
  split_ifs with hsp
  · exact h ⟨r.1, Nat.lt_trans r.2 t.2⟩ r.2 hsp
  · rfl

/-- `bobResponse P T t` depends only on `T` at strictly earlier rounds `< t`. -/
theorem bobResponse_congr {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    {T₁ T₂ : Fin n → Bool} {t : Fin n}
    (h : ∀ r : Fin n, r.1 < t.1 → P.speaker r = .alice → T₁ r = T₂ r) :
    bobResponse P T₁ t = bobResponse P T₂ t := by
  simp only [bobResponse]
  congr 1; funext r
  split_ifs with hsp
  · exact h ⟨r.1, Nat.lt_trans r.2 t.2⟩ r.2 hsp
  · rfl

/-- On Bob's rounds, `bobResponse` on the uncorrupted transcript equals that transcript. -/
theorem bobResponse_uncorruptedTranscript {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (x : X) {t : Fin n} (ht : P.speaker t = .bob) :
    bobResponse P (uncorruptedTranscript P x) t = uncorruptedTranscript P x t := by
  have hno := congrFun (sentBits_noCorruption P x) t
  rw [sentBits, run_fst_bob P _ x ht] at hno
  exact hno

/-- On Alice's rounds, `aliceResponse` on the uncorrupted transcript equals that transcript. -/
theorem aliceResponse_uncorruptedTranscript {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (x : X) {t : Fin n} (ht : P.speaker t = .alice) :
    aliceResponse P x (uncorruptedTranscript P x) t = uncorruptedTranscript P x t := by
  have hno := congrFun (sentBits_noCorruption P x) t
  rw [sentBits, run_fst_alice P _ x ht] at hno
  exact hno

/-- Bob's view under `OnlineAdversary.ofTarget T` depends only on `T` at Alice's rounds. -/
theorem bobView_ofTarget_eq {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (T : Fin n → Bool) (x : X) :
    bobView P (OnlineAdversary.ofTarget T) x =
      fun t ↦ if P.speaker t = .alice then T t else false := by
  funext t
  simp only [bobView]
  have ht := congrFun (transcript_ofTarget P T x) t
  simp only [transcript] at ht
  rw [ht]

/-- If `T₁` and `T₂` agree on all Alice rounds, then `OnlineAdversary.ofTarget T₁` and
`OnlineAdversary.ofTarget T₂` give Bob identical views. -/
theorem bobView_ofTarget_eq_of_alice_eq {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    {T₁ T₂ : Fin n → Bool} (x₁ x₂ : X)
    (h : ∀ t : Fin n, P.speaker t = .alice → T₁ t = T₂ t) :
    bobView P (OnlineAdversary.ofTarget T₁) x₁ = bobView P (OnlineAdversary.ofTarget T₂) x₂ := by
  rw [bobView_ofTarget_eq, bobView_ofTarget_eq]
  funext t
  split_ifs with ht
  · exact h t ht
  · rfl

/-- Under `OnlineAdversary.ofTarget T`, Alice's sent bit at an Alice round is `aliceResponse`. -/
theorem sentBits_ofTarget_alice {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (T : Fin n → Bool) (x : X) {t : Fin n} (ht : P.speaker t = .alice) :
    sentBits P (OnlineAdversary.ofTarget T) x t = aliceResponse P x T t := by
  simp only [sentBits, run_fst_alice P _ x ht, aliceResponse]
  congr 1
  funext r
  have hr := congrFun (transcript_ofTarget P T x) ⟨r.1, Nat.lt_trans r.2 t.2⟩
  simp only [transcript] at hr
  simp only [hr]

/-- Under `OnlineAdversary.ofTarget T`, Bob's sent bit at a Bob round is `bobResponse`. -/
theorem sentBits_ofTarget_bob {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (T : Fin n → Bool) (x : X) {t : Fin n} (ht : P.speaker t = .bob) :
    sentBits P (OnlineAdversary.ofTarget T) x t = bobResponse P T t := by
  simp only [sentBits, run_fst_bob P _ x ht, bobResponse]
  congr 1
  funext r
  have hr := congrFun (transcript_ofTarget P T x) ⟨r.1, Nat.lt_trans r.2 t.2⟩
  simp only [transcript] at hr
  simp only [hr]

/-- Under `OnlineAdversary.ofTarget T`, total corruptions split into Alice-round and Bob-round
discrepancies. -/
theorem corruptions_ofTarget_eq_add {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (T : Fin n → Bool) (x : X) :
    corruptions P (OnlineAdversary.ofTarget T) x =
      #{t : Fin n | P.speaker t = .alice ∧ aliceResponse P x T t ≠ T t} +
        #{t : Fin n | P.speaker t = .bob ∧ bobResponse P T t ≠ T t} := by
  have hdisj : Disjoint
      (univ.filter fun t : Fin n ↦ P.speaker t = .alice ∧ aliceResponse P x T t ≠ T t)
      (univ.filter fun t : Fin n ↦ P.speaker t = .bob ∧ bobResponse P T t ≠ T t) := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2
    rw [h1.1] at h2
    exact Party.noConfusion h2.1
  rw [← Finset.card_union_of_disjoint hdisj, corruptions, hammingDist, transcript_ofTarget]
  congr 1
  ext t
  simp only [mem_filter, mem_union, mem_univ, true_and]
  cases hsp : P.speaker t
  · simp only [sentBits_ofTarget_alice P T x hsp, true_and, false_and, or_false, reduceCtorEq]
  · simp only [sentBits_ofTarget_bob P T x hsp, true_and, false_and, false_or, reduceCtorEq]

/-- Mixing two transcripts `T₁` (on Alice rounds) and `T₂` (on Bob rounds). -/
def mixTranscript {n : ℕ} (speaker : Fin n → Party) (T₁ T₂ : Fin n → Bool) : Fin n → Bool :=
  fun t ↦ match speaker t with
    | .alice => T₁ t
    | .bob => T₂ t

/-- Value of `mixTranscript` on Alice's rounds. -/
@[simp]
theorem mixTranscript_alice {n : ℕ} {speaker : Fin n → Party} (T₁ T₂ : Fin n → Bool)
    {t : Fin n} (ht : speaker t = .alice) :
    mixTranscript speaker T₁ T₂ t = T₁ t := by
  simp only [mixTranscript, ht]

/-- Value of `mixTranscript` on Bob's rounds. -/
@[simp]
theorem mixTranscript_bob {n : ℕ} {speaker : Fin n → Party} (T₁ T₂ : Fin n → Bool)
    {t : Fin n} (ht : speaker t = .bob) :
    mixTranscript speaker T₁ T₂ t = T₂ t := by
  simp only [mixTranscript, ht]

/-- Under `OnlineAdversary.noCorruption`, Bob's view equals his view under
`OnlineAdversary.ofTarget (mixTranscript P.speaker (uncorruptedTranscript P x₁) T₂)`. -/
theorem bobView_noCorruption_eq_mixTranscript {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (x₁ x₂ : X) (T₂ : Fin n → Bool) :
    bobView P (OnlineAdversary.noCorruption n) x₁ =
      bobView P (OnlineAdversary.ofTarget
        (mixTranscript P.speaker (uncorruptedTranscript P x₁) T₂)) x₂ := by
  rw [bobView_ofTarget_eq]
  funext t
  simp only [bobView]
  split_ifs with ht
  · simp only [mixTranscript_alice _ _ ht, uncorruptedTranscript, transcript]
  · rfl

/-! ### Round-indexed Alice and Bob strings (`Fin A → Bool`, `Fin B → Bool`) -/

/-- Chronological order isomorphism enumerating Alice's speaking rounds. -/
def aliceOrderIso {n : ℕ} (speaker : Fin n → Party) :
    Fin (aliceCount speaker) ≃o
      {t : Fin n // t ∈ univ.filter (fun r : Fin n ↦ speaker r = .alice)} :=
  (univ.filter fun r : Fin n ↦ speaker r = .alice).orderIsoOfFin rfl

/-- Chronological order isomorphism enumerating Bob's speaking rounds. -/
def bobOrderIso {n : ℕ} (speaker : Fin n → Party) :
    Fin (bobCount speaker) ≃o
      {t : Fin n // t ∈ univ.filter (fun r : Fin n ↦ speaker r = .bob)} :=
  (univ.filter fun r : Fin n ↦ speaker r = .bob).orderIsoOfFin rfl

/-- The round index of Alice's `i`-th bit. -/
def aliceRound {n : ℕ} (speaker : Fin n → Party) (i : Fin (aliceCount speaker)) : Fin n :=
  (aliceOrderIso speaker i).1

/-- The round index of Bob's `j`-th bit. -/
def bobRound {n : ℕ} (speaker : Fin n → Party) (j : Fin (bobCount speaker)) : Fin n :=
  (bobOrderIso speaker j).1

/-- Alice speaks at `aliceRound speaker i`. -/
theorem speaker_aliceRound {n : ℕ} (speaker : Fin n → Party) (i : Fin (aliceCount speaker)) :
    speaker (aliceRound speaker i) = .alice :=
  (Finset.mem_filter.mp (aliceOrderIso speaker i).2).2

/-- Bob speaks at `bobRound speaker j`. -/
theorem speaker_bobRound {n : ℕ} (speaker : Fin n → Party) (j : Fin (bobCount speaker)) :
    speaker (bobRound speaker j) = .bob :=
  (Finset.mem_filter.mp (bobOrderIso speaker j).2).2

/-- `aliceRound` is strictly increasing. -/
theorem aliceRound_strictMono {n : ℕ} (speaker : Fin n → Party) :
    StrictMono (aliceRound speaker) := fun _ _ h ↦
  (aliceOrderIso speaker).strictMono h

/-- `bobRound` is strictly increasing. -/
theorem bobRound_strictMono {n : ℕ} (speaker : Fin n → Party) :
    StrictMono (bobRound speaker) := fun _ _ h ↦
  (bobOrderIso speaker).strictMono h

/-- Combine Alice's `A`-bit received string `a` and Bob's `B`-bit received string `b` into a
full `n`-bit transcript according to `speaker`. -/
def combineTranscript {n : ℕ} (speaker : Fin n → Party)
    (a : Fin (aliceCount speaker) → Bool) (b : Fin (bobCount speaker) → Bool) : Fin n → Bool :=
  fun t ↦
    match h : speaker t with
    | .alice => a ((aliceOrderIso speaker).symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩⟩)
    | .bob => b ((bobOrderIso speaker).symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩⟩)

/-- `combineTranscript` evaluates to `a i` on Alice's `i`-th round. -/
@[simp]
theorem combineTranscript_aliceRound {n : ℕ} (speaker : Fin n → Party)
    (a : Fin (aliceCount speaker) → Bool) (b : Fin (bobCount speaker) → Bool)
    (i : Fin (aliceCount speaker)) :
    combineTranscript speaker a b (aliceRound speaker i) = a i := by
  have hsp : speaker (aliceRound speaker i) = .alice := speaker_aliceRound speaker i
  dsimp only [combineTranscript]
  split
  · rename_i heq
    have hsub : (⟨aliceRound speaker i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩ :
        {t : Fin n // t ∈ univ.filter fun r : Fin n ↦ speaker r = .alice}) =
        aliceOrderIso speaker i := Subtype.ext rfl
    rw [hsub, OrderIso.symm_apply_apply]
  · rename_i heq
    rw [hsp] at heq
    exact Party.noConfusion heq

/-- `combineTranscript` evaluates to `b j` on Bob's `j`-th round. -/
@[simp]
theorem combineTranscript_bobRound {n : ℕ} (speaker : Fin n → Party)
    (a : Fin (aliceCount speaker) → Bool) (b : Fin (bobCount speaker) → Bool)
    (j : Fin (bobCount speaker)) :
    combineTranscript speaker a b (bobRound speaker j) = b j := by
  have hsp : speaker (bobRound speaker j) = .bob := speaker_bobRound speaker j
  dsimp only [combineTranscript]
  split
  · rename_i heq
    rw [hsp] at heq
    exact Party.noConfusion heq
  · rename_i heq
    have hsub : (⟨bobRound speaker j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩ :
        {t : Fin n // t ∈ univ.filter fun r : Fin n ↦ speaker r = .bob}) =
        bobOrderIso speaker j := Subtype.ext rfl
    rw [hsub, OrderIso.symm_apply_apply]

/-- Alice's `A`-bit sequence `a(x; b)` of bits she sends when holding input `x` and receiving
`b : Fin B → Bool` from Bob (`arXiv:2305.04376`, Sections 4.2 and 4.3). -/
def aliceString {X : Type*} {n : ℕ} (P : InteractiveProtocol X n) (x : X)
    (b : Fin (bobCount P.speaker) → Bool) : Fin (aliceCount P.speaker) → Bool :=
  fun i ↦ aliceResponse P x (combineTranscript P.speaker (fun _ ↦ false) b) (aliceRound P.speaker i)

/-- `aliceString` depends only on `speaker` and `aliceSend`, not on `bobSend`. -/
theorem aliceString_bobSend_indep {X : Type*} {n : ℕ}
    (speaker : Fin n → Party)
    (aliceSend : X → (t : Fin n) → (Fin t → Bool) → Bool)
    (bobSend₁ bobSend₂ : (t : Fin n) → (Fin t → Bool) → Bool)
    (x : X) (b : Fin (bobCount speaker) → Bool) :
    aliceString (⟨speaker, aliceSend, bobSend₁⟩ : InteractiveProtocol X n) x b =
      aliceString (⟨speaker, aliceSend, bobSend₂⟩ : InteractiveProtocol X n) x b := by rfl

/-- Bob's `B`-bit sequence `β(a)` of bits he sends when receiving `a : Fin A → Bool` from
Alice (`arXiv:2305.04376`, Sections 4.2 and 4.3). -/
def bobString {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (a : Fin (aliceCount P.speaker) → Bool) : Fin (bobCount P.speaker) → Bool :=
  fun j ↦ bobResponse P (combineTranscript P.speaker a (fun _ ↦ false)) (bobRound P.speaker j)

/-- `aliceString P x b i` depends only on `b j` at Bob rounds strictly before Alice's `i`-th
round. -/
theorem aliceString_causal {X : Type*} {n : ℕ} (P : InteractiveProtocol X n) (x : X)
    {b₁ b₂ : Fin (bobCount P.speaker) → Bool} {i : Fin (aliceCount P.speaker)}
    (hb : ∀ j : Fin (bobCount P.speaker),
      (bobRound P.speaker j).1 < (aliceRound P.speaker i).1 → b₁ j = b₂ j) :
    aliceString P x b₁ i = aliceString P x b₂ i := by
  refine aliceResponse_congr P x fun r hr hrb ↦ ?_
  let j := (bobOrderIso P.speaker).symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrb⟩⟩
  have hrj : bobRound P.speaker j = r := by
    dsimp only [bobRound, j]
    exact congrArg Subtype.val ((bobOrderIso P.speaker).apply_symm_apply _)
  rw [← hrj, combineTranscript_bobRound, combineTranscript_bobRound]
  exact hb j (by rwa [hrj])

/-- If `aFn b i` depends only on `b` at Bob rounds strictly before Alice's `i`-th round, then
`b ↦ bobString P (aFn b)` is strictly causal on `Fin (bobCount P.speaker)`. -/
theorem bobString_causal {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (aFn : (Fin (bobCount P.speaker) → Bool) → Fin (aliceCount P.speaker) → Bool)
    (ha : ∀ (b₁ b₂ : Fin (bobCount P.speaker) → Bool) (i : Fin (aliceCount P.speaker)),
      (∀ j : Fin (bobCount P.speaker),
        (bobRound P.speaker j).1 < (aliceRound P.speaker i).1 → b₁ j = b₂ j) →
      aFn b₁ i = aFn b₂ i) :
    ∀ (b₁ b₂ : Fin (bobCount P.speaker) → Bool) (j : Fin (bobCount P.speaker)),
      (∀ k : Fin (bobCount P.speaker), k.1 < j.1 → b₁ k = b₂ k) →
      bobString P (aFn b₁) j = bobString P (aFn b₂) j := by
  intro b₁ b₂ j hkj
  refine bobResponse_congr P fun r hr hra ↦ ?_
  let i := (aliceOrderIso P.speaker).symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hra⟩⟩
  have hri : aliceRound P.speaker i = r := by
    dsimp only [aliceRound, i]
    exact congrArg Subtype.val ((aliceOrderIso P.speaker).apply_symm_apply _)
  rw [← hri, combineTranscript_aliceRound, combineTranscript_aliceRound]
  refine ha b₁ b₂ i fun k hk ↦ hkj k ?_
  have hlt_round : bobRound P.speaker k < bobRound P.speaker j :=
    lt_trans (by change (bobRound P.speaker k).1 < (aliceRound P.speaker i).1; exact hk)
      (by change (aliceRound P.speaker i).1 < (bobRound P.speaker j).1; rwa [hri])
  exact (bobRound_strictMono P.speaker).lt_iff_lt.mp hlt_round

/-- Under `OnlineAdversary.ofTarget (combineTranscript P.speaker a b)`, total corruptions
equal `hammingDist (aliceString P x b) a + hammingDist b (bobString P a)`. -/
theorem corruptions_ofTarget_combineTranscript {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (a : Fin (aliceCount P.speaker) → Bool) (b : Fin (bobCount P.speaker) → Bool) (x : X) :
    corruptions P (OnlineAdversary.ofTarget (combineTranscript P.speaker a b)) x =
      hammingDist (aliceString P x b) a + hammingDist b (bobString P a) := by
  rw [corruptions_ofTarget_eq_add]
  have hA : #{t : Fin n | P.speaker t = .alice ∧
      aliceResponse P x (combineTranscript P.speaker a b) t ≠ combineTranscript P.speaker a b t} =
      hammingDist (aliceString P x b) a := by
    rw [hammingDist]
    refine Finset.card_bij (fun t ht ↦ (aliceOrderIso P.speaker).symm
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2.1⟩⟩) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      set i := (aliceOrderIso P.speaker).symm
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.2.1⟩⟩
      have hti : aliceRound P.speaker i = t :=
        congrArg Subtype.val ((aliceOrderIso P.speaker).apply_symm_apply _)
      have hresp : aliceString P x b i =
          aliceResponse P x (combineTranscript P.speaker a b) t := by
        rw [aliceString, hti]
        refine aliceResponse_congr P x fun r _ hrb ↦ ?_
        let j := (bobOrderIso P.speaker).symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrb⟩⟩
        have hrj : bobRound P.speaker j = r :=
          congrArg Subtype.val ((bobOrderIso P.speaker).apply_symm_apply _)
        rw [← hrj, combineTranscript_bobRound, combineTranscript_bobRound]
      have hcomb : combineTranscript P.speaker a b t = a i := by
        rw [← hti, combineTranscript_aliceRound]
      rw [hresp, ← hcomb]
      exact ht.2.2
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := congrArg (fun i ↦ (aliceOrderIso P.speaker i).1) heq
      simpa only [OrderIso.apply_symm_apply] using h1
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨aliceRound P.speaker i, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, speaker_aliceRound P.speaker i, ?_⟩
        have hresp : aliceResponse P x (combineTranscript P.speaker a b) (aliceRound P.speaker i) =
            aliceString P x b i := by
          rw [aliceString]
          refine aliceResponse_congr P x fun r _ hrb ↦ ?_
          let j := (bobOrderIso P.speaker).symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrb⟩⟩
          have hrj : bobRound P.speaker j = r :=
            congrArg Subtype.val ((bobOrderIso P.speaker).apply_symm_apply _)
          rw [← hrj, combineTranscript_bobRound, combineTranscript_bobRound]
        rw [hresp, combineTranscript_aliceRound]
        exact hi.2
      · have hsub : (⟨aliceRound P.speaker i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, speaker_aliceRound P.speaker i⟩⟩ :
            {t : Fin n // t ∈ univ.filter fun r : Fin n ↦ P.speaker r = .alice}) =
            aliceOrderIso P.speaker i := Subtype.ext rfl
        rw [hsub, OrderIso.symm_apply_apply]
  have hB : #{t : Fin n | P.speaker t = .bob ∧
      bobResponse P (combineTranscript P.speaker a b) t ≠ combineTranscript P.speaker a b t} =
      hammingDist b (bobString P a) := by
    rw [hammingDist_comm, hammingDist]
    refine Finset.card_bij (fun t ht ↦ (bobOrderIso P.speaker).symm
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2.1⟩⟩) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      set j := (bobOrderIso P.speaker).symm
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.2.1⟩⟩
      have htj : bobRound P.speaker j = t :=
        congrArg Subtype.val ((bobOrderIso P.speaker).apply_symm_apply _)
      have hresp : bobString P a j =
          bobResponse P (combineTranscript P.speaker a b) t := by
        rw [bobString, htj]
        refine bobResponse_congr P fun r _ hra ↦ ?_
        let i := (aliceOrderIso P.speaker).symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hra⟩⟩
        have hri : aliceRound P.speaker i = r :=
          congrArg Subtype.val ((aliceOrderIso P.speaker).apply_symm_apply _)
        rw [← hri, combineTranscript_aliceRound, combineTranscript_aliceRound]
      have hcomb : combineTranscript P.speaker a b t = b j := by
        rw [← htj, combineTranscript_bobRound]
      rw [hresp, ← hcomb]
      exact ht.2.2
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := congrArg (fun j ↦ (bobOrderIso P.speaker j).1) heq
      simpa only [OrderIso.apply_symm_apply] using h1
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨bobRound P.speaker j, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, speaker_bobRound P.speaker j, ?_⟩
        have hresp : bobResponse P (combineTranscript P.speaker a b) (bobRound P.speaker j) =
            bobString P a j := by
          rw [bobString]
          refine bobResponse_congr P fun r _ hra ↦ ?_
          let i := (aliceOrderIso P.speaker).symm
            ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hra⟩⟩
          have hri : aliceRound P.speaker i = r :=
            congrArg Subtype.val ((aliceOrderIso P.speaker).apply_symm_apply _)
          rw [← hri, combineTranscript_aliceRound, combineTranscript_aliceRound]
        rw [hresp, combineTranscript_bobRound]
        exact hj.2
      · have hsub : (⟨bobRound P.speaker j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, speaker_bobRound P.speaker j⟩⟩ :
            {t : Fin n // t ∈ univ.filter fun r : Fin n ↦ P.speaker r = .bob}) =
            bobOrderIso P.speaker j := Subtype.ext rfl
        rw [hsub, OrderIso.symm_apply_apply]
  rw [hA, hB]

/-- Running `OnlineAdversary.ofTarget (mixTranscript P.speaker (T x₁) (T x₂))` on input `x₂`
incurs corruption count exactly `hammingDist (T x₁) (T x₂)`, where `T x` is the uncorrupted
transcript of `P` on `x`. -/
theorem corruptions_ofTarget_mixTranscript {X : Type*} {n : ℕ} (P : InteractiveProtocol X n)
    (x₁ x₂ : X) :
    corruptions P (OnlineAdversary.ofTarget
      (mixTranscript P.speaker (uncorruptedTranscript P x₁) (uncorruptedTranscript P x₂))) x₂ =
      hammingDist (uncorruptedTranscript P x₁) (uncorruptedTranscript P x₂) := by
  set T₁ := uncorruptedTranscript P x₁
  set T₂ := uncorruptedTranscript P x₂
  set Tm := mixTranscript P.speaker T₁ T₂
  have hA : ∀ t : Fin n, P.speaker t = .alice → aliceResponse P x₂ Tm t = T₂ t := by
    intro t ht
    have hno := congrFun (sentBits_noCorruption P x₂) t
    rw [sentBits, run_fst_alice P _ x₂ ht] at hno
    dsimp only [T₂]
    rw [← hno, aliceResponse]
    congr 1
    funext r
    by_cases hrb : P.speaker ⟨r.1, Nat.lt_trans r.2 t.2⟩ = .bob
    · simp only [hrb, ↓reduceIte, Tm, mixTranscript, T₂, uncorruptedTranscript, transcript]
    · simp only [hrb, ↓reduceIte]
  have hB : ∀ t : Fin n, P.speaker t = .bob → bobResponse P Tm t = T₁ t := by
    intro t ht
    have hno := congrFun (sentBits_noCorruption P x₁) t
    rw [sentBits, run_fst_bob P _ x₁ ht] at hno
    dsimp only [T₁]
    rw [← hno, bobResponse]
    congr 1
    funext r
    by_cases hra : P.speaker ⟨r.1, Nat.lt_trans r.2 t.2⟩ = .alice
    · simp only [hra, ↓reduceIte, Tm, mixTranscript, T₁, uncorruptedTranscript, transcript]
    · simp only [hra, ↓reduceIte]
  rw [corruptions_ofTarget_eq_add]
  have hdisj : Disjoint
      (univ.filter fun t : Fin n ↦ P.speaker t = .alice ∧ aliceResponse P x₂ Tm t ≠ Tm t)
      (univ.filter fun t : Fin n ↦ P.speaker t = .bob ∧ bobResponse P Tm t ≠ Tm t) := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2
    rw [h1.1] at h2
    exact Party.noConfusion h2.1
  rw [← Finset.card_union_of_disjoint hdisj, hammingDist]
  congr 1
  ext t
  simp only [mem_union, mem_filter, mem_univ, true_and]
  cases hsp : P.speaker t
  · simp only [hA t hsp, Tm, mixTranscript, hsp, true_and, false_and, or_false, reduceCtorEq]
    exact ne_comm
  · simp only [hB t hsp, Tm, mixTranscript, hsp, true_and, false_and, false_or, reduceCtorEq]

/-! ### Protocol splitting into two sections -/

/-- Restrict protocol `P` of length `n` to its first `n₁ ≤ n` rounds. -/
def splitFirst {X : Type*} {n n₁ : ℕ} (P : InteractiveProtocol X n) (h : n₁ ≤ n) :
    InteractiveProtocol X n₁ where
  speaker t := P.speaker ⟨t.1, Nat.lt_of_lt_of_le t.2 h⟩
  aliceSend x t hist := P.aliceSend x ⟨t.1, Nat.lt_of_lt_of_le t.2 h⟩ hist
  bobSend t hist := P.bobSend ⟨t.1, Nat.lt_of_lt_of_le t.2 h⟩ hist

/-- Restrict protocol `P` of length `n` to its remaining `n - n₁` rounds, conditioned on
Alice having received `aliceHist₁ x` in the first `n₁` rounds (on Bob rounds) and Bob having
received `bobHist₁` in the first `n₁` rounds (on Alice rounds). -/
def splitSecond {X : Type*} {n n₁ : ℕ} (P : InteractiveProtocol X n) (h : n₁ ≤ n)
    (aliceHist₁ : X → Fin n₁ → Bool) (bobHist₁ : Fin n₁ → Bool) :
    InteractiveProtocol X (n - n₁) where
  speaker t := P.speaker ⟨n₁ + t.1, by omega⟩
  aliceSend x t hist := P.aliceSend x ⟨n₁ + t.1, by omega⟩ fun r ↦
    if hr : r.1 < n₁ then
      if P.speaker ⟨r.1, Nat.lt_of_lt_of_le hr h⟩ = .bob then aliceHist₁ x ⟨r.1, hr⟩ else false
    else
      hist ⟨r.1 - n₁, by have hrlt : r.1 < n₁ + t.1 := r.2; omega⟩
  bobSend t hist := P.bobSend ⟨n₁ + t.1, by omega⟩ fun r ↦
    if hr : r.1 < n₁ then
      if P.speaker ⟨r.1, Nat.lt_of_lt_of_le hr h⟩ = .alice then bobHist₁ ⟨r.1, hr⟩ else false
    else
      hist ⟨r.1 - n₁, by have hrlt : r.1 < n₁ + t.1 := r.2; omega⟩

/-- The speaker schedule of `splitSecond` is independent of the conditioning histories. -/
theorem splitSecond_speaker_eq {X : Type*} {n n₁ : ℕ} (P : InteractiveProtocol X n) (h : n₁ ≤ n)
    (aliceHist₁ aliceHist₁' : X → Fin n₁ → Bool) (bobHist₁ bobHist₁' : Fin n₁ → Bool) :
    (splitSecond P h aliceHist₁ bobHist₁).speaker =
      (splitSecond P h aliceHist₁' bobHist₁').speaker := by rfl

/-- Alice's speaking function in `splitSecond` is independent of `bobHist₁`. -/
theorem splitSecond_aliceSend_eq {X : Type*} {n n₁ : ℕ} (P : InteractiveProtocol X n) (h : n₁ ≤ n)
    (aliceHist₁ : X → Fin n₁ → Bool) (bobHist₁ bobHist₁' : Fin n₁ → Bool) :
    (splitSecond P h aliceHist₁ bobHist₁).aliceSend =
      (splitSecond P h aliceHist₁ bobHist₁').aliceSend := by rfl

/-- Alice's speaking counts across the two sections sum to the total Alice speaking count. -/
theorem aliceCount_split {X : Type*} {n n₁ : ℕ} (P : InteractiveProtocol X n) (h : n₁ ≤ n)
    (aliceHist₁ : X → Fin n₁ → Bool) (bobHist₁ : Fin n₁ → Bool) :
    aliceCount (splitFirst P h).speaker +
      aliceCount (splitSecond P h aliceHist₁ bobHist₁).speaker = aliceCount P.speaker := by
  have h1 : aliceCount (splitFirst P h).speaker =
      #{t : Fin n | P.speaker t = .alice ∧ t.1 < n₁} := by
    rw [aliceCount]
    refine Finset.card_bij (fun (t : Fin n₁) _ ↦ ⟨t.1, Nat.lt_of_lt_of_le t.2 h⟩) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, ht.2, t.2⟩
    · intro t₁ _ t₂ _ heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨⟨t.1, ht.2.2⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ht.2.1⟩
  have h2 : aliceCount (splitSecond P h aliceHist₁ bobHist₁).speaker =
      #{t : Fin n | P.speaker t = .alice ∧ ¬ t.1 < n₁} := by
    rw [aliceCount]
    refine Finset.card_bij (fun (t : Fin (n - n₁)) _ ↦ ⟨n₁ + t.1, by omega⟩) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, ht.2, by dsimp; omega⟩
    · intro t₁ _ t₂ _ heq
      have hval : n₁ + t₁.1 = n₁ + t₂.1 := Fin.mk.inj heq
      exact Fin.ext (by omega)
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨⟨t.1 - n₁, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [splitSecond]
        convert ht.2.1 using 2
        ext; dsimp; omega
      · ext; dsimp; omega
  rw [h1, h2, aliceCount]
  have hdisj : Disjoint
      (univ.filter fun t : Fin n ↦ P.speaker t = .alice ∧ t.1 < n₁)
      (univ.filter fun t : Fin n ↦ P.speaker t = .alice ∧ ¬ t.1 < n₁) := by
    rw [Finset.disjoint_filter]
    intro t _ ha hb
    exact hb.2 ha.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext t
  simp only [mem_union, mem_filter, mem_univ, true_and]
  by_cases ht : t.1 < n₁ <;> simp [ht]

/-- Bob's speaking counts across the two sections sum to the total Bob speaking count. -/
theorem bobCount_split {X : Type*} {n n₁ : ℕ} (P : InteractiveProtocol X n) (h : n₁ ≤ n)
    (aliceHist₁ : X → Fin n₁ → Bool) (bobHist₁ : Fin n₁ → Bool) :
    bobCount (splitFirst P h).speaker +
      bobCount (splitSecond P h aliceHist₁ bobHist₁).speaker = bobCount P.speaker := by
  have hA := aliceCount_split P h aliceHist₁ bobHist₁
  have htot := aliceCount_add_bobCount P.speaker
  have h1 := aliceCount_add_bobCount (splitFirst P h).speaker
  have h2 := aliceCount_add_bobCount (splitSecond P h aliceHist₁ bobHist₁).speaker
  omega

/-- Concatenate an online adversary `adv₁` on the first `n₁` rounds with `adv₂` on the
remaining `n - n₁` rounds. -/
def concatAdversary {n n₁ : ℕ} (h : n₁ ≤ n) (adv₁ : OnlineAdversary n₁)
    (adv₂ : OnlineAdversary (n - n₁)) : OnlineAdversary n where
  corrupt t prev sent :=
    if ht : t.1 < n₁ then
      adv₁.corrupt ⟨t.1, ht⟩ prev sent
    else
      adv₂.corrupt ⟨t.1 - n₁, by omega⟩
        (fun r ↦ prev ⟨n₁ + r.1, by have hr : r.1 < t.1 - n₁ := r.2; omega⟩) sent

/-- Helper for transporting `OnlineAdversary.corrupt` across equal `Fin` indices. -/
private theorem corrupt_congr {n : ℕ} (adv : OnlineAdversary n) {t₁ t₂ : Fin n} (ht : t₁ = t₂)
    {h₁ : Fin t₁ → Bool × Bool} {h₂ : Fin t₂ → Bool × Bool}
    (hh : ∀ (i : ℕ) (hi₁ : i < t₁.1) (hi₂ : i < t₂.1), h₁ ⟨i, hi₁⟩ = h₂ ⟨i, hi₂⟩)
    {s₁ s₂ : Bool} (hs : s₁ = s₂) :
    adv.corrupt t₁ h₁ s₁ = adv.corrupt t₂ h₂ s₂ := by
  subst ht; subst hs
  congr 1
  funext r
  exact hh r.1 r.2 r.2

/-- On the first `n₁` rounds, running `P` with `concatAdversary` agrees identically with
running `splitFirst P h` with `adv₁`. -/
theorem run_concatAdversary_first {X : Type*} {n n₁ : ℕ} (P : InteractiveProtocol X n)
    (h : n₁ ≤ n) (adv₁ : OnlineAdversary n₁) (adv₂ : OnlineAdversary (n - n₁)) (x : X)
    (t : Fin n₁) :
    run P (concatAdversary h adv₁ adv₂) x ⟨t.1, Nat.lt_of_lt_of_le t.2 h⟩ =
      run (splitFirst P h) adv₁ x t := by
  suffices hgen : ∀ (m : ℕ) (hm : m < n₁),
      run P (concatAdversary h adv₁ adv₂) x ⟨m, Nat.lt_of_lt_of_le hm h⟩ =
        run (splitFirst P h) adv₁ x ⟨m, hm⟩ from hgen t.1 t.2
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    let t : Fin n₁ := ⟨m, hm⟩
    have hfst : (run P (concatAdversary h adv₁ adv₂) x ⟨m, Nat.lt_of_lt_of_le hm h⟩).1 =
        (run (splitFirst P h) adv₁ x t).1 := by
      cases hsp : P.speaker ⟨m, Nat.lt_of_lt_of_le hm h⟩
      · have hsp1 : (splitFirst P h).speaker t = .alice := hsp
        rw [run_fst_alice P _ x hsp, run_fst_alice (splitFirst P h) _ x hsp1]
        change P.aliceSend x ⟨m, _⟩ _ = P.aliceSend x ⟨m, _⟩ _
        congr 1
        funext r
        have hr := ih r.1 r.2 (Nat.lt_trans r.2 hm)
        simp only [hr]
        rfl
      · have hsp1 : (splitFirst P h).speaker t = .bob := hsp
        rw [run_fst_bob P _ x hsp, run_fst_bob (splitFirst P h) _ x hsp1]
        change P.bobSend ⟨m, _⟩ _ = P.bobSend ⟨m, _⟩ _
        congr 1
        funext r
        have hr := ih r.1 r.2 (Nat.lt_trans r.2 hm)
        simp only [hr]
        rfl
    have hsnd : (run P (concatAdversary h adv₁ adv₂) x ⟨m, Nat.lt_of_lt_of_le hm h⟩).2 =
        (run (splitFirst P h) adv₁ x t).2 := by
      rw [run_snd, run_snd]
      simp only [concatAdversary, hm, ↓reduceDIte]
      exact corrupt_congr adv₁ rfl (fun i hi _ ↦ ih i hi (Nat.lt_trans hi hm)) hfst
    exact Prod.ext hfst hsnd

/-- On the remaining `n - n₁` rounds, if the first-section transcript matches `aliceHist₁ x`
on Bob rounds and `bobHist₁` on Alice rounds, then running `P` with `concatAdversary` agrees
identically with running `splitSecond` with `adv₂`. -/
theorem run_concatAdversary_second {X : Type*} {n n₁ : ℕ} (P : InteractiveProtocol X n)
    (h : n₁ ≤ n) (aliceHist₁ : X → Fin n₁ → Bool) (bobHist₁ : Fin n₁ → Bool)
    (adv₁ : OnlineAdversary n₁) (adv₂ : OnlineAdversary (n - n₁)) (x : X)
    (hA : ∀ r : Fin n₁, (splitFirst P h).speaker r = .bob →
      transcript (splitFirst P h) adv₁ x r = aliceHist₁ x r)
    (hB : ∀ r : Fin n₁, (splitFirst P h).speaker r = .alice →
      transcript (splitFirst P h) adv₁ x r = bobHist₁ r)
    (t : Fin (n - n₁)) :
    run P (concatAdversary h adv₁ adv₂) x ⟨n₁ + t.1, by omega⟩ =
      run (splitSecond P h aliceHist₁ bobHist₁) adv₂ x t := by
  suffices hgen : ∀ (m : ℕ) (hm : m < n - n₁),
      run P (concatAdversary h adv₁ adv₂) x ⟨n₁ + m, by omega⟩ =
        run (splitSecond P h aliceHist₁ bobHist₁) adv₂ x ⟨m, hm⟩ from hgen t.1 t.2
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    let t : Fin (n - n₁) := ⟨m, hm⟩
    have hfst : (run P (concatAdversary h adv₁ adv₂) x ⟨n₁ + m, by omega⟩).1 =
        (run (splitSecond P h aliceHist₁ bobHist₁) adv₂ x t).1 := by
      cases hsp : P.speaker ⟨n₁ + m, by omega⟩
      · have hsp2 : (splitSecond P h aliceHist₁ bobHist₁).speaker t = .alice := hsp
        rw [run_fst_alice P _ x hsp,
          run_fst_alice (splitSecond P h aliceHist₁ bobHist₁) _ x hsp2]
        change P.aliceSend x ⟨n₁ + m, _⟩ _ = P.aliceSend x ⟨n₁ + m, _⟩ _
        congr 1
        funext r
        by_cases hr : r.1 < n₁
        · simp only [hr, ↓reduceDIte]
          by_cases hrb : P.speaker ⟨r.1, Nat.lt_of_lt_of_le hr h⟩ = .bob
          · simp only [hrb, ↓reduceIte]
            have h1 := run_concatAdversary_first P h adv₁ adv₂ x ⟨r.1, hr⟩
            have h1' : (run P (concatAdversary h adv₁ adv₂) x
                ⟨r.1, Nat.lt_trans r.2 (by omega)⟩).2 =
                transcript (splitFirst P h) adv₁ x ⟨r.1, hr⟩ := congrArg Prod.snd h1
            rw [h1', hA ⟨r.1, hr⟩ hrb]
          · simp only [hrb, ↓reduceIte]
        · simp only [hr, ↓reduceDIte]
          have hrlt : r.1 < n₁ + m := r.2
          have hlt : r.1 - n₁ < m := by omega
          have heq : n₁ + (r.1 - n₁) = r.1 := by omega
          have hih := ih (r.1 - n₁) hlt (Nat.lt_trans hlt hm)
          have hidx : (⟨n₁ + (r.1 - n₁), by omega⟩ : Fin n) =
              ⟨r.1, Nat.lt_trans r.2 (by omega)⟩ := Fin.ext heq
          rw [← hidx, hih]
          rfl
      · have hsp2 : (splitSecond P h aliceHist₁ bobHist₁).speaker t = .bob := hsp
        rw [run_fst_bob P _ x hsp,
          run_fst_bob (splitSecond P h aliceHist₁ bobHist₁) _ x hsp2]
        change P.bobSend ⟨n₁ + m, _⟩ _ = P.bobSend ⟨n₁ + m, _⟩ _
        congr 1
        funext r
        by_cases hr : r.1 < n₁
        · simp only [hr, ↓reduceDIte]
          by_cases hra : P.speaker ⟨r.1, Nat.lt_of_lt_of_le hr h⟩ = .alice
          · simp only [hra, ↓reduceIte]
            have h1 := run_concatAdversary_first P h adv₁ adv₂ x ⟨r.1, hr⟩
            have h1' : (run P (concatAdversary h adv₁ adv₂) x
                ⟨r.1, Nat.lt_trans r.2 (by omega)⟩).2 =
                transcript (splitFirst P h) adv₁ x ⟨r.1, hr⟩ := congrArg Prod.snd h1
            rw [h1', hB ⟨r.1, hr⟩ hra]
          · simp only [hra, ↓reduceIte]
        · simp only [hr, ↓reduceDIte]
          have hrlt : r.1 < n₁ + m := r.2
          have hlt : r.1 - n₁ < m := by omega
          have heq : n₁ + (r.1 - n₁) = r.1 := by omega
          have hih := ih (r.1 - n₁) hlt (Nat.lt_trans hlt hm)
          have hidx : (⟨n₁ + (r.1 - n₁), by omega⟩ : Fin n) =
              ⟨r.1, Nat.lt_trans r.2 (by omega)⟩ := Fin.ext heq
          rw [← hidx, hih]
          rfl
    have hsnd : (run P (concatAdversary h adv₁ adv₂) x ⟨n₁ + m, by omega⟩).2 =
        (run (splitSecond P h aliceHist₁ bobHist₁) adv₂ x t).2 := by
      rw [run_snd, run_snd]
      have hnotlt : ¬ (n₁ + m < n₁) := by omega
      simp only [concatAdversary, hnotlt, ↓reduceDIte]
      exact corrupt_congr adv₂ (Fin.ext (by dsimp [t]; omega))
        (fun i hi₁ hi₂ ↦ ih i hi₂ (Nat.lt_trans hi₂ hm)) hfst
    exact Prod.ext hfst hsnd

/-- Additivity of corruptions across `concatAdversary`. -/
theorem corruptions_concatAdversary {X : Type*} {n n₁ : ℕ} (P : InteractiveProtocol X n)
    (h : n₁ ≤ n) (aliceHist₁ : X → Fin n₁ → Bool) (bobHist₁ : Fin n₁ → Bool)
    (adv₁ : OnlineAdversary n₁) (adv₂ : OnlineAdversary (n - n₁)) (x : X)
    (hA : ∀ r : Fin n₁, (splitFirst P h).speaker r = .bob →
      transcript (splitFirst P h) adv₁ x r = aliceHist₁ x r)
    (hB : ∀ r : Fin n₁, (splitFirst P h).speaker r = .alice →
      transcript (splitFirst P h) adv₁ x r = bobHist₁ r) :
    corruptions P (concatAdversary h adv₁ adv₂) x =
      corruptions (splitFirst P h) adv₁ x +
        corruptions (splitSecond P h aliceHist₁ bobHist₁) adv₂ x := by
  have h1 : corruptions (splitFirst P h) adv₁ x =
      #{t : Fin n | (sentBits P (concatAdversary h adv₁ adv₂) x t ≠
        transcript P (concatAdversary h adv₁ adv₂) x t) ∧ t.1 < n₁} := by
    rw [corruptions, hammingDist]
    refine Finset.card_bij (fun (t : Fin n₁) _ ↦ ⟨t.1, Nat.lt_of_lt_of_le t.2 h⟩) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_, t.2⟩
      simp only [sentBits, transcript, run_concatAdversary_first P h adv₁ adv₂ x t]
      exact ht.2
    · intro t₁ _ t₂ _ heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨⟨t.1, ht.2.2⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hrun := run_concatAdversary_first P h adv₁ adv₂ x ⟨t.1, ht.2.2⟩
      simpa only [sentBits, transcript, ← hrun] using ht.2.1
  have h2 : corruptions (splitSecond P h aliceHist₁ bobHist₁) adv₂ x =
      #{t : Fin n | (sentBits P (concatAdversary h adv₁ adv₂) x t ≠
        transcript P (concatAdversary h adv₁ adv₂) x t) ∧ ¬ t.1 < n₁} := by
    rw [corruptions, hammingDist]
    refine Finset.card_bij (fun (t : Fin (n - n₁)) _ ↦ ⟨n₁ + t.1, by omega⟩) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_, by dsimp; omega⟩
      simp only [sentBits, transcript,
        run_concatAdversary_second P h aliceHist₁ bobHist₁ adv₁ adv₂ x hA hB t]
      exact ht.2
    · intro t₁ _ t₂ _ heq
      have hval : n₁ + t₁.1 = n₁ + t₂.1 := Fin.mk.inj heq
      exact Fin.ext (by omega)
    · intro t ht
      rw [Finset.mem_filter] at ht
      have htge : ¬ t.1 < n₁ := ht.2.2
      refine ⟨⟨t.1 - n₁, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hsec := run_concatAdversary_second P h aliceHist₁ bobHist₁ adv₁ adv₂ x hA hB
          ⟨t.1 - n₁, by omega⟩
        have hidx : (⟨n₁ + (t.1 - n₁), by omega⟩ : Fin n) = t := by
          ext; dsimp; omega
        rw [hidx] at hsec
        simpa only [sentBits, transcript, ← hsec] using ht.2.1
      · ext; dsimp; omega
  rw [h1, h2, corruptions, hammingDist]
  have hdisj : Disjoint
      (univ.filter fun t : Fin n ↦
        (sentBits P (concatAdversary h adv₁ adv₂) x t ≠
          transcript P (concatAdversary h adv₁ adv₂) x t) ∧ t.1 < n₁)
      (univ.filter fun t : Fin n ↦
        (sentBits P (concatAdversary h adv₁ adv₂) x t ≠
          transcript P (concatAdversary h adv₁ adv₂) x t) ∧ ¬ t.1 < n₁) := by
    rw [Finset.disjoint_filter]
    intro t _ ha hb
    exact hb.2 ha.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext t
  simp only [mem_union, mem_filter, mem_univ, true_and]
  by_cases ht : t.1 < n₁ <;> simp [ht]

/-- Bob's view under `concatAdversary` agrees for two executions whenever both sections give
identical Bob views. -/
theorem bobView_concatAdversary_eq {X : Type*} {n n₁ : ℕ} (P : InteractiveProtocol X n)
    (h : n₁ ≤ n) (aliceHist₁ : X → Fin n₁ → Bool) (bobHist₁ : Fin n₁ → Bool)
    {adv₁ adv₁' : OnlineAdversary n₁} {adv₂ adv₂' : OnlineAdversary (n - n₁)} {x₁ x₂ : X}
    (hA₁ : ∀ r : Fin n₁, (splitFirst P h).speaker r = .bob →
      transcript (splitFirst P h) adv₁ x₁ r = aliceHist₁ x₁ r)
    (hB₁ : ∀ r : Fin n₁, (splitFirst P h).speaker r = .alice →
      transcript (splitFirst P h) adv₁ x₁ r = bobHist₁ r)
    (hA₂ : ∀ r : Fin n₁, (splitFirst P h).speaker r = .bob →
      transcript (splitFirst P h) adv₁' x₂ r = aliceHist₁ x₂ r)
    (hB₂ : ∀ r : Fin n₁, (splitFirst P h).speaker r = .alice →
      transcript (splitFirst P h) adv₁' x₂ r = bobHist₁ r)
    (hv₁ : bobView (splitFirst P h) adv₁ x₁ = bobView (splitFirst P h) adv₁' x₂)
    (hv₂ : bobView (splitSecond P h aliceHist₁ bobHist₁) adv₂ x₁ =
      bobView (splitSecond P h aliceHist₁ bobHist₁) adv₂' x₂) :
    bobView P (concatAdversary h adv₁ adv₂) x₁ =
      bobView P (concatAdversary h adv₁' adv₂') x₂ := by
  funext t
  by_cases ht : t.1 < n₁
  · have h1 := run_concatAdversary_first P h adv₁ adv₂ x₁ ⟨t.1, ht⟩
    have h2 := run_concatAdversary_first P h adv₁' adv₂' x₂ ⟨t.1, ht⟩
    have hv := congrFun hv₁ ⟨t.1, ht⟩
    simp only [bobView, splitFirst] at hv ⊢
    rw [h1, h2]
    exact hv
  · have hidx : (⟨n₁ + (t.1 - n₁), by omega⟩ : Fin n) = t := by
      ext; dsimp; omega
    have h1 := run_concatAdversary_second P h aliceHist₁ bobHist₁ adv₁ adv₂ x₁ hA₁ hB₁
      ⟨t.1 - n₁, by omega⟩
    have h2 := run_concatAdversary_second P h aliceHist₁ bobHist₁ adv₁' adv₂' x₂ hA₂ hB₂
      ⟨t.1 - n₁, by omega⟩
    have hv := congrFun hv₂ ⟨t.1 - n₁, by omega⟩
    simp only [bobView, splitSecond] at hv ⊢
    rw [hidx] at h1 h2 hv
    rw [h1, h2]
    exact hv

/-! ### Interactive Error-Correcting Codes (`iECC`) and resilience -/

/-- An interactive error-correcting code (`iECC`) for a `k`-bit message `x ∈ {0, 1}^k`
(`arXiv:2305.04376`, Definition in Section 3.1). Bob's decoder is allowed to be randomized
(`PMF (Fin k → Bool)`), strictly subsuming deterministic decoders via `PMF.pure`. -/
@[ext]
structure IECC (k : ℕ) where
  /-- Total number of communicated bits `|π|`. -/
  n : ℕ
  /-- Underlying non-adaptive interactive protocol. -/
  proto : InteractiveProtocol (Fin k → Bool) n
  /-- Bob's (possibly randomized) decoding map from his view of the transcript to a guess
  in `{0, 1}^k`. -/
  decode : (Fin n → Bool) → PMF (Fin k → Bool)

/-- An `iECC` is resilient to an `α`-fraction of errors with probability greater than `1 / 2`
if for every input `x` and every online adversary flipping at most `α * n` bits, Bob outputs
`x` with probability strictly greater than `1 / 2`. -/
def IsResilientGtHalf {k : ℕ} (C : IECC k) (α : ℝ) : Prop :=
  ∀ (x : Fin k → Bool) (adv : OnlineAdversary C.n),
    (corruptions C.proto adv x : ℝ) ≤ α * C.n →
      (1 / 2 : ℝ) < (C.decode (bobView C.proto adv x) x).toReal

/-- An `iECC` is `α`-error resilient (probability `1`) if for every input `x` and every online
adversary flipping at most `α * n` bits, Bob outputs `x` with probability `1`. -/
def IsErrorResilient {k : ℕ} (C : IECC k) (α : ℝ) : Prop :=
  ∀ (x : Fin k → Bool) (adv : OnlineAdversary C.n),
    (corruptions C.proto adv x : ℝ) ≤ α * C.n →
      C.decode (bobView C.proto adv x) x = 1

/-- A family `π = {π_k}_{k ∈ ℕ}` of `iECC`s is `α`-error resilient if there exists `k₀` such
that `π_k` is `α`-error resilient for all `k > k₀` (`arXiv:2305.04376`, Section 3.1). -/
def IsFamilyErrorResilient (π : (k : ℕ) → IECC k) (α : ℝ) : Prop :=
  ∃ k₀ : ℕ, ∀ k > k₀, IsErrorResilient (π k) α

/-- Characterization of `IsResilientGtHalf`. -/
theorem isResilientGtHalf_iff {k : ℕ} {C : IECC k} {α : ℝ} :
    IsResilientGtHalf C α ↔
      ∀ (x : Fin k → Bool) (adv : OnlineAdversary C.n),
        (corruptions C.proto adv x : ℝ) ≤ α * C.n →
          (1 / 2 : ℝ) < (C.decode (bobView C.proto adv x) x).toReal :=
  Iff.rfl

/-- Characterization of `IsErrorResilient`. -/
theorem isErrorResilient_iff {k : ℕ} {C : IECC k} {α : ℝ} :
    IsErrorResilient C α ↔
      ∀ (x : Fin k → Bool) (adv : OnlineAdversary C.n),
        (corruptions C.proto adv x : ℝ) ≤ α * C.n →
          C.decode (bobView C.proto adv x) x = 1 :=
  Iff.rfl

/-- Characterization of `IsFamilyErrorResilient`. -/
theorem isFamilyErrorResilient_iff {π : (k : ℕ) → IECC k} {α : ℝ} :
    IsFamilyErrorResilient π α ↔ ∃ k₀ : ℕ, ∀ k > k₀, IsErrorResilient (π k) α :=
  Iff.rfl

/-- Probability-`1` error resilience implies resilience with probability `> 1 / 2`. -/
theorem IsErrorResilient.to_isResilientGtHalf {k : ℕ} {C : IECC k} {α : ℝ}
    (h : IsErrorResilient C α) : IsResilientGtHalf C α := by
  intro x adv hcor
  rw [h x adv hcor, ENNReal.toReal_one]
  norm_num

/-- An attack succeeds on protocol `P` with budget `C` bits if there exist two distinct inputs
`x₁ ≠ x₂` and online adversary strategies corrupting at most `C` bits each such that Bob's
view is identical in both executions (`arXiv:2305.04376`, Section 4). -/
def AttackSucceedsWithBits {X : Type*} {n : ℕ} (P : InteractiveProtocol X n) (C : ℝ) : Prop :=
  ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧
    ∃ adv₁ adv₂ : OnlineAdversary n,
      (corruptions P adv₁ x₁ : ℝ) ≤ C ∧
      (corruptions P adv₂ x₂ : ℝ) ≤ C ∧
      bobView P adv₁ x₁ = bobView P adv₂ x₂

/-- Characterization of `AttackSucceedsWithBits`. -/
theorem attackSucceedsWithBits_iff {X : Type*} {n : ℕ} {P : InteractiveProtocol X n} {C : ℝ} :
    AttackSucceedsWithBits P C ↔
      ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧
        ∃ adv₁ adv₂ : OnlineAdversary n,
          (corruptions P adv₁ x₁ : ℝ) ≤ C ∧
          (corruptions P adv₂ x₂ : ℝ) ≤ C ∧
          bobView P adv₁ x₁ = bobView P adv₂ x₂ :=
  Iff.rfl

/-- Monotonicity of `AttackSucceedsWithBits` in the corruption budget. -/
theorem AttackSucceedsWithBits.mono {X : Type*} {n : ℕ} {P : InteractiveProtocol X n}
    {C₁ C₂ : ℝ} (h : AttackSucceedsWithBits P C₁) (hle : C₁ ≤ C₂) :
    AttackSucceedsWithBits P C₂ := by
  rcases h with ⟨x₁, x₂, hne, adv₁, adv₂, h1, h2, hv⟩
  exact ⟨x₁, x₂, hne, adv₁, adv₂, h1.trans hle, h2.trans hle, hv⟩

/-- If an attack succeeds with budget `α * C.n` bits, then `C` cannot be resilient to an
`α`-fraction of errors with probability greater than `1 / 2`. -/
theorem not_isResilientGtHalf_of_attackSucceedsWithBits {k : ℕ} {C : IECC k} {α : ℝ}
    (hatk : AttackSucceedsWithBits C.proto (α * C.n)) : ¬ IsResilientGtHalf C α := by
  intro hres
  rcases hatk with ⟨x₁, x₂, hne, adv₁, adv₂, h1, h2, hv⟩
  have hp1 := hres x₁ adv₁ h1
  have hp2 := hres x₂ adv₂ h2
  rw [hv] at hp1
  set μ := C.decode (bobView C.proto adv₂ x₂)
  have hsum_enn : μ x₁ + μ x₂ ≤ 1 := by
    have hle : ∑ x ∈ ({x₁, x₂} : Finset (Fin k → Bool)), μ x ≤ ∑' x, μ x :=
      sum_le_tsum _
    rw [PMF.tsum_coe] at hle
    rwa [Finset.sum_pair hne] at hle
  have hne1 : μ x₁ ≠ ⊤ := PMF.apply_ne_top μ x₁
  have hne2 : μ x₂ ≠ ⊤ := PMF.apply_ne_top μ x₂
  have hsum_real : (μ x₁).toReal + (μ x₂).toReal ≤ 1 := by
    rw [← ENNReal.toReal_add hne1 hne2]
    exact (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩)
      ENNReal.one_ne_top).mpr hsum_enn
  linarith

/-- Even in the noiseless setting (`α ≥ 0`), if an `iECC` for `k`-bit messages succeeds with
probability `> 1 / 2`, then Alice must transmit at least `k` bits. -/
theorem aliceCount_ge_of_isResilientGtHalf {k : ℕ} {C : IECC k} {α : ℝ}
    (hα : 0 ≤ α) (hres : IsResilientGtHalf C α) :
    k ≤ aliceCount C.proto.speaker := by
  by_contra hlt
  push Not at hlt
  let f : (Fin k → Bool) → ({t : Fin C.n // C.proto.speaker t = .alice} → Bool) :=
    fun x t ↦ (run C.proto (OnlineAdversary.noCorruption C.n) x t.1).2
  have hcard_dom : Fintype.card (Fin k → Bool) = 2 ^ k := by
    simp
  have hcard_cod : Fintype.card ({t : Fin C.n // C.proto.speaker t = .alice} → Bool) =
      2 ^ aliceCount C.proto.speaker := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
    rfl
  have hcard_lt :
      Fintype.card ({t : Fin C.n // C.proto.speaker t = .alice} → Bool) <
        Fintype.card (Fin k → Bool) := by
    rw [hcard_dom, hcard_cod]
    exact Nat.pow_lt_pow_right (by norm_num) hlt
  obtain ⟨x₁, x₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  have hv : bobView C.proto (OnlineAdversary.noCorruption C.n) x₁ =
      bobView C.proto (OnlineAdversary.noCorruption C.n) x₂ := by
    funext t
    simp only [bobView]
    split_ifs with ht
    · exact congrFun hfeq ⟨t, ht⟩
    · rfl
  have hatk : AttackSucceedsWithBits C.proto (α * C.n) := by
    refine ⟨x₁, x₂, hne, OnlineAdversary.noCorruption C.n, OnlineAdversary.noCorruption C.n,
      ?_, ?_, hv⟩
    · simp only [corruptions_noCorruption, Nat.cast_zero]
      positivity
    · simp only [corruptions_noCorruption, Nat.cast_zero]
      positivity
  exact not_isResilientGtHalf_of_attackSucceedsWithBits hatk hres

end Papers.arxiv_2305_04376

end
