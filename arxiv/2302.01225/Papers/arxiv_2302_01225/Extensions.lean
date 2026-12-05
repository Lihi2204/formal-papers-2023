module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Ruszil, "Asymmetric Cryptosystem
   Using Careful Synchronization", arXiv:2302.01225, https://arxiv.org/abs/2302.01225. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_01225/README.md.
-/

public import Papers.arxiv_2302_01225.BasicCrypto
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Extensions: Adding States, Adding `a`-Clusters, and Extended Encryption/Decryption

This module formalizes Section 5 (`Extensions`) of Jakub Ruszil,
*Asymmetric Cryptosystem Using Careful Synchronization* (`arXiv:2302.01225`, `main.tex:211-282`),
except for the polynomial-time Turing machine complexity theorem of Lemma 6, which lives in
`ExtendedDecryptionAlg.lean`.

## Main definitions

* `Papers.arxiv_2302_01225.addStatePFA`: automaton `A'` obtained by adjoining a new state `q'`
  with `δ'(q', a) = q` (Lemma 3).
* `Papers.arxiv_2302_01225.aImage`, `stabilizeIndex`, `bImageOfStabilize`, `addClustersPFA`:
  stabilization index `m` with `Q.a^m = Q.a^{m+1}`, sets `B_i = Q_i.a^m b`, and union with
  depth-`≤ 1` `a`-clusters (Lemma 4).
* `Papers.arxiv_2302_01225.ExtendedCiphertext`, `ExtState`, `ExtendedCiphertext.extBlock`:
  the extended ciphertext construction (Section 5.1) and partition sets `Q_i' = Q_i ∪ A_i ∪ C_i`.
* `Papers.arxiv_2302_01225.ExtendedCiphertext.decryptPartitionRep`,
  `ExtendedCiphertext.decryptedEdge`: the algebraic partition recovery procedure and decrypted
  plaintext graph (Section 5.2).

## Main results

* `Papers.arxiv_2302_01225.lemma3_literal_counterexample`: counterexample to the literal
  statement of Lemma 3 (`q ∈ p.a⁻¹`).
* `Papers.arxiv_2302_01225.lemma3_add_state_repaired`, `lemma3_add_state_of_nontrivial`:
  sharp repaired Lemma 3 (`q ∈ Q.a` and `w` starts with `a`).
* `Papers.arxiv_2302_01225.lemma4_literal_counterexample`: counterexample to the literal
  statement of Lemma 4 when `w` contains no `b`.
* `Papers.arxiv_2302_01225.lemma4_add_cycle_repaired`, `lemma4_add_cycle_of_aImage_nontrivial`:
  sharp repaired Lemma 4 (`w` starts with `a^{m₁} b`, `m₁ ≥ 1`).
* `Papers.arxiv_2302_01225.ExtendedCiphertext.extended_partition`: `{Q_1', ..., Q_{|u|+1}'}`
  forms a partition of `P` (`main.tex:245`).
* `Papers.arxiv_2302_01225.ExtendedCiphertext.lemma5_extended_sync_image`: Lemma 5
  (`lemma:extended_1`) — `P.w = {q_l^1, ..., q_l^{|u|+1}}`.
* `Papers.arxiv_2302_01225.ExtendedCiphertext.extended_decrypt_partition_correct` and
  `extended_decrypt_recovers_plaintextPath`: exact recovery of `Q_i'` and `plaintextPath u`.

## References

* Jakub Ruszil, *Asymmetric Cryptosystem Using Careful Synchronization*, `arXiv:2302.01225`,
  Section 5 (`main.tex:211-282`).
-/

public section

namespace Papers.arxiv_2302_01225

open Cslib

universe u

/-! ### Helper: Structure of Carefully Synchronizing Words on `{a, b}` -/

/-- If `b` is not total on `Q` and `|Q| ≥ 2` (`Nontrivial Q`), every carefully synchronizing word
for `A : PFA Q Letter` starts with `a`. -/
theorem syncWord_starts_with_a {Q : Type u} [Nontrivial Q] {A : PFA Q Letter}
    (hb : ¬ A.IsTotalOnLetter .b) {w : List Letter} {qbar : Q}
    (hw : A.IsCarefullySyncWordTo w qbar) :
    ∃ w' : List Letter, w = .a :: w' := by
  cases w with
  | nil =>
    obtain ⟨q₁, q₂, hne⟩ := exists_pair_ne Q
    have h1 := hw q₁
    have h2 := hw q₂
    simp only [PFA.evalFrom_nil, Option.some.injEq] at h1 h2
    exact (hne (h1.trans h2.symm)).elim
  | cons c w' =>
    cases c with
    | a => exact ⟨w', rfl⟩
    | b =>
      exfalso
      apply hb
      intro q
      have hq := hw q
      rw [PFA.evalFrom_cons] at hq
      cases htr : A.tr q .b with
      | none => simp [htr] at hq
      | some _ => rfl

/-- Total `a`-step function extracted from `A.IsTotalOnLetter .a`. -/
@[expose]
def stepA {Q : Type u} (A : PFA Q Letter) (ha : A.IsTotalOnLetter .a) (q : Q) : Q :=
  (A.tr q .a).get (ha q)

theorem tr_a_eq_some_stepA {Q : Type u} (A : PFA Q Letter) (ha : A.IsTotalOnLetter .a) (q : Q) :
    A.tr q .a = some (stepA A ha q) :=
  (Option.some_get (ha q)).symm

theorem evalFrom_replicate_a {Q : Type u} (A : PFA Q Letter) (ha : A.IsTotalOnLetter .a)
    (q : Q) (k : ℕ) :
    A.evalFrom q (List.replicate k .a) = some ((stepA A ha)^[k] q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, PFA.evalFrom_cons, tr_a_eq_some_stepA A ha q, Option.bind_some, ih,
      Function.iterate_succ_apply]

/-- The image `Q.a^k` of all states under `a^k`. -/
@[expose]
def aImage {Q : Type u} (A : PFA Q Letter) (ha : A.IsTotalOnLetter .a) (k : ℕ) : Set Q :=
  ((stepA A ha)^[k]) '' Set.univ

theorem setAction_replicate_a {Q : Type u} (A : PFA Q Letter) (ha : A.IsTotalOnLetter .a)
    (k : ℕ) :
    A.setAction Set.univ (List.replicate k .a) = some (aImage A ha k) := by
  rw [PFA.setAction_eq_some_iff]
  refine ⟨fun q _ => by rw [evalFrom_replicate_a A ha q k]; rfl, ?_⟩
  ext r
  simp only [aImage, Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq,
    evalFrom_replicate_a A ha, Option.some.injEq]

theorem aImage_succ_subset {Q : Type u} (A : PFA Q Letter) (ha : A.IsTotalOnLetter .a) (k : ℕ) :
    aImage A ha (k + 1) ⊆ aImage A ha k := by
  rintro r ⟨q, -, rfl⟩
  rw [Function.iterate_succ_apply]
  exact ⟨stepA A ha q, trivial, rfl⟩

theorem aImage_antitone {Q : Type u} (A : PFA Q Letter) (ha : A.IsTotalOnLetter .a)
    {i j : ℕ} (hij : i ≤ j) :
    aImage A ha j ⊆ aImage A ha i := by
  induction hij with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => exact (aImage_succ_subset A ha m).trans ih

theorem aImage_eq_of_eq_succ {Q : Type u} (A : PFA Q Letter) (ha : A.IsTotalOnLetter .a)
    {m : ℕ} (hm : aImage A ha m = aImage A ha (m + 1)) :
    ∀ k : ℕ, aImage A ha (m + k) = aImage A ha m := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : aImage A ha (m + (k + 1)) = (stepA A ha) '' aImage A ha (m + k) := by
      ext r
      simp only [aImage, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨(stepA A ha)^[m + k] q, ⟨q, rfl⟩, (Function.iterate_succ_apply' _ _ _).symm⟩
      · rintro ⟨x, ⟨q, rfl⟩, rfl⟩
        exact ⟨q, Function.iterate_succ_apply' _ _ _⟩
    have hstep0 : aImage A ha (m + 1) = (stepA A ha) '' aImage A ha m := by
      ext r
      simp only [aImage, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨(stepA A ha)^[m] q, ⟨q, rfl⟩, (Function.iterate_succ_apply' _ _ _).symm⟩
      · rintro ⟨x, ⟨q, rfl⟩, rfl⟩
        exact ⟨q, Function.iterate_succ_apply' _ _ _⟩
    rw [hstep, ih, ← hstep0, ← hm]

/-- For every finite PFA with total `a`, the descending chain `Q.a^k` stabilizes at some `m`. -/
theorem exists_aImage_stabilize {Q : Type u} [Finite Q] (A : PFA Q Letter)
    (ha : A.IsTotalOnLetter .a) :
    ∃ m : ℕ, aImage A ha m = aImage A ha (m + 1) := by
  classical
  rcases nonempty_fintype Q with ⟨_⟩
  by_contra hno
  push Not at hno
  let cardAt (k : ℕ) : ℕ := (Finset.univ.image ((stepA A ha)^[k])).card
  have hstrict : ∀ k : ℕ, cardAt (k + 1) < cardAt k := by
    intro k
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨q, rfl⟩ := hx
      exact ⟨stepA A ha q, (Function.iterate_succ_apply _ _ _).symm⟩
    · intro heq
      apply hno k
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [aImage, Set.mem_image, Set.mem_univ, true_and]
      simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hx.symm
  have hdesc : ∀ k : ℕ, cardAt k + k ≤ cardAt 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hstrict k
      omega
  have := hdesc (cardAt 0 + 1)
  omega

/-- The smallest integer `m ∈ ℕ` such that `Q.a^m = Q.a^{m+1}` (`main.tex:229`). -/
noncomputable def stabilizeIndex {Q : Type u} [Fintype Q] (A : PFA Q Letter)
    (ha : A.IsTotalOnLetter .a) : ℕ := by
  classical
  exact Nat.find (exists_aImage_stabilize A ha)

theorem aImage_stabilizeIndex_eq_succ {Q : Type u} [Fintype Q] (A : PFA Q Letter)
    (ha : A.IsTotalOnLetter .a) :
    aImage A ha (stabilizeIndex A ha) = aImage A ha (stabilizeIndex A ha + 1) := by
  classical
  exact Nat.find_spec (exists_aImage_stabilize A ha)

theorem aImage_stabilizeIndex_subset {Q : Type u} [Fintype Q] (A : PFA Q Letter)
    (ha : A.IsTotalOnLetter .a) (t : ℕ) :
    aImage A ha (stabilizeIndex A ha) ⊆ aImage A ha t := by
  by_cases h : t ≤ stabilizeIndex A ha
  · exact aImage_antitone A ha h
  · have hge : stabilizeIndex A ha ≤ t := Nat.le_of_not_le h
    rw [← Nat.add_sub_of_le hge,
      aImage_eq_of_eq_succ A ha (aImage_stabilizeIndex_eq_succ A ha)]

/-- Decomposition of any word `w` starting with `a` and containing `b` as `a^{m₁} b w'` with
`1 ≤ m₁`. -/
theorem word_starts_with_a_pow_b {Q : Type u} [Fintype Q] {A : PFA Q Letter}
    (ha : A.IsTotalOnLetter .a) (hb : ¬ A.IsTotalOnLetter .b)
    (hcard : ∃ x y : Q, x ∈ aImage A ha (stabilizeIndex A ha) ∧
      y ∈ aImage A ha (stabilizeIndex A ha) ∧ x ≠ y)
    {w : List Letter} {qbar : Q} (hw : A.IsCarefullySyncWordTo w qbar) :
    ∃ (m₁ : ℕ) (w' : List Letter), 1 ≤ m₁ ∧ w = List.replicate m₁ .a ++ (.b :: w') := by
  have : Nontrivial Q := by
    obtain ⟨x, y, _, _, hne⟩ := hcard
    exact ⟨⟨x, y, hne⟩⟩
  obtain ⟨u, rfl⟩ := syncWord_starts_with_a hb hw
  have hmemB : Letter.b ∈ u := by
    by_contra hnob
    have halla : ∀ c ∈ u, c = .a := by
      intro c hc
      cases c with
      | a => rfl
      | b => exact (hnob hc).elim
    have huEq : u = List.replicate u.length .a := List.eq_replicate_iff.mpr ⟨rfl, halla⟩
    have hwEq : Letter.a :: u = List.replicate (u.length + 1) .a := by
      rw [List.replicate_succ, ← huEq]
    have hact : A.setAction Set.univ (Letter.a :: u) = some {qbar} :=
      (fact1_word_iff A (Letter.a :: u) qbar).mp hw
    rw [hwEq, setAction_replicate_a A ha (u.length + 1), Option.some.injEq] at hact
    obtain ⟨x, y, hx, hy, hne⟩ := hcard
    have hx' : x ∈ ({qbar} : Set Q) := hact ▸ aImage_stabilizeIndex_subset A ha (u.length + 1) hx
    have hy' : y ∈ ({qbar} : Set Q) := hact ▸ aImage_stabilizeIndex_subset A ha (u.length + 1) hy
    rw [Set.mem_singleton_iff] at hx' hy'
    exact hne (hx'.trans hy'.symm)
  have hsplit : ∀ l : List Letter, Letter.b ∈ l →
      ∃ (k : ℕ) (w' : List Letter), l = List.replicate k .a ++ (.b :: w') := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons c l ih =>
      intro h
      cases c with
      | b => exact ⟨0, l, rfl⟩
      | a =>
        have hl : Letter.b ∈ l := by
          rcases List.mem_cons.mp h with hc | hl
          · cases hc
          · exact hl
        obtain ⟨k, w', rfl⟩ := ih hl
        exact ⟨k + 1, w', by rw [List.replicate_succ, List.cons_append]⟩
  obtain ⟨k, w', rfl⟩ := hsplit u hmemB
  exact ⟨k + 1, w', by omega, by rw [List.replicate_succ, List.cons_append]⟩

/-! ### Lemma 3 (`lemma:add_state`, `main.tex:215-221`): Counterexample and Sharp Repair -/

/-- Automaton `A' = (Q ∪ {q'}, {a, b}, δ')` obtained from `A` by adjoining a new state `none`
(`q'`) with `δ'(q', a) = some q` and `δ'(q', b) = none` (`main.tex:217`). -/
@[expose]
def addStatePFA {Q : Type u} (A : PFA Q Letter) (q : Q) : PFA (Option Q) Letter where
  tr
    | some s, c => (A.tr s c).map some
    | none, .a => some (some q)
    | none, .b => none

theorem evalFrom_addStatePFA_some {Q : Type u} (A : PFA Q Letter) (q s : Q) (w : List Letter) :
    (addStatePFA A q).evalFrom (some s) w = (A.evalFrom s w).map some := by
  induction w generalizing s with
  | nil => rfl
  | cons c w ih =>
    rw [PFA.evalFrom_cons, PFA.evalFrom_cons]
    cases h : A.tr s c with
    | none =>
      rw [show (addStatePFA A q).tr (some s) c = none by simp [addStatePFA, h]]
      rfl
    | some s' =>
      rw [show (addStatePFA A q).tr (some s) c = some (some s') by simp [addStatePFA, h],
        Option.bind_some, Option.bind_some, ih]

/-- **Disproof of literal Lemma 3 (`lemma:add_state`, `main.tex:215-218`)**: On `samplePublicKey`
(where `a` is the only total letter and `w = [a, b]` carefully synchronizes `A` to `2`), state
`q = 0` satisfies the literal hypothesis `∃ p, q ∈ p.a⁻¹` (with `p = 1`, since `δ(0, a) = 1`),
yet `w = [a, b]` fails to carefully synchronize `addStatePFA samplePublicKey 0`. -/
theorem lemma3_literal_counterexample :
    samplePublicKey.IsTotalOnLetter .a ∧
    ¬ samplePublicKey.IsTotalOnLetter .b ∧
    samplePublicKey.IsCarefullySyncWordTo [.a, .b] ⟨2, by decide⟩ ∧
    (∃ p : Fin 3, ⟨0, by decide⟩ ∈ samplePublicKey.preimage {p} [.a]) ∧
    ¬ (addStatePFA samplePublicKey ⟨0, by decide⟩).IsCarefullySyncWord [.a, .b] := by
  refine ⟨samplePublicKey_total_a, samplePublicKey_not_total_b, samplePublicKey_sync,
    ⟨⟨1, by decide⟩, (PFA.mem_preimage_singleton_letter_iff ..).mpr samplePublicKey_tr_0_a⟩, ?_⟩
  rintro ⟨qbar, hq⟩
  have hnone := hq none
  rw [PFA.evalFrom_cons, show (addStatePFA samplePublicKey ⟨0, by decide⟩).tr none .a =
    some (some ⟨0, by decide⟩) from rfl, Option.bind_some, evalFrom_addStatePFA_some,
    PFA.evalFrom_singleton, samplePublicKey_tr_0_b] at hnone
  cases hnone

/-- **Lemma 3 (sharp repair, `lemma:add_state`)**: If `w` carefully synchronizes `A` to `qbar`,
`w` starts with `a`, and `q ∈ Q.a` (i.e., `∃ p ∈ Q, δ(p, a) = q`, equivalently `p ∈ q.a⁻¹`),
then `w` carefully synchronizes `addStatePFA A q` to `some qbar`. -/
theorem lemma3_add_state_repaired {Q : Type u} {A : PFA Q Letter} {w : List Letter} {qbar q : Q}
    (hw : A.IsCarefullySyncWordTo w qbar) (hstart : ∃ w' : List Letter, w = .a :: w')
    (hq : ∃ p : Q, A.tr p .a = some q) :
    (addStatePFA A q).IsCarefullySyncWordTo w (some qbar) := by
  obtain ⟨w', rfl⟩ := hstart
  obtain ⟨p, hp⟩ := hq
  intro s
  cases s with
  | some x =>
    rw [evalFrom_addStatePFA_some, hw x]
    rfl
  | none =>
    rw [PFA.evalFrom_cons, show (addStatePFA A q).tr none .a = some (some q) from rfl,
      Option.bind_some, evalFrom_addStatePFA_some]
    have hpw := hw p
    rw [PFA.evalFrom_cons, hp, Option.bind_some] at hpw
    rw [hpw]
    rfl

/-- **Lemma 3 (repaired corollary)**: When `|Q| ≥ 2` and `b` is not total on `Q`, the first-letter
condition holds automatically. -/
theorem lemma3_add_state_of_nontrivial {Q : Type u} [Nontrivial Q] {A : PFA Q Letter}
    (hb : ¬ A.IsTotalOnLetter .b) {w : List Letter} {qbar q : Q}
    (hw : A.IsCarefullySyncWordTo w qbar) (hq : ∃ p : Q, A.tr p .a = some q) :
    (addStatePFA A q).IsCarefullySyncWordTo w (some qbar) :=
  lemma3_add_state_repaired hw (syncWord_starts_with_a hb hw) hq

/-! ### Lemma 4 (`lemma:add_cycle`, `main.tex:223-235`): Counterexample and Sharp Repair -/

/-- The set `B = Q.a^m b` of states reachable from `Q.a^m` via letter `b` (`main.tex:229`). -/
@[expose]
def bImageOfStabilize {Q : Type u} [Fintype Q] (A : PFA Q Letter)
    (ha : A.IsTotalOnLetter .a) : Set Q :=
  {r | ∃ q ∈ aImage A ha (stabilizeIndex A ha), A.tr q .b = some r}

/-- Automaton `B' = (⋃_{i < k} A_i) ∪ (⋃_{r < l} C_r)` with `b`-transitions from every center
state of each cluster `C_r` into some copy `B_j` (`main.tex:229`). -/
@[expose]
noncomputable def addClustersPFA {Q : Type u} {k l : ℕ} {S : Fin l → Type u}
    (A : PFA Q Letter) (C : ∀ r : Fin l, FLTS (S r) Unit)
    (bTargetBlock : ∀ r : Fin l, S r → Fin k)
    (bTargetState : ∀ r : Fin l, S r → Q) :
    PFA ((Fin k × Q) ⊕ (Σ r : Fin l, S r)) Letter where
  tr
    | .inl (i, q), c => (A.tr q c).map fun q' => .inl (i, q')
    | .inr ⟨r, s⟩, .a => some (.inr ⟨r, (C r).tr s ()⟩)
    | .inr ⟨r, s⟩, .b => by
      classical
      exact if s ∈ clusterCenter (C r) then
        some (.inl (bTargetBlock r s, bTargetState r s))
      else
        none

/-- Concrete 2-state PFA where `a` is the only total letter and `w = [a]` carefully synchronizes
it to state `1`. -/
@[expose]
def twoStateAOnly : PFA (Fin 2) Letter where
  tr
    | ⟨0, _⟩, .a => some ⟨1, by decide⟩
    | ⟨1, _⟩, .a => some ⟨1, by decide⟩
    | ⟨0, _⟩, .b => none
    | ⟨1, _⟩, .b => some ⟨1, by decide⟩

theorem twoStateAOnly_total_a : twoStateAOnly.IsTotalOnLetter .a := by
  intro q; fin_cases q <;> rfl

private theorem twoStateAOnly_not_total_b : ¬ twoStateAOnly.IsTotalOnLetter .b := by
  intro h; have := h 0; simp [twoStateAOnly] at this

private theorem twoStateAOnly_sync_a :
    twoStateAOnly.IsCarefullySyncWordTo [.a] ⟨1, by decide⟩ := by
  intro q; fin_cases q <;> rfl

/-- Depth-1 two-state `a`-cluster `0 → 1 → 1` with center `{1}`. -/
@[expose]
def depthOneCluster2 : FLTS (Fin 2) Unit where
  tr _ _ := ⟨1, by decide⟩

private theorem depthOneCluster2_isACluster : IsACluster depthOneCluster2 := by
  refine ⟨⟨0⟩, fun x y => ?_⟩
  rw [sameComponent_iff_exists_iterate]
  refine ⟨1, 1, ?_⟩
  rfl

private theorem depthOneCluster2_center : clusterCenter depthOneCluster2 = {⟨1, by decide⟩} := by
  ext q
  fin_cases q
  · rw [mem_clusterCenter_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h => absurd h (by decide)⟩
    rintro ⟨n, hn, hfn⟩
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply'] at hfn
      have h1 : depthOneCluster2.tr ((fun x => depthOneCluster2.tr x ())^[n] ⟨0, by decide⟩) () =
          ⟨1, by decide⟩ := rfl
      rw [h1] at hfn
      exact absurd hfn (by decide)
  · rw [mem_clusterCenter_iff, Set.mem_singleton_iff]
    exact ⟨fun _ => rfl, fun _ => ⟨1, by decide, rfl⟩⟩

private theorem depthOneCluster2_depth : clusterDepth depthOneCluster2 = 1 := by
  apply le_antisymm
  · rw [clusterDepth_le_iff]
    intro x
    rw [depthOneCluster2_center]
    rfl
  · have h0 : distToCenter depthOneCluster2 0 = 1 := by
      have hne : (0 : Fin 2) ∉ clusterCenter depthOneCluster2 := by
        rw [depthOneCluster2_center]; decide
      have hmem : (1 : Fin 2) ∈ clusterCenter depthOneCluster2 := by
        rw [depthOneCluster2_center]; rfl
      rw [distToCenter_of_not_mem _ hne]
      change distToCenter depthOneCluster2 1 + 1 = 1
      rw [(distToCenter_eq_zero_iff _ _).mpr hmem]
    exact h0 ▸ distToCenter_le_clusterDepth depthOneCluster2 0

/-- **Disproof of literal Lemma 4 (`lemma:add_cycle`, `main.tex:223-230`)**: On `twoStateAOnly`
(where `a` is the *only* total letter, `w = [a]` carefully synchronizes `A` to `1`, `m = 1`, and
`B_0 = {1}`), adding the depth-1 `a`-cluster `depthOneCluster2` with `b`-transition from its center
into `B_0` yields `P'.[a] ≠ {inl (0, 1)}` because `w = [a]` contains no `b`. -/
theorem lemma4_literal_counterexample :
    twoStateAOnly.IsTotalOnLetter .a ∧
    ¬ twoStateAOnly.IsTotalOnLetter .b ∧
    twoStateAOnly.IsCarefullySyncWordTo [.a] ⟨1, by decide⟩ ∧
    IsACluster depthOneCluster2 ∧
    clusterDepth depthOneCluster2 = 1 ∧
    (⟨1, by decide⟩ : Fin 2) ∈ bImageOfStabilize twoStateAOnly twoStateAOnly_total_a ∧
    (addClustersPFA (k := 1) (l := 1) twoStateAOnly (fun _ => depthOneCluster2)
      (fun _ _ => 0) (fun _ _ => ⟨1, by decide⟩)).setAction Set.univ [.a] ≠
      some {p | ∃ i : Fin 1, p = .inl (i, ⟨1, by decide⟩)} := by
  have h1mem : (⟨1, by decide⟩ : Fin 2) ∈
      aImage twoStateAOnly twoStateAOnly_total_a
        (stabilizeIndex twoStateAOnly twoStateAOnly_total_a) := by
    have hfix : ∀ k : ℕ, (stepA twoStateAOnly twoStateAOnly_total_a)^[k] ⟨1, by decide⟩ =
        ⟨1, by decide⟩ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
    exact ⟨⟨1, by decide⟩, trivial, hfix _⟩
  refine ⟨twoStateAOnly_total_a, twoStateAOnly_not_total_b, twoStateAOnly_sync_a,
    depthOneCluster2_isACluster, depthOneCluster2_depth, ⟨⟨1, by decide⟩, h1mem, rfl⟩, ?_⟩
  intro heq
  have hact := (PFA.setAction_eq_some_iff _ _ _ _).mp heq
  have hmem : Sum.inr (⟨0, ⟨1, by decide⟩⟩ : Σ _ : Fin 1, Fin 2) ∈
      {p : (Fin 1 × Fin 2) ⊕ (Σ _ : Fin 1, Fin 2) | ∃ i : Fin 1, p = .inl (i, ⟨1, by decide⟩)} := by
    rw [hact.2]
    exact ⟨Sum.inr ⟨0, ⟨0, by decide⟩⟩, trivial, rfl⟩
  rcases hmem with ⟨i, hi⟩
  cases hi

/-- **Lemma 4 (sharp repair, `lemma:add_cycle`)**: Assuming `w = a^{m₁} b w'` with `1 ≤ m₁`
carefully synchronizes `A` to `qbar`, and every added cluster `C_r` has depth `≤ 1` with every
center state mapped under `b` into some `B_j = Q_j.a^m b`, we have
`P'.w = {.inl (0, qbar), ..., .inl (k - 1, qbar)}`. -/
theorem lemma4_add_cycle_repaired {Q : Type u} [Fintype Q] {k l : ℕ} {S : Fin l → Type u}
    [∀ r, Fintype (S r)]
    {A : PFA Q Letter} (ha : A.IsTotalOnLetter .a)
    (C : ∀ r : Fin l, FLTS (S r) Unit) (hdepth : ∀ r, clusterDepth (C r) ≤ 1)
    (bTargetBlock : ∀ r : Fin l, S r → Fin k)
    (bTargetState : ∀ r : Fin l, S r → Q)
    (hbTarget : ∀ r (s : S r), s ∈ clusterCenter (C r) →
      bTargetState r s ∈ bImageOfStabilize A ha)
    {w w' : List Letter} {m₁ : ℕ} {qbar : Q}
    (hm₁ : 1 ≤ m₁) (hwEq : w = List.replicate m₁ .a ++ (.b :: w'))
    (hw : A.IsCarefullySyncWordTo w qbar) :
    let B' := addClustersPFA A C bTargetBlock bTargetState
    (∀ p, ∃ i : Fin k, B'.evalFrom p w = some (.inl (i, qbar))) ∧
    B'.setAction Set.univ w = some {p | ∃ i : Fin k, p = .inl (i, qbar)} := by
  intro B'
  have hinl : ∀ (i : Fin k) (q : Q) (u : List Letter),
      B'.evalFrom (.inl (i, q)) u = (A.evalFrom q u).map fun r => .inl (i, r) := by
    intro i q u
    induction u generalizing q with
    | nil => rfl
    | cons c u ih =>
      rw [PFA.evalFrom_cons, PFA.evalFrom_cons]
      cases h : A.tr q c with
      | none =>
        rw [show B'.tr (.inl (i, q)) c = none by simp [B', addClustersPFA, h]]
        rfl
      | some q' =>
        rw [show B'.tr (.inl (i, q)) c = some (.inl (i, q')) by simp [B', addClustersPFA, h],
          Option.bind_some, Option.bind_some, ih]
  have hclusterA : ∀ (r : Fin l) (s : S r) (t : ℕ),
      B'.evalFrom (.inr ⟨r, s⟩) (List.replicate t .a) =
        some (.inr ⟨r, (fun x => (C r).tr x ())^[t] s⟩) := by
    intro r s t
    induction t generalizing s with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ, PFA.evalFrom_cons]
      change B'.evalFrom (.inr ⟨r, (C r).tr s ()⟩) (List.replicate t .a) = _
      rw [ih, Function.iterate_succ_apply]
  have hbSync : ∀ q ∈ bImageOfStabilize A ha, A.evalFrom q w' = some qbar := by
    rintro q ⟨x, hx, hxb⟩
    have hx' : x ∈ aImage A ha m₁ := aImage_stabilizeIndex_subset A ha m₁ hx
    obtain ⟨q₀, -, hq₀⟩ := hx'
    have hq₀w := hw q₀
    rw [hwEq, PFA.evalFrom_append, evalFrom_replicate_a A ha q₀ m₁, Option.bind_some, hq₀,
      PFA.evalFrom_cons, hxb, Option.bind_some] at hq₀w
    exact hq₀w
  have heval : ∀ p, ∃ i : Fin k, B'.evalFrom p w = some (.inl (i, qbar)) := by
    intro p
    cases p with
    | inl iq =>
      refine ⟨iq.1, ?_⟩
      rw [hinl, hw iq.2]
      rfl
    | inr rs =>
      rcases rs with ⟨r, s⟩
      let cState : S r := (fun x => (C r).tr x ())^[m₁] s
      have hcMem : cState ∈ clusterCenter (C r) := by
        rw [← cluster_depth_one_image (C r) (hdepth r) hm₁]
        exact ⟨s, trivial, rfl⟩
      refine ⟨bTargetBlock r cState, ?_⟩
      rw [hwEq, PFA.evalFrom_append, hclusterA r s m₁, Option.bind_some, PFA.evalFrom_cons]
      have htrB : B'.tr (.inr ⟨r, cState⟩) .b =
          some (.inl (bTargetBlock r cState, bTargetState r cState)) := by
        classical
        simp [B', addClustersPFA, hcMem]
      rw [htrB, Option.bind_some, hinl, hbSync _ (hbTarget r cState hcMem)]
      rfl
  refine ⟨heval, ?_⟩
  rw [PFA.setAction_eq_some_iff]
  refine ⟨fun p _ => by obtain ⟨i, hi⟩ := heval p; rw [hi]; rfl, ?_⟩
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨.inl (i, qbar), by rw [hinl, hw qbar]; rfl⟩
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := heval x
    rw [hi, Option.some.injEq] at hx
    exact ⟨i, hx.symm⟩

/-- **Lemma 4 (repaired corollary)**: When `b` is not total on `Q` and `|Q.a^m| ≥ 2`, every
carefully synchronizing word `w` automatically starts with `a^{m₁} b` (`m₁ ≥ 1`). -/
theorem lemma4_add_cycle_of_aImage_nontrivial {Q : Type u} [Fintype Q] {k l : ℕ}
    {S : Fin l → Type u} [∀ r, Fintype (S r)]
    {A : PFA Q Letter} (ha : A.IsTotalOnLetter .a) (hb : ¬ A.IsTotalOnLetter .b)
    (hcard : ∃ x y : Q, x ∈ aImage A ha (stabilizeIndex A ha) ∧
      y ∈ aImage A ha (stabilizeIndex A ha) ∧ x ≠ y)
    (C : ∀ r : Fin l, FLTS (S r) Unit) (hdepth : ∀ r, clusterDepth (C r) ≤ 1)
    (bTargetBlock : ∀ r : Fin l, S r → Fin k)
    (bTargetState : ∀ r : Fin l, S r → Q)
    (hbTarget : ∀ r (s : S r), s ∈ clusterCenter (C r) →
      bTargetState r s ∈ bImageOfStabilize A ha)
    {w : List Letter} {qbar : Q} (hw : A.IsCarefullySyncWordTo w qbar) :
    (addClustersPFA A C bTargetBlock bTargetState).setAction Set.univ w =
      some {p | ∃ i : Fin k, p = .inl (i, qbar)} := by
  obtain ⟨m₁, w', hm₁, hwEq⟩ := word_starts_with_a_pow_b ha hb hcard hw
  exact (lemma4_add_cycle_repaired ha C hdepth bTargetBlock bTargetState hbTarget hm₁ hwEq hw).2

/-! ### Section 5.1–5.2: Extended Encryption, Partition, Lemma 5, and Decryption -/

/-- State space of an extended ciphertext (`main.tex:239-245`): `|u| + 1` copies `Q_i`, added
states `A_i` from Stage `ext_enc:point2`, and `l` added depth-`≤ 1` `a`-clusters `S_r` from Stage
`ext_enc:point1`. -/
abbrev ExtState (Q : Type u) (k l : ℕ) (AddState : Fin k → Type u) (S : Fin l → Type u) : Type u :=
  (Fin k × Q) ⊕ (Σ i : Fin k, AddState i) ⊕ (Σ r : Fin l, S r)

/-- An extended ciphertext constructed via Section 5.1 (`main.tex:239-246`) using repaired Lemmas 3
and 4. -/
structure ExtendedCiphertext {Q : Type u} [Fintype Q] (A : PFA Q Letter)
    (ha : A.IsTotalOnLetter .a) (u : List Bool) where
  /-- Number `l` of added depth-`≤ 1` `a`-clusters (Stage `ext_enc:point1`). -/
  numClusters : ℕ
  /-- State types `S_r` of the added `a`-clusters. -/
  clusterStates : Fin numClusters → Type u
  /-- Finiteness of each added cluster. -/
  clusterFintype : ∀ r, Fintype (clusterStates r)
  /-- Unary DFA structure of each added `a`-cluster `C_r`. -/
  cluster : ∀ r, FLTS (clusterStates r) Unit
  /-- Each `C_r` is an `a`-cluster. -/
  cluster_isACluster : ∀ r, IsACluster (cluster r)
  /-- Each `C_r` has depth at most `1`. -/
  cluster_depth_le_one : ∀ r, @clusterDepth _ (clusterFintype r) (cluster r) ≤ 1
  /-- Target copy `j ∈ Fin (|u| + 1)` for `ρ(q, b) ∈ B_j` on center states `q ∈ K_r`. -/
  clusterTargetBlock : ∀ r, clusterStates r → Fin (u.length + 1)
  /-- Target state in `B = Q.a^m b` for `ρ(q, b)` on center states `q ∈ K_r`. -/
  clusterTargetState : ∀ r, clusterStates r → Q
  /-- Every center state's `b`-target belongs to `B = Q.a^m b`. -/
  clusterTarget_mem : ∀ r s, s ∈ clusterCenter (cluster r) →
    clusterTargetState r s ∈ bImageOfStabilize A ha
  /-- Added state types `A_i` for each copy `i` (Stage `ext_enc:point2`). -/
  addStates : Fin (u.length + 1) → Type u
  /-- `a`-transition target in `Q_i` for each state in `A_i` (repaired Lemma 3). -/
  addTarget : ∀ i, addStates i → Q
  /-- Every added state in `A_i` targets a state in `Q.a` (`main.tex:243`, repaired Lemma 3). -/
  addTarget_mem_aImage : ∀ i s, ∃ p : Q, A.tr p .a = some (addTarget i s)
  /-- Step 3 (`enc:point3`): completion for remaining undefined `b`-transitions. -/
  fillB : ExtState Q (u.length + 1) numClusters addStates clusterStates →
    ExtState Q (u.length + 1) numClusters addStates clusterStates
  /-- Step 2 (`enc:point2`): source states in `Q_i'` for the plaintext transitions. -/
  msgSrc : Fin u.length → ExtState Q (u.length + 1) numClusters addStates clusterStates
  /-- Step 2 (`enc:point2`): target states in `Q_{i+1}'` for the plaintext transitions. -/
  msgDst : Fin u.length → ExtState Q (u.length + 1) numClusters addStates clusterStates
  /-- Step 4 (`enc:point4`): intra-block `{0, 1}` transitions within each `Q_i'`. -/
  noise : ExtState Q (u.length + 1) numClusters addStates clusterStates → Bool →
    Option (ExtState Q (u.length + 1) numClusters addStates clusterStates)

namespace ExtendedCiphertext

variable {Q : Type u} [Fintype Q] {A : PFA Q Letter} {ha : A.IsTotalOnLetter .a} {u : List Bool}

/-- The block index `i ∈ Fin (|u| + 1)` assigned to each state `p ∈ P` by `Q_i' = Q_i ∪ A_i ∪ C_i`
(`main.tex:245`). -/
@[expose]
noncomputable def extBlock (B : ExtendedCiphertext A ha u) :
    ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates → Fin (u.length + 1)
  | .inl (i, _) => i
  | .inr (.inl ⟨i, _⟩) => i
  | .inr (.inr ⟨r, s⟩) =>
    B.clusterTargetBlock r (@clusterDest _ (B.clusterFintype r).finite (B.cluster r) s)

theorem extBlock_inl (B : ExtendedCiphertext A ha u) (i : Fin (u.length + 1)) (q : Q) :
    B.extBlock (.inl (i, q)) = i := rfl

/-- The set `C_i` of added-cluster states belonging to block `i` (`main.tex:245`). -/
def blockC (B : ExtendedCiphertext A ha u) (i : Fin (u.length + 1)) :
    Set (ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates) :=
  {p | ∃ r s, p = .inr (.inr ⟨r, s⟩) ∧
    ∃ q ∈ clusterCenter (B.cluster r),
      B.clusterTargetBlock r q = i ∧
        (s = q ∨ s ∈ @clusterBranch _ (B.clusterFintype r).finite (B.cluster r) q)}

/-- The partition block `Q_i' = Q_i ∪ A_i ∪ C_i` (`main.tex:245`). -/
def blockSet (B : ExtendedCiphertext A ha u) (i : Fin (u.length + 1)) :
    Set (ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates) :=
  {p | ∃ q, p = .inl (i, q)} ∪ {p | ∃ s, p = .inr (.inl ⟨i, s⟩)} ∪ B.blockC i

/-- `p ∈ Q_i'` if and only if `B.extBlock p = i`. -/
theorem mem_blockSet_iff (B : ExtendedCiphertext A ha u) (i : Fin (u.length + 1))
    (p : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates) :
    p ∈ B.blockSet i ↔ B.extBlock p = i := by
  cases p with
  | inl iq =>
    rcases iq with ⟨j, q⟩
    simp [blockSet, blockC, extBlock, eq_comm]
  | inr rest =>
    cases rest with
    | inl is =>
      rcases is with ⟨j, s⟩
      simp only [blockSet, blockC, extBlock, Set.mem_union, Set.mem_ofPred_eq, reduceCtorEq,
        exists_false, false_or, false_and, or_false, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq]
      constructor
      · rintro ⟨s', rfl, _⟩; rfl
      · rintro rfl; exact ⟨s, rfl, HEq.rfl⟩
    | inr rs =>
      rcases rs with ⟨r, s⟩
      let _ := B.clusterFintype r
      simp only [blockSet, blockC, extBlock, Set.mem_union, Set.mem_ofPred_eq, reduceCtorEq,
        exists_false, false_or, Sum.inr.injEq, Sigma.mk.injEq]
      constructor
      · rintro ⟨r', s', h1, q, hqC, hblk, hsq⟩
        obtain ⟨rfl, hs'⟩ := h1
        cases eq_of_heq hs'
        rcases hsq with rfl | hbr
        · rwa [clusterDest_of_mem_center (B.cluster r) hqC]
        · rw [mem_clusterBranch_iff] at hbr
          rwa [hbr.2]
      · intro hblk
        refine ⟨r, s, ⟨rfl, HEq.rfl⟩, clusterDest (B.cluster r) s,
          clusterDest_mem_center (B.cluster r) s, hblk, ?_⟩
        by_cases hmem : s ∈ clusterCenter (B.cluster r)
        · exact Or.inl (clusterDest_of_mem_center (B.cluster r) hmem).symm
        · exact Or.inr ((mem_clusterBranch_iff _ _ _).mpr ⟨hmem, rfl⟩)

/-- **Partition property (`main.tex:245`)**: The sets `Q_0', ..., Q_{|u|}'` form a partition of `P`
(pairwise disjoint, nonempty when `Q` is nonempty, and covering all of `P`). -/
theorem extended_partition (B : ExtendedCiphertext A ha u) [Nonempty Q] :
    (∀ i, (B.blockSet i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B.blockSet i) (B.blockSet j)) ∧
    (⋃ i, B.blockSet i) = Set.univ := by
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · obtain ⟨q⟩ := ‹Nonempty Q›
    exact ⟨.inl (i, q), (B.mem_blockSet_iff i _).mpr rfl⟩
  · rw [Set.disjoint_left]
    intro p hpi hpj
    rw [B.mem_blockSet_iff] at hpi hpj
    exact hij (hpi.symm.trans hpj)
  · ext p
    simp [B.mem_blockSet_iff]

/-- Validity of Steps 2 and 4 with respect to the partition `Q_i'` (`main.tex:240-245`). -/
structure ValidBitEdges (B : ExtendedCiphertext A ha u) : Prop where
  /-- Step 2 source lies in `Q_i'`. -/
  msgSrc_block : ∀ i : Fin u.length, B.extBlock (B.msgSrc i) = i.castSucc
  /-- Step 2 target lies in `Q_{i+1}'`. -/
  msgDst_block : ∀ i : Fin u.length, B.extBlock (B.msgDst i) = i.succ
  /-- Step 4 edges stay within the same block `Q_i'`. -/
  noise_intra : ∀ p x q, B.noise p x = some q → B.extBlock q = B.extBlock p
  /-- Determinism: Step 4 does not overwrite Step 2 transitions. -/
  noise_disjoint : ∀ i : Fin u.length, B.noise (B.msgSrc i) u[i.val] = none

/-- The `Σ = {a, b}`-restriction of the extended ciphertext `B` (a total DFA `FLTS`). -/
@[expose]
noncomputable def sigmaDFA (B : ExtendedCiphertext A ha u) :
    FLTS (ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates) Letter where
  tr
    | .inl (i, q), .a => .inl (i, stepA A ha q)
    | .inr (.inl ⟨i, s⟩), .a => .inl (i, B.addTarget i s)
    | .inr (.inr ⟨r, s⟩), .a => .inr (.inr ⟨r, (B.cluster r).tr s ()⟩)
    | .inl (i, q), .b =>
      match A.tr q .b with
      | some q' => .inl (i, q')
      | none => B.fillB (.inl (i, q))
    | .inr (.inl ⟨i, s⟩), .b => B.fillB (.inr (.inl ⟨i, s⟩))
    | .inr (.inr ⟨r, s⟩), .b => by
      classical
      exact if s ∈ clusterCenter (B.cluster r) then
        .inl (B.clusterTargetBlock r s, B.clusterTargetState r s)
      else
        B.fillB (.inr (.inr ⟨r, s⟩))

/-- The `{0, 1}`-restriction of the extended ciphertext `B` (Steps 2 and 4 on `Q_i'`). -/
noncomputable def bitRestriction (B : ExtendedCiphertext A ha u) :
    PFA (ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates) Bool where
  tr p x := by
    classical
    exact if h : ∃ i : Fin u.length, B.msgSrc i = p ∧ u[i.val] = x then
      some (B.msgDst (Classical.choose h))
    else
      B.noise p x

theorem sigmaDFA_mtr_inl_of_evalFrom (B : ExtendedCiphertext A ha u) (i : Fin (u.length + 1))
    {q r : Q} {w : List Letter} (hw : A.evalFrom q w = some r) :
    B.sigmaDFA.mtr (.inl (i, q)) w = .inl (i, r) := by
  induction w generalizing q with
  | nil =>
    simp only [PFA.evalFrom_nil, Option.some.injEq] at hw
    simp [hw]
  | cons c w ih =>
    rw [PFA.evalFrom_cons] at hw
    cases htr : A.tr q c with
    | none => simp [htr] at hw
    | some q' =>
      rw [htr, Option.bind_some] at hw
      have hstep : B.sigmaDFA.tr (.inl (i, q)) c = .inl (i, q') := by
        cases c with
        | a =>
          have hq' : stepA A ha q = q' := by
            have := tr_a_eq_some_stepA A ha q
            rw [htr, Option.some.injEq] at this
            exact this.symm
          simp [sigmaDFA, hq']
        | b => simp [sigmaDFA, htr]
      change B.sigmaDFA.mtr (B.sigmaDFA.tr (.inl (i, q)) c) w = .inl (i, r)
      rw [hstep]
      exact ih hw

theorem sigmaDFA_mtr_cluster_replicate_a (B : ExtendedCiphertext A ha u) (r : Fin B.numClusters)
    (s : B.clusterStates r) (t : ℕ) :
    B.sigmaDFA.mtr (.inr (.inr ⟨r, s⟩)) (List.replicate t .a) =
      .inr (.inr ⟨r, (fun x => (B.cluster r).tr x ())^[t] s⟩) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ]
    change B.sigmaDFA.mtr (.inr (.inr ⟨r, (B.cluster r).tr s ()⟩)) (List.replicate t .a) = _
    rw [ih, Function.iterate_succ_apply]

/-- Evaluation of `w = a^{m₁} b w'` on every state of `B.sigmaDFA`. -/
theorem lemma5_mtr (B : ExtendedCiphertext A ha u) {w w' : List Letter} {m₁ : ℕ} {qbar : Q}
    (hm₁ : 1 ≤ m₁) (hwEq : w = List.replicate m₁ .a ++ (.b :: w'))
    (hw : A.IsCarefullySyncWordTo w qbar) :
    (∀ i q, B.sigmaDFA.mtr (.inl (i, q)) w = .inl (i, qbar)) ∧
    (∀ i s, B.sigmaDFA.mtr (.inr (.inl ⟨i, s⟩)) w = .inl (i, qbar)) ∧
    (∀ r s,
      B.sigmaDFA.mtr (.inr (.inr ⟨r, s⟩)) w =
        .inl (B.clusterTargetBlock r ((fun x => (B.cluster r).tr x ())^[m₁] s), qbar)) := by
  have hbSync : ∀ q ∈ bImageOfStabilize A ha, A.evalFrom q w' = some qbar := by
    rintro q ⟨x, hx, hxb⟩
    obtain ⟨q₀, -, hq₀⟩ := aImage_stabilizeIndex_subset A ha m₁ hx
    have hq₀w := hw q₀
    rw [hwEq, PFA.evalFrom_append, evalFrom_replicate_a A ha q₀ m₁, Option.bind_some, hq₀,
      PFA.evalFrom_cons, hxb, Option.bind_some] at hq₀w
    exact hq₀w
  refine ⟨fun i q => B.sigmaDFA_mtr_inl_of_evalFrom i (hw q), fun i s => ?_, fun r s => ?_⟩
  · obtain ⟨p, hp⟩ := B.addTarget_mem_aImage i s
    have hstart : ∃ u' : List Letter, w = .a :: u' :=
      ⟨List.replicate (m₁ - 1) .a ++ (.b :: w'), by
        rw [hwEq]
        conv_lhs => rw [← Nat.sub_add_cancel hm₁]
        rw [List.replicate_succ, List.cons_append]⟩
    obtain ⟨u', hu'⟩ := hstart
    rw [hu']
    change B.sigmaDFA.mtr (.inl (i, B.addTarget i s)) u' = .inl (i, qbar)
    have hpw := hw p
    rw [hu', PFA.evalFrom_cons, hp, Option.bind_some] at hpw
    exact B.sigmaDFA_mtr_inl_of_evalFrom i hpw
  · let _ := B.clusterFintype r
    let cState := (fun x => (B.cluster r).tr x ())^[m₁] s
    have hcMem : cState ∈ clusterCenter (B.cluster r) := by
      rw [← cluster_depth_one_image (B.cluster r) (B.cluster_depth_le_one r) hm₁]
      exact ⟨s, trivial, rfl⟩
    rw [hwEq, FLTS.mtr_append_eq, B.sigmaDFA_mtr_cluster_replicate_a r s m₁]
    change B.sigmaDFA.mtr (B.sigmaDFA.tr (.inr (.inr ⟨r, cState⟩)) .b) w' = _
    have htrB : B.sigmaDFA.tr (.inr (.inr ⟨r, cState⟩)) .b =
        .inl (B.clusterTargetBlock r cState, B.clusterTargetState r cState) := by
      classical
      simp [sigmaDFA, hcMem]
    rw [htrB]
    exact B.sigmaDFA_mtr_inl_of_evalFrom _ (hbSync _ (B.clusterTarget_mem r cState hcMem))

/-- **Lemma 5 (`lemma:extended_1`, `main.tex:249-255`)**: For an extended ciphertext `B`, after
removing `{0, 1}`, `P.w = {.inl (0, qbar), ..., .inl (|u|, qbar)}`. -/
theorem lemma5_extended_sync_image (B : ExtendedCiphertext A ha u)
    {w w' : List Letter} {m₁ : ℕ} {qbar : Q}
    (hm₁ : 1 ≤ m₁) (hwEq : w = List.replicate m₁ .a ++ (.b :: w'))
    (hw : A.IsCarefullySyncWordTo w qbar) :
    (PFA.ofFLTS B.sigmaDFA).setAction Set.univ w =
      some {p | ∃ i : Fin (u.length + 1), p = .inl (i, qbar)} := by
  obtain ⟨h1, h2, h3⟩ := B.lemma5_mtr hm₁ hwEq hw
  rw [PFA.setAction_eq_some_iff]
  refine ⟨fun p _ => by rw [PFA.evalFrom_ofFLTS]; rfl, ?_⟩
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, PFA.evalFrom_ofFLTS, Option.some.injEq]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨.inl (i, qbar), h1 i qbar⟩
  · rintro ⟨x, rfl⟩
    cases x with
    | inl iq => exact ⟨iq.1, h1 iq.1 iq.2⟩
    | inr rest =>
      cases rest with
      | inl is => exact ⟨is.1, h2 is.1 is.2⟩
      | inr rs => exact ⟨_, h3 rs.1 rs.2⟩

/-! ### Exact Partition Recovery (Algebraic Core of Lemma 6, `main.tex:261-278`) -/

/-- `a`-step function of `B.sigmaDFA`. -/
@[expose]
noncomputable def aStep (B : ExtendedCiphertext A ha u)
    (p : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates) :
    ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates :=
  B.sigmaDFA.tr p .a

theorem aStep_eq (B : ExtendedCiphertext A ha u)
    (p : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates) :
    B.aStep p = B.sigmaDFA.tr p .a := rfl

/-- Every `a`-cluster in `B` separates `(Q_i ∪ A_i)` from every added cluster `S_r` and from
other copies. -/
theorem sameComponent_aStep_cluster_iff (B : ExtendedCiphertext A ha u) (r : Fin B.numClusters)
    (s : B.clusterStates r)
    (p : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates) :
    SameComponent B.aStep (.inr (.inr ⟨r, s⟩)) p ↔ ∃ s', p = .inr (.inr ⟨r, s'⟩) := by
  have hiter : ∀ (r₀ : Fin B.numClusters) (t : ℕ) (x : B.clusterStates r₀),
      B.aStep^[t] (.inr (.inr ⟨r₀, x⟩)) =
        .inr (.inr ⟨r₀, (fun y => (B.cluster r₀).tr y ())^[t] x⟩) := by
    intro r₀ t
    induction t with
    | zero => intro x; rfl
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih ((B.cluster r₀).tr x ())
  have hiterNot : ∀ (t : ℕ) (y : (Fin (u.length + 1) × Q) ⊕ (Σ i, B.addStates i)),
      ∃ iq : Fin (u.length + 1) × Q,
        B.aStep^[t + 1] (match y with | .inl x => .inl x | .inr x => .inr (.inl x)) = .inl iq := by
    intro t
    induction t with
    | zero =>
      intro y
      cases y with
      | inl iq => exact ⟨(iq.1, stepA A ha iq.2), rfl⟩
      | inr is => exact ⟨(is.1, B.addTarget is.1 is.2), rfl⟩
    | succ t ih =>
      intro y
      obtain ⟨iq, hiq⟩ := ih y
      rw [Function.iterate_succ_apply', hiq]
      exact ⟨(iq.1, stepA A ha iq.2), rfl⟩
  rw [sameComponent_iff_exists_iterate]
  constructor
  · rintro ⟨i, j, hij⟩
    rw [hiter] at hij
    cases p with
    | inl iq =>
      cases j with
      | zero => cases hij
      | succ j =>
        obtain ⟨iq', hiq'⟩ := hiterNot j (.inl iq)
        rw [hiq'] at hij
        cases hij
    | inr rest =>
      cases rest with
      | inl is =>
        cases j with
        | zero => cases hij
        | succ j =>
          obtain ⟨iq', hiq'⟩ := hiterNot j (.inr is)
          rw [hiq'] at hij
          cases hij
      | inr r's' =>
        rcases r's' with ⟨r', s'⟩
        rw [hiter] at hij
        injection hij with h1
        injection h1 with h2
        have hr : r = r' := congrArg Sigma.fst h2
        subst hr
        exact ⟨s', rfl⟩
  · rintro ⟨s', rfl⟩
    obtain ⟨i, j, hij⟩ :=
      (sameComponent_iff_exists_iterate _ s s').mp ((B.cluster_isACluster r).2 s s')
    exact ⟨i, j, by rw [hiter, hiter, hij]⟩

/-- Every `a`-cluster containing a state of `Q_i ∪ A_i` stays inside `Q_i ∪ A_i`. -/
theorem sameComponent_aStep_base_block (B : ExtendedCiphertext A ha u) (i : Fin (u.length + 1))
    {p p' : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates}
    (hp : (∃ q, p = .inl (i, q)) ∨ (∃ s, p = .inr (.inl ⟨i, s⟩)))
    (hcomp : SameComponent B.aStep p p') :
    (∃ q, p' = .inl (i, q)) ∨ (∃ s, p' = .inr (.inl ⟨i, s⟩)) := by
  have hstep : ∀ (x : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates) (t : ℕ),
      ((∃ q, x = .inl (i, q)) ∨ (∃ s, x = .inr (.inl ⟨i, s⟩))) →
      (∃ q, B.aStep^[t] x = .inl (i, q)) ∨ (∃ s, B.aStep^[t] x = .inr (.inl ⟨i, s⟩)) := by
    intro x t
    induction t generalizing x with
    | zero => exact id
    | succ t ih =>
      intro hx
      rw [Function.iterate_succ_apply]
      apply ih
      rcases hx with ⟨q, rfl⟩ | ⟨s, rfl⟩
      · exact Or.inl ⟨stepA A ha q, rfl⟩
      · exact Or.inl ⟨B.addTarget i s, rfl⟩
  rw [sameComponent_iff_exists_iterate] at hcomp
  obtain ⟨t₁, t₂, ht⟩ := hcomp
  have h1 := hstep p t₁ hp
  rw [ht] at h1
  cases p' with
  | inl jq =>
    have h2 : ∀ t, ∃ q', B.aStep^[t] (.inl jq) = .inl (jq.1, q') := by
      intro t
      induction t with
      | zero => exact ⟨jq.2, rfl⟩
      | succ t ih => obtain ⟨q', hq'⟩ := ih; rw [Function.iterate_succ_apply', hq']; exact ⟨_, rfl⟩
    obtain ⟨q', hq'⟩ := h2 t₂
    rw [hq'] at h1
    rcases h1 with ⟨q'', hEq⟩ | ⟨s'', hEq⟩
    · injection hEq with hEq'
      have hj : jq.1 = i := (congrArg Prod.fst hEq')
      exact Or.inl ⟨jq.2, by rw [← hj]⟩
    · cases hEq
  | inr rest =>
    cases rest with
    | inl js =>
      rcases js with ⟨j, s⟩
      cases t₂ with
      | zero =>
        rcases h1 with ⟨_, hEq⟩ | ⟨s', hEq⟩
        · cases hEq
        · injection hEq with h1'
          injection h1' with h2'
          have hj : j = i := congrArg Sigma.fst h2'
          subst hj
          exact Or.inr ⟨s, rfl⟩
      | succ t₂ =>
        have h2 : ∀ t q, ∃ q', B.aStep^[t] (.inl (j, q)) = .inl (j, q') := by
          intro t q
          induction t with
          | zero => exact ⟨q, rfl⟩
          | succ t ih =>
            obtain ⟨q', hq'⟩ := ih; rw [Function.iterate_succ_apply', hq']; exact ⟨_, rfl⟩
        rw [Function.iterate_succ_apply] at h1
        have hstep1 : B.aStep (.inr (.inl ⟨j, s⟩)) = .inl (j, B.addTarget j s) := rfl
        rw [hstep1] at h1
        obtain ⟨q', hq'⟩ := h2 t₂ (B.addTarget j s)
        rw [hq'] at h1
        rcases h1 with ⟨_, hEq⟩ | ⟨_, hEq⟩
        · injection hEq with hEq'
          have hj : j = i := congrArg Prod.fst hEq'
          subst hj
          exact Or.inr ⟨s, rfl⟩
        · cases hEq
    | inr rs =>
      rcases rs with ⟨r, s⟩
      have h2 : ∀ t, ∃ s', B.aStep^[t] (.inr (.inr ⟨r, s⟩)) = .inr (.inr ⟨r, s'⟩) := by
        intro t
        induction t with
        | zero => exact ⟨s, rfl⟩
        | succ t ih =>
          obtain ⟨s', hs'⟩ := ih; rw [Function.iterate_succ_apply', hs']; exact ⟨_, rfl⟩
      obtain ⟨s', hs'⟩ := h2 t₂
      rw [hs'] at h1
      rcases h1 with ⟨_, hEq⟩ | ⟨_, hEq⟩
      · cases hEq
      · injection hEq with hEq'; cases hEq'

/-- Algebraic partition recovery function (Lemma 6, `main.tex:261-278`):
given ONLY `B.sigmaDFA` and the private key `w = a^{m₁} b w'`, assigns to each state `p ∈ P`
its exact synchronizing representative `(i, qbar)` such that `p ∈ Q_i'`. -/
@[expose]
noncomputable def decryptPartitionRep (B : ExtendedCiphertext A ha u)
    (w w' : List Letter)
    (p : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates) :
    ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates := by
  classical
  exact if ∀ x, SameComponent B.aStep p x → B.sigmaDFA.mtr x w = B.sigmaDFA.mtr p w then
    B.sigmaDFA.mtr p w
  else
    let d := if ∃ x, SameComponent B.aStep p x ∧ B.aStep x = p then p else B.aStep p
    B.sigmaDFA.mtr (B.sigmaDFA.tr d .b) w'

theorem decryptPartitionRep_eq (B : ExtendedCiphertext A ha u) (w w' : List Letter)
    (p : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates) :
    B.decryptPartitionRep w w' p = (by
      classical
      exact if ∀ x, SameComponent B.aStep p x → B.sigmaDFA.mtr x w = B.sigmaDFA.mtr p w then
        B.sigmaDFA.mtr p w
      else
        let d := if ∃ x, SameComponent B.aStep p x ∧ B.aStep x = p then p else B.aStep p
        B.sigmaDFA.mtr (B.sigmaDFA.tr d .b) w') := rfl

/-- **Algebraic Correctness of Extended Partition Recovery (`main.tex:261-278`)**: For every state
`p ∈ P`, `B.decryptPartitionRep w w' p = .inl (B.extBlock p, qbar)`, so the fibers of
`decryptPartitionRep` are *precisely* the partition blocks `Q_0', ..., Q_{|u|}'`. -/
theorem extended_decrypt_partition_correct (B : ExtendedCiphertext A ha u)
    {w w' : List Letter} {m₁ : ℕ} {qbar : Q}
    (hm₁ : 1 ≤ m₁) (hwEq : w = List.replicate m₁ .a ++ (.b :: w'))
    (hw : A.IsCarefullySyncWordTo w qbar)
    (p : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates) :
    B.decryptPartitionRep w w' p = .inl (B.extBlock p, qbar) := by
  classical
  obtain ⟨h1, h2, h3⟩ := B.lemma5_mtr hm₁ hwEq hw
  have hbSync : ∀ q ∈ bImageOfStabilize A ha, A.evalFrom q w' = some qbar := by
    rintro q ⟨x, hx, hxb⟩
    obtain ⟨q₀, -, hq₀⟩ := aImage_stabilizeIndex_subset A ha m₁ hx
    have hq₀w := hw q₀
    rw [hwEq, PFA.evalFrom_append, evalFrom_replicate_a A ha q₀ m₁, Option.bind_some, hq₀,
      PFA.evalFrom_cons, hxb, Option.bind_some] at hq₀w
    exact hq₀w
  unfold decryptPartitionRep
  cases p with
  | inl iq =>
    have hconst : ∀ x, SameComponent B.aStep (.inl iq) x →
        B.sigmaDFA.mtr x w = B.sigmaDFA.mtr (.inl iq) w := by
      intro x hx
      rw [h1 iq.1 iq.2]
      rcases B.sameComponent_aStep_base_block iq.1 (Or.inl ⟨iq.2, rfl⟩) hx with
        ⟨q', rfl⟩ | ⟨s', rfl⟩
      · exact h1 iq.1 q'
      · exact h2 iq.1 s'
    rw [ite_eq_left_of_eq_true _ _ (eq_true hconst)]
    exact h1 iq.1 iq.2
  | inr rest =>
    cases rest with
    | inl is =>
      rcases is with ⟨i, s⟩
      have hconst : ∀ x, SameComponent B.aStep (.inr (.inl ⟨i, s⟩)) x →
          B.sigmaDFA.mtr x w = B.sigmaDFA.mtr (.inr (.inl ⟨i, s⟩)) w := by
        intro x hx
        rw [h2 i s]
        rcases B.sameComponent_aStep_base_block i (Or.inr ⟨s, rfl⟩) hx with
          ⟨q', rfl⟩ | ⟨s', rfl⟩
        · exact h1 i q'
        · exact h2 i s'
      rw [ite_eq_left_of_eq_true _ _ (eq_true hconst)]
      exact h2 i s
    | inr rs =>
      rcases rs with ⟨r, s⟩
      let _ := B.clusterFintype r
      by_cases hconst : ∀ x, SameComponent B.aStep (.inr (.inr ⟨r, s⟩)) x →
          B.sigmaDFA.mtr x w = B.sigmaDFA.mtr (.inr (.inr ⟨r, s⟩)) w
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hconst)]
        -- Case 2: `x ↦ x.w` is constant on cluster `S_r`.
        let dest := clusterDest (B.cluster r) s
        have hdestMem : dest ∈ clusterCenter (B.cluster r) :=
          clusterDest_mem_center (B.cluster r) s
        obtain ⟨y, hyC, hydest⟩ :=
          (clusterCenter_iterate_bijOn (B.cluster r) m₁).surjOn hdestMem
        have hcomp : SameComponent B.aStep (.inr (.inr ⟨r, s⟩)) (.inr (.inr ⟨r, y⟩)) :=
          (B.sameComponent_aStep_cluster_iff r s _).mpr ⟨y, rfl⟩
        have heq := hconst (.inr (.inr ⟨r, y⟩)) hcomp
        rw [← heq, h3 r y, hydest]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hconst)]
        -- Case 3: cluster `S_r` is split; `d` is `s` (if in center) or `aStep s` (branch dest).
        have hcenterIff :
            (∃ x, SameComponent B.aStep (.inr (.inr ⟨r, s⟩)) x ∧ B.aStep x = .inr (.inr ⟨r, s⟩)) ↔
              s ∈ clusterCenter (B.cluster r) := by
          rw [← cluster_depth_one_image (B.cluster r) (B.cluster_depth_le_one r) (le_refl 1)]
          simp only [Function.iterate_one, Set.mem_image, Set.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, hxstep⟩
            obtain ⟨s', rfl⟩ := (B.sameComponent_aStep_cluster_iff r s x).mp hx
            have ha' : B.aStep (.inr (.inr ⟨r, s'⟩)) = .inr (.inr ⟨r, (B.cluster r).tr s' ()⟩) :=
              rfl
            rw [ha'] at hxstep
            injection hxstep with h1'
            injection h1' with h2'
            exact ⟨s', eq_of_heq (Sigma.mk.inj_iff.mp h2').2⟩
          · rintro ⟨s', hs'⟩
            refine ⟨.inr (.inr ⟨r, s'⟩),
              (B.sameComponent_aStep_cluster_iff r s _).mpr ⟨s', rfl⟩, ?_⟩
            have ha' : B.aStep (.inr (.inr ⟨r, s'⟩)) = .inr (.inr ⟨r, (B.cluster r).tr s' ()⟩) :=
              rfl
            rw [ha', hs']
        have hdEq :
            (if ∃ x, SameComponent B.aStep (.inr (.inr ⟨r, s⟩)) x ∧
                B.aStep x = .inr (.inr ⟨r, s⟩) then
              Sum.inr (Sum.inr ⟨r, s⟩)
            else B.aStep (.inr (.inr ⟨r, s⟩))) =
              .inr (.inr ⟨r, clusterDest (B.cluster r) s⟩) := by
          by_cases hmem : ∃ x, SameComponent B.aStep (.inr (.inr ⟨r, s⟩)) x ∧
              B.aStep x = .inr (.inr ⟨r, s⟩)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)]
            have hC := hcenterIff.mp hmem
            rw [clusterDest_of_mem_center (B.cluster r) hC]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem)]
            have hnotC : s ∉ clusterCenter (B.cluster r) := fun h => hmem (hcenterIff.mpr h)
            rw [clusterDest_eq_step_of_depth_le_one (B.cluster r) (B.cluster_depth_le_one r) hnotC]
            rfl
        rw [hdEq]
        have hdestMem : clusterDest (B.cluster r) s ∈ clusterCenter (B.cluster r) :=
          clusterDest_mem_center (B.cluster r) s
        have htrB : B.sigmaDFA.tr (.inr (.inr ⟨r, clusterDest (B.cluster r) s⟩)) .b =
            .inl (B.clusterTargetBlock r (clusterDest (B.cluster r) s),
              B.clusterTargetState r (clusterDest (B.cluster r) s)) := by
          simp [sigmaDFA, hdestMem]
        change B.sigmaDFA.mtr
          (B.sigmaDFA.tr (.inr (.inr ⟨r, clusterDest (B.cluster r) s⟩)) .b) w' = _
        rw [htrB]
        exact B.sigmaDFA_mtr_inl_of_evalFrom _
          (hbSync _ (B.clusterTarget_mem r _ hdestMem))

/-- Decrypted `{0, 1}`-transition relation on synchronizing representatives for Extended Decryption
(`main.tex:279`). -/
def decryptedEdge (B : ExtendedCiphertext A ha u) (w w' : List Letter)
    (r₁ r₂ : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates)
    (x : Bool) : Prop :=
  r₁ ≠ r₂ ∧ ∃ p₁ p₂,
    B.decryptPartitionRep w w' p₁ = r₁ ∧
    B.decryptPartitionRep w w' p₂ = r₂ ∧
    B.bitRestriction.tr p₁ x = some p₂

/-- **Extended Decryption Correctness (`main.tex:279`)**: Applying Extended Decryption recovers the
exact plaintext path graph `plaintextPath u` on the synchronizing representatives `{.inl (i, qbar)}`
(and hence uniquely determines `u`). -/
theorem extended_decrypt_recovers_plaintextPath (B : ExtendedCiphertext A ha u)
    (hvalid : B.ValidBitEdges) {w w' : List Letter} {m₁ : ℕ} {qbar : Q}
    (hm₁ : 1 ≤ m₁) (hwEq : w = List.replicate m₁ .a ++ (.b :: w'))
    (hw : A.IsCarefullySyncWordTo w qbar)
    (i j : Fin (u.length + 1)) (x : Bool) :
    B.decryptedEdge w w' (.inl (i, qbar)) (.inl (j, qbar)) x ↔
      (plaintextPath u).tr i x = some j := by
  classical
  rw [plaintextPath_tr_eq_some_iff]
  unfold decryptedEdge
  constructor
  · rintro ⟨hne, p₁, p₂, hp₁, hp₂, htr⟩
    rw [B.extended_decrypt_partition_correct hm₁ hwEq hw p₁] at hp₁
    rw [B.extended_decrypt_partition_correct hm₁ hwEq hw p₂] at hp₂
    have hi : B.extBlock p₁ = i := by
      injection hp₁ with h'; exact congrArg Prod.fst h'
    have hj : B.extBlock p₂ = j := by
      injection hp₂ with h'; exact congrArg Prod.fst h'
    have hij : i ≠ j := fun h => hne (by simp [h])
    change (if h : ∃ idx : Fin u.length, B.msgSrc idx = p₁ ∧ u[idx.val] = x then
      some (B.msgDst (Classical.choose h)) else B.noise p₁ x) = some p₂ at htr
    split_ifs at htr with hex
    · set idx := Classical.choose hex
      have hidxSpec := Classical.choose_spec hex
      have hidxBlock : idx.castSucc = i := by
        rw [← hvalid.msgSrc_block idx, hidxSpec.1, hi]
      have hp₂Eq : B.msgDst idx = p₂ := Option.some.inj htr
      have hjBlock : idx.succ = j := by
        rw [← hvalid.msgDst_block idx, hp₂Eq, hj]
      have hival : idx.val = i.val := congrArg Fin.val hidxBlock
      refine ⟨hival ▸ idx.isLt, ?_, ?_⟩
      · have hget : u[i.val]'(hival ▸ idx.isLt) = u[idx.val] := by
          congr 1; exact hival.symm
        exact hget.trans hidxSpec.2
      · have h1 := congrArg Fin.val hjBlock
        simp only [Fin.val_succ] at h1
        omega
    · have hsame := hvalid.noise_intra p₁ x p₂ htr
      exact (hij (hi.symm.trans (hsame.symm.trans hj))).elim
  · rintro ⟨hlt, hux, hjval⟩
    have hne : (Sum.inl (i, qbar) :
        ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates) ≠ .inl (j, qbar) := by
      intro h
      injection h with h'
      have h1 : i.val = j.val := congrArg (fun p => p.1.val) h'
      omega
    let idx : Fin u.length := ⟨i.val, hlt⟩
    refine ⟨hne, B.msgSrc idx, B.msgDst idx, ?_, ?_, ?_⟩
    · rw [B.extended_decrypt_partition_correct hm₁ hwEq hw, hvalid.msgSrc_block idx]
      rfl
    · rw [B.extended_decrypt_partition_correct hm₁ hwEq hw, hvalid.msgDst_block idx]
      have hsucc : idx.succ = j := Fin.ext hjval.symm
      rw [hsucc]
    · change (if h : ∃ idx' : Fin u.length, B.msgSrc idx' = B.msgSrc idx ∧ u[idx'.val] = x then
        some (B.msgDst (Classical.choose h)) else B.noise (B.msgSrc idx) x) = some (B.msgDst idx)
      have hex : ∃ idx' : Fin u.length, B.msgSrc idx' = B.msgSrc idx ∧ u[idx'.val] = x :=
        ⟨idx, rfl, hux⟩
      simp only [hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      have hblockEq : (Classical.choose hex).castSucc = idx.castSucc := by
        rw [← hvalid.msgSrc_block, hspec.1, hvalid.msgSrc_block]
      have hidxEq : Classical.choose hex = idx := Fin.ext (by simpa using congrArg Fin.val hblockEq)
      rw [hidxEq]

end ExtendedCiphertext

/-! ### Non-Vacuity Witness Exercising All Three Cases of Lemma 6 (Including Split `a`-Cluster) -/

/-- A 4-state depth-1 `a`-cluster whose center is a 2-cycle `{1, 2}` with two branches `0 → 1`
and `3 → 2`, matching the cluster structure of the Section 5.2 example (`main.tex:282`). -/
@[expose]
def splitCluster4 : FLTS (Fin 4) Unit where
  tr q _ :=
    match q.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩

private theorem splitCluster4_isACluster : IsACluster splitCluster4 := by
  refine ⟨⟨0⟩, fun x y => ?_⟩
  rw [sameComponent_iff_exists_iterate]
  have hr : ∀ s : Fin 4, ∃ k, (fun q => splitCluster4.tr q ())^[k] s = ⟨1, by decide⟩ := by
    intro s
    fin_cases s
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨i, hi⟩ := hr x
  obtain ⟨j, hj⟩ := hr y
  exact ⟨i, j, hi.trans hj.symm⟩

private theorem splitCluster4_center (q : Fin 4) :
    q ∈ clusterCenter splitCluster4 ↔ q = ⟨1, by decide⟩ ∨ q = ⟨2, by decide⟩ := by
  fin_cases q
  · rw [mem_clusterCenter_iff]
    refine ⟨?_, fun h => by simp at h⟩
    rintro ⟨n, hn, hfn⟩
    exfalso
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply] at hfn
      have hclosed : ∀ m (s : Fin 4), (s = 1 ∨ s = 2) →
          ((fun x => splitCluster4.tr x ())^[m] s = 1 ∨
            (fun x => splitCluster4.tr x ())^[m] s = 2) := by
        intro m
        induction m with
        | zero => exact fun _ h => h
        | succ m ih =>
          intro s hs
          rw [Function.iterate_succ_apply]
          rcases hs with rfl | rfl
          · exact ih 2 (Or.inr rfl)
          · exact ih 1 (Or.inl rfl)
      have := hclosed n 1 (Or.inl rfl)
      change (fun x => splitCluster4.tr x ())^[n] 1 = 0 at hfn
      rw [hfn] at this
      rcases this with h1 | h2 <;> exact absurd (congrArg Fin.val (by assumption)) (by decide)
  · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨2, by decide, rfl⟩⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => ⟨2, by decide, rfl⟩⟩
  · rw [mem_clusterCenter_iff]
    refine ⟨?_, fun h => by simp at h⟩
    rintro ⟨n, hn, hfn⟩
    exfalso
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply] at hfn
      have hclosed : ∀ m (s : Fin 4), (s = 1 ∨ s = 2) →
          ((fun x => splitCluster4.tr x ())^[m] s = 1 ∨
            (fun x => splitCluster4.tr x ())^[m] s = 2) := by
        intro m
        induction m with
        | zero => exact fun _ h => h
        | succ m ih =>
          intro s hs
          rw [Function.iterate_succ_apply]
          rcases hs with rfl | rfl
          · exact ih 2 (Or.inr rfl)
          · exact ih 1 (Or.inl rfl)
      have := hclosed n 2 (Or.inr rfl)
      change (fun x => splitCluster4.tr x ())^[n] 2 = 3 at hfn
      rw [hfn] at this
      rcases this with h1 | h2 <;> exact absurd (congrArg Fin.val (by assumption)) (by decide)

private theorem splitCluster4_depth_le_one : clusterDepth splitCluster4 ≤ 1 := by
  rw [clusterDepth_le_iff]
  intro x
  rw [splitCluster4_center]
  fin_cases x <;> decide

/-- Joint non-vacuity witness for Extended Encryption, Lemma 5, and Extended Decryption on
`samplePublicKey` (`|Q| = 3`, `u = [false, true]`, `w = [a, b]`), with nonempty added states
`A_i` and a 4-state depth-1 `a`-cluster whose center `{1, 2}` splits across blocks `0` and `1`
(genuinely exercising Case 3 of Lemma 6). -/
theorem extensions_nonvacuity_witness :
    ∃ (B : ExtendedCiphertext samplePublicKey samplePublicKey_total_a [false, true]),
      B.ValidBitEdges ∧
      (PFA.ofFLTS B.sigmaDFA).setAction Set.univ [.a, .b] =
        some {p | ∃ i : Fin 3, p = .inl (i, ⟨2, by decide⟩)} ∧
      (∀ p, B.decryptPartitionRep [.a, .b] [] p = .inl (B.extBlock p, ⟨2, by decide⟩)) ∧
      (∀ i j x, B.decryptedEdge [.a, .b] [] (.inl (i, ⟨2, by decide⟩))
        (.inl (j, ⟨2, by decide⟩)) x ↔ (plaintextPath [false, true]).tr i x = some j) := by
  have h2mem : (⟨2, by decide⟩ : Fin 3) ∈ bImageOfStabilize samplePublicKey
      samplePublicKey_total_a := by
    have hfix : ∀ k, (stepA samplePublicKey samplePublicKey_total_a)^[k] ⟨2, by decide⟩ =
        ⟨2, by decide⟩ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
    exact ⟨⟨2, by decide⟩, ⟨⟨2, by decide⟩, trivial, hfix _⟩, rfl⟩
  let B : ExtendedCiphertext samplePublicKey samplePublicKey_total_a [false, true] :=
    { numClusters := 1
      clusterStates := fun _ => Fin 4
      clusterFintype := fun _ => inferInstance
      cluster := fun _ => splitCluster4
      cluster_isACluster := fun _ => splitCluster4_isACluster
      cluster_depth_le_one := fun _ => splitCluster4_depth_le_one
      clusterTargetBlock := fun _ s =>
        if s = ⟨1, by decide⟩ then ⟨0, by decide⟩ else ⟨1, by decide⟩
      clusterTargetState := fun _ _ => ⟨2, by decide⟩
      clusterTarget_mem := fun _ _ _ => h2mem
      addStates := fun _ => Fin 1
      addTarget := fun _ _ => ⟨1, by decide⟩
      addTarget_mem_aImage := fun _ _ => ⟨⟨0, by decide⟩, rfl⟩
      fillB := fun p => p
      msgSrc := fun i => .inl (i.castSucc, ⟨0, by decide⟩)
      msgDst := fun i => .inl (i.succ, ⟨1, by decide⟩)
      noise := fun _ _ => none }
  have hvalid : B.ValidBitEdges :=
    { msgSrc_block := fun _ => rfl
      msgDst_block := fun _ => rfl
      noise_intra := fun _ _ _ h => by cases h
      noise_disjoint := fun _ => rfl }
  refine ⟨B, hvalid,
    B.lemma5_extended_sync_image (m₁ := 1) (w' := []) (le_refl 1) rfl samplePublicKey_sync,
    fun p => B.extended_decrypt_partition_correct (m₁ := 1) (w' := []) (le_refl 1) rfl
      samplePublicKey_sync p,
    fun i j x => B.extended_decrypt_recovers_plaintextPath hvalid (m₁ := 1) (w' := [])
      (le_refl 1) rfl samplePublicKey_sync i j x⟩

end Papers.arxiv_2302_01225
