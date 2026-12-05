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

public import Papers.arxiv_2302_01225.Defs
import Mathlib.Tactic.FinCases

/-!
# Basic Encryption and Decryption (`arXiv:2302.01225`, Sections 3–4)

This module formalizes Sections 3 (`Basic encryption`) and 4 (`Basic decryption`, except the
Word-RAM algorithm of Lemma 2 which lives in `BasicDecryptionAlg.lean`) of Jakub Ruszil,
*Asymmetric Cryptosystem Using Careful Synchronization* (`arXiv:2302.01225`).

## Main definitions

* `Papers.arxiv_2302_01225.plaintextPath`: the path automaton `P` encoding a binary plaintext
  `u ∈ {0, 1}*`.
* `Papers.arxiv_2302_01225.BasicCiphertext`: ciphertext automaton `B = (P, Σ ∪ {0, 1}, ρ)`
  built from public key `A` and plaintext `u` via Steps 1–4 (`main.tex:156-161`).
* `Papers.arxiv_2302_01225.HasBitEdge`, `IsBitPath`, `BitSourceTargetDisjoint`: directed
  `{0, 1}`-edge and path predicates for Fact 3.
* `Papers.arxiv_2302_01225.BasicCiphertext.decryptedEdge`: the cross-block `{0, 1}`-relation
  computed by Basic Decryption Step 3 (`main.tex:204`).

## Main results

* `Papers.arxiv_2302_01225.BasicCiphertext.fact2_sigma_isTotal`: Fact 2 (`fact:2`) — removing
  `{0, 1}` transitions from `B` yields a total DFA (`Cslib.FLTS`) over `Σ`.
* `Papers.arxiv_2302_01225.fact3_counterexample_path_length_two` and
  `fact3_counterexample_empty`: counterexamples showing the literal statement of the unlabeled
  Fact at `main.tex:168-170` does not hold without endpoint disjointness (and nonemptiness).
* `Papers.arxiv_2302_01225.fact3_repaired_le_one` and `fact3_repaired_eq_one`: sharp repaired
  version of Fact 3 under source/target disjointness.
* `Papers.arxiv_2302_01225.BasicCiphertext.lemma1_basic_sync_image`: Lemma 1 (`lemma:1`) —
  `P.w = {q_l^1, ..., q_l^{|u|+1}}` after removing `{0, 1}`.
* `Papers.arxiv_2302_01225.BasicCiphertext.basicDecrypt_recovers_plaintextPath`: Basic
  Decryption Steps 1–3 recover the exact plaintext path graph `P` (and uniquely determine `u`).

## References

* Jakub Ruszil, *Asymmetric Cryptosystem Using Careful Synchronization*, `arXiv:2302.01225`,
  Sections 3–4.
-/

public section

namespace Papers.arxiv_2302_01225

open Cslib

universe u v

/-! ### Plaintext Path Automaton (`main.tex:155`) -/

/-- Path automaton `P = ({p_0, ..., p_|u|}, {0, 1}, γ)` encoding plaintext `u ∈ {0, 1}*` as a
directed path `p_i --u[i]--> p_{i+1}` (`main.tex:155`). -/
@[expose]
def plaintextPath (u : List Bool) : PFA (Fin (u.length + 1)) Bool where
  tr p x :=
    if h : p.val < u.length then
      if u[p.val] = x then some ⟨p.val + 1, Nat.succ_lt_succ h⟩ else none
    else
      none

theorem plaintextPath_tr_eq_some_iff (u : List Bool) (p q : Fin (u.length + 1)) (x : Bool) :
    (plaintextPath u).tr p x = some q ↔
      ∃ h : p.val < u.length, u[p.val] = x ∧ q.val = p.val + 1 := by
  unfold plaintextPath
  dsimp only
  split_ifs with h1 h2
  · simp [h1, h2, Fin.ext_iff, eq_comm]
  · simp only [false_iff, not_exists, not_and]
    intro _ heq _
    exact h2 heq
  · simp only [false_iff, not_exists]
    intro hlt
    exact (h1 hlt).elim

/-- The plaintext path uniquely determines the plaintext word `u`. -/
theorem plaintextPath_injective :
    Function.Injective (fun u : List Bool =>
      (⟨u.length, fun i j x => (plaintextPath u).tr i x = some j⟩ :
        Σ n : ℕ, Fin (n + 1) → Fin (n + 1) → Bool → Prop)) := by
  intro u₁ u₂ h
  have hlen : u₁.length = u₂.length := congrArg Sigma.fst h
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have h1 : (plaintextPath u₁).tr ⟨i, Nat.lt_succ_of_lt hi₁⟩ u₁[i] =
      some ⟨i + 1, Nat.succ_lt_succ hi₁⟩ := by
    rw [plaintextPath_tr_eq_some_iff]
    exact ⟨hi₁, rfl, rfl⟩
  have h2 : (plaintextPath u₂).tr ⟨i, Nat.lt_succ_of_lt hi₂⟩ u₁[i] =
      some ⟨i + 1, Nat.succ_lt_succ hi₂⟩ := by
    have hEq : (fun (a b : Fin (u₁.length + 1)) (x : Bool) => (plaintextPath u₁).tr a x = some b) ≍
        (fun (a b : Fin (u₂.length + 1)) (x : Bool) => (plaintextPath u₂).tr a x = some b) :=
      (Sigma.mk.inj_iff.mp h).2
    have hstep : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
        {f₁ : Fin (n₁ + 1) → Fin (n₁ + 1) → Bool → Prop}
        {f₂ : Fin (n₂ + 1) → Fin (n₂ + 1) → Bool → Prop},
        f₁ ≍ f₂ → ∀ (i : ℕ) (h₁ : i < n₁) (h₂ : i < n₂) (x : Bool),
          f₁ ⟨i, Nat.lt_succ_of_lt h₁⟩ ⟨i + 1, Nat.succ_lt_succ h₁⟩ x →
          f₂ ⟨i, Nat.lt_succ_of_lt h₂⟩ ⟨i + 1, Nat.succ_lt_succ h₂⟩ x := by
      rintro n₁ _ rfl f₁ f₂ hf i h₁ _ x hx
      rw [eq_of_heq hf] at hx
      exact hx
    exact hstep hlen hEq i hi₁ hi₂ u₁[i] h1
  obtain ⟨_, hu, _⟩ := (plaintextPath_tr_eq_some_iff u₂ _ _ _).mp h2
  exact hu.symm

/-! ### Basic Encryption (`main.tex:154-162`) -/

/-- A ciphertext constructed by the Basic Encryption procedure (Steps 1–4, `main.tex:156-161`)
from a public key `A : PFA Q α` and binary plaintext `u : List Bool`. The state set is
`P = Fin (u.length + 1) × Q` (disjoint union of `|u| + 1` copies `Q_i` of `Q`), and the alphabet
is `α ⊕ Bool` (representing `Σ ∪ {0, 1}`). -/
structure BasicCiphertext {Q : Type u} {α : Type v} (A : PFA Q α) (u : List Bool) where
  /-- Step 2 (`enc:point2`): source state in copy `Q_i` for the `i`-th plaintext transition. -/
  msgSrc : Fin u.length → Q
  /-- Step 2 (`enc:point2`): target state in copy `Q_{i+1}` for the `i`-th plaintext transition. -/
  msgDst : Fin u.length → Q
  /-- Step 3 (`enc:point3`): completion map defining transitions for all `(p, a)` where `A.tr` is
  undefined. -/
  fill : Fin (u.length + 1) × Q → α → Fin (u.length + 1) × Q
  /-- Step 4 (`enc:point4`): intra-block `{0, 1}` transitions within each copy `Q_i`. -/
  noise : Fin (u.length + 1) → Q → Bool → Option Q
  /-- Well-definedness (determinism) of `ρ`: Step 4 does not overwrite Step 2 transitions. -/
  noise_disjoint : ∀ i : Fin u.length, noise i.castSucc (msgSrc i) u[i.val] = none

namespace BasicCiphertext

variable {Q : Type u} {α : Type v} {A : PFA Q α} {u : List Bool}

/-- Transition function `ρ` of the basic ciphertext automaton `B = (P, Σ ∪ {0, 1}, ρ)`
(`main.tex:156-161`). -/
@[expose]
def automaton [DecidableEq Q] (B : BasicCiphertext A u) :
    PFA (Fin (u.length + 1) × Q) (α ⊕ Bool) where
  tr
    | (i, q), .inl a =>
      match A.tr q a with
      | some q' => some (i, q')
      | none => some (B.fill (i, q) a)
    | (i, q), .inr x =>
      if h : i.val < u.length then
        if q = B.msgSrc ⟨i.val, h⟩ ∧ x = u[i.val] then
          some (⟨i.val + 1, Nat.succ_lt_succ h⟩, B.msgDst ⟨i.val, h⟩)
        else
          (B.noise i q x).map (i, ·)
      else
        (B.noise i q x).map (i, ·)

/-- Restriction of the ciphertext `B` obtained by removing `{0, 1}` letters
(`main.tex:165, 186`). -/
@[expose]
def sigmaRestriction (B : BasicCiphertext A u) : PFA (Fin (u.length + 1) × Q) α where
  tr p a :=
    match A.tr p.2 a with
    | some q' => some (p.1, q')
    | none => some (B.fill p a)

/-- Restriction of the ciphertext `B` obtained by removing `Σ` letters (`main.tex:169`). -/
@[expose]
def bitRestriction [DecidableEq Q] (B : BasicCiphertext A u) :
    PFA (Fin (u.length + 1) × Q) Bool where
  tr p x := B.automaton.tr p (.inr x)

@[simp]
theorem automaton_tr_inl [DecidableEq Q] (B : BasicCiphertext A u)
    (p : Fin (u.length + 1) × Q) (a : α) :
    B.automaton.tr p (.inl a) = B.sigmaRestriction.tr p a := rfl

@[simp]
theorem automaton_tr_inr [DecidableEq Q] (B : BasicCiphertext A u)
    (p : Fin (u.length + 1) × Q) (x : Bool) :
    B.automaton.tr p (.inr x) = B.bitRestriction.tr p x := rfl

/-! ### Fact 2 (`main.tex:163-166`, ) -/

/-- **Fact 2 (`fact:2`)**: After removing letters `x ∈ {0, 1}` from ciphertext `B`, every
transition over `Σ` is defined, yielding a total DFA (`Cslib.FLTS`). -/
theorem fact2_sigma_isTotal (B : BasicCiphertext A u) : B.sigmaRestriction.IsTotal := by
  intro p a
  cases htr : A.tr p.2 a <;> simp [sigmaRestriction, htr]

/-- The DFA (`Cslib.FLTS`) over `Σ` obtained by removing `{0, 1}` from `B`. -/
@[expose]
def sigmaDFA (B : BasicCiphertext A u) : FLTS (Fin (u.length + 1) × Q) α :=
  B.sigmaRestriction.toFLTS B.fact2_sigma_isTotal

/-! ### Lemma 1 (`main.tex:184-190`, ) -/

/-- Whenever `A.evalFrom q w = some r`, evaluating `w` in `B.sigmaRestriction` from `(i, q)`
stays inside copy `Q_i` and reaches `(i, r)` without invoking any Step-3 fill transitions. -/
theorem sigmaRestriction_evalFrom_of_evalFrom (B : BasicCiphertext A u)
    (i : Fin (u.length + 1)) {q r : Q} {w : List α} (hw : A.evalFrom q w = some r) :
    B.sigmaRestriction.evalFrom (i, q) w = some (i, r) := by
  induction w generalizing q with
  | nil =>
    simp only [PFA.evalFrom_nil, Option.some.injEq] at hw ⊢
    exact congrArg (i, ·) hw
  | cons a w ih =>
    rw [PFA.evalFrom_cons] at hw ⊢
    cases htr : A.tr q a with
    | none => simp [htr] at hw
    | some q' =>
      rw [htr, Option.bind_some] at hw
      have hstep : B.sigmaRestriction.tr (i, q) a = some (i, q') := by
        simp [sigmaRestriction, htr]
      rw [hstep, Option.bind_some]
      exact ih hw

/-- Every state `(i, q)` in copy `Q_i` maps to `(i, qbar)` under a carefully synchronizing word
`w` for `A`. -/
theorem lemma1_evalFrom (B : BasicCiphertext A u) {w : List α} {qbar : Q}
    (hw : A.IsCarefullySyncWordTo w qbar) (i : Fin (u.length + 1)) (q : Q) :
    B.sigmaRestriction.evalFrom (i, q) w = some (i, qbar) :=
  B.sigmaRestriction_evalFrom_of_evalFrom i (hw q)

/-- **Lemma 1 (`lemma:1`, `main.tex:184-190`)**: If `Q.w = {qbar}`, then after removing `{0, 1}`
from `B`, we have `P.w = {(0, qbar), ..., (|u|, qbar)}`. -/
theorem lemma1_basic_sync_image (B : BasicCiphertext A u) {w : List α} {qbar : Q}
    (hw : A.IsCarefullySyncWordTo w qbar) :
    B.sigmaRestriction.setAction Set.univ w =
      some {p | ∃ i : Fin (u.length + 1), p = (i, qbar)} := by
  rw [PFA.setAction_eq_some_iff]
  refine ⟨fun p _ => by rw [B.lemma1_evalFrom hw p.1 p.2]; rfl, ?_⟩
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(i, qbar), B.lemma1_evalFrom hw i qbar⟩
  · rintro ⟨r, hr⟩
    rw [B.lemma1_evalFrom hw r.1 r.2] at hr
    exact ⟨r.1, (Option.some.inj hr).symm⟩

/-- Exact fiber characterization for Lemma 2: state `p` maps to `(i, qbar)` under `w` if and only
if `p` belongs to block `Q_i` (`p.1 = i`). -/
theorem lemma1_fiber_iff (B : BasicCiphertext A u) {w : List α} {qbar : Q}
    (hw : A.IsCarefullySyncWordTo w qbar) (p : Fin (u.length + 1) × Q)
    (i : Fin (u.length + 1)) :
    B.sigmaRestriction.evalFrom p w = some (i, qbar) ↔ p.1 = i := by
  rw [B.lemma1_evalFrom hw p.1 p.2]
  simp

/-- Two states lie in the same copy `Q_i` if and only if they have the same image under `w`. -/
theorem lemma1_same_block_iff (B : BasicCiphertext A u) {w : List α} {qbar : Q}
    (hw : A.IsCarefullySyncWordTo w qbar) (p₁ p₂ : Fin (u.length + 1) × Q) :
    B.sigmaRestriction.evalFrom p₁ w = B.sigmaRestriction.evalFrom p₂ w ↔ p₁.1 = p₂.1 := by
  rw [B.lemma1_evalFrom hw p₁.1 p₁.2, B.lemma1_evalFrom hw p₂.1 p₂.2]
  simp

/-! ### Basic Decryption Correctness (`main.tex:200-206`) -/

/-- Decrypted `{0, 1}`-transition relation on synchronizing representatives (`main.tex:204`):
there is a decrypted `x`-transition from `r₁` to `r₂` if and only if `r₁ ≠ r₂` and some states
`p₁, p₂` in the fibers of `r₁, r₂` under `w` are joined by `x` in `B`. -/
def decryptedEdge [DecidableEq Q] (B : BasicCiphertext A u) (w : List α)
    (r₁ r₂ : Fin (u.length + 1) × Q) (x : Bool) : Prop :=
  r₁ ≠ r₂ ∧ ∃ p₁ p₂ : Fin (u.length + 1) × Q,
    B.sigmaRestriction.evalFrom p₁ w = some r₁ ∧
    B.sigmaRestriction.evalFrom p₂ w = some r₂ ∧
    B.bitRestriction.tr p₁ x = some p₂

/-- **Basic Decryption Correctness (`main.tex:200-206`)**: Applying Steps 1–3 of Basic Decryption
to `B` with private key `w` recovers the exact plaintext path graph `plaintextPath u` on the
synchronizing representatives `{(i, qbar)}`. -/
theorem basicDecrypt_recovers_plaintextPath [DecidableEq Q] (B : BasicCiphertext A u)
    {w : List α} {qbar : Q} (hw : A.IsCarefullySyncWordTo w qbar)
    (i j : Fin (u.length + 1)) (x : Bool) :
    B.decryptedEdge w (i, qbar) (j, qbar) x ↔ (plaintextPath u).tr i x = some j := by
  rw [plaintextPath_tr_eq_some_iff]
  unfold decryptedEdge
  constructor
  · rintro ⟨hne, p₁, p₂, hp₁, hp₂, htr⟩
    have hi : p₁.1 = i := (B.lemma1_fiber_iff hw p₁ i).mp hp₁
    have hj : p₂.1 = j := (B.lemma1_fiber_iff hw p₂ j).mp hp₂
    have hij : i ≠ j := fun h => hne (by simp [h])
    change B.automaton.tr (p₁.1, p₁.2) (.inr x) = some p₂ at htr
    simp only [automaton] at htr
    split_ifs at htr with hlt hmatch
    · simp only [Option.some.injEq] at htr
      have hp2fst : p₂.1 = ⟨p₁.1.val + 1, Nat.succ_lt_succ hlt⟩ := congrArg Prod.fst htr.symm
      refine ⟨hi ▸ hlt, ?_, ?_⟩
      · simpa [hi] using hmatch.2.symm
      · rw [← hj, hp2fst]
        simp [hi]
    · cases hopt : B.noise p₁.1 p₁.2 x with
      | none => simp [hopt] at htr
      | some q' =>
        simp only [hopt, Option.map_some, Option.some.injEq] at htr
        have hp2fst : p₂.1 = p₁.1 := (congrArg Prod.fst htr).symm
        exact (hij (by rw [← hi, ← hp2fst, hj])).elim
    · cases hopt : B.noise p₁.1 p₁.2 x with
      | none => simp [hopt] at htr
      | some q' =>
        simp only [hopt, Option.map_some, Option.some.injEq] at htr
        have hp2fst : p₂.1 = p₁.1 := (congrArg Prod.fst htr).symm
        exact (hij (by rw [← hi, ← hp2fst, hj])).elim
  · rintro ⟨hlt, hux, hjval⟩
    have hne : (i, qbar) ≠ (j, qbar) := by
      intro h
      have h1 : i = j := congrArg Prod.fst h
      have h2 : i.val = j.val := congrArg Fin.val h1
      omega
    refine ⟨hne, (i, B.msgSrc ⟨i.val, hlt⟩), (j, B.msgDst ⟨i.val, hlt⟩),
      B.lemma1_evalFrom hw i _, B.lemma1_evalFrom hw j _, ?_⟩
    change B.automaton.tr (i, B.msgSrc ⟨i.val, hlt⟩) (.inr x) = some (j, B.msgDst ⟨i.val, hlt⟩)
    simp only [automaton, hlt, ↓reduceDIte, hux, and_self, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, and_true]
    exact Fin.ext hjval.symm

end BasicCiphertext

/-! ### Fact 3 (`main.tex:168-170`): Counterexample and Sharp Repair -/

/-- Directed edge relation of a `{0, 1}`-labeled digraph (`PFA V Bool`). -/
def HasBitEdge {V : Type u} (G : PFA V Bool) (x y : V) : Prop :=
  ∃ b : Bool, G.tr x b = some y

/-- A directed path of length `l.length - 1` (number of edges) in a `{0, 1}`-labeled digraph. -/
def IsBitPath {V : Type u} (G : PFA V Bool) (l : List V) : Prop :=
  l ≠ [] ∧ l.IsChain (HasBitEdge G)

/-- Source-target disjointness: no vertex has both an incoming and an outgoing `{0, 1}`-edge. -/
def BitSourceTargetDisjoint {V : Type u} (G : PFA V Bool) : Prop :=
  ∀ x y z : V, HasBitEdge G x y → ¬ HasBitEdge G y z

/-- **Fact 3 (sharp repair, upper bound)**: If the source and target vertices of `{0, 1}`
transitions are disjoint, every directed path in the `{0, 1}`-digraph has length at most `1`. -/
theorem fact3_repaired_le_one {V : Type u} {G : PFA V Bool}
    (hdisj : BitSourceTargetDisjoint G) {l : List V} (hp : IsBitPath G l) :
    l.length - 1 ≤ 1 := by
  cases l with
  | nil => exact (hp.1 rfl).elim
  | cons v₀ rest =>
    cases rest with
    | nil => simp
    | cons v₁ rest' =>
      cases rest' with
      | nil => simp
      | cons v₂ rest'' =>
        have hch := hp.2
        rw [List.isChain_cons_cons] at hch
        have hch2 := hch.2
        rw [List.isChain_cons_cons] at hch2
        exact (hdisj v₀ v₁ v₂ hch.1 hch2.1).elim

/-- **Fact 3 (sharp repair, exact longest path length 1)**: Under source-target disjointness and
at least one `{0, 1}`-edge (e.g., nonempty plaintext `u ≠ []`), every directed path has length at
most `1` and there exists a directed path of length `1`. -/
theorem fact3_repaired_eq_one {Q : Type u} {α : Type v} [DecidableEq Q]
    {A : PFA Q α} {u : List Bool} (B : BasicCiphertext A u)
    (hu : u ≠ []) (hdisj : BitSourceTargetDisjoint B.bitRestriction) :
    (∀ l, IsBitPath B.bitRestriction l → l.length - 1 ≤ 1) ∧
      ∃ l, IsBitPath B.bitRestriction l ∧ l.length - 1 = 1 := by
  refine ⟨fun l hl => fact3_repaired_le_one hdisj hl, ?_⟩
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
  let v₀ : Fin (u.length + 1) × Q := (⟨0, Nat.zero_lt_succ _⟩, B.msgSrc ⟨0, hpos⟩)
  let v₁ : Fin (u.length + 1) × Q := (⟨1, Nat.succ_lt_succ hpos⟩, B.msgDst ⟨0, hpos⟩)
  refine ⟨[v₀, v₁], ⟨by simp, ?_⟩, rfl⟩
  rw [List.isChain_cons_cons]
  refine ⟨⟨u[0], ?_⟩, List.IsChain.singleton v₁⟩
  change B.automaton.tr v₀ (.inr u[0]) = some v₁
  simp [BasicCiphertext.automaton, v₀, v₁, hpos]

/-! ### Concrete Non-Degenerate Public Key and Fact 3 Counterexamples -/

/-- A concrete non-degenerate 3-state binary PFA over `Letter = {a, b}` where `a` is defined on
all states, `b` is undefined at state `0`, and `w = [a, b]` carefully synchronizes `A` to `2`. -/
@[expose]
def samplePublicKey : PFA (Fin 3) Letter where
  tr
    | ⟨0, _⟩, .a => some ⟨1, by decide⟩
    | ⟨1, _⟩, .a => some ⟨1, by decide⟩
    | ⟨2, _⟩, .a => some ⟨2, by decide⟩
    | ⟨0, _⟩, .b => none
    | ⟨1, _⟩, .b => some ⟨2, by decide⟩
    | ⟨2, _⟩, .b => some ⟨2, by decide⟩

/-- Standing assumption (`main.tex:149`): letter `a` is total on `samplePublicKey`. -/
theorem samplePublicKey_tr_0_a :
    samplePublicKey.tr ⟨0, by decide⟩ .a = some ⟨1, by decide⟩ := rfl

theorem samplePublicKey_tr_0_b :
    samplePublicKey.tr ⟨0, by decide⟩ .b = none := rfl

theorem samplePublicKey_total_a : samplePublicKey.IsTotalOnLetter .a := by
  intro q; fin_cases q <;> rfl

/-- Letter `b` is not total on `samplePublicKey` (`δ(0, b)` is undefined). -/
theorem samplePublicKey_not_total_b : ¬ samplePublicKey.IsTotalOnLetter .b := by
  intro h
  have := h 0
  simp [samplePublicKey] at this

/-- `[.a, .b]` carefully synchronizes `samplePublicKey` to state `2`. -/
theorem samplePublicKey_sync :
    samplePublicKey.IsCarefullySyncWordTo [.a, .b] ⟨2, by decide⟩ := by
  intro q
  fin_cases q <;> rfl

/-- **Disproof of literal Fact 3 (`main.tex:168-170`)**: Under the literal Basic Encryption rules
(Steps 1–4) on `samplePublicKey` and plaintext `u = [false, true]` (even with zero Step-4 noise
edges), choosing `msgDst 0 = msgSrc 1` produces a valid ciphertext whose `{0, 1}`-digraph
contains a directed path of length `2`. -/
theorem fact3_counterexample_path_length_two :
    ∃ (B : BasicCiphertext samplePublicKey [false, true]) (l : List (Fin 3 × Fin 3)),
      IsBitPath B.bitRestriction l ∧ l.length - 1 = 2 := by
  let B : BasicCiphertext samplePublicKey [false, true] :=
    { msgSrc := fun _ => ⟨0, by decide⟩
      msgDst := fun _ => ⟨0, by decide⟩
      fill := fun p _ => p
      noise := fun _ _ _ => none
      noise_disjoint := fun _ => rfl }
  refine ⟨B, [(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩),
    (⟨2, by decide⟩, ⟨0, by decide⟩)], ⟨by simp, ?_⟩, rfl⟩
  rw [List.isChain_cons_cons, List.isChain_cons_cons]
  refine ⟨⟨false, ?_⟩, ⟨true, ?_⟩, List.IsChain.singleton _⟩
  · rfl
  · rfl

/-- **Disproof of literal Fact 3 on empty plaintext (`main.tex:168-170`)**: When `u = []` and no
Step-4 noise edges are added, every directed path in the `{0, 1}`-digraph has length `0`. -/
theorem fact3_counterexample_empty :
    ∃ (B : BasicCiphertext samplePublicKey []),
      ∀ l : List (Fin 1 × Fin 3), IsBitPath B.bitRestriction l → l.length - 1 = 0 := by
  let B : BasicCiphertext samplePublicKey [] :=
    { msgSrc := fun i => Fin.elim0 i
      msgDst := fun i => Fin.elim0 i
      fill := fun p _ => p
      noise := fun _ _ _ => none
      noise_disjoint := fun i => Fin.elim0 i }
  refine ⟨B, fun l hl => ?_⟩
  cases l with
  | nil => exact (hl.1 rfl).elim
  | cons v₀ rest =>
    cases rest with
    | nil => rfl
    | cons v₁ rest' =>
      have hch := hl.2
      rw [List.isChain_cons_cons] at hch
      obtain ⟨b, hb⟩ := hch.1
      simp [BasicCiphertext.bitRestriction, BasicCiphertext.automaton, B] at hb

/-- Joint non-vacuity witness for Basic Encryption, Fact 2, repaired Fact 3, Lemma 1, and Basic
Decryption on a non-degenerate 3-state public key with plaintext `[false, true]` and non-trivial
Step-3 fill and Step-4 intra-block noise transitions. -/
theorem basicCrypto_nonvacuity_witness :
    ∃ (B : BasicCiphertext samplePublicKey [false, true]),
      B.sigmaRestriction.IsTotal ∧
      BitSourceTargetDisjoint B.bitRestriction ∧
      B.sigmaRestriction.setAction Set.univ [.a, .b] =
        some {p | ∃ i : Fin 3, p = (i, ⟨2, by decide⟩)} ∧
      (∀ i j x, B.decryptedEdge [.a, .b] (i, ⟨2, by decide⟩) (j, ⟨2, by decide⟩) x ↔
        (plaintextPath [false, true]).tr i x = some j) := by
  let B : BasicCiphertext samplePublicKey [false, true] :=
    { msgSrc := fun _ => ⟨0, by decide⟩
      msgDst := fun _ => ⟨1, by decide⟩
      fill := fun _ _ => (⟨1, by decide⟩, ⟨2, by decide⟩)
      noise := fun _ q x =>
        if q = ⟨2, by decide⟩ ∧ x = false then some ⟨1, by decide⟩ else none
      noise_disjoint := fun i => by fin_cases i <;> decide }
  refine ⟨B, B.fact2_sigma_isTotal, ?_, B.lemma1_basic_sync_image samplePublicKey_sync,
    fun i j x => B.basicDecrypt_recovers_plaintextPath samplePublicKey_sync i j x⟩
  intro x y z hxy hyz
  obtain ⟨bx, hbx⟩ := hxy
  obtain ⟨by_, hby⟩ := hyz
  have hy_q : y.2 = ⟨1, by decide⟩ := by
    rcases x with ⟨ix, qx⟩
    rcases y with ⟨iy, qy⟩
    fin_cases ix <;> fin_cases qx <;> fin_cases bx <;>
      dsimp [BasicCiphertext.bitRestriction, BasicCiphertext.automaton, B] at hbx <;>
      cases hbx <;> rfl
  rcases y with ⟨iy, qy⟩
  change qy = ⟨1, by decide⟩ at hy_q
  subst hy_q
  fin_cases iy <;> fin_cases by_ <;>
    dsimp [BasicCiphertext.bitRestriction, BasicCiphertext.automaton, B] at hby <;>
    cases hby

end Papers.arxiv_2302_01225
