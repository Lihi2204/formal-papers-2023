module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02749.FinCFGBarHillel
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List

/-!
# Section 3 (Part 4): Algorithmic Decidability of `dnreg_G(n) ≤ c`

Formalization of Theorem `egal_constanta` (`main.tex:219-221`) from Section 3 of Victor Mitrana
and Mihaela Păun, *"On the Degree of Extension of Some Models Defining Non-Regular Languages"*
(`arXiv:2309.02749`): given a context-free grammar `G` and `c : ℕ`, it is algorithmically decidable
whether `dnreg_G(n) ≤ c` for all `n`.

We construct an effective `FinENFA` (`boundedStackENFA G c`) accepting `L(G, ≤ c)` by simulating
leftmost derivations with at most `c` non-regular rule applications on a bounded sentential stack
of height at most `1 + (c + 1) * R`, determinize and complement it via `FinAutomata`, intersect
with `G` by effective Bar-Hillel, and test non-emptiness via `finCFGNonempty`.

## Main definitions

* `Papers.arxiv_2309_02749.boundedStackENFA`: effective `FinENFA` accepting `L(G, ≤ c)`.
* `Papers.arxiv_2309_02749.decDnregLe`: primitive recursive decision procedure for
  `∀ n, dnregGrammar G.toCFG n ≤ c`.

## Main results

* `boundedStackENFA_accepts`: `(boundedStackENFA G c).toENFA.accepts = langBoundedDnreg G.toCFG c`.
* `FinCFG.primrecPred_dnreg_le`, `FinCFG.computablePred_dnreg_le` (Theorem `egal_constanta`,
  `main.tex:219-221`): `∀ n, dnregGrammar G.toCFG n ≤ c` is primitive recursive and hence
  algorithmically decidable.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Bounded-stack `FinENFA` for `L(G, ≤ c)` -/

private def isRightLinearRaw : List (Bool × ℕ) → Bool
  | [] => true
  | [(true, _)] => true
  | (false, _) :: rest => isRightLinearRaw rest
  | (true, _) :: _ :: _ => false

private lemma isRightLinearRaw_encodeSym_iff {numT numNT : ℕ}
    (l : List (Symbol (Fin numT) (Fin (numNT + 1)))) :
    isRightLinearRaw (l.map FinCFG.encodeSym) = true ↔
      (∃ w : List (Fin numT), l = w.map Symbol.terminal) ∨
      (∃ (w : List (Fin numT)) (B : Fin (numNT + 1)),
        l = w.map Symbol.terminal ++ [Symbol.nonterminal B]) := by
  induction l with
  | nil => exact ⟨fun _ ↦ Or.inl ⟨[], rfl⟩, fun _ ↦ rfl⟩
  | cons s rest ih =>
    cases s with
    | terminal a =>
      simp only [List.map_cons, FinCFG.encodeSym_terminal, isRightLinearRaw, ih]
      constructor
      · rintro (⟨w, rfl⟩ | ⟨w, B, rfl⟩)
        · exact Or.inl ⟨a :: w, rfl⟩
        · exact Or.inr ⟨a :: w, B, rfl⟩
      · rintro (⟨w, hw⟩ | ⟨w, B, hw⟩)
        · cases w with
          | nil => simp at hw
          | cons b ws => simp only [List.map_cons, List.cons.injEq] at hw; exact Or.inl ⟨ws, hw.2⟩
        · cases w with
          | nil => simp at hw
          | cons b ws =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at hw
            exact Or.inr ⟨ws, B, hw.2⟩
    | nonterminal A =>
      cases rest with
      | nil => exact ⟨fun _ ↦ Or.inr ⟨[], A, rfl⟩, fun _ ↦ rfl⟩
      | cons s₂ rest₂ =>
        simp only [List.map_cons, FinCFG.encodeSym_nonterminal, isRightLinearRaw,
          Bool.false_eq_true, false_iff]
        rintro (⟨w, hw⟩ | ⟨w, B, hw⟩)
        · cases w <;> simp at hw
        · cases w <;> simp at hw

private lemma isRightLinearRaw_eq_true_iff {numT numNT : ℕ}
    (r : ContextFreeRule (Fin numT) (Fin (numNT + 1))) :
    isRightLinearRaw (FinCFG.encodeRule r).2 = true ↔ IsRegularRule r := by
  simp only [FinCFG.encodeRule_eq, isRightLinearRaw_encodeSym_iff]
  exact (isRegularRule_iff r).symm

/-- Strict upper bound `1 + max |rhs|` on right-hand side lengths in a `FinCFG`. -/
def cfgMaxRhs (G : FinCFG) : ℕ :=
  1 + G.rules.foldl (fun acc r ↦ max acc r.2.length) 0

private lemma cfgMaxRhs_pos (G : FinCFG) : 0 < cfgMaxRhs G := by
  unfold cfgMaxRhs; omega

private lemma length_le_cfgMaxRhs (G : FinCFG) {r : ℕ × List (Bool × ℕ)} (hr : r ∈ G.rules) :
    r.2.length ≤ cfgMaxRhs G := by
  unfold cfgMaxRhs
  have hfold : ∀ (l : List (ℕ × List (Bool × ℕ))) (acc : ℕ),
      acc ≤ l.foldl (fun a x ↦ max a x.2.length) acc ∧
      ∀ x ∈ l, x.2.length ≤ l.foldl (fun a x ↦ max a x.2.length) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ by cases h⟩
    | cons y rest ih =>
      intro acc
      rcases ih (max acc y.2.length) with ⟨h1, h2⟩
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hx'
  have hle := (hfold G.rules 0).2 r hr
  omega

/-- Stack-length capacity `1 + (c + 1) * cfgMaxRhs G` for the bounded-stack NFA. -/
@[expose] def bsCap (G : FinCFG) (c : ℕ) : ℕ :=
  1 + (c + 1) * cfgMaxRhs G

/-- Integer code for a raw CFG symbol in `boundedStackENFA`. -/
def bsEncSym (numT : ℕ) (s : Bool × ℕ) : ℕ :=
  if s.1 then numT + s.2 else s.2

/-- Radix integer code for a raw sentential stack in `boundedStackENFA`. -/
def bsEncStack (numT numNT : ℕ) : List (Bool × ℕ) → ℕ
  | [] => 0
  | s :: rest => (bsEncSym numT s + 1) + (numT + numNT + 2) * bsEncStack numT numNT rest

/-- Integer state code pairing non-regular step count `k ≤ c` with stack `γ`. -/
@[expose] def bsEncState (c numT numNT k : ℕ) (γ : List (Bool × ℕ)) : ℕ :=
  k + (c + 1) * bsEncStack numT numNT γ

private lemma bsEncSym_lt {numT numNT : ℕ} {s : Bool × ℕ}
    (hs : FinCFG.validSym numT numNT s = true) :
    bsEncSym numT s < numT + numNT + 1 := by
  cases s with
  | mk b x =>
    cases b with
    | false =>
      simp only [FinCFG.validSym_eq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hs
      simp only [bsEncSym, Bool.false_eq_true, ↓reduceIte]; omega
    | true =>
      simp only [FinCFG.validSym_eq, ↓reduceIte, decide_eq_true_eq] at hs
      simp only [bsEncSym, ↓reduceIte]; omega

private lemma bsEncSym_inj {numT numNT : ℕ} {s₁ s₂ : Bool × ℕ}
    (h1 : FinCFG.validSym numT numNT s₁ = true) (h2 : FinCFG.validSym numT numNT s₂ = true)
    (heq : bsEncSym numT s₁ = bsEncSym numT s₂) : s₁ = s₂ := by
  cases s₁ with
  | mk b₁ x₁ =>
    cases s₂ with
    | mk b₂ x₂ =>
      cases b₁ <;> cases b₂ <;>
        simp only [FinCFG.validSym_eq, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true_eq] at h1 h2 <;>
        simp only [bsEncSym, Bool.false_eq_true, ↓reduceIte] at heq
      · exact Prod.ext rfl heq
      · omega
      · omega
      · exact Prod.ext rfl (by omega)

private lemma bsEncStack_lt {numT numNT : ℕ} (γ : List (Bool × ℕ))
    (hγ : ∀ s ∈ γ, FinCFG.validSym numT numNT s = true) :
    bsEncStack numT numNT γ < (numT + numNT + 2) ^ γ.length := by
  induction γ with
  | nil => simp [bsEncStack]
  | cons s rest ih =>
    have hs := bsEncSym_lt (hγ s List.mem_cons_self)
    have hrest := ih (fun x hx ↦ hγ x (List.mem_cons_of_mem _ hx))
    set B := numT + numNT + 2
    simp only [bsEncStack, List.length_cons, pow_succ']
    calc (bsEncSym numT s + 1) + B * bsEncStack numT numNT rest
        < B + B * bsEncStack numT numNT rest := Nat.add_lt_add_right (by omega) _
      _ = B * (bsEncStack numT numNT rest + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ B * B ^ rest.length := Nat.mul_le_mul_left B hrest

private lemma bsEncStack_inj {numT numNT : ℕ} {γ₁ γ₂ : List (Bool × ℕ)}
    (h1 : ∀ s ∈ γ₁, FinCFG.validSym numT numNT s = true)
    (h2 : ∀ s ∈ γ₂, FinCFG.validSym numT numNT s = true)
    (heq : bsEncStack numT numNT γ₁ = bsEncStack numT numNT γ₂) : γ₁ = γ₂ := by
  induction γ₁ generalizing γ₂ with
  | nil =>
    cases γ₂ with
    | nil => rfl
    | cons s₂ r₂ => simp only [bsEncStack] at heq; omega
  | cons s₁ r₁ ih =>
    cases γ₂ with
    | nil => simp only [bsEncStack] at heq; omega
    | cons s₂ r₂ =>
      simp only [bsEncStack] at heq
      set B := numT + numNT + 2
      have hB : 0 < B := by omega
      have hs1 := bsEncSym_lt (h1 s₁ List.mem_cons_self)
      have hs2 := bsEncSym_lt (h2 s₂ List.mem_cons_self)
      have hmod := congrArg (· % B) heq
      simp only [Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (show bsEncSym numT s₁ + 1 < B by omega),
        Nat.mod_eq_of_lt (show bsEncSym numT s₂ + 1 < B by omega)] at hmod
      have hsym : s₁ = s₂ := bsEncSym_inj (h1 s₁ List.mem_cons_self) (h2 s₂ List.mem_cons_self)
        (by omega)
      subst hsym
      have hrest : bsEncStack numT numNT r₁ = bsEncStack numT numNT r₂ :=
        Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel heq)
      rw [ih (fun x hx ↦ h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ h2 x (List.mem_cons_of_mem _ hx)) hrest]

private lemma bsEncState_lt (G : FinCFG) (c : ℕ) {k : ℕ} {γ : List (Bool × ℕ)}
    (hk : k ≤ c) (hlen : γ.length ≤ bsCap G c)
    (hγ : ∀ s ∈ γ, FinCFG.validSym G.numT G.numNT s = true) :
    bsEncState c G.numT G.numNT k γ < (c + 1) * (G.numT + G.numNT + 2) ^ (bsCap G c + 1) := by
  unfold bsEncState
  have hst := bsEncStack_lt γ hγ
  have hpow : (G.numT + G.numNT + 2) ^ γ.length ≤ (G.numT + G.numNT + 2) ^ (bsCap G c + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hst' : bsEncStack G.numT G.numNT γ + 1 ≤ (G.numT + G.numNT + 2) ^ (bsCap G c + 1) := by
    omega
  calc k + (c + 1) * bsEncStack G.numT G.numNT γ
      < (c + 1) + (c + 1) * bsEncStack G.numT G.numNT γ := Nat.add_lt_add_right (by omega) _
    _ = (c + 1) * (bsEncStack G.numT G.numNT γ + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ (c + 1) * (G.numT + G.numNT + 2) ^ (bsCap G c + 1) := Nat.mul_le_mul_left (c + 1) hst'

private lemma bsEncState_inj {c numT numNT k₁ k₂ : ℕ} {γ₁ γ₂ : List (Bool × ℕ)}
    (hk₁ : k₁ ≤ c) (hk₂ : k₂ ≤ c)
    (h1 : ∀ s ∈ γ₁, FinCFG.validSym numT numNT s = true)
    (h2 : ∀ s ∈ γ₂, FinCFG.validSym numT numNT s = true)
    (heq : bsEncState c numT numNT k₁ γ₁ = bsEncState c numT numNT k₂ γ₂) :
    k₁ = k₂ ∧ γ₁ = γ₂ := by
  unfold bsEncState at heq
  have hk : k₁ = k₂ := by
    have := congrArg (· % (c + 1)) heq
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show k₁ < c + 1 by omega),
      Nat.mod_eq_of_lt (show k₂ < c + 1 by omega)] using this
  subst hk
  have hst : bsEncStack numT numNT γ₁ = bsEncStack numT numNT γ₂ :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos c) (Nat.add_left_cancel heq)
  exact ⟨rfl, bsEncStack_inj h1 h2 hst⟩

private def bsAllSyms (numT numNT : ℕ) : List (Bool × ℕ) :=
  (List.range numT).map (fun a ↦ (false, a)) ++ (List.range (numNT + 1)).map (fun A ↦ (true, A))

private lemma mem_bsAllSyms_iff (numT numNT : ℕ) (s : Bool × ℕ) :
    s ∈ bsAllSyms numT numNT ↔ FinCFG.validSym numT numNT s = true := by
  cases s with
  | mk b x =>
    cases b <;> simp [bsAllSyms, FinCFG.validSym_eq]

private def bsAllStacks (numT numNT B : ℕ) : List (List (Bool × ℕ)) :=
  (List.range (B + 1)).flatMap fun len ↦ (List.replicate len (bsAllSyms numT numNT)).sections

private lemma mem_bsAllStacks_iff (numT numNT B : ℕ) (γ : List (Bool × ℕ)) :
    γ ∈ bsAllStacks numT numNT B ↔
      γ.length ≤ B ∧ ∀ s ∈ γ, FinCFG.validSym numT numNT s = true := by
  simp only [bsAllStacks, List.mem_flatMap, List.mem_range, List.mem_sections,
    List.forall₂_iff_get, List.length_replicate]
  constructor
  · rintro ⟨len, hlen, hγlen, hget⟩
    refine ⟨by omega, fun s hs ↦ ?_⟩
    rcases List.mem_iff_getElem.mp hs with ⟨i, hi, rfl⟩
    have hmem := hget i hi (by omega)
    simp only [List.get_eq_getElem, List.getElem_replicate, mem_bsAllSyms_iff] at hmem
    exact hmem
  · rintro ⟨hlen, hval⟩
    refine ⟨γ.length, by omega, rfl, fun i hi₁ _ ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_replicate, mem_bsAllSyms_iff]
    exact hval γ[i] (List.getElem_mem hi₁)

/-- Epsilon edges of `boundedStackENFA G c`. -/
def boundedStackENFAEps (G : FinCFG) (c : ℕ) : List (ℕ × ℕ) :=
  let B := bsCap G c
  (List.range (c + 1)).flatMap fun k ↦
    (bsAllStacks G.numT G.numNT B).flatMap fun γ ↦
      match γ with
      | (true, A) :: rest =>
        G.rules.flatMap fun r ↦
          if FinCFG.validRule G.numT G.numNT r && decide (r.1 = A) &&
              decide (r.2.length + rest.length ≤ B) then
            if isRightLinearRaw r.2 then
              [(bsEncState c G.numT G.numNT k γ, bsEncState c G.numT G.numNT k (r.2 ++ rest))]
            else if k < c then
              [(bsEncState c G.numT G.numNT k γ,
                bsEncState c G.numT G.numNT (k + 1) (r.2 ++ rest))]
            else []
          else []
      | _ => []

/-- Character-labeled edges of `boundedStackENFA G c`. -/
def boundedStackENFAChar (G : FinCFG) (c : ℕ) : List (ℕ × ℕ × ℕ) :=
  let B := bsCap G c
  (List.range (c + 1)).flatMap fun k ↦
    (bsAllStacks G.numT G.numNT B).flatMap fun γ ↦
      match γ with
      | (false, a) :: rest =>
        [(bsEncState c G.numT G.numNT k γ, a, bsEncState c G.numT G.numNT k rest)]
      | _ => []

/-- Effective `FinENFA` simulating leftmost derivations of `G.toCFG` with at most `c` non-regular
rule applications (`L(G, ≤ c)`). -/
abbrev boundedStackENFA (G : FinCFG) (c : ℕ) : FinENFA where
  numStates := (c + 1) * (G.numT + G.numNT + 2) ^ (bsCap G c + 1)
  numAlpha := G.numT
  starts := [bsEncState c G.numT G.numNT 0 [(true, G.initial % (G.numNT + 1))]]
  accepts := (List.range (c + 1)).map fun k ↦ bsEncState c G.numT G.numNT k []
  epsEdges := boundedStackENFAEps G c
  charEdges := boundedStackENFAChar G c

private lemma encodeSym_valid (G : FinCFG) (s : Symbol (Fin G.numT) (Fin (G.numNT + 1))) :
    FinCFG.validSym G.numT G.numNT (FinCFG.encodeSym s) = true := by
  cases s with
  | terminal a => simp [FinCFG.validSym_eq, FinCFG.encodeSym_terminal, a.isLt]
  | nonterminal A => simp [FinCFG.validSym_eq, FinCFG.encodeSym_nonterminal, A.isLt]

private lemma map_encodeSym_valid (G : FinCFG)
    (l : List (Symbol (Fin G.numT) (Fin (G.numNT + 1)))) :
    ∀ s ∈ l.map FinCFG.encodeSym, FinCFG.validSym G.numT G.numNT s = true := by
  intro s hs; rcases List.mem_map.mp hs with ⟨x, _, rfl⟩; exact encodeSym_valid G x

private lemma exists_map_encodeSym_of_valid (G : FinCFG) (γ : List (Bool × ℕ))
    (hγ : ∀ s ∈ γ, FinCFG.validSym G.numT G.numNT s = true) :
    ∃ l : List (Symbol (Fin G.numT) (Fin (G.numNT + 1))), γ = l.map FinCFG.encodeSym := by
  induction γ with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
    rcases ih (fun q hq ↦ hγ q (List.mem_cons_of_mem _ hq)) with ⟨l, rfl⟩
    cases p with
    | mk b x =>
      have hp := hγ (b, x) List.mem_cons_self
      cases b with
      | false =>
        simp only [FinCFG.validSym_eq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hp
        exact ⟨Symbol.terminal ⟨x, hp⟩ :: l, rfl⟩
      | true =>
        simp only [FinCFG.validSym_eq, ↓reduceIte, decide_eq_true_eq] at hp
        exact ⟨Symbol.nonterminal ⟨x, hp⟩ :: l, rfl⟩

private def bsTermPrefix {T N : Type*} : List (Symbol T N) → List T
  | .terminal a :: rest => a :: bsTermPrefix rest
  | _ => []

private def bsEndNT {T N : Type*} : List (Symbol T N) → Option N
  | [.nonterminal B] => some B
  | .terminal _ :: rest => bsEndNT rest
  | _ => none

private lemma bsRegDecomp {T N : Type*} {r : ContextFreeRule T N} (h : IsRegularRule r) :
    (bsEndNT r.output = none ∧ r.output = (bsTermPrefix r.output).map Symbol.terminal) ∨
    (∃ B : N, bsEndNT r.output = some B ∧
      r.output = (bsTermPrefix r.output).map Symbol.terminal ++ [Symbol.nonterminal B]) := by
  have h1 : ∀ w : List T, bsTermPrefix (N := N) (w.map Symbol.terminal) = w ∧
      bsEndNT (N := N) (w.map Symbol.terminal) = none := by
    intro w; induction w with
    | nil => simp [bsTermPrefix, bsEndNT]
    | cons a ws ih => simp [bsTermPrefix, bsEndNT, ih.1, ih.2]
  have h2 : ∀ (w : List T) (B : N),
      bsTermPrefix (w.map Symbol.terminal ++ [Symbol.nonterminal B]) = w ∧
      bsEndNT (w.map Symbol.terminal ++ [Symbol.nonterminal B]) = some B := by
    intro w B; induction w with
    | nil => simp [bsTermPrefix, bsEndNT]
    | cons a ws ih => simp [bsTermPrefix, bsEndNT, ih.1, ih.2]
  rcases (isRegularRule_iff r).mp h with ⟨w, hw⟩ | ⟨w, B, hw⟩
  · left; rw [hw, (h1 w).1, (h1 w).2]; exact ⟨rfl, rfl⟩
  · right; rw [hw, (h2 w B).1, (h2 w B).2]; exact ⟨B, rfl, rfl⟩

private lemma parseForest_cast_props {T : Type*} {G : ContextFreeGrammar T}
    {xs ys : List (Symbol T G.NT)} (h : xs = ys) (ch : ParseForest G xs) :
    (h ▸ ch).yield = ch.yield ∧ (h ▸ ch).nonregCount = ch.nonregCount ∧
      (h ▸ ch).size = ch.size := by
  subst h; exact ⟨rfl, rfl, rfl⟩

/-- `boundedStackENFA G c` accepts the exact bounded-non-regularity language `L(G.toCFG, ≤ c)`. -/
theorem boundedStackENFA_accepts (G : FinCFG) (c : ℕ) :
    (boundedStackENFA G c).toENFA.accepts = langBoundedDnreg G.toCFG c := by
  let E := boundedStackENFA G c
  let encS : Symbol (Fin G.numT) G.toCFG.NT → Bool × ℕ
    | .terminal a => (false, a.val)
    | .nonterminal A => (true, A.val)
  have henc_val : ∀ l : List (Symbol (Fin G.numT) G.toCFG.NT),
      ∀ s ∈ l.map encS, FinCFG.validSym G.numT G.numNT s = true := by
    intro l s hs
    rcases List.mem_map.mp hs with ⟨sym, _, rfl⟩
    cases sym with
    | terminal a => exact decide_eq_true a.isLt
    | nonterminal A => exact decide_eq_true A.isLt
  have henc_rule : ∀ r : ContextFreeRule (Fin G.numT) G.toCFG.NT,
      (FinCFG.encodeRule r).2 = r.output.map encS := fun r ↦ by
    change r.output.map FinCFG.encodeSym = r.output.map encS
    exact List.map_congr_left fun s _ ↦ by cases s <;> rfl
  let mkSt (k : ℕ) (l : List (Symbol (Fin G.numT) G.toCFG.NT))
      (hk : k ≤ c) (hlen : l.length ≤ bsCap G c) : Fin E.numStates :=
    ⟨bsEncState c G.numT G.numNT k (l.map encS),
      bsEncState_lt G c hk (by rw [List.length_map]; exact hlen) (henc_val l)⟩
  have hsound : ∀ (xs : List (Option (Fin G.numT))) (s₁ s₂ : Fin E.numStates),
      E.toENFA.IsPath s₁ s₂ xs →
      ∀ (k₁ k₂ : ℕ) (l₁ l₂ : List (Symbol (Fin G.numT) G.toCFG.NT)),
        k₁ ≤ c → k₂ ≤ c →
        s₁.val = bsEncState c G.numT G.numNT k₁ (l₁.map encS) →
        s₂.val = bsEncState c G.numT G.numNT k₂ (l₂.map encS) →
        k₁ ≤ k₂ ∧ CFGDeriv G.toCFG l₁ (xs.reduceOption.map Symbol.terminal ++ l₂) (k₂ - k₁) := by
    intro xs s₁ s₂ hp
    induction hp with
    | nil s =>
      intro k₁ k₂ l₁ l₂ hk₁ hk₂ hs₁ hs₂
      have heq := hs₁.symm.trans hs₂
      rcases bsEncState_inj hk₁ hk₂ (henc_val l₁) (henc_val l₂) heq with ⟨rfl, hl⟩
      have hl' : l₁ = l₂ := List.map_injective_iff.mpr (fun s₁ s₂ h ↦ by
        cases s₁ <;> cases s₂ <;> simp only [encS, Prod.mk.injEq, Bool.false_eq_true,
          Bool.true_eq_false, false_and, true_and, Symbol.terminal.injEq,
          Symbol.nonterminal.injEq] at h ⊢
        · exact Fin.ext h
        · exact Fin.ext h) hl
      subst hl'
      refine ⟨le_rfl, ?_⟩
      simp only [List.reduceOption_nil, List.map_nil, List.nil_append, Nat.sub_self]
      exact CFGDeriv.refl l₁
    | cons s' s₁ s₂ oa rest hstep hrest ih =>
      intro k₁ k₂ l₁ l₂ hk₁ hk₂ hs₁ hs₂
      cases oa with
      | some a =>
        change (s₁.val, a.val, s'.val) ∈ E.charEdges at hstep
        simp only [E, boundedStackENFA, boundedStackENFAChar, List.mem_flatMap,
          List.mem_range] at hstep
        rcases hstep with ⟨k, hk, γ, hγ_mem, hmatch⟩
        rw [mem_bsAllStacks_iff] at hγ_mem
        cases γ with
        | nil => cases hmatch
        | cons p γrest =>
          cases p with
          | mk b x =>
            cases b with
            | true => cases hmatch
            | false =>
              simp only [List.mem_singleton, Prod.mk.injEq] at hmatch
              rcases hmatch with ⟨hsrc, ha_eq, hdst⟩
              have heq_src : bsEncState c G.numT G.numNT k₁ (l₁.map encS) =
                  bsEncState c G.numT G.numNT k ((false, x) :: γrest) := hs₁.symm.trans hsrc
              rcases bsEncState_inj hk₁ (by omega) (henc_val l₁) hγ_mem.2 heq_src with
                ⟨rfl, hl₁_eq⟩
              cases l₁ with
              | nil => simp at hl₁_eq
              | cons sym l₁rest =>
                simp only [List.map_cons, List.cons.injEq] at hl₁_eq
                cases sym with
                | nonterminal A' => simp [encS] at hl₁_eq
                | terminal a' =>
                  simp only [encS, Prod.mk.injEq, true_and] at hl₁_eq
                  have ha'_eq : a' = a := Fin.ext (hl₁_eq.1.trans ha_eq.symm)
                  subst ha'_eq
                  rcases ih k₁ k₂ l₁rest l₂ hk₁ hk₂ (by rw [hdst, ← hl₁_eq.2]) hs₂ with ⟨hle, hd⟩
                  refine ⟨hle, ?_⟩
                  rw [List.reduceOption_cons_of_some, List.map_cons, List.cons_append]
                  exact hd.append_left [Symbol.terminal a']
      | none =>
        change (s₁.val, s'.val) ∈ E.epsEdges at hstep
        simp only [E, boundedStackENFA, boundedStackENFAEps, List.mem_flatMap,
          List.mem_range] at hstep
        rcases hstep with ⟨k, hk, γ, hγ_mem, hmatch⟩
        rw [mem_bsAllStacks_iff] at hγ_mem
        cases γ with
        | nil => cases hmatch
        | cons p γrest =>
          cases p with
          | mk b A =>
            cases b with
            | false => cases hmatch
            | true =>
              simp only [List.mem_flatMap] at hmatch
              rcases hmatch with ⟨rawR, hraw_mem, hif⟩
              split_ifs at hif with hcond hreg hkc
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                rcases hcond with ⟨⟨hvalid, rfl⟩, _⟩
                simp only [List.mem_singleton, Prod.mk.injEq] at hif
                rcases hif with ⟨hsrc, hdst⟩
                rcases (FinCFG.validRule_iff_exists_decode rawR).mp hvalid with ⟨r0, rfl⟩
                let r : ContextFreeRule (Fin G.numT) G.toCFG.NT := r0
                have hr_mem : r ∈ G.toCFG.rules := (G.mem_toCFG_rules_iff r).mpr hraw_mem
                have hr_reg : IsRegularRule r := (isRightLinearRaw_eq_true_iff r).mp hreg
                have heq_src : bsEncState c G.numT G.numNT k₁ (l₁.map encS) =
                    bsEncState c G.numT G.numNT k ((true, r.input.val) :: γrest) :=
                  hs₁.symm.trans hsrc
                rcases bsEncState_inj hk₁ (by omega) (henc_val l₁) hγ_mem.2 heq_src with
                  ⟨rfl, hl₁_eq⟩
                cases l₁ with
                | nil => simp at hl₁_eq
                | cons sym l₁rest =>
                  simp only [List.map_cons, List.cons.injEq] at hl₁_eq
                  cases sym with
                  | terminal a' => simp [encS] at hl₁_eq
                  | nonterminal A' =>
                    simp only [encS, Prod.mk.injEq, true_and] at hl₁_eq
                    have hA' : A' = r.input := Fin.ext hl₁_eq.1
                    subst hA'
                    have hdst' : s'.val = bsEncState c G.numT G.numNT k₁
                        ((r.output ++ l₁rest).map encS) := by
                      rw [hdst, List.map_append, ← henc_rule r, ← hl₁_eq.2]
                    rcases ih k₁ k₂ (r.output ++ l₁rest) l₂ hk₁ hk₂ hdst' hs₂ with ⟨hle, hd⟩
                    refine ⟨hle, ?_⟩
                    rw [List.reduceOption_cons_of_none]
                    have h1 := (CFGDeriv.single_reg hr_mem hr_reg).append_right l₁rest
                    simpa [Nat.zero_add] using h1.trans hd
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                rcases hcond with ⟨⟨hvalid, rfl⟩, _⟩
                simp only [List.mem_singleton, Prod.mk.injEq] at hif
                rcases hif with ⟨hsrc, hdst⟩
                rcases (FinCFG.validRule_iff_exists_decode rawR).mp hvalid with ⟨r0, rfl⟩
                let r : ContextFreeRule (Fin G.numT) G.toCFG.NT := r0
                have hr_mem : r ∈ G.toCFG.rules := (G.mem_toCFG_rules_iff r).mpr hraw_mem
                have hr_nr : ¬ IsRegularRule r := by
                  intro h; exact hreg ((isRightLinearRaw_eq_true_iff r).mpr h)
                have heq_src : bsEncState c G.numT G.numNT k₁ (l₁.map encS) =
                    bsEncState c G.numT G.numNT k ((true, r.input.val) :: γrest) :=
                  hs₁.symm.trans hsrc
                rcases bsEncState_inj hk₁ (by omega) (henc_val l₁) hγ_mem.2 heq_src with
                  ⟨rfl, hl₁_eq⟩
                cases l₁ with
                | nil => simp at hl₁_eq
                | cons sym l₁rest =>
                  simp only [List.map_cons, List.cons.injEq] at hl₁_eq
                  cases sym with
                  | terminal a' => simp [encS] at hl₁_eq
                  | nonterminal A' =>
                    simp only [encS, Prod.mk.injEq, true_and] at hl₁_eq
                    have hA' : A' = r.input := Fin.ext hl₁_eq.1
                    subst hA'
                    have hdst' : s'.val = bsEncState c G.numT G.numNT (k₁ + 1)
                        ((r.output ++ l₁rest).map encS) := by
                      rw [hdst, List.map_append, ← henc_rule r, ← hl₁_eq.2]
                    rcases ih (k₁ + 1) k₂ (r.output ++ l₁rest) l₂ (by omega) hk₂ hdst' hs₂ with
                      ⟨hle, hd⟩
                    refine ⟨by omega, ?_⟩
                    rw [List.reduceOption_cons_of_none]
                    have h1 := (CFGDeriv.single_nonreg hr_mem hr_nr).append_right l₁rest
                    have htot := h1.trans hd
                    have hsub : 1 + (k₂ - (k₁ + 1)) = k₂ - k₁ := by omega
                    rwa [hsub] at htot
              · cases hif
              · cases hif
  have hconsume : ∀ (u : List (Fin G.numT)) (k : ℕ)
      (tail : List (Symbol (Fin G.numT) G.toCFG.NT))
      (hk : k ≤ c) (hlen : u.length + tail.length ≤ bsCap G c),
      ∃ xs : List (Option (Fin G.numT)), xs.reduceOption = u ∧
        E.toENFA.IsPath (mkSt k (u.map Symbol.terminal ++ tail) hk
            (by rw [List.length_append, List.length_map]; exact hlen))
          (mkSt k tail hk (by omega)) xs := by
    intro u
    induction u with
    | nil => intro k tail hk hlen; exact ⟨[], rfl, .nil _⟩
    | cons a us ih =>
      intro k tail hk hlen
      rcases ih k tail hk (by simp at hlen; omega) with ⟨xs, hred, hp⟩
      refine ⟨some a :: xs, by simp [hred], .cons _ _ _ _ _ ?_ hp⟩
      change (_, a.val, _) ∈ E.charEdges
      simp only [E, boundedStackENFA, boundedStackENFAChar, List.mem_flatMap, List.mem_range]
      refine ⟨k, by omega, ((a :: us).map Symbol.terminal ++ tail).map encS,
        (mem_bsAllStacks_iff ..).mpr ⟨by
          simp only [List.length_map, List.length_append, List.length_cons] at hlen ⊢; omega,
          henc_val _⟩, ?_⟩
      simp [mkSt, encS]
  have hcomp : ∀ (sz : ℕ),
      (∀ {s : Symbol (Fin G.numT) G.toCFG.NT} (t : ParseTree G.toCFG s), t.size ≤ sz →
        ∀ (k : ℕ) (rest : List (Symbol (Fin G.numT) G.toCFG.NT))
          (hk : k + t.nonregCount ≤ c) (hrl : rest.length ≤ k * cfgMaxRhs G),
          ∃ xs : List (Option (Fin G.numT)), xs.reduceOption = t.yield ∧
            E.toENFA.IsPath
              (mkSt k (s :: rest) (by omega)
                (by simp only [List.length_cons, bsCap]; have := Nat.mul_le_mul_right (cfgMaxRhs G)
                      (show k ≤ c + 1 by omega); omega))
              (mkSt (k + t.nonregCount) rest hk
                (by simp only [bsCap]; have := Nat.mul_le_mul_right (cfgMaxRhs G)
                      (show k ≤ c + 1 by omega); omega))
              xs) ∧
      (∀ {ss : List (Symbol (Fin G.numT) G.toCFG.NT)} (f : ParseForest G.toCFG ss),
        f.size ≤ sz →
        ∀ (k : ℕ) (rest : List (Symbol (Fin G.numT) G.toCFG.NT))
          (hk : k + f.nonregCount ≤ c) (hrl : ss.length + rest.length ≤ k * cfgMaxRhs G),
          ∃ xs : List (Option (Fin G.numT)), xs.reduceOption = f.yield ∧
            E.toENFA.IsPath
              (mkSt k (ss ++ rest) (by omega)
                (by
                  simp only [List.length_append, bsCap]
                  have := Nat.mul_le_mul_right (cfgMaxRhs G) (show k ≤ c + 1 by omega)
                  omega))
              (mkSt (k + f.nonregCount) rest hk
                (by simp only [bsCap]; have := Nat.mul_le_mul_right (cfgMaxRhs G)
                      (show k ≤ c + 1 by omega); omega))
              xs) := by
    intro sz; induction sz with
    | zero =>
      refine ⟨fun t hs ↦ ?_, fun f hs ↦ ?_⟩
      · match t, hs with | .leaf _, hs | .node _ _ _, hs => simp at hs
      · match f, hs with
        | .nil, _ =>
          intro k rest hk hrl
          exact ⟨[], by simp, by simp [ParseForest.nonregCount_nil]⟩
        | .cons _ _, hs => simp at hs
    | succ sz' ih =>
      refine ⟨fun t hs k rest hk hrl ↦ ?_, fun f hs k rest hk hrl ↦ ?_⟩
      · match t, hs, hk with
        | .leaf a, _, hk =>
          have h1 : [a].length + rest.length ≤ bsCap G c := by
            simp only [List.length_singleton, bsCap]
            have := Nat.mul_le_mul_right (cfgMaxRhs G) (show k ≤ c + 1 by omega); omega
          rcases hconsume [a] k rest (by omega) h1 with ⟨xs, hred, hp⟩
          refine ⟨xs, by simpa using hred, ?_⟩
          have hcap_r : rest.length ≤ bsCap G c := by omega
          have hend : mkSt k rest (by omega) hcap_r =
              mkSt (k + (ParseTree.leaf a : ParseTree G.toCFG (.terminal a)).nonregCount) rest
                hk hcap_r := by
            apply Fin.ext; simp [mkSt]
          rw [← hend]; exact hp
        | .node r hr ch, hs, hk =>
          have hr_raw : FinCFG.encodeRule r ∈ G.rules := (G.mem_toCFG_rules_iff r).mp hr
          have hr_len : r.output.length ≤ cfgMaxRhs G := by
            have h1 := length_le_cfgMaxRhs G hr_raw
            rw [henc_rule r, List.length_map] at h1
            exact h1
          have hstep_len : r.output.length + rest.length ≤ bsCap G c := by
            simp only [bsCap]
            have : (k + 1) * cfgMaxRhs G ≤ (c + 1) * cfgMaxRhs G :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hstep_len' : (r.output ++ rest).length ≤ bsCap G c := by
            rw [List.length_append]; exact hstep_len
          by_cases hreg : IsRegularRule r
          · have hstep_eps : E.toENFA.IsPath
                (mkSt k (Symbol.nonterminal r.input :: rest) (by omega) (by
                  simp only [List.length_cons, bsCap]
                  have := Nat.mul_le_mul_right (cfgMaxRhs G) (show k ≤ c + 1 by omega); omega))
                (mkSt k (r.output ++ rest) (by omega) hstep_len') [none] := by
              rw [εNFA.isPath_singleton]
              change (_, _) ∈ E.epsEdges
              simp only [E, boundedStackENFA, boundedStackENFAEps, List.mem_flatMap, List.mem_range]
              refine ⟨k, by omega, (Symbol.nonterminal r.input :: rest).map encS,
                (mem_bsAllStacks_iff ..).mpr ⟨by
                  simp only [List.length_map, List.length_cons, bsCap]
                  have := Nat.mul_le_mul_right (cfgMaxRhs G) (show k ≤ c + 1 by omega); omega,
                  henc_val _⟩, ?_⟩
              simp only [List.map_cons, encS, List.mem_flatMap]
              refine ⟨FinCFG.encodeRule r, hr_raw, ?_⟩
              have hval : FinCFG.validRule G.numT G.numNT (FinCFG.encodeRule r) = true :=
                (FinCFG.validRule_iff_exists_decode _).mpr ⟨r, rfl⟩
              have hrl_raw : isRightLinearRaw (r.output.map encS) = true := by
                rw [← henc_rule r]; exact (isRightLinearRaw_eq_true_iff r).mpr hreg
              have hfst : (FinCFG.encodeRule r).1 = r.input.val := rfl
              simp [hval, hfst, henc_rule, hstep_len, hrl_raw, mkSt, encS, List.map_append]
            rcases bsRegDecomp hreg with ⟨_, hdec⟩ | ⟨B, _, hdec⟩
            · have hch_inv : ch.yield = bsTermPrefix r.output ∧ ch.nonregCount = 0 := by
                let wy := ch.yield
                let mc := ch.nonregCount
                have hto : CFGDeriv G.toCFG r.output (wy.map Symbol.terminal) mc := ch.toCFGDeriv
                rw [hdec] at hto
                have hinv := hto.map_terminal_inv
                exact ⟨List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hinv.1,
                  hinv.2⟩
              have hlen_u : (bsTermPrefix r.output).length + rest.length ≤ bsCap G c := by
                have hle_eq : (bsTermPrefix r.output).length = r.output.length := by
                  conv_rhs => rw [hdec]
                  rw [List.length_map]
                omega
              have hlen_u' : ((bsTermPrefix r.output).map Symbol.terminal ++ rest).length ≤
                  bsCap G c := by
                rw [List.length_append, List.length_map]; exact hlen_u
              rcases hconsume (bsTermPrefix r.output) k rest (by omega) hlen_u with ⟨xs, hred, hp⟩
              refine ⟨none :: xs, by simp [hch_inv.1, hred], ?_⟩
              have hst_eq : mkSt k (r.output ++ rest) (by omega) hstep_len' =
                  mkSt k ((bsTermPrefix r.output).map Symbol.terminal ++ rest)
                    (by omega) hlen_u' := by
                apply Fin.ext; dsimp only [mkSt]
                exact congrArg (bsEncState c G.numT G.numNT k)
                  (congrArg (List.map encS) (congrArg (· ++ rest) hdec))
              have hcnt_eq : k + (ParseTree.node r hr ch).nonregCount = k := by
                simp [hreg, hch_inv.2]
              have hend_eq : mkSt k rest (by omega) (by omega) =
                  mkSt (k + (ParseTree.node r hr ch).nonregCount) rest hk (by
                    simp only [bsCap]; have := Nat.mul_le_mul_right (cfgMaxRhs G)
                      (show k ≤ c + 1 by omega); omega) := by
                apply Fin.ext; dsimp only [mkSt]; rw [hcnt_eq]
              have htot := (εNFA.isPath_append ..).mpr ⟨_, hstep_eps, hst_eq ▸ (hend_eq ▸ hp)⟩
              simpa using htot
            · let ch' : ParseForest G.toCFG
                  ((bsTermPrefix r.output).map Symbol.terminal ++ [Symbol.nonterminal B]) :=
                hdec ▸ ch
              let sp := ParseForest.split ((bsTermPrefix r.output).map Symbol.terminal) ch'
              have hch'_props := parseForest_cast_props hdec ch
              have hch'_y : ch'.yield = ch.yield := hch'_props.1
              have hch'_c : ch'.nonregCount = ch.nonregCount := hch'_props.2.1
              have hch'_s : ch'.size = ch.size := hch'_props.2.2
              have hsp_eq : sp.1.append sp.2 = ch' := ParseForest.append_split _ _
              have hsp1_inv := sp.1.toCFGDeriv.map_terminal_inv
              have hsp1_y : sp.1.yield = bsTermPrefix r.output :=
                List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hsp1_inv.1
              have hsp1_c : sp.1.nonregCount = 0 := hsp1_inv.2
              match hsp2 : sp.2 with
              | .cons tB .nil =>
                have htB_y : ch.yield = bsTermPrefix r.output ++ tB.yield := by
                  rw [← hch'_y, ← hsp_eq, ParseForest.yield_append, hsp1_y, hsp2]; simp
                have htB_c : tB.nonregCount = (ParseTree.node r hr ch).nonregCount := by
                  simp only [ParseTree.nonregCount_node, hreg, ↓reduceIte, zero_add]
                  rw [← hch'_c, ← hsp_eq, ParseForest.nonregCount_append, hsp1_c, zero_add, hsp2]
                  simp
                have htB_s : tB.size ≤ sz' := by
                  have h1 := ParseForest.size_append sp.1 sp.2
                  rw [hsp_eq, hch'_s, hsp2, ParseForest.size_cons, ParseForest.size_nil] at h1
                  simp only [ParseTree.size_node] at hs; omega
                have hlen_u : (bsTermPrefix r.output).length +
                    (Symbol.nonterminal B :: rest).length ≤ bsCap G c := by
                  have hle_eq : (bsTermPrefix r.output).length + 1 = r.output.length := by
                    conv_rhs => rw [hdec]
                    rw [List.length_append, List.length_map, List.length_singleton]
                  simp only [List.length_cons]; omega
                have hlen_u' : ((bsTermPrefix r.output).map Symbol.terminal ++
                    (Symbol.nonterminal B :: rest)).length ≤ bsCap G c := by
                  rw [List.length_append, List.length_map]; exact hlen_u
                rcases hconsume (bsTermPrefix r.output) k (Symbol.nonterminal B :: rest)
                  (by omega) hlen_u with ⟨xs₁, hred₁, hp₁⟩
                rcases ih.1 tB htB_s k rest (by omega) hrl with ⟨xs₂, hred₂, hp₂⟩
                refine ⟨none :: (xs₁ ++ xs₂),
                  by simp [List.reduceOption_cons_of_none, List.reduceOption_append,
                    htB_y, hred₁, hred₂], ?_⟩
                have hst1 : mkSt k (r.output ++ rest) (by omega) hstep_len' =
                    mkSt k ((bsTermPrefix r.output).map Symbol.terminal ++
                      (Symbol.nonterminal B :: rest)) (by omega) hlen_u' := by
                  apply Fin.ext; dsimp only [mkSt]
                  have hcat : r.output ++ rest =
                      (bsTermPrefix r.output).map Symbol.terminal ++
                        (Symbol.nonterminal B :: rest) := by
                    conv_lhs => rw [hdec]
                    rw [List.append_assoc, List.singleton_append]
                  exact congrArg (bsEncState c G.numT G.numNT k)
                    (congrArg (List.map encS) hcat)
                have hst2 : mkSt (k + tB.nonregCount) rest (by omega) (by
                    simp only [bsCap]; have := Nat.mul_le_mul_right (cfgMaxRhs G)
                      (show k ≤ c + 1 by omega); omega) =
                    mkSt (k + (ParseTree.node r hr ch).nonregCount) rest hk (by
                      simp only [bsCap]; have := Nat.mul_le_mul_right (cfgMaxRhs G)
                        (show k ≤ c + 1 by omega); omega) := by
                  apply Fin.ext; dsimp only [mkSt]; rw [htB_c]
                have hmid : mkSt k (Symbol.nonterminal B :: rest) (by omega) (by omega) =
                    mkSt k (Symbol.nonterminal B :: rest) (by omega) (by
                      simp only [List.length_cons, bsCap]
                      have := Nat.mul_le_mul_right (cfgMaxRhs G) (show k ≤ c + 1 by omega)
                      omega) := rfl
                have hp12 : E.toENFA.IsPath
                    (mkSt k (r.output ++ rest) (by omega) hstep_len')
                    (mkSt (k + (ParseTree.node r hr ch).nonregCount) rest hk (by
                      simp only [bsCap]; have := Nat.mul_le_mul_right (cfgMaxRhs G)
                        (show k ≤ c + 1 by omega); omega))
                    (xs₁ ++ xs₂) :=
                  (εNFA.isPath_append ..).mpr ⟨_, hst1 ▸ (hmid ▸ hp₁), hst2 ▸ hp₂⟩
                simpa using (εNFA.isPath_append ..).mpr ⟨_, hstep_eps, hp12⟩
          · have hk_lt : k < c := by
              simp only [ParseTree.nonregCount_node, hreg, ↓reduceIte] at hk; omega
            have hstep_eps : E.toENFA.IsPath
                (mkSt k (Symbol.nonterminal r.input :: rest) (by omega) (by
                  simp only [List.length_cons, bsCap]
                  have := Nat.mul_le_mul_right (cfgMaxRhs G) (show k ≤ c + 1 by omega); omega))
                (mkSt (k + 1) (r.output ++ rest) (by omega) hstep_len') [none] := by
              rw [εNFA.isPath_singleton]
              change (_, _) ∈ E.epsEdges
              simp only [E, boundedStackENFA, boundedStackENFAEps, List.mem_flatMap, List.mem_range]
              refine ⟨k, by omega, (Symbol.nonterminal r.input :: rest).map encS,
                (mem_bsAllStacks_iff ..).mpr ⟨by
                  simp only [List.length_map, List.length_cons, bsCap]
                  have := Nat.mul_le_mul_right (cfgMaxRhs G) (show k ≤ c + 1 by omega); omega,
                  henc_val _⟩, ?_⟩
              simp only [List.map_cons, encS, List.mem_flatMap]
              refine ⟨FinCFG.encodeRule r, hr_raw, ?_⟩
              have hval : FinCFG.validRule G.numT G.numNT (FinCFG.encodeRule r) = true :=
                (FinCFG.validRule_iff_exists_decode _).mpr ⟨r, rfl⟩
              have hrl_raw : isRightLinearRaw (r.output.map encS) = false := by
                rw [← henc_rule r, Bool.eq_false_iff]
                intro h; exact hreg ((isRightLinearRaw_eq_true_iff r).mp h)
              have hfst : (FinCFG.encodeRule r).1 = r.input.val := rfl
              simp [hval, hfst, henc_rule, hstep_len, hrl_raw, hk_lt, mkSt, encS, List.map_append]
            have hch_s : ch.size ≤ sz' := by simp only [ParseTree.size_node] at hs; omega
            have hch_hk : (k + 1) + ch.nonregCount ≤ c := by
              simp only [ParseTree.nonregCount_node, hreg, ↓reduceIte] at hk; omega
            have hch_rl : r.output.length + rest.length ≤ (k + 1) * cfgMaxRhs G := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rcases ih.2 ch hch_s (k + 1) rest hch_hk hch_rl with ⟨xs, hred, hp⟩
            refine ⟨none :: xs, by simp [hred], ?_⟩
            have hcnt_eq : (k + 1) + ch.nonregCount = k + (ParseTree.node r hr ch).nonregCount := by
              simp only [ParseTree.nonregCount_node, hreg, ↓reduceIte]; omega
            have hend_eq : mkSt ((k + 1) + ch.nonregCount) rest hch_hk (by
                simp only [bsCap]; have := Nat.mul_le_mul_right (cfgMaxRhs G)
                  (show k + 1 ≤ c + 1 by omega); omega) =
                mkSt (k + (ParseTree.node r hr ch).nonregCount) rest hk (by
                  simp only [bsCap]; have := Nat.mul_le_mul_right (cfgMaxRhs G)
                    (show k ≤ c + 1 by omega); omega) := by
              apply Fin.ext; dsimp only [mkSt]; rw [hcnt_eq]
            have hp' : E.toENFA.IsPath
                (mkSt (k + 1) (r.output ++ rest) (by omega) hstep_len')
                (mkSt (k + (ParseTree.node r hr ch).nonregCount) rest hk (by
                  simp only [bsCap]; have := Nat.mul_le_mul_right (cfgMaxRhs G)
                    (show k ≤ c + 1 by omega); omega))
                xs := by
              rw [← hend_eq]; exact hp
            simpa using (εNFA.isPath_append ..).mpr ⟨_, hstep_eps, hp'⟩
      · match f, hs, hk, hrl with
        | .nil, _, hk, _ =>
          exact ⟨[], by simp, by simp [ParseForest.nonregCount_nil]⟩
        | @ParseForest.cons _ _ _ ss' h tl, hs, hk, hrl =>
          simp only [ParseForest.size_cons] at hs
          simp only [ParseForest.nonregCount_cons] at hk
          simp only [List.length_cons] at hrl
          rcases ih.1 h (by omega) k (ss' ++ rest) (by omega)
            (by simp only [List.length_append]; omega) with ⟨xs₁, hred₁, hp₁⟩
          have hrl₂ : ss'.length + rest.length ≤ (k + h.nonregCount) * cfgMaxRhs G := by
            have := Nat.mul_le_mul_right (cfgMaxRhs G) (Nat.le_add_right k h.nonregCount)
            omega
          rcases ih.2 tl (by omega) (k + h.nonregCount) rest (by omega) hrl₂ with ⟨xs₂, hred₂, hp₂⟩
          refine ⟨xs₁ ++ xs₂, by simp [List.reduceOption_append, hred₁, hred₂], ?_⟩
          have hcnt : (k + h.nonregCount) + tl.nonregCount =
              k + (h.nonregCount + tl.nonregCount) := Nat.add_assoc ..
          have hend_eq : mkSt ((k + h.nonregCount) + tl.nonregCount) rest (by omega) (by
              simp only [bsCap]; have := Nat.mul_le_mul_right (cfgMaxRhs G)
                (show k + h.nonregCount ≤ c + 1 by omega); omega) =
              mkSt (k + (ParseForest.cons h tl).nonregCount) rest (by simpa using hk) (by
                simp only [bsCap]; have := Nat.mul_le_mul_right (cfgMaxRhs G)
                  (show k ≤ c + 1 by omega); omega) := by
            apply Fin.ext; simp [mkSt, hcnt]
          exact (εNFA.isPath_append ..).mpr ⟨_, hp₁, hend_eq ▸ hp₂⟩
  ext w
  rw [εNFA.mem_accepts_iff_exists_path, mem_langBoundedDnreg_iff]
  constructor
  · rintro ⟨s₁, s₂, xs, hs₁, hs₂, rfl, hp⟩
    simp only [FinENFA.toENFA_start, FinENFA.toENFA_accept, boundedStackENFA, Set.mem_ofPred_eq,
      List.mem_singleton, List.mem_map, List.mem_range] at hs₁ hs₂
    rcases hs₂ with ⟨k, hk, hs₂⟩
    have hs₁' : s₁.val = bsEncState c G.numT G.numNT 0
        ([Symbol.nonterminal G.toCFG.initial].map encS) := by
      simpa [FinCFG.toCFG_initial, encS] using hs₁
    have hs₂' : s₂.val = bsEncState c G.numT G.numNT k (([] : List _).map encS) :=
      hs₂.symm
    rcases hsound xs s₁ s₂ hp 0 k [Symbol.nonterminal G.toCFG.initial] []
        (Nat.zero_le _) (by omega) hs₁' hs₂' with ⟨_, hd⟩
    exact ⟨k, by omega, by simpa using hd⟩
  · rintro ⟨k, hk, hd⟩
    rcases cfgDeriv_iff_exists_parseTree.mp hd with ⟨t, hy, hc⟩
    have hcap1 : ([Symbol.nonterminal G.toCFG.initial] :
        List (Symbol (Fin G.numT) G.toCFG.NT)).length ≤ bsCap G c := by
      simp [bsCap]
    rcases (hcomp t.size).1 t le_rfl 0 [] (by omega) (by simp) with ⟨xs, hred, hp⟩
    refine ⟨mkSt 0 [Symbol.nonterminal G.toCFG.initial] (Nat.zero_le _) hcap1,
      mkSt (0 + t.nonregCount) [] (by omega) (by simp [bsCap]), xs, ?_, ?_,
      hred.trans hy, hp⟩
    · simp [E, FinENFA.toENFA_start, boundedStackENFA, mkSt, FinCFG.toCFG_initial, encS]
    · simp only [E, FinENFA.toENFA_accept, boundedStackENFA, Set.mem_ofPred_eq, List.mem_map,
        List.mem_range]
      exact ⟨t.nonregCount, by omega, by simp [mkSt]⟩

/-! ### Primitivity of `boundedStackENFA` and `decDnregLe` (`main.tex:219-221`) -/

private lemma primrec_isRightLinearRaw : Primrec isRightLinearRaw := by
  let stepFn : (Bool × ℕ) → ℕ → ℕ := fun s st ↦
    if st = 0 then 1
    else if st = 1 then (if s.1 then 2 else 1)
    else 2
  have hstep : Primrec₂ (fun (_ : List (Bool × ℕ)) (p : (Bool × ℕ) × ℕ) ↦ stepFn p.1 p.2) := by
    have hs : PrimrecPred (fun u : List (Bool × ℕ) × ((Bool × ℕ) × ℕ) ↦ u.2.1.1 = true) :=
      Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const true)
    have hst0 : PrimrecPred (fun u : List (Bool × ℕ) × ((Bool × ℕ) × ℕ) ↦ u.2.2 = 0) :=
      Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hst1 : PrimrecPred (fun u : List (Bool × ℕ) × ((Bool × ℕ) × ℕ) ↦ u.2.2 = 1) :=
      Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    have b1 := Primrec.ite hs (Primrec.const 2) (Primrec.const 1)
    exact (Primrec.ite hst0 (Primrec.const 1) (Primrec.ite hst1 b1 (Primrec.const 2))).to₂.of_eq
      fun _ ⟨⟨b, x⟩, st⟩ ↦ by cases b <;> simp [stepFn]
  have hfold : Primrec (fun l : List (Bool × ℕ) ↦ l.foldr stepFn 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) hstep
  have hspec : ∀ l : List (Bool × ℕ),
      (l.foldr stepFn 0 = 0 ↔ l = []) ∧
      (l.foldr stepFn 0 ≤ 1 ↔ isRightLinearRaw l = true) := by
    intro l
    induction l with
    | nil => simp [isRightLinearRaw]
    | cons s rest ih =>
      rcases ih with ⟨h0, h1⟩
      set st := rest.foldr stepFn 0
      cases s with
      | mk b x =>
        cases b with
        | false =>
          have hst_new : stepFn (false, x) st = if st ≤ 1 then 1 else 2 := by
            simp only [stepFn, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
          rw [List.foldr_cons, hst_new]
          constructor
          · constructor
            · intro h; split_ifs at h
            · intro h; cases h
          · simp only [isRightLinearRaw]; rw [← h1]
            split_ifs <;> omega
        | true =>
          cases rest with
          | nil =>
            simp [List.foldr_cons, stepFn, isRightLinearRaw]
          | cons s2 rest2 =>
            have hne : st ≠ 0 := fun h ↦ List.cons_ne_nil s2 rest2 (h0.mp h)
            have h2 : stepFn (true, x) st = 2 := by
              simp only [stepFn, hne, ↓reduceIte]; split_ifs <;> rfl
            rw [List.foldr_cons, h2]
            simp [isRightLinearRaw]
  refine (Primrec.nat_le.comp hfold (Primrec.const 1)).decide.of_eq fun l ↦ ?_
  by_cases h : isRightLinearRaw l = true
  · rw [h, decide_eq_true ((hspec l).2.mpr h)]
  · have hf : isRightLinearRaw l = false := Bool.eq_false_iff.mpr h
    rw [hf, decide_eq_false (fun hle ↦ h ((hspec l).2.mp hle))]

private lemma primrec_bsEncStack :
    Primrec (fun p : (ℕ × ℕ) × List (Bool × ℕ) ↦ bsEncStack p.1.1 p.1.2 p.2) := by
  have hstep : Primrec₂ (fun (nt : ℕ × ℕ) (q : (Bool × ℕ) × ℕ) ↦
      (bsEncSym nt.1 q.1 + 1) + (nt.1 + nt.2 + 2) * q.2) := by
    have hnumT : Primrec (fun u : (ℕ × ℕ) × ((Bool × ℕ) × ℕ) ↦ u.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hnumNT : Primrec (fun u : (ℕ × ℕ) × ((Bool × ℕ) × ℕ) ↦ u.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hb : PrimrecPred (fun u : (ℕ × ℕ) × ((Bool × ℕ) × ℕ) ↦ u.2.1.1 = true) :=
      Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const true)
    have hx : Primrec (fun u : (ℕ × ℕ) × ((Bool × ℕ) × ℕ) ↦ u.2.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hacc : Primrec (fun u : (ℕ × ℕ) × ((Bool × ℕ) × ℕ) ↦ u.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hsym := Primrec.ite hb (Primrec.nat_add.comp hnumT hx) hx
    have hbase := Primrec.nat_add.comp (Primrec.nat_add.comp hnumT hnumNT) (Primrec.const 2)
    exact (Primrec.nat_add.comp (Primrec.succ.comp hsym)
      (Primrec.nat_mul.comp hbase hacc)).to₂.of_eq fun nt ⟨⟨b, x⟩, acc⟩ ↦ by
        cases b <;> simp [bsEncSym]
  refine (Primrec.list_foldr Primrec.snd (Primrec.const 0)
    (hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun ⟨⟨numT, numNT⟩, γ⟩ ↦ ?_
  induction γ with
  | nil => rfl
  | cons s rest ih => simp only [List.foldr_cons, bsEncStack, ih]

private lemma primrec_bsEncState :
    Primrec (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (Bool × ℕ)) ↦
      bsEncState p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  unfold bsEncState
  have hc : Primrec (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (Bool × ℕ)) ↦ p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hnt : Primrec (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (Bool × ℕ)) ↦ (p.1.2.1, p.1.2.2)) :=
    Primrec.snd.comp Primrec.fst
  have hk : Primrec (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (Bool × ℕ)) ↦ p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hγ : Primrec (fun p : (ℕ × ℕ × ℕ) × (ℕ × List (Bool × ℕ)) ↦ p.2.2) :=
    Primrec.snd.comp Primrec.snd
  exact Primrec.nat_add.comp hk
    (Primrec.nat_mul.comp (Primrec.succ.comp hc) (primrec_bsEncStack.comp (hnt.pair hγ)))

private lemma primrec_bsAllStacks :
    Primrec (fun p : (ℕ × ℕ) × ℕ ↦ bsAllStacks p.1.1 p.1.2 p.2) := by
  have hsyms : Primrec (fun nt : ℕ × ℕ ↦ bsAllSyms nt.1 nt.2) := by
    unfold bsAllSyms
    exact Primrec.list_append.comp
      (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
        ((Primrec.const false).pair Primrec.snd).to₂)
      (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
        ((Primrec.const true).pair Primrec.snd).to₂)
  have hrow : Primrec₂ (fun (p : (ℕ × ℕ) × ℕ) (len : ℕ) ↦
      (List.replicate len (bsAllSyms p.1.1 p.1.2)).sections) :=
    (Primrec.list_sections.comp
      (Primrec.list_replicate.comp Primrec.snd (hsyms.comp (Primrec.fst.comp Primrec.fst)))).to₂
  exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) hrow

private abbrev BSCfgRaw := ℕ × ℕ × ℕ × List (ℕ × List (Bool × ℕ))

/-- `boundedStackENFA` is primitive recursive in `(G, c)`. -/
theorem primrec_boundedStackENFA : Primrec₂ boundedStackENFA := by
  have hvalidRule : PrimrecRel (fun (r : ℕ × List (Bool × ℕ)) (nt : ℕ × ℕ) ↦
      FinCFG.validRule nt.1 nt.2 r = true) := by
    have hsym : PrimrecRel (fun (s : Bool × ℕ) (nt : ℕ × ℕ) ↦
        FinCFG.validSym nt.1 nt.2 s = true) := by
      have hb : Primrec (fun u : (Bool × ℕ) × (ℕ × ℕ) ↦ FinCFG.validSym u.2.1 u.2.2 u.1) :=
        (Primrec.ite
          (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const true))
          (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))).decide
          (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.fst.comp Primrec.snd)).decide).of_eq fun ⟨⟨b, x⟩, nt⟩ ↦ by
          cases b <;> simp [FinCFG.validSym_eq]
      exact Primrec.eq.comp hb (Primrec.const true)
    refine ((PrimrecRel.comp Primrec.nat_lt (Primrec.fst.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))).and
      ((PrimrecRel.forall_mem_list hsym).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).of_eq
      fun ⟨r, nt⟩ ↦ ?_
    dsimp only; rw [FinCFG.validRule_eq]
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  have hmaxRhs : Primrec (fun rules : List (ℕ × List (Bool × ℕ)) ↦
      1 + rules.foldl (fun acc (r : ℕ × List (Bool × ℕ)) ↦ max acc r.2.length) 0) :=
    Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.list_foldl Primrec.id (Primrec.const 0)
        (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂)
  have hraw : Primrec (fun p : BSCfgRaw × ℕ ↦
      FinENFA.equivTuple (boundedStackENFA (FinCFG.equivTuple.symm p.1) p.2)) := by
    have hnt : Primrec (fun p : BSCfgRaw × ℕ ↦ p.1.1) := Primrec.fst.comp Primrec.fst
    have ht : Primrec (fun p : BSCfgRaw × ℕ ↦ p.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hinit : Primrec (fun p : BSCfgRaw × ℕ ↦ p.1.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hrules : Primrec (fun p : BSCfgRaw × ℕ ↦ p.1.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hc : Primrec (fun p : BSCfgRaw × ℕ ↦ p.2) := Primrec.snd
    have hB : Primrec (fun p : BSCfgRaw × ℕ ↦
        1 + (p.2 + 1) *
          (1 + p.1.2.2.2.foldl (fun acc (r : ℕ × List (Bool × ℕ)) ↦ max acc r.2.length) 0)) :=
      Primrec.nat_add.comp (Primrec.const 1)
        (Primrec.nat_mul.comp (Primrec.succ.comp hc) (hmaxRhs.comp hrules))
    have hnumSt : Primrec (fun p : BSCfgRaw × ℕ ↦
        (p.2 + 1) * (p.1.2.1 + p.1.1 + 2) ^
          (1 + (p.2 + 1) *
            (1 + p.1.2.2.2.foldl
              (fun acc (r : ℕ × List (Bool × ℕ)) ↦ max acc r.2.length) 0) + 1)) :=
      Primrec.nat_mul.comp (Primrec.succ.comp hc)
        (Primrec.nat_pow.comp
          (Primrec.nat_add.comp (Primrec.nat_add.comp ht hnt) (Primrec.const 2))
          (Primrec.succ.comp hB))
    have hparams : Primrec (fun p : BSCfgRaw × ℕ ↦ (p.2, p.1.2.1, p.1.1)) :=
      hc.pair (ht.pair hnt)
    have hstarts : Primrec (fun p : BSCfgRaw × ℕ ↦
        [bsEncState p.2 p.1.2.1 p.1.1 0 [(true, p.1.2.2.1 % (p.1.1 + 1))]]) :=
      Primrec.list_cons.comp
        (primrec_bsEncState.comp (hparams.pair
          ((Primrec.const 0).pair
            (Primrec.list_cons.comp
              ((Primrec.const true).pair (Primrec.nat_mod.comp hinit (Primrec.succ.comp hnt)))
              (Primrec.const [])))))
        (Primrec.const [])
    have haccepts : Primrec (fun p : BSCfgRaw × ℕ ↦
        (List.range (p.2 + 1)).map fun k ↦ bsEncState p.2 p.1.2.1 p.1.1 k []) :=
      Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp hc))
        (primrec_bsEncState.comp ((hparams.comp Primrec.fst).pair
          (Primrec.snd.pair (Primrec.const [])))).to₂
    have hstacks : Primrec (fun p : BSCfgRaw × ℕ ↦
        bsAllStacks p.1.2.1 p.1.1
          (1 + (p.2 + 1) *
            (1 + p.1.2.2.2.foldl (fun acc (r : ℕ × List (Bool × ℕ)) ↦ max acc r.2.length) 0))) :=
      primrec_bsAllStacks.comp ((ht.pair hnt).pair hB)
    have hepsRule : Primrec₂ (fun (q : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ((Bool × ℕ) × List (Bool × ℕ)))
        (r : ℕ × List (Bool × ℕ)) ↦
        if FinCFG.validRule q.1.1.2.1 q.1.1.2.2 r && decide (r.1 = q.2.1.2) &&
            decide (r.2.length + q.2.2.length ≤ q.1.2.1) then
          if isRightLinearRaw r.2 then
            [(bsEncState q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.2 (q.2.1 :: q.2.2),
              bsEncState q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.2 (r.2 ++ q.2.2))]
          else if q.1.2.2 < q.1.1.1 then
            [(bsEncState q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.2 (q.2.1 :: q.2.2),
              bsEncState q.1.1.1 q.1.1.2.1 q.1.1.2.2 (q.1.2.2 + 1) (r.2 ++ q.2.2))]
          else []
        else []) := by
      let W := (((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ((Bool × ℕ) × List (Bool × ℕ))) ×
        (ℕ × List (Bool × ℕ))
      have hq : Primrec (fun w : W ↦ w.1) := Primrec.fst
      have hr : Primrec (fun w : W ↦ w.2) := Primrec.snd
      have hpar := Primrec.fst.comp (Primrec.fst.comp hq)
      have hBq := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hq))
      have hk := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hq))
      have hhd := Primrec.fst.comp (Primrec.snd.comp hq)
      have hrest := Primrec.snd.comp (Primrec.snd.comp hq)
      have hγ := Primrec.list_cons.comp hhd hrest
      have hsrc := primrec_bsEncState.comp (hpar.pair (hk.pair hγ))
      have hdst0 := primrec_bsEncState.comp
        (hpar.pair (hk.pair (Primrec.list_append.comp (Primrec.snd.comp hr) hrest)))
      have hdst1 := primrec_bsEncState.comp
        (hpar.pair ((Primrec.succ.comp hk).pair
          (Primrec.list_append.comp (Primrec.snd.comp hr) hrest)))
      have hcond : PrimrecPred (fun u : W ↦
          FinCFG.validRule u.1.1.1.2.1 u.1.1.1.2.2 u.2 = true ∧
          u.2.1 = u.1.2.1.2 ∧ u.2.2.length + u.1.2.2.length ≤ u.1.1.2.1) :=
        (hvalidRule.comp hr (Primrec.snd.comp hpar)).and
        ((Primrec.eq.comp (Primrec.fst.comp hr) (Primrec.snd.comp hhd)).and
         (Primrec.nat_le.comp
           (Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.snd.comp hr))
             (Primrec.list_length.comp hrest)) hBq))
      have hrl : PrimrecPred (fun u : W ↦ isRightLinearRaw u.2.2 = true) :=
        Primrec.eq.comp (primrec_isRightLinearRaw.comp (Primrec.snd.comp hr)) (Primrec.const true)
      have hlt : PrimrecPred (fun u : W ↦ u.1.1.2.2 < u.1.1.1.1) :=
        Primrec.nat_lt.comp hk (Primrec.fst.comp hpar)
      have hb0 := Primrec.list_cons.comp (hsrc.pair hdst0) (Primrec.const [])
      have hb1 := Primrec.ite hlt (Primrec.list_cons.comp (hsrc.pair hdst1) (Primrec.const []))
        (Primrec.const [])
      refine (Primrec.ite hcond (Primrec.ite hrl hb0 hb1) (Primrec.const [])).to₂.of_eq
        fun q r ↦ ?_
      by_cases h1 : FinCFG.validRule q.1.1.2.1 q.1.1.2.2 r = true ∧
          r.1 = q.2.1.2 ∧ r.2.length + q.2.2.length ≤ q.1.2.1
      · simp only [h1, and_self, Bool.and_self, decide_true, ↓reduceIte]
      · have h1b : (FinCFG.validRule q.1.1.2.1 q.1.1.2.2 r &&
            decide (r.1 = q.2.1.2) &&
            decide (r.2.length + q.2.2.length ≤ q.1.2.1)) = false := by
          rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact h1 ⟨h.1.1, h.1.2, h.2⟩
        simp [h1, h1b]
    have hhdSym : Primrec (List.head? : List (Bool × ℕ) → Option (Bool × ℕ)) :=
      (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0)).of_eq fun l ↦ by cases l <;> rfl
    have htlSym : Primrec (List.tail : List (Bool × ℕ) → List (Bool × ℕ)) :=
      (Primrec.list_drop.comp (Primrec.const 1) Primrec.id).of_eq fun l ↦ by cases l <;> rfl
    have hepsγ : Primrec₂ (fun (u : (BSCfgRaw × ℕ) × ℕ) (γ : List (Bool × ℕ)) ↦
        match γ with
        | (true, A) :: rest =>
          u.1.1.2.2.2.flatMap fun r ↦
            if FinCFG.validRule u.1.1.2.1 u.1.1.1 r && decide (r.1 = A) &&
                decide (r.2.length + rest.length ≤
                  1 + (u.1.2 + 1) * (1 + u.1.1.2.2.2.foldl
                    (fun acc (r' : ℕ × List (Bool × ℕ)) ↦ max acc r'.2.length) 0)) then
              if isRightLinearRaw r.2 then
                [(bsEncState u.1.2 u.1.1.2.1 u.1.1.1 u.2 ((true, A) :: rest),
                  bsEncState u.1.2 u.1.1.2.1 u.1.1.1 u.2 (r.2 ++ rest))]
              else if u.2 < u.1.2 then
                [(bsEncState u.1.2 u.1.1.2.1 u.1.1.1 u.2 ((true, A) :: rest),
                  bsEncState u.1.2 u.1.1.2.1 u.1.1.1 (u.2 + 1) (r.2 ++ rest))]
              else []
            else []
        | _ => []) := by
      let U := ((BSCfgRaw × ℕ) × ℕ) × List (Bool × ℕ)
      have hu : Primrec (fun v : U ↦ v.1) := Primrec.fst
      have hγ : Primrec (fun v : U ↦ v.2) := Primrec.snd
      have hhdOpt := hhdSym.comp hγ
      have hhdVal := Primrec.option_getD.comp hhdOpt (Primrec.const (false, 0))
      have htlVal := htlSym.comp hγ
      have hok : PrimrecPred (fun v : U ↦
          v.2.head?.isSome = true ∧ (v.2.head?.getD (false, 0)).1 = true) :=
        (Primrec.eq.comp (Primrec.option_isSome.comp hhdOpt) (Primrec.const true)).and
          (Primrec.eq.comp (Primrec.fst.comp hhdVal) (Primrec.const true))
      have hq : Primrec (fun v : U ↦
          (((v.1.1.2, v.1.1.1.2.1, v.1.1.1.1),
            (1 + (v.1.1.2 + 1) * (1 + v.1.1.1.2.2.2.foldl
              (fun acc (r' : ℕ × List (Bool × ℕ)) ↦ max acc r'.2.length) 0),
              v.1.2)),
            (v.2.head?.getD (false, 0), v.2.tail))) :=
        ((hparams.comp (Primrec.fst.comp hu)).pair
          ((hB.comp (Primrec.fst.comp hu)).pair (Primrec.snd.comp hu))).pair
          (hhdVal.pair htlVal)
      have hfm := Primrec.list_flatMap (hrules.comp (Primrec.fst.comp hu))
        (hepsRule.comp (hq.comp Primrec.fst) Primrec.snd).to₂
      refine (Primrec.ite hok hfm (Primrec.const [])).to₂.of_eq fun u γ ↦ ?_
      cases γ with
      | nil => simp
      | cons s rest =>
        cases s with
        | mk b A =>
          cases b
          · simp
          · simp only [List.head?_cons, Option.isSome_some, Option.getD_some, and_self, ↓reduceIte,
              List.tail_cons]
            rfl
    have heps : Primrec (fun p : BSCfgRaw × ℕ ↦
        boundedStackENFAEps (FinCFG.equivTuple.symm p.1) p.2) :=
      (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp hc))
        (Primrec.list_flatMap (hstacks.comp Primrec.fst) hepsγ).to₂).of_eq fun p ↦ by
        simp only [boundedStackENFAEps, bsCap, cfgMaxRhs, FinCFG.equivTuple_symm_apply]
        refine List.flatMap_congr fun k _ ↦ List.flatMap_congr fun γ _ ↦ ?_
        cases γ with
        | nil => rfl
        | cons s rest => cases s with | mk b A => cases b <;> rfl
    have hchγ : Primrec₂ (fun (u : (BSCfgRaw × ℕ) × ℕ) (γ : List (Bool × ℕ)) ↦
        match γ with
        | (false, a) :: rest =>
          [(bsEncState u.1.2 u.1.1.2.1 u.1.1.1 u.2 ((false, a) :: rest), a,
            bsEncState u.1.2 u.1.1.2.1 u.1.1.1 u.2 rest)]
        | _ => []) := by
      let U := ((BSCfgRaw × ℕ) × ℕ) × List (Bool × ℕ)
      have hu : Primrec (fun v : U ↦ v.1) := Primrec.fst
      have hγ : Primrec (fun v : U ↦ v.2) := Primrec.snd
      have hhdOpt := hhdSym.comp hγ
      have hhdVal := Primrec.option_getD.comp hhdOpt (Primrec.const (true, 0))
      have htlVal := htlSym.comp hγ
      have hok : PrimrecPred (fun v : U ↦
          v.2.head?.isSome = true ∧ (v.2.head?.getD (true, 0)).1 = false) :=
        (Primrec.eq.comp (Primrec.option_isSome.comp hhdOpt) (Primrec.const true)).and
          (Primrec.eq.comp (Primrec.fst.comp hhdVal) (Primrec.const false))
      have hpar := hparams.comp (Primrec.fst.comp hu)
      have hk := Primrec.snd.comp hu
      have hsrc := primrec_bsEncState.comp (hpar.pair (hk.pair hγ))
      have hdst := primrec_bsEncState.comp (hpar.pair (hk.pair htlVal))
      have hel := Primrec.list_cons.comp
        (hsrc.pair ((Primrec.snd.comp hhdVal).pair hdst)) (Primrec.const [])
      refine (Primrec.ite hok hel (Primrec.const [])).to₂.of_eq fun u γ ↦ ?_
      cases γ with
      | nil => simp
      | cons s rest => cases s with | mk b a => cases b <;> simp
    have hch : Primrec (fun p : BSCfgRaw × ℕ ↦
        boundedStackENFAChar (FinCFG.equivTuple.symm p.1) p.2) :=
      (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp hc))
        (Primrec.list_flatMap (hstacks.comp Primrec.fst) hchγ).to₂).of_eq fun p ↦ by
        simp only [boundedStackENFAChar, bsCap, cfgMaxRhs, FinCFG.equivTuple_symm_apply]
        refine List.flatMap_congr fun k _ ↦ List.flatMap_congr fun γ _ ↦ ?_
        cases γ with
        | nil => rfl
        | cons s rest => cases s with | mk b a => cases b <;> rfl
    exact (hnumSt.pair (ht.pair (hstarts.pair (haccepts.pair (heps.pair hch))))).of_eq fun p ↦ by
      simp [FinENFA.equivTuple_apply, FinCFG.equivTuple_symm_apply, boundedStackENFA, bsCap,
        cfgMaxRhs]
  exact (((Primrec.of_equiv_symm (e := FinENFA.equivTuple)).comp
    (hraw.comp (((Primrec.of_equiv (e := FinCFG.equivTuple)).comp Primrec.fst).pair
      Primrec.snd))).to₂).of_eq fun G c ↦ by
    simp [FinCFG.equivTuple_apply, FinCFG.equivTuple_symm_apply, FinENFA.equivTuple_apply,
      FinENFA.equivTuple_symm_apply]

/-- Effective Boolean decision procedure for `∀ n, dnregGrammar G.toCFG n ≤ c`. -/
def decDnregLe (G : FinCFG) (c : ℕ) : Bool :=
  !finCFGNonempty (finCFGInterDFA G (finDFAComplNonempty (finENFAToDFA (boundedStackENFA G c))))

/-- `decDnregLe G c = true` iff `dnregGrammar G.toCFG n ≤ c` for all `n`. -/
theorem decDnregLe_eq_true_iff (G : FinCFG) (c : ℕ) :
    decDnregLe G c = true ↔ ∀ n : ℕ, dnregGrammar G.toCFG n ≤ c := by
  unfold decDnregLe
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, finCFGNonempty_eq_true_iff]
  have hlang :
      (finCFGInterDFA G
        (finDFAComplNonempty (finENFAToDFA (boundedStackENFA G c)))).toCFG.language =
      G.toCFG.language ⊓ ((langBoundedDnreg G.toCFG c)ᶜ ⊓ { w : List (Fin G.numT) | w ≠ [] }) := by
    rw [finCFGInterDFA_language G _ rfl]
    ext w
    change (w ∈ G.toCFG.language ∧
        w.map (fun a ↦ a) ∈
          (finDFAComplNonempty (finENFAToDFA (boundedStackENFA G c))).toDFA.accepts) ↔
      w ∈ G.toCFG.language ∧ (w ∉ langBoundedDnreg G.toCFG c ∧ w ≠ [])
    rw [List.map_id'' (fun _ ↦ rfl), finDFAComplNonempty_accepts, finENFAToDFA_accepts,
      boundedStackENFA_accepts]
    rfl
  rw [hlang]
  constructor
  · intro hne n
    rw [dnregGrammar_le_iff]
    intro w _ hw_ne
    by_cases hw : w ∈ G.toCFG.language
    · by_contra hgt
      apply hne
      refine ⟨w, hw, ?_, hw_ne⟩
      intro hmem
      have hmem' : w ∈ langBoundedDnreg G.toCFG c := hmem
      rw [mem_langBoundedDnreg_iff] at hmem'
      rcases hmem' with ⟨k, hk, hd⟩
      have hle := dnregWord_le_of_deriv G.toCFG hd
      omega
    · rw [dnregWord_eq_zero_of_not_mem _ hw]; exact Nat.zero_le _
  · rintro hall ⟨w, hw, hnot, hw_ne⟩
    have hle := (dnregGrammar_le_iff G.toCFG).mp (hall w.length) w rfl hw_ne
    exact hnot ((mem_langBoundedDnreg_iff G.toCFG c w).mpr
      ⟨dnregWord G.toCFG w, hle, exists_deriv_dnregWord G.toCFG hw⟩)

/-- `decDnregLe` is primitive recursive. -/
theorem primrec_decDnregLe : Primrec₂ decDnregLe := by
  have hcfg : Primrec (fun p : FinCFG × ℕ ↦
      finCFGInterDFA p.1 (finDFAComplNonempty (finENFAToDFA (boundedStackENFA p.1 p.2)))) :=
    primrec_finCFGInterDFA.comp Primrec.fst
      (primrec_finDFAComplNonempty.comp
        (primrec_finENFAToDFA.comp (primrec_boundedStackENFA.comp Primrec.fst Primrec.snd)))
  exact ((Primrec.dom_bool Bool.not).comp (primrec_finCFGNonempty.comp hcfg)).to₂

/-- Primitive recursiveness of `∀ n, dnregGrammar G.toCFG n ≤ c` (`main.tex:219-221`). -/
theorem FinCFG.primrecPred_dnreg_le :
    PrimrecPred (fun p : FinCFG × ℕ ↦ ∀ n : ℕ, dnregGrammar p.1.toCFG n ≤ p.2) :=
  (Primrec.eq.comp (primrec_decDnregLe.comp Primrec.fst Primrec.snd) (Primrec.const true)).of_eq
    fun ⟨G, c⟩ ↦ decDnregLe_eq_true_iff G c

/-- **Theorem `egal_constanta` (`main.tex:219-221`)**: For any finite context-free grammar `G` and
`c : ℕ`, it is algorithmically decidable whether `dnreg_G(n) ≤ c` for all `n`. -/
theorem FinCFG.computablePred_dnreg_le :
    ComputablePred (fun p : FinCFG × ℕ ↦ ∀ n : ℕ, dnregGrammar p.1.toCFG n ≤ p.2) :=
  FinCFG.primrecPred_dnreg_le.computablePred

end Papers.arxiv_2309_02749
