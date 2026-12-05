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

public import Papers.arxiv_2309_02749.CFGCore
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 8a): Bounded-Stack QCNF Semantics and Level-Vector Simulation

Core bounded-stack semantics and level-by-level bit-vector simulation for the Theorem at
`main.tex:310-312` of Victor Mitrana and Mihaela Păun, *"On the Degree of
Extension of Some Models Defining Non-Regular Languages"* (`arXiv:2309.02749`).

## Main definitions

* `Papers.arxiv_2309_02749.QCNFPushClose`, `qcnfRead`, `qcnfStep`, `qcnfInit`, `qcnfRun`:
  bounded-stack leftmost-derivation semantics for a grammar in quasi Chomsky normal form.
* `Papers.arxiv_2309_02749.LevelTable`, `encLevelTable`: level-indexed bit-vector tables
  representing stack sets of height at most `k + 1` in base `p = |N|`.
* `Papers.arxiv_2309_02749.initLevels`, `readLevels`, `pushCloseLevels`, `stepLevels`,
  `acceptsLevelTable`, `acceptsLevels`: executable level-by-level bit-vector simulation.
* `Papers.arxiv_2309_02749.fixedWordWidth`, `fixedWordTok`: fixed-width binary token encoding
  for finite alphabets.

## Main results

* `mem_language_iff_nil_mem_qcnfRun`: for a QCNF grammar with `dnregGrammar G w.length ≤ k`,
  `w ∈ G.language ↔ [] ∈ qcnfRun G k w`.
* `acceptsLevels_eq_true_iff`: the bit-vector simulation matches `qcnfRun`.
* `length_encLevelTable_le`: a `(k + 2)`-level table has encoded bit-length at most
  `(4 * p + 4) * p ^ k`.
-/

public section

namespace Papers.arxiv_2309_02749

open Turing Turing.MultiTapeTM

/-! ### Section 1: Bounded-stack QCNF semantics (`QCNFPushClose`, `qcnfRun`) -/

section BoundedStack

variable {T : Type*} (G : ContextFreeGrammar T)

/-- Push-closure of a set `S` of nonterminal stacks under QCNF binary rules `A → BC`, keeping stack
length at most `k + 1`. -/
inductive QCNFPushClose (k : ℕ) (S : Set (List G.NT)) : List G.NT → Prop where
  | base {γ : List G.NT} : γ ∈ S → γ.length ≤ k + 1 → QCNFPushClose k S γ
  | push {A B C : G.NT} {γ : List G.NT} :
      QCNFPushClose k S (A :: γ) →
      ⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ ∈ G.rules →
      (B :: C :: γ).length ≤ k + 1 →
      QCNFPushClose k S (B :: C :: γ)

/-- Monotonicity of `QCNFPushClose` in the base set. -/
theorem QCNFPushClose.mono {k : ℕ} {S₁ S₂ : Set (List G.NT)} (hsub : S₁ ⊆ S₂) {γ : List G.NT}
    (h : QCNFPushClose G k S₁ γ) : QCNFPushClose G k S₂ γ := by
  induction h with
  | base hmem hlen => exact .base (hsub hmem) hlen
  | push _ hr hlen ih => exact .push ih hr hlen

/-- Every stack in `QCNFPushClose G k S` has length at most `k + 1`. -/
theorem QCNFPushClose.length_le {k : ℕ} {S : Set (List G.NT)} {γ : List G.NT}
    (h : QCNFPushClose G k S γ) : γ.length ≤ k + 1 := by
  induction h with
  | base _ hlen => exact hlen
  | push _ _ hlen _ => exact hlen

/-- Idempotence of `QCNFPushClose`. -/
theorem QCNFPushClose.idem {k : ℕ} {S : Set (List G.NT)} {γ : List G.NT}
    (h : QCNFPushClose G k { δ | QCNFPushClose G k S δ } γ) : QCNFPushClose G k S γ := by
  induction h with
  | base hmem _ => exact hmem
  | push _ hr hlen ih => exact .push ih hr hlen

/-- Reading terminal `a` from a set `S` of stacks via QCNF rules `A → aB` (neutral) and `A → a`
(pop). -/
def qcnfRead (a : T) (S : Set (List G.NT)) : Set (List G.NT) :=
  { γ' | (∃ A B γ, (A :: γ) ∈ S ∧
            ⟨A, [Symbol.terminal a, Symbol.nonterminal B]⟩ ∈ G.rules ∧ γ' = B :: γ) ∨
         (∃ A, (A :: γ') ∈ S ∧ ⟨A, [Symbol.terminal a]⟩ ∈ G.rules) }

/-- One step of the bounded-stack QCNF recognizer on terminal `a`: read `a` then push-close. -/
def qcnfStep (k : ℕ) (S : Set (List G.NT)) (a : T) : Set (List G.NT) :=
  { γ | QCNFPushClose G k (qcnfRead G a S) γ }

/-- Initial reachable stack set for budget `k`: push-closure of `{[G.initial]}`. -/
def qcnfInit (k : ℕ) : Set (List G.NT) :=
  { γ | QCNFPushClose G k {[G.initial]} γ }

/-- Reachable stacks after reading terminal word `w` with stack-height budget `k + 1`. -/
def qcnfRun (k : ℕ) (w : List T) : Set (List G.NT) :=
  w.foldl (qcnfStep G k) (qcnfInit G k)

private lemma derives_of_pushClose {k : ℕ} {S : Set (List G.NT)} {u : List T}
    (hS : ∀ γ ∈ S, G.Derives [Symbol.nonterminal G.initial]
      (u.map Symbol.terminal ++ γ.map Symbol.nonterminal))
    {γ : List G.NT} (h : QCNFPushClose G k S γ) :
    G.Derives [Symbol.nonterminal G.initial]
      (u.map Symbol.terminal ++ γ.map Symbol.nonterminal) := by
  induction h with
  | base hmem _ => exact hS _ hmem
  | @push A B C γ _ hr _ ih =>
    have hstep : G.Derives
        (u.map Symbol.terminal ++ [Symbol.nonterminal A] ++ γ.map Symbol.nonterminal)
        (u.map Symbol.terminal ++ [Symbol.nonterminal B, Symbol.nonterminal C] ++
          γ.map Symbol.nonterminal) :=
      Relation.ReflTransGen.single
        ⟨_, hr, (ContextFreeRule.Rewrites.input_output.append_left _).append_right _⟩
    have ih' : G.Derives [Symbol.nonterminal G.initial]
        (u.map Symbol.terminal ++ [Symbol.nonterminal A] ++ γ.map Symbol.nonterminal) := by
      simpa [List.append_assoc] using ih
    simpa [List.append_assoc] using ih'.trans hstep

private lemma derives_of_mem_qcnfRun {k : ℕ} (w : List T) :
    ∀ γ ∈ qcnfRun G k w,
      G.Derives [Symbol.nonterminal G.initial]
        (w.map Symbol.terminal ++ γ.map Symbol.nonterminal) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro γ hγ
    refine derives_of_pushClose G (u := []) (fun δ hδ ↦ ?_) hγ
    rw [Set.mem_singleton_iff] at hδ
    subst hδ
    simpa using ContextFreeGrammar.Derives.refl _
  | append_singleton w a ih =>
    intro γ hγ
    simp only [qcnfRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at hγ
    refine derives_of_pushClose G (u := w ++ [a]) (fun δ hδ ↦ ?_) hγ
    rcases hδ with ⟨A, B, γ₀, hmem, hr, rfl⟩ | ⟨A, hmem, hr⟩
    · have hprev : G.Derives [Symbol.nonterminal G.initial]
          (w.map Symbol.terminal ++ [Symbol.nonterminal A] ++ γ₀.map Symbol.nonterminal) := by
        simpa [List.append_assoc] using ih (A :: γ₀) hmem
      have hstep : G.Derives
          (w.map Symbol.terminal ++ [Symbol.nonterminal A] ++ γ₀.map Symbol.nonterminal)
          (w.map Symbol.terminal ++ [Symbol.terminal a, Symbol.nonterminal B] ++
            γ₀.map Symbol.nonterminal) :=
        Relation.ReflTransGen.single
          ⟨_, hr, (ContextFreeRule.Rewrites.input_output.append_left _).append_right _⟩
      simpa [List.map_append, List.append_assoc] using hprev.trans hstep
    · have hprev : G.Derives [Symbol.nonterminal G.initial]
          (w.map Symbol.terminal ++ [Symbol.nonterminal A] ++ δ.map Symbol.nonterminal) := by
        simpa [List.append_assoc] using ih (A :: δ) hmem
      have hstep : G.Derives
          (w.map Symbol.terminal ++ [Symbol.nonterminal A] ++ δ.map Symbol.nonterminal)
          (w.map Symbol.terminal ++ [Symbol.terminal a] ++ δ.map Symbol.nonterminal) :=
        Relation.ReflTransGen.single
          ⟨_, hr, (ContextFreeRule.Rewrites.input_output.append_left _).append_right _⟩
      simpa [List.map_append, List.append_assoc] using hprev.trans hstep

private lemma foldl_qcnfStep_pushClosed (k : ℕ) (S : Set (List G.NT)) (u : List T) :
    ∀ γ, QCNFPushClose G k (u.foldl (qcnfStep G k) { δ | QCNFPushClose G k S δ }) γ →
      γ ∈ u.foldl (qcnfStep G k) { δ | QCNFPushClose G k S δ } := by
  induction u using List.reverseRecOn with
  | nil => intro γ hγ; exact QCNFPushClose.idem G hγ
  | append_singleton u a _ =>
    intro γ hγ
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, qcnfStep] at hγ ⊢
    exact QCNFPushClose.idem G hγ

private lemma complete_qcnfRun_of_parseTree {G : ContextFreeGrammar T}
    (hQ : IsQuasiChomskyNormalForm G) {k : ℕ} :
    ∀ (n : ℕ) (A : G.NT) (t : ParseTree G (Symbol.nonterminal A)),
      t.size = n →
      ∀ (S : Set (List G.NT)) (δ : List G.NT),
        1 + t.nonregCount + δ.length ≤ k + 1 →
        QCNFPushClose G k S (A :: δ) →
        δ ∈ t.yield.foldl (qcnfStep G k) { γ | QCNFPushClose G k S γ } := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A t hsize S δ hbud hmem
    cases t with
    | node r hr ch =>
      cases r with
      | mk lhs rhs =>
        rcases hQ ⟨lhs, rhs⟩ hr with ⟨a, hout⟩ | ⟨a, B, hout⟩ | ⟨B, C, hout⟩
        · simp only at hout; subst hout
          cases ch with
          | cons t1 ch1 =>
            cases t1 with
            | leaf _ =>
              cases ch1 with
              | nil =>
                simp only [ParseTree.yield_node, ParseForest.yield_cons, ParseTree.yield_leaf,
                  ParseForest.yield_nil, List.append_nil, List.foldl_cons, List.foldl_nil]
                exact QCNFPushClose.base (Or.inr ⟨lhs, hmem, hr⟩) (by omega)
        · simp only at hout; subst hout
          cases ch with
          | cons t1 ch1 =>
            cases t1 with
            | leaf _ =>
              cases ch1 with
              | cons tB ch2 =>
                cases ch2 with
                | nil =>
                  have hreg : IsRegularRule
                      (⟨lhs, [Symbol.terminal a, Symbol.nonterminal B]⟩ :
                        ContextFreeRule T G.NT) :=
                    (isRegularRule_iff _).mpr (Or.inr ⟨[a], B, by simp⟩)
                  have hnr :
                      (ParseTree.node ⟨lhs, _⟩ hr (.cons (.leaf a) (.cons tB .nil))).nonregCount
                        = tB.nonregCount := by
                    simp [hreg]
                  have hsB : tB.size < n := by rw [← hsize]; simp; omega
                  have hstep : QCNFPushClose G k
                      (qcnfRead G a { γ | QCNFPushClose G k S γ }) (B :: δ) :=
                    QCNFPushClose.base (Or.inl ⟨lhs, B, δ, hmem, hr, rfl⟩) (by simp; omega)
                  simp only [ParseTree.yield_node, ParseForest.yield_cons, ParseTree.yield_leaf,
                    ParseForest.yield_nil, List.append_nil, List.singleton_append, List.foldl_cons]
                  exact ih tB.size hsB B tB rfl (qcnfRead G a { γ | QCNFPushClose G k S γ }) δ
                    (by omega) hstep
        · simp only at hout; subst hout
          cases ch with
          | cons tB ch1 =>
            cases ch1 with
            | cons tC ch2 =>
              cases ch2 with
              | nil =>
                have hnotreg : ¬ IsRegularRule
                    (⟨lhs, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ :
                      ContextFreeRule T G.NT) :=
                  (hQ.isQuasiNormalForm.not_isRegularRule_iff hr).mpr ⟨[B, C], le_rfl, rfl⟩
                have hnr : (ParseTree.node ⟨lhs, _⟩ hr (.cons tB (.cons tC .nil))).nonregCount =
                    1 + tB.nonregCount + tC.nonregCount := by
                  simp [hnotreg]; omega
                have hsB : tB.size < n := by rw [← hsize]; simp; omega
                have hsC : tC.size < n := by rw [← hsize]; simp; omega
                have hpush : QCNFPushClose G k S (B :: C :: δ) :=
                  QCNFPushClose.push hmem hr (by simp; omega)
                have hmid : C :: δ ∈
                    tB.yield.foldl (qcnfStep G k) { γ | QCNFPushClose G k S γ } :=
                  ih tB.size hsB B tB rfl S (C :: δ) (by simp; omega) hpush
                have hmid' : QCNFPushClose G k
                    (tB.yield.foldl (qcnfStep G k) { γ | QCNFPushClose G k S γ }) (C :: δ) :=
                  QCNFPushClose.base hmid (by simp; omega)
                have hfin := ih tC.size hsC C tC rfl
                  (tB.yield.foldl (qcnfStep G k) { γ | QCNFPushClose G k S γ }) δ
                  (by omega) hmid'
                have hclosed : { γ | QCNFPushClose G k
                    (tB.yield.foldl (qcnfStep G k) { γ | QCNFPushClose G k S γ }) γ } =
                    tB.yield.foldl (qcnfStep G k) { γ | QCNFPushClose G k S γ } := by
                  ext γ
                  exact ⟨foldl_qcnfStep_pushClosed G k S tB.yield γ, fun hγ ↦
                    QCNFPushClose.base hγ (by
                      cases htB : tB.yield using List.reverseRecOn with
                      | nil => rw [htB] at hγ; exact hγ.length_le
                      | append_singleton u a =>
                        rw [htB, List.foldl_append, List.foldl_cons, List.foldl_nil] at hγ
                        exact hγ.length_le)⟩
                rw [hclosed] at hfin
                simpa [List.foldl_append] using hfin

/-- For a QCNF grammar `G` and any word `w` with `dnregGrammar G w.length ≤ k`, `w ∈ G.language`
iff the empty stack is reachable in `qcnfRun G k w`. -/
theorem mem_language_iff_nil_mem_qcnfRun [Finite T] {G : ContextFreeGrammar T}
    (hQ : IsQuasiChomskyNormalForm G) {k : ℕ} {w : List T}
    (hk : dnregGrammar G w.length ≤ k) :
    w ∈ G.language ↔ [] ∈ qcnfRun G k w := by
  constructor
  · intro hw
    have hne : w ≠ [] := fun h0 ↦ hQ.isQuasiNormalForm.isProper.not_mem_language_nil (h0 ▸ hw)
    have hdw : dnregWord G w ≤ k := (dnregGrammar_le_iff G).mp hk w rfl hne
    have hd : CFGDeriv G [Symbol.nonterminal G.initial] (w.map Symbol.terminal) (dnregWord G w) :=
      exists_deriv_dnregWord G hw
    rcases (cfgDeriv_iff_exists_parseTree).mp hd with ⟨t, hy, hnr⟩
    have hinit : QCNFPushClose G k {[G.initial]} [G.initial] :=
      QCNFPushClose.base (Set.mem_singleton _) (by simp)
    have hres := complete_qcnfRun_of_parseTree hQ t.size G.initial t rfl {[G.initial]} []
      (by simp [hnr]; omega) hinit
    simpa [qcnfRun, qcnfInit, hy] using hres
  · intro hmem
    have hd := derives_of_mem_qcnfRun G w [] hmem
    simpa [ContextFreeGrammar.mem_language_iff] using hd

end BoundedStack

/-! ### Section 3: Fixed-width binary alphabet encoding and `blockMap` -/

section BlockMap

/-- Fixed bit-width for encoding elements of a finite type `T`, at least `1`. -/
def fixedWordWidth (T : Type) [Fintype T] : ℕ :=
  max 1 (Nat.clog 2 (Fintype.card T))

/-- `fixedWordWidth T` is always positive. -/
theorem fixedWordWidth_pos (T : Type) [Fintype T] : 0 < fixedWordWidth T :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- `Fintype.card T ≤ 2 ^ fixedWordWidth T`. -/
theorem card_le_two_pow_fixedWordWidth (T : Type) [Fintype T] :
    Fintype.card T ≤ 2 ^ fixedWordWidth T :=
  (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

/-- Little-endian `b`-bit binary encoding of a natural number `n`. -/
def natToBits (b n : ℕ) : List Bool :=
  List.ofFn fun i : Fin b ↦ n.testBit i.val

/-- `natToBits b n` has length `b`. -/
@[simp] theorem length_natToBits (b n : ℕ) : (natToBits b n).length = b := by
  simp [natToBits]

/-- `natToBits b` is injective on naturals strictly below `2 ^ b`. -/
theorem natToBits_inj {b n₁ n₂ : ℕ} (h₁ : n₁ < 2 ^ b) (h₂ : n₂ < 2 ^ b)
    (heq : natToBits b n₁ = natToBits b n₂) : n₁ = n₂ := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · have hget := congrArg (fun l : List Bool ↦ l[i]?) heq
    simpa [natToBits, hi] using hget
  · have hge : b ≤ i := Nat.le_of_not_lt hi
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h₁ (Nat.pow_le_pow_right (by decide) hge)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h₂ (Nat.pow_le_pow_right (by decide) hge))]

/-- Fixed-width binary encoding of elements of `T` via `Fintype.equivFin T`. -/
noncomputable def fixedWordTok (T : Type) [Fintype T] : T ↪ List Bool :=
  ⟨fun a ↦ natToBits (fixedWordWidth T) (Fintype.equivFin T a).val, fun a b h ↦ by
    have hlt := card_le_two_pow_fixedWordWidth T
    have ha : (Fintype.equivFin T a).val < 2 ^ fixedWordWidth T :=
      lt_of_lt_of_le (Fintype.equivFin T a).isLt hlt
    have hb : (Fintype.equivFin T b).val < 2 ^ fixedWordWidth T :=
      lt_of_lt_of_le (Fintype.equivFin T b).isLt hlt
    exact (Fintype.equivFin T).injective (Fin.ext (natToBits_inj ha hb h))⟩

/-- Every token of `fixedWordTok T` has exact length `fixedWordWidth T`. -/
@[simp] theorem length_fixedWordTok (T : Type) [Fintype T] (a : T) :
    (fixedWordTok T a).length = fixedWordWidth T := by
  change (natToBits (fixedWordWidth T) (Fintype.equivFin T a).val).length = fixedWordWidth T
  exact length_natToBits _ _

/-- Every token of `fixedWordTok T` is nonempty. -/
theorem fixedWordTok_ne_nil (T : Type) [Fintype T] (a : T) : fixedWordTok T a ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [length_fixedWordTok, List.length_nil] at this
  have := fixedWordWidth_pos T
  omega

/-- Partition `l` into contiguous blocks of length `m` (discarding any trailing partial block of
length `< m`) and map each `m`-block to an `n`-block via `f`. -/
def blockMap (m n : ℕ) (f : (Fin m → Bool) → (Fin n → Bool)) (l : List Bool) : List Bool :=
  if m = 0 then []
  else if hlen : m ≤ l.length then
    List.ofFn (f fun i ↦ l[i.val]'(lt_of_lt_of_le i.isLt hlen)) ++ blockMap m n f (l.drop m)
  else []
termination_by l.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- `blockMap` returns `[]` on lists strictly shorter than `m`. -/
theorem blockMap_eq_nil_of_lt {m n : ℕ} (f : (Fin m → Bool) → (Fin n → Bool)) {l : List Bool}
    (hlt : l.length < m) : blockMap m n f l = [] := by
  rw [blockMap]
  split_ifs with hm hlen
  · rfl
  · omega
  · rfl

/-- Unfolding `blockMap` on `u ++ v` when `u.length = m` (`m > 0`). -/
theorem blockMap_append_eq {m n : ℕ} (hm : 0 < m) (f : (Fin m → Bool) → (Fin n → Bool))
    (u v : List Bool) (hu : u.length = m) :
    blockMap m n f (u ++ v) =
      List.ofFn (f fun i ↦ u[i.val]'(by omega)) ++ blockMap m n f v := by
  rw [blockMap]
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hlen : m ≤ (u ++ v).length := by simp [hu]
  simp only [hm0, ↓reduceIte, hlen, ↓reduceDIte]
  congr 1
  · congr 2
    funext i
    exact List.getElem_append_left (by omega)
  · rw [List.drop_left' hu]

/-- Length of `blockMap m n f l` for `m > 0`. -/
theorem length_blockMap {m n : ℕ} (hm : 0 < m) (f : (Fin m → Bool) → (Fin n → Bool))
    (l : List Bool) : (blockMap m n f l).length = (l.length / m) * n := by
  obtain ⟨L, hL⟩ : ∃ L, l.length = L := ⟨_, rfl⟩
  induction L using Nat.strong_induction_on generalizing l with
  | _ L ih =>
    by_cases hlen : m ≤ l.length
    · have htake : (l.take m).length = m := by simp [hlen]
      have hsplit : l = l.take m ++ l.drop m := (List.take_append_drop m l).symm
      rw [hsplit, blockMap_append_eq hm f _ _ htake, List.length_append, List.length_ofFn]
      have hdrop_lt : (l.drop m).length < L := by simp [List.length_drop]; omega
      rw [ih (l.drop m).length hdrop_lt (l.drop m) rfl, List.length_drop]
      have hdiv : (l.length - m) / m + 1 = l.length / m := by
        conv_rhs => rw [← Nat.sub_add_cancel hlen]
        rw [Nat.add_div_right _ hm]
      calc n + (l.length - m) / m * n = ((l.length - m) / m + 1) * n := by ring
        _ = (l.length / m) * n := by rw [hdiv]
        _ = ((l.take m ++ l.drop m).length / m) * n := by rw [← hsplit]
    · rw [blockMap_eq_nil_of_lt f (Nat.lt_of_not_ge hlen), List.length_nil,
        Nat.div_eq_of_lt (Nat.lt_of_not_ge hlen), zero_mul]

/-- Indexing into `blockMap m n f l`. -/
theorem getElem_blockMap {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (f : (Fin m → Bool) → (Fin n → Bool)) (l : List Bool) (i : ℕ)
    (hi : i < (blockMap m n f l).length) :
    (blockMap m n f l)[i] =
      f (fun j ↦ l[(i / n) * m + j.val]'(by
        rw [length_blockMap hm] at hi
        have hq : i / n < l.length / m := (Nat.div_lt_iff_lt_mul hn).mpr hi
        have h1 : (i / n + 1) * m ≤ (l.length / m) * m := Nat.mul_le_mul_right m hq
        have h2 : (l.length / m) * m ≤ l.length := Nat.div_mul_le_self l.length m
        have : (i / n) * m + m = (i / n + 1) * m := by ring
        omega)) ⟨i % n, Nat.mod_lt i hn⟩ := by
  obtain ⟨L, hL⟩ : ∃ L, l.length = L := ⟨_, rfl⟩
  induction L using Nat.strong_induction_on generalizing l i with
  | _ L ih =>
    have hlen : m ≤ l.length := by
      rw [length_blockMap hm] at hi
      by_contra hlt
      rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt), zero_mul] at hi
      omega
    have htake : (l.take m).length = m := by simp [hlen]
    have hsplit : l = l.take m ++ l.drop m := (List.take_append_drop m l).symm
    have hbm := blockMap_append_eq hm f (l.take m) (l.drop m) htake
    rw [← hsplit] at hbm
    by_cases hilt : i < n
    · have hdiv0 : i / n = 0 := Nat.div_eq_of_lt hilt
      have hmod : i % n = i := Nat.mod_eq_of_lt hilt
      have hget : (blockMap m n f l)[i] =
          (List.ofFn (f fun j ↦ (l.take m)[j.val]'(by omega)))[i]'(by simp [hilt]) := by
        simp only [hbm]
        exact List.getElem_append_left (by simp [hilt])
      rw [hget, List.getElem_ofFn]
      congr 1
      · funext j; simp [hdiv0]
      · exact Fin.ext hmod.symm
    · have hge : n ≤ i := Nat.le_of_not_lt hilt
      have hi' : i - n < (blockMap m n f (l.drop m)).length := by
        rw [hbm, List.length_append, List.length_ofFn] at hi
        omega
      have hdrop_lt : (l.drop m).length < L := by simp [List.length_drop]; omega
      have hrec := ih (l.drop m).length hdrop_lt (l.drop m) (i - n) hi' rfl
      have hget : (blockMap m n f l)[i] = (blockMap m n f (l.drop m))[i - n] := by
        simp only [hbm]
        rw [List.getElem_append_right (by simp [hge])]
        simp only [List.length_ofFn]
      rw [hget, hrec]
      have hdiv : (i - n) / n + 1 = i / n := by
        conv_rhs => rw [← Nat.sub_add_cancel hge]
        rw [Nat.add_div_right _ hn]
      have hmod : (i - n) % n = i % n := by
        conv_rhs => rw [← Nat.sub_add_cancel hge]
        exact (Nat.add_mod_right (i - n) n).symm
      congr 1
      · funext j
        rw [List.getElem_drop]
        congr 1
        rw [← hdiv]; ring
      · exact Fin.ext hmod

/-- Bitwise OR of two bitstrings, padding the shorter one with `false`. -/
def orBits : List Bool → List Bool → List Bool
  | [], v => v
  | u, [] => u
  | a :: u, b :: v => (a || b) :: orBits u v

/-- `orBits [] v = v`. -/
@[simp] theorem orBits_nil_left (v : List Bool) : orBits [] v = v := by
  cases v <;> rfl

/-- `orBits u [] = u`. -/
@[simp] theorem orBits_nil_right (u : List Bool) : orBits u [] = u := by
  cases u <;> rfl

/-- `orBits (a :: u) (b :: v) = (a || b) :: orBits u v`. -/
@[simp] theorem orBits_cons_cons (a b : Bool) (u v : List Bool) :
    orBits (a :: u) (b :: v) = (a || b) :: orBits u v := by
  rw [orBits]

/-- Length of `orBits u v`. -/
@[simp] theorem length_orBits (u v : List Bool) :
    (orBits u v).length = max u.length v.length := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v => simp [orBits, ih]

/-- Indexing into `orBits u v` when both lists have equal length. -/
theorem getElem_orBits_of_length_eq {u v : List Bool} (heq : u.length = v.length) (i : ℕ)
    (hi : i < u.length) :
    (orBits u v)[i]'(by rw [length_orBits, heq, max_self]; exact heq ▸ hi) =
      (u[i] || v[i]'(heq ▸ hi)) := by
  induction u generalizing v i with
  | nil => simp at hi
  | cons a u ih =>
    cases v with
    | nil => simp at heq
    | cons b v =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [orBits, List.getElem_cons_succ]
        exact ih (Nat.succ.inj heq) i (Nat.lt_of_succ_lt_succ hi)

private lemma getElem_congr_list {L₁ L₂ : List Bool} (h : L₁ = L₂) (i : ℕ) (h1 : i < L₁.length) :
    L₁[i]'h1 = L₂[i]'(h ▸ h1) := by
  subst h; rfl

end BlockMap

/-! ### Section 4: Level-by-level bit-vector simulation (`LevelTable`) -/

section LevelSimulation

/-- A table of at least two bit-vectors whose `j`-th level has exact length `p ^ j`. -/
abbrev LevelTable (p : ℕ) :=
  { S : List (List Bool) // 2 ≤ S.length ∧ ∀ j (hj : j < S.length), S[j].length = p ^ j }

/-- Framing encoding of a `LevelTable p` as `encList encBits S.val`. -/
@[expose] def encLevelTable (p : ℕ) : LevelTable p ↪ List Bool :=
  ⟨fun S ↦ encList encBits S.val, fun _ _ h ↦ Subtype.ext ((encList encBits).injective h)⟩

/-- Unfolding `encLevelTable`. -/
@[simp] theorem encLevelTable_apply (p : ℕ) (S : LevelTable p) :
    encLevelTable p S = encList encBits S.val := rfl

/-- Length of `encList encBits S` as a sum over levels. -/
theorem length_encList_bits (S : List (List Bool)) :
    (encList encBits S).length = ∑ j ∈ Finset.range S.length, (2 * (S[j]?.getD []).length + 1) := by
  induction S with
  | nil => simp
  | cons L rest ih =>
    rw [encList_cons, List.length_append, length_frame, encBits_apply, ih,
      List.length_cons, Finset.sum_range_succ']
    simp [Nat.add_comm]

/-- Sum of geometric series bound for base `p ≥ 2`: `∑_{j < n} p^j ≤ p^n`. -/
theorem sum_pow_le_pow {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    ∑ j ∈ Finset.range n, p ^ j ≤ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h2 : 2 * p ^ n ≤ p ^ n * p := by
      calc 2 * p ^ n = p ^ n * 2 := by ring
        _ ≤ p ^ n * p := Nat.mul_le_mul_left _ hp
    omega

/-- Encoded length of a `LevelTable p` with `k + 2` levels (`p ≥ 2`) is at most `(4*p + 4) * p^k`.
-/
theorem length_encLevelTable_le {p : ℕ} (hp : 2 ≤ p) {S : LevelTable p} {k : ℕ}
    (hlen : S.val.length = k + 2) :
    (encLevelTable p S).length ≤ (4 * p + 4) * p ^ k := by
  rw [encLevelTable_apply, length_encList_bits, hlen]
  have hexact : ∑ j ∈ Finset.range (k + 2), (2 * (S.val[j]?.getD []).length + 1) =
      2 * (∑ j ∈ Finset.range (k + 2), p ^ j) + (k + 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < S.val.length := by rw [hlen]; exact Finset.mem_range.mp hj
    rw [List.getElem?_eq_getElem hj', Option.getD_some, S.property.2 j hj']
  rw [hexact]
  have hgeom : ∑ j ∈ Finset.range (k + 2), p ^ j ≤ 2 * (p * p ^ k) := by
    rw [Finset.sum_range_succ]
    have hprev := sum_pow_le_pow hp (k + 1)
    rw [pow_succ'] at hprev ⊢
    omega
  have hk_le : k ≤ p ^ k :=
    Nat.le_of_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp k))
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
  nlinarith

/-- The sum of `p ^ j + 1` over all levels of `S : LevelTable p` is bounded by
`(encLevelTable p S).length`. -/
theorem sum_pow_add_one_le_length_encLevelTable {p : ℕ} (S : LevelTable p) :
    ∑ j ∈ Finset.range S.val.length, (p ^ j + 1) ≤ (encLevelTable p S).length := by
  rw [encLevelTable_apply, length_encList_bits]
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j < S.val.length := Finset.mem_range.mp hj
  rw [List.getElem?_eq_getElem hj', Option.getD_some, S.property.2 j hj']
  omega

section FixedGrammar

variable {T : Type} (G : ContextFreeGrammar T) {p : ℕ} (eNT : G.NT ≃ Fin p)

/-- Base-`p` index of a stack `γ : List G.NT` with the top symbol as least significant digit. -/
def stackIdx : List G.NT → ℕ
  | [] => 0
  | A :: γ => (eNT A).val + p * stackIdx γ

/-- `stackIdx γ < p ^ γ.length`. -/
theorem stackIdx_lt (γ : List G.NT) : stackIdx G eNT γ < p ^ γ.length := by
  induction γ with
  | nil => simp [stackIdx]
  | cons A γ ih =>
    simp only [stackIdx, List.length_cons, pow_succ']
    have hA : (eNT A).val < p := (eNT A).isLt
    nlinarith

/-- Block map function for neutral transitions `A → aB` on a `p`-block. -/
def neutralBlock [DecidableEq T] [DecidableEq G.NT] (a : T) (c : Fin p → Bool) (B : Fin p) : Bool :=
  decide (∃ A : Fin p, c A = true ∧
    ⟨eNT.symm A, [Symbol.terminal a, Symbol.nonterminal (eNT.symm B)]⟩ ∈ G.rules)

/-- Block map function for pop transitions `A → a` on a `p`-block. -/
def popBlock [DecidableEq T] [DecidableEq G.NT] (a : T) (c : Fin p → Bool) (_ : Fin 1) : Bool :=
  decide (∃ A : Fin p, c A = true ∧ ⟨eNT.symm A, [Symbol.terminal a]⟩ ∈ G.rules)

/-- Block map function for push transitions `A → BC` on a `p`-block. -/
def pushBlock [DecidableEq T] [DecidableEq G.NT] (hp0 : 0 < p) (c : Fin p → Bool)
    (k : Fin (p * p)) : Bool :=
  let B : Fin p := ⟨k.val % p, Nat.mod_lt k.val hp0⟩
  let C : Fin p := ⟨k.val / p, (Nat.div_lt_iff_lt_mul hp0).mpr (by simp)⟩
  decide (∃ A : Fin p, c A = true ∧
    ⟨eNT.symm A, [Symbol.nonterminal (eNT.symm B), Symbol.nonterminal (eNT.symm C)]⟩ ∈ G.rules)

/-- Neutral transition on a single level bit-vector. -/
@[expose] def levelNeutral [DecidableEq T] [DecidableEq G.NT] (a : T) (L : List Bool) : List Bool :=
  blockMap p p (neutralBlock G eNT a) L

/-- Pop transition on a single level bit-vector. -/
@[expose] def levelPop [DecidableEq T] [DecidableEq G.NT] (a : T) (L : List Bool) : List Bool :=
  blockMap p 1 (popBlock G eNT a) L

/-- Push transition on a single level bit-vector. -/
@[expose] def levelPush [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (L : List Bool) :
    List Bool :=
  blockMap p (p * p) (pushBlock G eNT (by omega)) L

/-- Initial level-1 bit-vector (indicator of `[G.initial]`). -/
def initLevel1 [DecidableEq G.NT] : List Bool :=
  List.ofFn fun i : Fin p ↦ decide (eNT.symm i = G.initial)

/-- Length of `levelNeutral`. -/
theorem length_levelNeutral [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (a : T)
    (L : List Bool) : (levelNeutral G eNT a L).length = (L.length / p) * p :=
  length_blockMap (by omega) _ L

/-- Length of `levelPop`. -/
theorem length_levelPop [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (a : T) (L : List Bool) :
    (levelPop G eNT a L).length = L.length / p := by
  unfold levelPop
  simpa using length_blockMap (by omega) (popBlock G eNT a) L

/-- Length of `levelPush`. -/
theorem length_levelPush [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (L : List Bool) :
    (levelPush G eNT hp L).length = (L.length / p) * (p * p) :=
  length_blockMap (by omega) _ L

/-- Length of `initLevel1`. -/
@[simp] theorem length_initLevel1 [DecidableEq G.NT] : (initLevel1 G eNT).length = p := by
  simp [initLevel1]

/-- Iterating `levelPush` `j` times on `initLevel1` has length `p ^ (j + 1)`. -/
theorem length_iterate_levelPush [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (j : ℕ) :
    ((levelPush G eNT hp)^[j] (initLevel1 G eNT)).length = p ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', length_levelPush, ih, pow_succ,
      Nat.mul_div_cancel _ (by omega : 0 < p)]
    ring

/-- Raw list of `k + 2` initial push-closed levels. -/
def initLevelsList [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (k : ℕ) : List (List Bool) :=
  [false] :: (List.range (k + 1)).map (fun j ↦ (levelPush G eNT hp)^[j] (initLevel1 G eNT))

/-- Initial `LevelTable p` for budget `k`. -/
def initLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (k : ℕ) : LevelTable p :=
  ⟨initLevelsList G eNT hp k, by simp [initLevelsList], fun j hj ↦ by
    cases j with
    | zero => simp [initLevelsList]
    | succ j =>
      simp only [initLevelsList, List.length_cons, List.length_map, List.length_range] at hj
      simp only [initLevelsList, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      exact length_iterate_levelPush G eNT hp j⟩

/-- Underlying level list of `initLevels`. -/
theorem initLevels_val [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (k : ℕ) :
    (initLevels G eNT hp k).val =
      [false] ::
        (List.range (k + 1)).map (fun j ↦ (levelPush G eNT hp)^[j] (initLevel1 G eNT)) := by
  unfold initLevels initLevelsList; rfl

/-- Auxiliary streaming recursion for reading terminal `a` across adjacent levels. -/
def readLevelsAux [DecidableEq T] [DecidableEq G.NT] (a : T) :
    Option (List Bool) → List (List Bool) → List (List Bool)
  | none, [] => []
  | some prev, [] => [prev]
  | none, L :: rest => readLevelsAux a (some (levelNeutral G eNT a L)) rest
  | some prev, L :: rest =>
      orBits prev (levelPop G eNT a L) :: readLevelsAux a (some (levelNeutral G eNT a L)) rest

/-- Base equation of `readLevelsAux` for `none` on `[]`. -/
@[simp] theorem readLevelsAux_nil_none [DecidableEq T] [DecidableEq G.NT] (a : T) :
    readLevelsAux G eNT a none [] = [] := by
  rw [readLevelsAux]

/-- Base equation of `readLevelsAux` for `some prev` on `[]`. -/
@[simp] theorem readLevelsAux_nil_some [DecidableEq T] [DecidableEq G.NT] (a : T)
    (prev : List Bool) : readLevelsAux G eNT a (some prev) [] = [prev] := by
  rw [readLevelsAux]

/-- Step equation of `readLevelsAux` for `none` on `L :: rest`. -/
@[simp] theorem readLevelsAux_cons_none [DecidableEq T] [DecidableEq G.NT] (a : T) (L : List Bool)
    (rest : List (List Bool)) :
    readLevelsAux G eNT a none (L :: rest) =
      readLevelsAux G eNT a (some (levelNeutral G eNT a L)) rest := by
  rw [readLevelsAux]

/-- Step equation of `readLevelsAux` for `some prev` on `L :: rest`. -/
@[simp] theorem readLevelsAux_cons_some [DecidableEq T] [DecidableEq G.NT] (a : T)
    (prev L : List Bool) (rest : List (List Bool)) :
    readLevelsAux G eNT a (some prev) (L :: rest) =
      orBits prev (levelPop G eNT a L) ::
        readLevelsAux G eNT a (some (levelNeutral G eNT a L)) rest := by
  rw [readLevelsAux]

/-- Read terminal `a` across all levels of a list of bit-vectors. -/
def readLevelsList [DecidableEq T] [DecidableEq G.NT] (a : T) (S : List (List Bool)) :
    List (List Bool) :=
  readLevelsAux G eNT a none S

private lemma length_readLevelsAux [DecidableEq T] [DecidableEq G.NT] (a : T)
    (prev : Option (List Bool)) (S : List (List Bool)) :
    (readLevelsAux G eNT a prev S).length =
      match prev with
      | none => S.length
      | some _ => S.length + 1 := by
  induction S generalizing prev with
  | nil => cases prev <;> rfl
  | cons L rest ih =>
    cases prev with
    | none => simp [readLevelsAux, ih]
    | some p0 => simp [readLevelsAux, ih]

private lemma getElem_readLevelsAux_some [DecidableEq T] [DecidableEq G.NT] (a : T)
    (prev : List Bool) (S : List (List Bool)) (j : ℕ) (hj : j < S.length + 1) :
    (readLevelsAux G eNT a (some prev) S)[j]'(by rw [length_readLevelsAux]; exact hj) =
      if hlt : j < S.length then
        orBits (if j = 0 then prev else levelNeutral G eNT a (S[j - 1]'(by omega)))
          (levelPop G eNT a (S[j]'hlt))
      else
        if hj0 : j = 0 then prev else levelNeutral G eNT a (S[j - 1]'(by omega)) := by
  induction S generalizing prev j with
  | nil =>
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp [readLevelsAux]
  | cons L rest ih =>
    cases j with
    | zero => simp [readLevelsAux]
    | succ j =>
      simp only [readLevelsAux, List.getElem_cons_succ]
      rw [ih (levelNeutral G eNT a L) j (by simpa using hj)]
      cases j with
      | zero => cases rest <;> simp
      | succ j =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right, Nat.succ_ne_zero, ↓reduceIte,
          ↓reduceDIte, Nat.add_sub_cancel]
        rfl

private lemma getElem_readLevelsList [DecidableEq T] [DecidableEq G.NT] (a : T)
    (S : List (List Bool)) (j : ℕ) (hj : j < S.length) :
    (readLevelsList G eNT a S)[j]'(by rw [readLevelsList, length_readLevelsAux]; exact hj) =
      if hlt : j + 1 < S.length then
        orBits (levelNeutral G eNT a (S[j]'hj)) (levelPop G eNT a (S[j + 1]'hlt))
      else
        levelNeutral G eNT a (S[j]'hj) := by
  cases S with
  | nil => simp at hj
  | cons L0 rest =>
    simp only [readLevelsList, readLevelsAux]
    rw [getElem_readLevelsAux_some G eNT a (levelNeutral G eNT a L0) rest j (by simpa using hj)]
    cases j with
    | zero => cases rest <;> simp
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right, Nat.succ_ne_zero, ↓reduceIte,
        ↓reduceDIte, Nat.add_sub_cancel, List.getElem_cons_succ]

/-- Read terminal `a` on a `LevelTable p`, preserving length and per-level sizes `p ^ j`. -/
def readLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (a : T) (S : LevelTable p) :
    LevelTable p :=
  ⟨readLevelsList G eNT a S.val,
    by rw [readLevelsList, length_readLevelsAux]; exact S.property.1,
    fun j hj ↦ by
      have hj' : j < S.val.length := by simpa [readLevelsList, length_readLevelsAux] using hj
      rw [getElem_readLevelsList G eNT a S.val j hj']
      have hSj : S.val[j].length = p ^ j := S.property.2 j hj'
      by_cases hlt : j + 1 < S.val.length
      · simp only [hlt, ↓reduceDIte, length_orBits, length_levelNeutral G eNT hp,
          length_levelPop G eNT hp, hSj, S.property.2 (j + 1) hlt, pow_succ,
          Nat.mul_div_cancel _ (by omega : 0 < p)]
        cases j with
        | zero => simp [Nat.div_eq_of_lt (by omega : 1 < p)]
        | succ j =>
          rw [pow_succ, Nat.mul_div_cancel _ (by omega : 0 < p), max_self]
      · simp only [hlt, ↓reduceDIte, length_levelNeutral G eNT hp, hSj]
        cases j with
        | zero => have := S.property.1; omega
        | succ j => rw [pow_succ, Nat.mul_div_cancel _ (by omega : 0 < p)]⟩

/-- Underlying level list of `readLevels`. -/
theorem readLevels_val [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (a : T)
    (S : LevelTable p) :
    (readLevels G eNT hp a S).val = readLevelsAux G eNT a none S.val := by
  unfold readLevels readLevelsList; rfl

/-- Length preservation of `readLevels`. -/
@[simp] theorem length_readLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (a : T)
    (S : LevelTable p) : (readLevels G eNT hp a S).val.length = S.val.length := by
  rw [readLevels_val, length_readLevelsAux]

/-- Auxiliary streaming recursion for push-closing levels from bottom to top. -/
def pushCloseLevelsAux [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) :
    List Bool → List (List Bool) → List (List Bool)
  | _, [] => []
  | prev, L :: rest =>
      let cur := orBits L (levelPush G eNT hp prev)
      cur :: pushCloseLevelsAux hp cur rest

/-- Base equation of `pushCloseLevelsAux` on `[]`. -/
@[simp] theorem pushCloseLevelsAux_nil [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p)
    (prev : List Bool) : pushCloseLevelsAux G eNT hp prev [] = [] := by
  rw [pushCloseLevelsAux]

/-- Step equation of `pushCloseLevelsAux` on `L :: rest`. -/
@[simp] theorem pushCloseLevelsAux_cons [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p)
    (prev L : List Bool) (rest : List (List Bool)) :
    pushCloseLevelsAux G eNT hp prev (L :: rest) =
      orBits L (levelPush G eNT hp prev) ::
        pushCloseLevelsAux G eNT hp (orBits L (levelPush G eNT hp prev)) rest := by
  rw [pushCloseLevelsAux]

/-- Push-close a list of level bit-vectors. -/
def pushCloseLevelsList [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (S : List (List Bool)) :
    List (List Bool) :=
  pushCloseLevelsAux G eNT hp [] S

private lemma length_pushCloseLevelsAux [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p)
    (prev : List Bool) (S : List (List Bool)) :
    (pushCloseLevelsAux G eNT hp prev S).length = S.length := by
  induction S generalizing prev with
  | nil => rfl
  | cons L rest ih => simp [pushCloseLevelsAux, ih]

private lemma getElem_pushCloseLevelsAux [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p)
    (prev : List Bool) (S : List (List Bool)) :
    ∀ j (hj : j < S.length),
      (pushCloseLevelsAux G eNT hp prev S)[j]'(by rw [length_pushCloseLevelsAux]; exact hj) =
        orBits (S[j]'hj) (levelPush G eNT hp
          (if j = 0 then prev
           else (pushCloseLevelsAux G eNT hp prev S)[j - 1]'(by
             rw [length_pushCloseLevelsAux]; omega))) := by
  induction S generalizing prev with
  | nil => intro j hj; simp at hj
  | cons L rest ih =>
    intro j hj
    cases j with
    | zero => simp [pushCloseLevelsAux]
    | succ j =>
      simp only [pushCloseLevelsAux, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [ih (orBits L (levelPush G eNT hp prev)) j (by simpa using hj)]
      cases j with
      | zero => simp
      | succ j => simp

/-- Push-close a `LevelTable p`, preserving length and per-level sizes `p ^ j`. -/
def pushCloseLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (S : LevelTable p) :
    LevelTable p :=
  ⟨pushCloseLevelsList G eNT hp S.val,
    by rw [pushCloseLevelsList, length_pushCloseLevelsAux]; exact S.property.1,
    fun j hj ↦ by
      have hj' : j < S.val.length := by
        simpa [pushCloseLevelsList, length_pushCloseLevelsAux] using hj
      induction j with
      | zero =>
        change ((pushCloseLevelsAux G eNT hp [] S.val)[0]'(by
          rw [length_pushCloseLevelsAux]; exact hj')).length = p ^ 0
        rw [getElem_pushCloseLevelsAux G eNT hp [] S.val 0 hj']
        simp only [↓reduceIte, length_orBits, length_levelPush, List.length_nil, Nat.zero_div,
          zero_mul, S.property.2 0 hj', pow_zero]
        omega
      | succ j ih =>
        change ((pushCloseLevelsAux G eNT hp [] S.val)[j + 1]'(by
          rw [length_pushCloseLevelsAux]; exact hj')).length = p ^ (j + 1)
        rw [getElem_pushCloseLevelsAux G eNT hp [] S.val (j + 1) hj']
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, length_orBits,
          length_levelPush, S.property.2 (j + 1) hj']
        have hprev : ((pushCloseLevelsAux G eNT hp [] S.val)[j]'(by
            rw [length_pushCloseLevelsAux]; omega)).length = p ^ j :=
          ih (by rw [pushCloseLevelsList, length_pushCloseLevelsAux]; omega) (by omega)
        rw [hprev]
        cases j with
        | zero => simp [Nat.div_eq_of_lt (by omega : 1 < p)]
        | succ j =>
          rw [pow_succ (a := p) (n := j), Nat.mul_div_cancel _ (by omega : 0 < p)]
          have : p ^ j * (p * p) = p ^ (j + 1 + 1) := by ring
          rw [this, max_self]⟩

/-- Underlying level list of `pushCloseLevels`. -/
theorem pushCloseLevels_val [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p)
    (S : LevelTable p) :
    (pushCloseLevels G eNT hp S).val = pushCloseLevelsAux G eNT hp [] S.val := by
  unfold pushCloseLevels pushCloseLevelsList; rfl

/-- Length preservation of `pushCloseLevels`. -/
@[simp] theorem length_pushCloseLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p)
    (S : LevelTable p) : (pushCloseLevels G eNT hp S).val.length = S.val.length := by
  rw [pushCloseLevels_val, length_pushCloseLevelsAux]

/-- One combined step of the bit-vector recognizer on `(S, a)`: read `a`, then push-close. -/
@[expose] def stepLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (S : LevelTable p)
    (a : T) : LevelTable p :=
  pushCloseLevels G eNT hp (readLevels G eNT hp a S)

/-- Acceptance readout from a `LevelTable p`: bit `0` of level `0` (empty stack `[]`). -/
@[expose] def acceptsLevelTable {p : ℕ} (S : LevelTable p) : Bool :=
  (S.val.headD []).headD false

/-- Semantic readout equation for `acceptsLevelTable`. -/
theorem acceptsLevelTable_eq {p : ℕ} (S : LevelTable p) :
    acceptsLevelTable S = (S.val.headD []).headD false := rfl

/-- Executable level-by-level bit-vector recognizer for budget `k` on word `w`. -/
@[expose] def acceptsLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (k : ℕ)
    (w : List T) : Bool :=
  acceptsLevelTable (w.foldl (stepLevels G eNT hp) (initLevels G eNT hp k))

/-- Representation invariant relating a `LevelTable p` to a set `R` of nonterminal stacks of length
at most `k + 1`. -/
def LevelsRep (k : ℕ) (S : LevelTable p) (R : Set (List G.NT)) : Prop :=
  S.val.length = k + 2 ∧
    (∀ δ ∈ R, δ.length ≤ k + 1) ∧
    ∀ (γ : List G.NT) (hγ : γ.length < S.val.length),
      (S.val[γ.length]'hγ)[stackIdx G eNT γ]'(by
        rw [S.property.2 _ hγ]; exact stackIdx_lt G eNT γ) = true ↔ γ ∈ R

private lemma exists_finNT_stackIdx_iff (L : List Bool) {m : ℕ} (hL : L.length = p ^ (m + 1))
    (γ : List G.NT) (hγ : γ.length = m) {q : ℕ} (hq : q = stackIdx G eNT γ)
    (P : G.NT → Prop) :
    (∃ A : Fin p, L[q * p + A.val]'(by
        have hA := A.isLt
        have hq' : q < p ^ m := by rw [hq, ← hγ]; exact stackIdx_lt G eNT γ
        rw [hL, pow_succ]; nlinarith) = true ∧ P (eNT.symm A)) ↔
      ∃ A : G.NT, L[stackIdx G eNT (A :: γ)]'(by
          rw [hL, ← hγ]; exact stackIdx_lt G eNT (A :: γ)) = true ∧ P A := by
  constructor
  · rintro ⟨A, hA, hr⟩
    refine ⟨eNT.symm A, ?_, hr⟩
    convert hA using 2
    rw [hq]; simp only [stackIdx, Equiv.apply_symm_apply]; ring
  · rintro ⟨A, hA, hr⟩
    refine ⟨eNT A, ?_, by simpa using hr⟩
    convert hA using 2
    rw [hq]; simp only [stackIdx]; ring

private lemma getElem_levelNeutral [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (a : T)
    (L : List Bool) {m : ℕ} (hL : L.length = p ^ (m + 1)) (B : G.NT) (γ : List G.NT)
    (hγ : γ.length = m) :
    (levelNeutral G eNT a L)[stackIdx G eNT (B :: γ)]'(by
      rw [length_levelNeutral G eNT hp, hL, pow_succ, Nat.mul_div_cancel _ (by omega : 0 < p),
        ← pow_succ, ← hγ]
      exact stackIdx_lt G eNT (B :: γ)) = true ↔
      ∃ A : G.NT, L[stackIdx G eNT (A :: γ)]'(by
          rw [hL, ← hγ]; exact stackIdx_lt G eNT (A :: γ)) = true ∧
        ⟨A, [Symbol.terminal a, Symbol.nonterminal B]⟩ ∈ G.rules := by
  have hp0 : 0 < p := by omega
  unfold levelNeutral
  rw [getElem_blockMap hp0 hp0]
  have hB : (eNT B).val < p := (eNT B).isLt
  have hdiv : stackIdx G eNT (B :: γ) / p = stackIdx G eNT γ := by
    simp only [stackIdx]
    rw [Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hB, zero_add]
  have hmod : stackIdx G eNT (B :: γ) % p = (eNT B).val := by
    simp only [stackIdx]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]
  simp only [neutralBlock, decide_eq_true_eq]
  have hfin : (⟨stackIdx G eNT (B :: γ) % p, Nat.mod_lt _ hp0⟩ : Fin p) = eNT B := Fin.ext hmod
  rw [hfin, Equiv.symm_apply_apply]
  exact exists_finNT_stackIdx_iff G eNT L hL γ hγ hdiv
    (fun A ↦ ⟨A, [Symbol.terminal a, Symbol.nonterminal B]⟩ ∈ G.rules)

private lemma getElem_levelPop [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (a : T)
    (L : List Bool) {m : ℕ} (hL : L.length = p ^ (m + 1)) (γ : List G.NT) (hγ : γ.length = m) :
    (levelPop G eNT a L)[stackIdx G eNT γ]'(by
      rw [length_levelPop G eNT hp, hL, pow_succ, Nat.mul_div_cancel _ (by omega : 0 < p), ← hγ]
      exact stackIdx_lt G eNT γ) = true ↔
      ∃ A : G.NT, L[stackIdx G eNT (A :: γ)]'(by
          rw [hL, ← hγ]; exact stackIdx_lt G eNT (A :: γ)) = true ∧
        ⟨A, [Symbol.terminal a]⟩ ∈ G.rules := by
  have hp0 : 0 < p := by omega
  unfold levelPop
  rw [getElem_blockMap hp0 Nat.zero_lt_one]
  simp only [popBlock, decide_eq_true_eq, Nat.div_one]
  exact exists_finNT_stackIdx_iff G eNT L hL γ hγ rfl
    (fun A ↦ ⟨A, [Symbol.terminal a]⟩ ∈ G.rules)

private lemma getElem_levelPush [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (L : List Bool)
    {m : ℕ} (hL : L.length = p ^ (m + 1)) (B C : G.NT) (γ : List G.NT) (hγ : γ.length = m) :
    (levelPush G eNT hp L)[stackIdx G eNT (B :: C :: γ)]'(by
      rw [length_levelPush, hL, pow_succ, Nat.mul_div_cancel _ (by omega : 0 < p)]
      have : p ^ m * (p * p) = p ^ (B :: C :: γ).length := by simp [hγ]; ring
      rw [this]
      exact stackIdx_lt G eNT (B :: C :: γ)) = true ↔
      ∃ A : G.NT, L[stackIdx G eNT (A :: γ)]'(by
          rw [hL, ← hγ]; exact stackIdx_lt G eNT (A :: γ)) = true ∧
        ⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ ∈ G.rules := by
  have hp0 : 0 < p := by omega
  have hpp0 : 0 < p * p := Nat.mul_pos hp0 hp0
  unfold levelPush
  rw [getElem_blockMap hp0 hpp0]
  have hB : (eNT B).val < p := (eNT B).isLt
  have hC : (eNT C).val < p := (eNT C).isLt
  have hidx : stackIdx G eNT (B :: C :: γ) =
      ((eNT B).val + p * (eNT C).val) + (p * p) * stackIdx G eNT γ := by
    simp only [stackIdx]; ring
  have hBC_lt : (eNT B).val + p * (eNT C).val < p * p := by nlinarith
  have hdiv : stackIdx G eNT (B :: C :: γ) / (p * p) = stackIdx G eNT γ := by
    rw [hidx, Nat.add_mul_div_left _ _ hpp0, Nat.div_eq_of_lt hBC_lt, zero_add]
  have hmod : stackIdx G eNT (B :: C :: γ) % (p * p) = (eNT B).val + p * (eNT C).val := by
    rw [hidx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hBC_lt]
  have hmod_mod : (stackIdx G eNT (B :: C :: γ) % (p * p)) % p = (eNT B).val := by
    rw [hmod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]
  have hmod_div : (stackIdx G eNT (B :: C :: γ) % (p * p)) / p = (eNT C).val := by
    rw [hmod, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hB, zero_add]
  simp only [pushBlock, decide_eq_true_eq]
  have hltC : stackIdx G eNT (B :: C :: γ) % (p * p) / p < p :=
    (Nat.div_lt_iff_lt_mul hp0).mpr (by simpa [mul_comm] using Nat.mod_lt _ hpp0)
  have hfinB : (⟨(stackIdx G eNT (B :: C :: γ) % (p * p)) % p, Nat.mod_lt _ hp0⟩ : Fin p) =
      eNT B := Fin.ext hmod_mod
  have hfinC : (⟨(stackIdx G eNT (B :: C :: γ) % (p * p)) / p, hltC⟩ : Fin p) = eNT C :=
    Fin.ext hmod_div
  rw [hfinB, hfinC, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact exists_finNT_stackIdx_iff G eNT L hL γ hγ hdiv
    (fun A ↦ ⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ ∈ G.rules)

private lemma levelsRep_readLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) {k : ℕ}
    {S : LevelTable p} {R : Set (List G.NT)} (hrep : LevelsRep G eNT k S R) (a : T) :
    LevelsRep G eNT k (readLevels G eNT hp a S) (qcnfRead G a R) := by
  have hlenR : (readLevels G eNT hp a S).val.length = k + 2 := by
    change (readLevelsList G eNT a S.val).length = k + 2
    rw [readLevelsList, length_readLevelsAux]; exact hrep.1
  refine ⟨hlenR, ?_, fun γ hγ ↦ ?_⟩
  · intro δ hδ
    rcases hδ with ⟨A, B, γ₀, hmem, _, rfl⟩ | ⟨A, hmem, _⟩
    · have := hrep.2.1 (A :: γ₀) hmem; simp at this ⊢; omega
    · have := hrep.2.1 (A :: δ) hmem; simp at this; omega
  have hj : γ.length < S.val.length := by rw [hrep.1]; rw [hlenR] at hγ; exact hγ
  have hval : (readLevels G eNT hp a S).val[γ.length]'hγ =
      if hlt : γ.length + 1 < S.val.length then
        orBits (levelNeutral G eNT a (S.val[γ.length]'hj))
          (levelPop G eNT a (S.val[γ.length + 1]'hlt))
      else
        levelNeutral G eNT a (S.val[γ.length]'hj) :=
    getElem_readLevelsList G eNT a S.val γ.length hj
  rw [getElem_congr_list hval]
  cases γ with
  | nil =>
    simp only [List.length_nil] at hj hval ⊢
    have hlt : 0 + 1 < S.val.length := by rw [hrep.1]; omega
    have hval0 : (if hlt' : 0 + 1 < S.val.length then
        orBits (levelNeutral G eNT a (S.val[0]'hj)) (levelPop G eNT a (S.val[1]'hlt'))
      else levelNeutral G eNT a (S.val[0]'hj)) = levelPop G eNT a (S.val[1]'hlt) := by
      have hneu0 : levelNeutral G eNT a (S.val[0]'hj) = [] :=
        blockMap_eq_nil_of_lt _ (by rw [S.property.2 0 hj]; simp; omega)
      simp [hlt, hneu0]
    rw [getElem_congr_list hval0,
      getElem_levelPop G eNT hp a (S.val[1]'hlt) (S.property.2 1 hlt) [] rfl]
    constructor
    · rintro ⟨A, hA, hr⟩
      exact Or.inr ⟨A, (hrep.2.2 [A] (by rw [hrep.1]; simp)).mp hA, hr⟩
    · rintro (⟨_, _, _, _, _, hbad⟩ | ⟨A, hA, hr⟩)
      · simp at hbad
      · exact ⟨A, (hrep.2.2 [A] (by rw [hrep.1]; simp)).mpr hA, hr⟩
  | cons B γ' =>
    by_cases hlt : (B :: γ').length + 1 < S.val.length
    · have hval1 : (if hlt' : (B :: γ').length + 1 < S.val.length then
          orBits (levelNeutral G eNT a (S.val[(B :: γ').length]'hj))
            (levelPop G eNT a (S.val[(B :: γ').length + 1]'hlt'))
        else levelNeutral G eNT a (S.val[(B :: γ').length]'hj)) =
        orBits (levelNeutral G eNT a (S.val[(B :: γ').length]'hj))
          (levelPop G eNT a (S.val[(B :: γ').length + 1]'hlt)) := by simp only [hlt, ↓reduceDIte]
      rw [getElem_congr_list hval1]
      have heq_len : (levelNeutral G eNT a (S.val[(B :: γ').length]'hj)).length =
          (levelPop G eNT a (S.val[(B :: γ').length + 1]'hlt)).length := by
        rw [length_levelNeutral G eNT hp, length_levelPop G eNT hp, S.property.2 _ hj,
          S.property.2 _ hlt, pow_succ, Nat.mul_div_cancel _ (by omega : 0 < p),
          List.length_cons, pow_succ, Nat.mul_div_cancel _ (by omega : 0 < p), ← pow_succ]
      have hidx_neu : stackIdx G eNT (B :: γ') <
          (levelNeutral G eNT a (S.val[(B :: γ').length]'hj)).length := by
        rw [length_levelNeutral G eNT hp, S.property.2 _ hj, List.length_cons, pow_succ,
          Nat.mul_div_cancel _ (by omega : 0 < p), ← pow_succ]
        exact stackIdx_lt G eNT (B :: γ')
      rw [getElem_orBits_of_length_eq heq_len _ hidx_neu, Bool.or_eq_true,
        getElem_levelNeutral G eNT hp a _ (S.property.2 _ hj) B γ' rfl,
        getElem_levelPop G eNT hp a _ (S.property.2 _ hlt) (B :: γ') rfl]
      constructor
      · rintro (⟨A, hA, hr⟩ | ⟨A, hA, hr⟩)
        · exact Or.inl ⟨A, B, γ', (hrep.2.2 (A :: γ') (by simpa using hj)).mp hA, hr, rfl⟩
        · exact Or.inr ⟨A, (hrep.2.2 (A :: B :: γ') hlt).mp hA, hr⟩
      · rintro (⟨A, B', γ'', hA, hr, heq⟩ | ⟨A, hA, hr⟩)
        · cases heq
          exact Or.inl ⟨A, (hrep.2.2 (A :: γ') (by simpa using hj)).mpr hA, hr⟩
        · exact Or.inr ⟨A, (hrep.2.2 (A :: B :: γ') hlt).mpr hA, hr⟩
    · have hval1 : (if hlt' : (B :: γ').length + 1 < S.val.length then
          orBits (levelNeutral G eNT a (S.val[(B :: γ').length]'hj))
            (levelPop G eNT a (S.val[(B :: γ').length + 1]'hlt'))
        else levelNeutral G eNT a (S.val[(B :: γ').length]'hj)) =
        levelNeutral G eNT a (S.val[(B :: γ').length]'hj) := by simp only [hlt, ↓reduceDIte]
      rw [getElem_congr_list hval1,
        getElem_levelNeutral G eNT hp a _ (S.property.2 _ hj) B γ' rfl]
      constructor
      · rintro ⟨A, hA, hr⟩
        exact Or.inl ⟨A, B, γ', (hrep.2.2 (A :: γ') (by simpa using hj)).mp hA, hr, rfl⟩
      · rintro (⟨A, B', γ'', hA, hr, heq⟩ | ⟨A, hA, hr⟩)
        · cases heq
          exact ⟨A, (hrep.2.2 (A :: γ') (by simpa using hj)).mpr hA, hr⟩
        · exfalso
          have hlen := hrep.2.1 (A :: B :: γ') hA
          rw [hrep.1] at hlt
          simp only [List.length_cons] at hlen hlt
          omega

private lemma levelsRep_pushCloseLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) {k : ℕ}
    {S : LevelTable p} {R : Set (List G.NT)} (hrep : LevelsRep G eNT k S R) :
    LevelsRep G eNT k (pushCloseLevels G eNT hp S) { γ | QCNFPushClose G k R γ } := by
  have hlenS : (pushCloseLevels G eNT hp S).val.length = k + 2 := by
    change (pushCloseLevelsList G eNT hp S.val).length = k + 2
    rw [pushCloseLevelsList, length_pushCloseLevelsAux]; exact hrep.1
  refine ⟨hlenS, fun δ hδ ↦ hδ.length_le, ?_⟩
  intro γ hγ
  obtain ⟨m, hm⟩ : ∃ m, γ.length = m := ⟨_, rfl⟩
  induction m generalizing γ with
  | zero =>
    cases γ with
    | nil =>
      simp only [List.length_nil] at hγ ⊢
      have hj : 0 < S.val.length := by rw [hrep.1]; omega
      have hval0 : (pushCloseLevels G eNT hp S).val[0]'hγ = S.val[0]'hj :=
        (getElem_pushCloseLevelsAux G eNT hp [] S.val 0 hj).trans (by
          simp only [↓reduceIte]
          have h0 : levelPush G eNT hp [] = [] := blockMap_eq_nil_of_lt _ (by simp; omega)
          rw [h0, orBits_nil_right])
      rw [getElem_congr_list hval0]
      have hrep0 := hrep.2.2 [] hj
      simpa only [List.length_nil, Set.mem_ofPred_eq] using
        hrep0.trans ⟨fun hmem ↦ QCNFPushClose.base hmem (by simp),
          fun hcl ↦ by cases hcl with | base hmem _ => exact hmem⟩
    | cons _ _ => simp at hm
  | succ m ih =>
    cases γ with
    | nil => simp at hm
    | cons B γ' =>
      cases γ' with
      | nil =>
        have hm0 : m = 0 := by simp at hm; omega
        subst hm0
        simp only [List.length_singleton] at hγ ⊢
        have hj : 1 < S.val.length := by rw [hrep.1]; omega
        have hprev0 : ((pushCloseLevelsAux G eNT hp [] S.val)[0]'(by
            rw [length_pushCloseLevelsAux]; omega)).length = 1 := by
          have := (pushCloseLevels G eNT hp S).property.2 0 (by rw [hlenS]; omega)
          simpa [pushCloseLevels, pushCloseLevelsList] using this
        have hval1 : (pushCloseLevels G eNT hp S).val[1]'hγ = S.val[1]'hj :=
          (getElem_pushCloseLevelsAux G eNT hp [] S.val 1 hj).trans (by
            simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self]
            have h0 : levelPush G eNT hp ((pushCloseLevelsAux G eNT hp [] S.val)[0]'(by
                rw [length_pushCloseLevelsAux]; omega)) = [] :=
              blockMap_eq_nil_of_lt _ (by rw [hprev0]; omega)
            rw [h0, orBits_nil_right])
        rw [getElem_congr_list hval1]
        have hrep1 := hrep.2.2 [B] hj
        simpa only [List.length_singleton, Set.mem_ofPred_eq] using
          hrep1.trans ⟨fun hmem ↦ QCNFPushClose.base hmem (by simp),
            fun hcl ↦ by cases hcl with | base hmem _ => exact hmem⟩
      | cons C γ'' =>
        have hm' : (C :: γ'').length = m := by simpa using hm
        have hj : (B :: C :: γ'').length < S.val.length := by rw [hrep.1, ← hlenS]; exact hγ
        have hprev_lt : (C :: γ'').length < (pushCloseLevels G eNT hp S).val.length := by
          simp at hγ ⊢; omega
        have hprev_len : ((pushCloseLevels G eNT hp S).val[(C :: γ'').length]'hprev_lt).length =
            p ^ (γ''.length + 1) :=
          (pushCloseLevels G eNT hp S).property.2 (C :: γ'').length hprev_lt
        have hval2 : (pushCloseLevels G eNT hp S).val[(B :: C :: γ'').length]'hγ =
            orBits (S.val[(B :: C :: γ'').length]'hj)
              (levelPush G eNT hp ((pushCloseLevels G eNT hp S).val[(C :: γ'').length]'hprev_lt)) :=
          (getElem_pushCloseLevelsAux G eNT hp [] S.val (B :: C :: γ'').length hj).trans (by
            simp [pushCloseLevels, pushCloseLevelsList])
        have heq_len : (S.val[(B :: C :: γ'').length]'hj).length =
            (levelPush G eNT hp
              ((pushCloseLevels G eNT hp S).val[(C :: γ'').length]'hprev_lt)).length := by
          rw [S.property.2 _ hj, length_levelPush, hprev_len, pow_succ,
            Nat.mul_div_cancel _ (by omega : 0 < p)]
          simp only [List.length_cons]
          ring
        have hidx_S : stackIdx G eNT (B :: C :: γ'') <
            (S.val[(B :: C :: γ'').length]'hj).length := by
          rw [S.property.2 _ hj]; exact stackIdx_lt G eNT (B :: C :: γ'')
        rw [getElem_congr_list hval2, getElem_orBits_of_length_eq heq_len _ hidx_S, Bool.or_eq_true,
          getElem_levelPush G eNT hp _ hprev_len B C γ'' rfl, hrep.2.2 (B :: C :: γ'') hj]
        constructor
        · rintro (hmem | ⟨A, hA, hr⟩)
          · exact QCNFPushClose.base hmem (by rw [hlenS] at hγ; omega)
          · have hAcl : QCNFPushClose G k R (A :: γ'') :=
              (ih (A :: γ'') (by simp at hγ ⊢; omega) (by simpa using hm')).mp hA
            exact QCNFPushClose.push hAcl hr (by rw [hlenS] at hγ; omega)
        · intro hcl
          cases hcl with
          | base hmem _ => exact Or.inl hmem
          | push hAcl hr _ =>
            have hA := (ih (_ :: γ'') (by simp at hγ ⊢; omega) (by simpa using hm')).mpr hAcl
            exact Or.inr ⟨_, hA, hr⟩

private lemma levelsRep_initLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (k : ℕ) :
    LevelsRep G eNT k (initLevels G eNT hp k) (qcnfInit G k) := by
  have hlen : (initLevels G eNT hp k).val.length = k + 2 := by
    simp [initLevels, initLevelsList]
  refine ⟨hlen, fun δ hδ ↦ hδ.length_le, ?_⟩
  intro γ hγ
  obtain ⟨m, hm⟩ : ∃ m, γ.length = m := ⟨_, rfl⟩
  induction m generalizing γ with
  | zero =>
    cases γ with
    | nil =>
      simp only [initLevels, initLevelsList, List.length_nil, stackIdx, List.getElem_cons_zero,
        Bool.false_eq_true, false_iff]
      intro hcl
      cases hcl with
      | base hmem _ => simp at hmem
    | cons _ _ => simp at hm
  | succ m ih =>
    cases γ with
    | nil => simp at hm
    | cons B γ' =>
      cases γ' with
      | nil =>
        have hm0 : m = 0 := by simp at hm; omega
        subst hm0
        simp only [initLevels, initLevelsList, List.length_singleton, List.getElem_cons_succ,
          List.getElem_map, List.getElem_range, Function.iterate_zero, id_eq, initLevel1,
          List.getElem_ofFn, stackIdx, mul_zero, add_zero, Fin.eta, Equiv.symm_apply_apply,
          decide_eq_true_eq]
        constructor
        · intro hB; subst hB; exact QCNFPushClose.base (Set.mem_singleton _) (by simp)
        · intro hcl; cases hcl with
          | base hmem _ => simpa using hmem
      | cons C γ'' =>
        have hm' : (C :: γ'').length = m := by simpa using hm
        have hiter : (initLevels G eNT hp k).val[(B :: C :: γ'').length]'hγ =
            levelPush G eNT hp ((levelPush G eNT hp)^[γ''.length] (initLevel1 G eNT)) := by
          simp only [initLevels, initLevelsList, List.length_cons, List.getElem_cons_succ,
            List.getElem_map, List.getElem_range, Function.iterate_succ_apply']
        have hprev_eq : ∀ A : G.NT,
            (initLevels G eNT hp k).val[(A :: γ'').length]'(by simp at hγ ⊢; omega) =
              (levelPush G eNT hp)^[γ''.length] (initLevel1 G eNT) := fun A ↦ by
          simp only [initLevels, initLevelsList, List.length_cons, List.getElem_cons_succ,
            List.getElem_map, List.getElem_range]
        rw [getElem_congr_list hiter,
          getElem_levelPush G eNT hp _ (length_iterate_levelPush G eNT hp γ''.length) B C γ'' rfl]
        constructor
        · rintro ⟨A, hA, hr⟩
          have hA' : ((initLevels G eNT hp k).val[(A :: γ'').length]'(by
              simp at hγ ⊢; omega))[stackIdx G eNT (A :: γ'')]'(by
                rw [(initLevels G eNT hp k).property.2]; exact stackIdx_lt G eNT (A :: γ'')) =
              true := by
            rw [getElem_congr_list (hprev_eq A)]
            exact hA
          have hAcl : QCNFPushClose G k {[G.initial]} (A :: γ'') :=
            (ih (A :: γ'') (by simp at hγ ⊢; omega) (by simpa using hm')).mp hA'
          exact QCNFPushClose.push hAcl hr (by rw [hlen] at hγ; omega)
        · intro hcl
          cases hcl with
          | base hmem _ => simp at hmem
          | @push A _ _ _ hAcl hr _ =>
            have hA' := (ih (A :: γ'') (by simp at hγ ⊢; omega) (by simpa using hm')).mpr hAcl
            rw [getElem_congr_list (hprev_eq A)] at hA'
            exact ⟨A, hA', hr⟩

/-- `stepLevels` preserves the representation invariant `LevelsRep`. -/
theorem levelsRep_stepLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) {k : ℕ}
    {S : LevelTable p} {R : Set (List G.NT)} (hrep : LevelsRep G eNT k S R) (a : T) :
    LevelsRep G eNT k (stepLevels G eNT hp S a) (qcnfStep G k R a) :=
  levelsRep_pushCloseLevels G eNT hp (levelsRep_readLevels G eNT hp hrep a)

/-- Folding `stepLevels` over `w` from `initLevels G eNT hp k` represents `qcnfRun G k w`. -/
theorem levelsRep_foldl [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (k : ℕ) (w : List T) :
    LevelsRep G eNT k (w.foldl (stepLevels G eNT hp) (initLevels G eNT hp k)) (qcnfRun G k w) := by
  induction w using List.reverseRecOn with
  | nil => exact levelsRep_initLevels G eNT hp k
  | append_singleton w a ih =>
    simpa [qcnfRun, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      levelsRep_stepLevels G eNT hp ih a

private lemma headD_headD_eq_getElem (L : List (List Bool)) (h0 : 0 < L.length)
    (h1 : 0 < (L[0]'h0).length) :
    (L.headD []).headD false = (L[0]'h0)[0]'h1 := by
  cases L with
  | nil => simp at h0
  | cons L0 rest =>
    cases L0 with
    | nil => simp at h1
    | cons b bs => rfl

/-- The bit-vector recognizer `acceptsLevels G eNT hp k w` accepts iff `[] ∈ qcnfRun G k w`. -/
theorem acceptsLevels_eq_true_iff [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (k : ℕ)
    (w : List T) : acceptsLevels G eNT hp k w = true ↔ [] ∈ qcnfRun G k w := by
  have hrep := levelsRep_foldl G eNT hp k w
  set S := w.foldl (stepLevels G eNT hp) (initLevels G eNT hp k)
  have hS0 : 0 < S.val.length := by rw [hrep.1]; omega
  have hL0 : 0 < (S.val[0]'hS0).length := by rw [S.property.2 0 hS0]; simp
  have hnil := hrep.2.2 [] hS0
  have hacc : acceptsLevelTable S = (S.val[0]'hS0)[0]'hL0 :=
    headD_headD_eq_getElem S.val hS0 hL0
  simpa [acceptsLevels, S, hacc, stackIdx] using hnil

/-- Length preservation of `stepLevels`. -/
@[simp] theorem length_stepLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (S : LevelTable p)
    (a : T) : (stepLevels G eNT hp S a).val.length = S.val.length := by
  change (pushCloseLevelsList G eNT hp (readLevelsList G eNT a S.val)).length = S.val.length
  rw [pushCloseLevelsList, length_pushCloseLevelsAux, readLevelsList, length_readLevelsAux]

/-- Length of `initLevels`. -/
@[simp] theorem length_initLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (k : ℕ) :
    (initLevels G eNT hp k).val.length = k + 2 := by
  simp [initLevels, initLevelsList]

/-- Length of the table after folding `stepLevels` over any prefix `u`. -/
theorem length_foldl_stepLevels [DecidableEq T] [DecidableEq G.NT] (hp : 2 ≤ p) (k : ℕ)
    (u : List T) :
    (u.foldl (stepLevels G eNT hp) (initLevels G eNT hp k)).val.length = k + 2 := by
  induction u using List.reverseRecOn with
  | nil => exact length_initLevels G eNT hp k
  | append_singleton u a ih =>
    simpa [List.foldl_append, List.foldl_cons, List.foldl_nil, length_stepLevels] using ih

end FixedGrammar

end LevelSimulation

end Papers.arxiv_2309_02749
