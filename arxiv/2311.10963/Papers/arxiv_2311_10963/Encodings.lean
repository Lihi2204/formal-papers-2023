module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Wu, "Learning Deterministic Finite
   Automata from Confidence Oracles", arXiv:2311.10963, https://arxiv.org/abs/2311.10963.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10963.OracleMetric
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic

/-!
# Weighted Finite Automata, Heule–Verwer SAT/SMT/MIP Encodings, and Mod Languages

Formalizes Sections 3.1–3.3 (`main.tex:558-745`) of Wilson Wu,
"Learning Deterministic Finite Automata from Confidence Oracles" (`arXiv:2311.10963`).

## Main definitions

- `BoolSemiring`: the Boolean semiring `(𝔹, ∨, ∧, ⊥, ⊤)`.
- `WFA`, `WFA.wordMatrix`, `WFA.eval`: weighted finite automata over any semiring `F`.
- `IsOneHotBool`, `IsOneHotReal`, `IsDFAWFA`: `ONE(v)` standard-basis constraints over `𝔹` and `ℝ`.
- `dfaToBoolWFA`, `boolWFAToDFA`: exact correspondence between `n`-state DFAs and Boolean WFAs.
- `ExactConsistencySat`, `ForwardHVSat`, `BackwardHVSat`: encodings `eq:badencode`, `eq:for`,
  and `eq:back`.
- `boolToReal`, `smtEtaObjective`, `SMTEtaSat`, `MIPEtaSat`: the backward SMT (`eq:smt`) and
  `0/1` real MIP encodings for the `η`-distance problem on `α^{≤ k}`.
- `modLanguage`, `modDFA`: the benchmark language family `L_n` (`eq:mod`).

## Main results

- `dfaToBoolWFA_eval_eq_one_iff`, `boolWFAToDFA_accepts`, `exactConsistencySat_iff_exists_dfa`:
  DFAs are precisely Boolean WFAs with one-hot initial vector and one-hot transition rows.
- `forwardHV_oneHot_redundant`, `forwardHVSat_iff_exists_dfa`, `exists_dfa_start_zero_iff`:
  soundness, completeness, redundancy of non-empty `ONE(α_x)`, and `α_1 = e_1` symmetry breaking.
- `backwardHVSat_iff_exists_dfa`: soundness and completeness of the novel backward encoding.
- `smtEtaObjective_eq_truncDist`, `smtEtaSat_iff_exists_dfa`: exactness of the SMT `η`-distance
  encoding.
- `boolToRealWFA_eval`, `mipEtaSat_iff_exists_dfa`, `mipEtaSat_iff_smtEtaSat`: compatibility of
  `h : 𝔹 → ℝ` with DFA matrix multiplication and exact equivalence of the `0/1` MIP encoding.
- `modDFA_accepts`, `modLanguage_minDFAStateCount`: `L_n` has minimal DFA size exactly `n`.
-/

public section

namespace Papers.arxiv_2311_10963

open Matrix

section BoolSemiringDef

/-- The Boolean semiring `(𝔹, ∨, ∧, ⊥, ⊤)` (`main.tex:575-578`). -/
@[ext]
structure BoolSemiring where
  /-- Underlying Boolean truth value. -/
  val : Bool
deriving DecidableEq

/-- Additive identity `0 = ⊥` in `BoolSemiring`. -/
instance instZeroBoolSemiring : Zero BoolSemiring := ⟨⟨false⟩⟩

/-- Multiplicative identity `1 = ⊤` in `BoolSemiring`. -/
instance instOneBoolSemiring : One BoolSemiring := ⟨⟨true⟩⟩

/-- Boolean disjunction `+ = ∨` in `BoolSemiring`. -/
instance instAddBoolSemiring : Add BoolSemiring := ⟨fun a b ↦ ⟨a.val || b.val⟩⟩

/-- Boolean conjunction `* = ∧` in `BoolSemiring`. -/
instance instMulBoolSemiring : Mul BoolSemiring := ⟨fun a b ↦ ⟨a.val && b.val⟩⟩

/-- `CommSemiring` structure on `BoolSemiring` with `0 = false`, `1 = true`, `+ = or`, `* = and`. -/
instance instCommSemiringBoolSemiring : CommSemiring BoolSemiring where
  add_assoc a b c := by
    cases a; cases b; cases c
    exact congrArg BoolSemiring.mk (Bool.or_assoc _ _ _)
  zero_add a := by
    cases a
    exact congrArg BoolSemiring.mk (Bool.false_or _)
  add_zero a := by
    cases a
    exact congrArg BoolSemiring.mk (Bool.or_false _)
  add_comm a b := by
    cases a; cases b
    exact congrArg BoolSemiring.mk (Bool.or_comm _ _)
  mul_assoc a b c := by
    cases a; cases b; cases c
    exact congrArg BoolSemiring.mk (Bool.and_assoc _ _ _)
  one_mul a := by
    cases a
    exact congrArg BoolSemiring.mk (Bool.true_and _)
  mul_one a := by
    cases a
    exact congrArg BoolSemiring.mk (Bool.and_true _)
  mul_comm a b := by
    cases a; cases b
    exact congrArg BoolSemiring.mk (Bool.and_comm _ _)
  left_distrib a b c := by
    cases a; cases b; cases c
    rename_i a b c
    cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by
    cases a; cases b; cases c
    rename_i a b c
    cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by
    cases a
    exact congrArg BoolSemiring.mk (Bool.false_and _)
  mul_zero a := by
    cases a
    exact congrArg BoolSemiring.mk (Bool.and_false _)
  nsmul := nsmulRec
  npow := npowRec

/-- Value of `0` in `BoolSemiring`. -/
@[simp]
theorem BoolSemiring.val_zero : (0 : BoolSemiring).val = false := rfl

/-- Value of `1` in `BoolSemiring`. -/
@[simp]
theorem BoolSemiring.val_one : (1 : BoolSemiring).val = true := rfl

/-- Value of addition in `BoolSemiring`. -/
@[simp]
theorem BoolSemiring.val_add (a b : BoolSemiring) : (a + b).val = (a.val || b.val) := rfl

/-- Value of multiplication in `BoolSemiring`. -/
@[simp]
theorem BoolSemiring.val_mul (a b : BoolSemiring) : (a * b).val = (a.val && b.val) := rfl

/-- Every element of `BoolSemiring` is `0` or `1`. -/
theorem BoolSemiring.eq_zero_or_one (a : BoolSemiring) : a = 0 ∨ a = 1 := by
  rcases a with ⟨b⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In `BoolSemiring`, `a = 1 ↔ a.val = true`. -/
@[simp]
theorem BoolSemiring.eq_one_iff (a : BoolSemiring) : a = 1 ↔ a.val = true := by
  rcases a with ⟨b⟩; cases b <;> simp [BoolSemiring.ext_iff]

/-- In `BoolSemiring`, `a = 0 ↔ a.val = false`. -/
@[simp]
theorem BoolSemiring.eq_zero_iff (a : BoolSemiring) : a = 0 ↔ a.val = false := by
  rcases a with ⟨b⟩; cases b <;> simp [BoolSemiring.ext_iff]

/-- In `BoolSemiring`, `a ≠ 1 ↔ a = 0`. -/
theorem BoolSemiring.ne_one_iff (a : BoolSemiring) : a ≠ 1 ↔ a = 0 := by
  rcases a with ⟨b⟩; cases b <;> simp [BoolSemiring.ext_iff]

/-- A finite sum in `BoolSemiring` equals `1` iff at least one summand equals `1`. -/
theorem BoolSemiring.sum_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    (∑ i ∈ s, f i) = 1 ↔ ∃ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, BoolSemiring.eq_one_iff, BoolSemiring.val_add, Bool.or_eq_true,
      ← BoolSemiring.eq_one_iff, ← BoolSemiring.eq_one_iff, ih]
    constructor
    · rintro (h | ⟨i, hi, hfi⟩)
      · exact ⟨a, Finset.mem_insert_self a s, h⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
    · rintro ⟨i, hi, hfi⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Or.inl hfi
      · exact Or.inr ⟨i, hi', hfi⟩

end BoolSemiringDef

section WeightedAutomata

variable {α F : Type*} {n : ℕ}

/-- A weighted finite automaton (WFA) of size `n` over semiring `F` (`main.tex:562-568`). -/
@[ext]
structure WFA (α F : Type*) (n : ℕ) where
  /-- Initial weight vector `α_1 ∈ F^n`. -/
  init : Fin n → F
  /-- Final weight vector `α_∞ ∈ F^n`. -/
  final : Fin n → F
  /-- Transition matrix `A_a ∈ F^{n × n}` for each symbol `a ∈ α`. -/
  trans : α → Matrix (Fin n) (Fin n) F

/-- Product matrix `A_x = A_{x_1} ⋯ A_{x_k}` for a word `x ∈ α*` (`main.tex:573`). -/
@[expose]
def WFA.wordMatrix [Semiring F] (W : WFA α F n) : List α → Matrix (Fin n) (Fin n) F
  | [] => 1
  | a :: xs => W.trans a * W.wordMatrix xs

/-- `A_{[]} = 1`. -/
@[simp]
theorem WFA.wordMatrix_nil [Semiring F] (W : WFA α F n) : W.wordMatrix [] = 1 := rfl

/-- `A_{a :: x} = A_a A_x`. -/
@[simp]
theorem WFA.wordMatrix_cons [Semiring F] (W : WFA α F n) (a : α) (x : List α) :
    W.wordMatrix (a :: x) = W.trans a * W.wordMatrix x := rfl

/-- Homomorphism property `A_{x ++ y} = A_x A_y`. -/
theorem WFA.wordMatrix_append [Semiring F] (W : WFA α F n) (x y : List α) :
    W.wordMatrix (x ++ y) = W.wordMatrix x * W.wordMatrix y := by
  induction x with
  | nil => simp
  | cons a xs ih => simp [ih, Matrix.mul_assoc]

/-- Right extension `A_{x ++ [a]} = A_x A_a`. -/
theorem WFA.wordMatrix_append_singleton [Semiring F] (W : WFA α F n) (x : List α) (a : α) :
    W.wordMatrix (x ++ [a]) = W.wordMatrix x * W.trans a := by
  rw [W.wordMatrix_append, W.wordMatrix_cons, W.wordMatrix_nil, Matrix.mul_one]

/-- Output `W(x) = α_1ᵀ A_x α_∞` of a WFA on word `x` (`main.tex:571`). -/
@[expose]
def WFA.eval [Semiring F] (W : WFA α F n) (x : List α) : F :=
  dotProduct W.init (W.wordMatrix x *ᵥ W.final)

/-- Forward-vector evaluation identity `α_1ᵀ (A_x α_∞) = (α_1ᵀ A_x) α_∞`. -/
theorem WFA.eval_eq_vecMul [Semiring F] (W : WFA α F n) (x : List α) :
    W.eval x = dotProduct (W.init ᵥ* W.wordMatrix x) W.final := by
  simp [WFA.eval, Matrix.dotProduct_mulVec]

end WeightedAutomata

section OneHotAndDFACorrespondence

variable {α : Type*} {n : ℕ}

/-- Boolean `ONE(v)` predicate (`main.tex:601`): at least one entry is `1` and no two distinct
entries are both `1`. -/
@[expose]
def IsOneHotBool (v : Fin n → BoolSemiring) : Prop :=
  (∃ i : Fin n, v i = 1) ∧ ∀ i j : Fin n, i < j → ¬ (v i = 1 ∧ v j = 1)

/-- `IsOneHotBool v` holds iff there is a unique index `i` with `v i = 1`. -/
theorem isOneHotBool_iff_existsUnique {v : Fin n → BoolSemiring} :
    IsOneHotBool v ↔ ∃! i : Fin n, v i = 1 := by
  constructor
  · rintro ⟨⟨i, hi⟩, huniq⟩
    refine ⟨i, hi, fun j hj ↦ ?_⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (huniq i j hlt ⟨hi, hj⟩)
    · rfl
    · exact False.elim (huniq j i hgt ⟨hj, hi⟩)
  · rintro ⟨i, hi, huniq⟩
    refine ⟨⟨i, hi⟩, fun a b hab ⟨ha, hb⟩ ↦ ?_⟩
    have ha' : a = i := huniq a ha
    have hb' : b = i := huniq b hb
    omega

/-- Real `0/1` `ONE(v)` predicate (`main.tex:604`): entries in `{0, 1}` summing to `1`. -/
@[expose]
def IsOneHotReal (v : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, v i = 0 ∨ v i = 1) ∧ ∑ i : Fin n, v i = 1

/-- `IsOneHotReal v` holds iff `v` is a standard basis vector `e_i` over `ℝ`. -/
theorem isOneHotReal_iff_existsUnique {v : Fin n → ℝ} :
    IsOneHotReal v ↔ ∃ i : Fin n, v i = 1 ∧ ∀ j : Fin n, j ≠ i → v j = 0 := by
  constructor
  · rintro ⟨h01, hsum⟩
    have hex : ∃ i : Fin n, v i = 1 := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ i : Fin n, v i = 0 := fun i ↦ (h01 i).resolve_right (hno i)
      simp [hall0] at hsum
    rcases hex with ⟨i, hi⟩
    refine ⟨i, hi, fun j hj ↦ ?_⟩
    have hnn : ∀ k : Fin n, 0 ≤ v k := fun k ↦ by
      rcases h01 k with h | h <;> linarith
    have hsplit : ∑ k ∈ Finset.univ.erase i, v k = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hnn k)).mp hsplit
    exact hzero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  · rintro ⟨i, hi, hrest⟩
    refine ⟨fun j ↦ ?_, ?_⟩
    · by_cases hji : j = i
      · exact Or.inr (hji ▸ hi)
      · exact Or.inl (hrest j hji)
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ hrest j hj)
        (fun h ↦ False.elim (h (Finset.mem_univ i))), hi]

/-- Standard basis vector `e_i` over `BoolSemiring`. -/
@[expose]
def stdBasisBool (i : Fin n) : Fin n → BoolSemiring :=
  fun j ↦ if j = i then 1 else 0

/-- Standard basis vector `e_i` over `ℝ`. -/
@[expose]
def stdBasisReal (i : Fin n) : Fin n → ℝ :=
  fun j ↦ if j = i then 1 else 0

/-- `stdBasisBool i` satisfies `IsOneHotBool`. -/
theorem isOneHotBool_stdBasisBool (i : Fin n) : IsOneHotBool (stdBasisBool i) :=
  isOneHotBool_iff_existsUnique.mpr ⟨i, by simp [stdBasisBool], fun j hj ↦ by
    by_contra hne
    simp [stdBasisBool, hne] at hj⟩

/-- `stdBasisReal i` satisfies `IsOneHotReal`. -/
theorem isOneHotReal_stdBasisReal (i : Fin n) : IsOneHotReal (stdBasisReal i) :=
  isOneHotReal_iff_existsUnique.mpr ⟨i, by simp [stdBasisReal], fun j hj ↦ by
    simp [stdBasisReal, hj]⟩

/-- A Boolean WFA represents a DFA iff `α_1` and every row of every `A_a` are one-hot
(`main.tex:575-582, 590`). -/
@[expose]
def IsDFAWFA (W : WFA α BoolSemiring n) : Prop :=
  IsOneHotBool W.init ∧ ∀ (a : α) (i : Fin n), IsOneHotBool (W.trans a i)

/-- Convert an `n`-state DFA into its canonical Boolean WFA (`main.tex:575-582`). -/
noncomputable def dfaToBoolWFA (M : DFA α (Fin n)) : WFA α BoolSemiring n where
  init := stdBasisBool M.start
  final i := by classical exact if i ∈ M.accept then 1 else 0
  trans a i j := if j = M.step i a then 1 else 0

/-- The Boolean WFA of any DFA satisfies `IsDFAWFA`. -/
theorem dfaToBoolWFA_isDFAWFA (M : DFA α (Fin n)) : IsDFAWFA (dfaToBoolWFA M) :=
  ⟨isOneHotBool_stdBasisBool M.start, fun a i ↦ isOneHotBool_stdBasisBool (M.step i a)⟩

private lemma vecMul_stdBasisBool (i : Fin n) (A : Matrix (Fin n) (Fin n) BoolSemiring) :
    stdBasisBool i ᵥ* A = A i := by
  ext j
  simp only [Matrix.vecMul, dotProduct, stdBasisBool]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki]
  · intro h
    exact False.elim (h (Finset.mem_univ i))

private lemma dfaToBoolWFA_vecMul_wordMatrix (M : DFA α (Fin n)) (x : List α) :
    (dfaToBoolWFA M).init ᵥ* (dfaToBoolWFA M).wordMatrix x = stdBasisBool (M.eval x) := by
  induction x using List.reverseRecOn with
  | nil =>
    simp [dfaToBoolWFA, DFA.eval_nil]
  | append_singleton xs a ih =>
    rw [WFA.wordMatrix_append_singleton, ← Matrix.vecMul_vecMul, ih, vecMul_stdBasisBool,
      DFA.eval_append_singleton]
    rfl

/-- The Boolean WFA of a DFA accepts exactly the same words as the DFA (`main.tex:575-582`). -/
theorem dfaToBoolWFA_eval_eq_one_iff (M : DFA α (Fin n)) (x : List α) :
    (dfaToBoolWFA M).eval x = 1 ↔ x ∈ M.accepts := by
  classical
  rw [WFA.eval_eq_vecMul, dfaToBoolWFA_vecMul_wordMatrix]
  simp only [dotProduct, stdBasisBool, dfaToBoolWFA, DFA.mem_accepts]
  rw [Finset.sum_eq_single (M.eval x)]
  · by_cases h : M.eval x ∈ M.accept <;> simp [h]
  · intro k _ hk
    simp [hk]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Extract the underlying `n`-state DFA from any Boolean WFA satisfying `IsDFAWFA`. -/
noncomputable def boolWFAToDFA (W : WFA α BoolSemiring n) (hW : IsDFAWFA W) :
    DFA α (Fin n) where
  start := Classical.choose (isOneHotBool_iff_existsUnique.mp hW.1)
  step i a := Classical.choose (isOneHotBool_iff_existsUnique.mp (hW.2 a i))
  accept := {i : Fin n | W.final i = 1}

private lemma boolWFAToDFA_init_eq (W : WFA α BoolSemiring n) (hW : IsDFAWFA W) :
    W.init = stdBasisBool (boolWFAToDFA W hW).start := by
  have hspec := Classical.choose_spec (isOneHotBool_iff_existsUnique.mp hW.1)
  funext j
  by_cases hj : j = (boolWFAToDFA W hW).start
  · simp only [hj, stdBasisBool, ↓reduceIte]
    exact hspec.1
  · simp only [stdBasisBool, hj, ↓reduceIte]
    exact (BoolSemiring.ne_one_iff _).mp fun h1 ↦ hj (hspec.2 j h1)

private lemma boolWFAToDFA_trans_eq (W : WFA α BoolSemiring n) (hW : IsDFAWFA W)
    (a : α) (i : Fin n) :
    W.trans a i = stdBasisBool ((boolWFAToDFA W hW).step i a) := by
  have hspec := Classical.choose_spec (isOneHotBool_iff_existsUnique.mp (hW.2 a i))
  funext j
  by_cases hj : j = (boolWFAToDFA W hW).step i a
  · simp only [hj, stdBasisBool, ↓reduceIte]
    exact hspec.1
  · simp only [stdBasisBool, hj, ↓reduceIte]
    exact (BoolSemiring.ne_one_iff _).mp fun h1 ↦ hj (hspec.2 j h1)

/-- The DFA extracted from a valid Boolean WFA accepts `{x | W.eval x = 1}`. -/
theorem boolWFAToDFA_accepts (W : WFA α BoolSemiring n) (hW : IsDFAWFA W) :
    (boolWFAToDFA W hW).accepts = {x : List α | W.eval x = 1} := by
  have hW_eq : dfaToBoolWFA (boolWFAToDFA W hW) = W := by
    apply WFA.ext
    · exact (boolWFAToDFA_init_eq W hW).symm
    · funext i
      classical
      dsimp only [dfaToBoolWFA, boolWFAToDFA]
      rcases (W.final i).eq_zero_or_one with h0 | h1
      · simp [h0]
      · simp [h1]
    · funext a i j
      exact (congrFun (boolWFAToDFA_trans_eq W hW a i) j).symm
  ext x
  rw [← dfaToBoolWFA_eval_eq_one_iff (boolWFAToDFA W hW) x, hW_eq]
  rfl

/-- Satisfiability of the direct WFA exact-consistency encoding `eq:badencode`
(`main.tex:587-594`). -/
@[expose]
def ExactConsistencySat (Cpos Cneg : Set (List α)) (n : ℕ) : Prop :=
  ∃ W : WFA α BoolSemiring n,
    IsDFAWFA W ∧
      (∀ x ∈ Cpos, W.eval x = 1) ∧
      (∀ x ∈ Cneg, W.eval x = 0)

/-- Exact equivalence between `eq:badencode` and existence of a consistent `n`-state DFA
(`main.tex:583-611`). -/
theorem exactConsistencySat_iff_exists_dfa (Cpos Cneg : Set (List α)) (n : ℕ) :
    ExactConsistencySat Cpos Cneg n ↔
      ∃ M : DFA α (Fin n), (∀ x ∈ Cpos, x ∈ M.accepts) ∧ (∀ x ∈ Cneg, x ∉ M.accepts) := by
  constructor
  · rintro ⟨W, hW, hpos, hneg⟩
    refine ⟨boolWFAToDFA W hW, ?_, ?_⟩
    · intro x hx
      rw [boolWFAToDFA_accepts]
      exact hpos x hx
    · intro x hx hmem
      rw [boolWFAToDFA_accepts] at hmem
      have h0 : W.eval x = 0 := hneg x hx
      have h1 : W.eval x = 1 := hmem
      rw [h0] at h1
      exact Bool.false_ne_true (congrArg BoolSemiring.val h1)
  · rintro ⟨M, hpos, hneg⟩
    refine ⟨dfaToBoolWFA M, dfaToBoolWFA_isDFAWFA M, ?_, ?_⟩
    · intro x hx
      exact (dfaToBoolWFA_eval_eq_one_iff M x).mpr (hpos x hx)
    · intro x hx
      exact (BoolSemiring.ne_one_iff _).mp
        (mt (dfaToBoolWFA_eval_eq_one_iff M x).mp (hneg x hx))

/-- Symmetry breaking (`main.tex:634`): for `0 < n`, an `n`-state DFA consistent with `(C_+, C_-)`
exists iff one exists with initial state `0` (`α_1 = e_1`). -/
theorem exists_dfa_start_zero_iff (Cpos Cneg : Set (List α)) {n : ℕ} (hn : 0 < n) :
    (∃ M : DFA α (Fin n), (∀ x ∈ Cpos, x ∈ M.accepts) ∧ (∀ x ∈ Cneg, x ∉ M.accepts)) ↔
      ∃ M : DFA α (Fin n), M.start = ⟨0, hn⟩ ∧
        (∀ x ∈ Cpos, x ∈ M.accepts) ∧ (∀ x ∈ Cneg, x ∉ M.accepts) := by
  constructor
  · rintro ⟨M, hpos, hneg⟩
    let s0 : Fin n := ⟨0, hn⟩
    let e : Equiv.Perm (Fin n) := Equiv.swap M.start s0
    refine ⟨M.reindex e, ?_, ?_, ?_⟩
    · change e M.start = s0
      simp [e]
    · intro x hx
      rw [DFA.accepts_reindex]
      exact hpos x hx
    · intro x hx
      rw [DFA.accepts_reindex]
      exact hneg x hx
  · rintro ⟨M, _, hpos, hneg⟩
    exact ⟨M, hpos, hneg⟩

end OneHotAndDFACorrespondence

section HeuleVerwerEncodings

variable {α : Type*} {n : ℕ}

/-- Prefix closure `Pref(S)` of a set of words (`main.tex:616`). -/
@[expose]
def wordPrefixes (S : Set (List α)) : Set (List α) :=
  {p : List α | ∃ w ∈ S, p <+: w}

/-- Suffix closure `Suff(S)` of a set of words (`main.tex:658`). -/
@[expose]
def wordSuffixes (S : Set (List α)) : Set (List α) :=
  {s : List α | ∃ w ∈ S, s <:+ w}

/-- Forward Heule–Verwer encoding `eq:for` (`main.tex:625-633`). -/
@[expose]
def ForwardHVSat (Cpos Cneg : Set (List α)) (n : ℕ) : Prop :=
  let P := wordPrefixes (Cpos ∪ Cneg)
  ∃ (αvec : List α → Fin n → BoolSemiring) (αinf : Fin n → BoolSemiring)
    (A : α → Matrix (Fin n) (Fin n) BoolSemiring),
    (∀ x ∈ P, IsOneHotBool (αvec x)) ∧
    (∀ a i, IsOneHotBool (A a i)) ∧
    (∀ x a, x ++ [a] ∈ P → αvec (x ++ [a]) = αvec x ᵥ* A a) ∧
    (∀ x ∈ Cpos, dotProduct (αvec x) αinf = 1) ∧
    (∀ x ∈ Cneg, dotProduct (αvec x) αinf = 0)

/-- Multiplying a one-hot row vector on the right by a row-one-hot Boolean matrix produces a
one-hot vector. -/
private lemma isOneHotBool_vecMul {v : Fin n → BoolSemiring}
    {A : Matrix (Fin n) (Fin n) BoolSemiring}
    (hv : IsOneHotBool v) (hA : ∀ i, IsOneHotBool (A i)) :
    IsOneHotBool (v ᵥ* A) := by
  rcases isOneHotBool_iff_existsUnique.mp hv with ⟨i, hi, huniq⟩
  have hv_eq : v = stdBasisBool i := by
    funext j
    by_cases hji : j = i
    · simp only [hji, stdBasisBool, ↓reduceIte]
      exact hi
    · simp only [stdBasisBool, hji, ↓reduceIte]
      exact (BoolSemiring.ne_one_iff _).mp fun h1 ↦ hji (huniq j h1)
  rw [hv_eq, vecMul_stdBasisBool]
  exact hA i

/-- Redundancy of `ONE(α_x)` for non-empty `x ∈ Pref(S)` (`main.tex:636-637`): once `α_{[]}` and
all rows of `A_a` are one-hot and the forward transition equations hold, every `α_x` on `Pref(S)`
is automatically one-hot. -/
theorem forwardHV_oneHot_redundant {S : Set (List α)}
    {αvec : List α → Fin n → BoolSemiring} {A : α → Matrix (Fin n) (Fin n) BoolSemiring}
    (h0 : IsOneHotBool (αvec [])) (hA : ∀ a i, IsOneHotBool (A a i))
    (htrans : ∀ x a, x ++ [a] ∈ wordPrefixes S → αvec (x ++ [a]) = αvec x ᵥ* A a) :
    ∀ x ∈ wordPrefixes S, IsOneHotBool (αvec x) := by
  intro x
  induction x using List.reverseRecOn with
  | nil =>
    intro _
    exact h0
  | append_singleton p a ih =>
    intro hpa
    have hp : p ∈ wordPrefixes S := by
      rcases hpa with ⟨w, hw, hpref⟩
      exact ⟨w, hw, (List.prefix_append p [a]).trans hpref⟩
    rw [htrans p a hpa]
    exact isOneHotBool_vecMul (ih hp) (hA a)

/-- Soundness and completeness of the forward Heule–Verwer encoding `eq:for` (`main.tex:625-633`)
on any nonempty example set `C_+ ∪ C_-`. -/
theorem forwardHVSat_iff_exists_dfa {Cpos Cneg : Set (List α)} (hne : (Cpos ∪ Cneg).Nonempty)
    (n : ℕ) :
    ForwardHVSat Cpos Cneg n ↔
      ∃ M : DFA α (Fin n), (∀ x ∈ Cpos, x ∈ M.accepts) ∧ (∀ x ∈ Cneg, x ∉ M.accepts) := by
  rw [← exactConsistencySat_iff_exists_dfa]
  constructor
  · rintro ⟨αvec, αinf, A, hoh, hA, htrans, hpos, hneg⟩
    have hnil : ([] : List α) ∈ wordPrefixes (Cpos ∪ Cneg) := by
      rcases hne with ⟨w, hw⟩
      exact ⟨w, hw, List.nil_prefix⟩
    let W : WFA α BoolSemiring n := { init := αvec [], final := αinf, trans := A }
    have hα_eq : ∀ x ∈ wordPrefixes (Cpos ∪ Cneg), αvec x = W.init ᵥ* W.wordMatrix x := by
      intro x
      induction x using List.reverseRecOn with
      | nil =>
        intro _
        simp [W]
      | append_singleton p a ih =>
        intro hpa
        have hp : p ∈ wordPrefixes (Cpos ∪ Cneg) := by
          rcases hpa with ⟨w, hw, hpref⟩
          exact ⟨w, hw, (List.prefix_append p [a]).trans hpref⟩
        rw [htrans p a hpa, ih hp, W.wordMatrix_append_singleton, Matrix.vecMul_vecMul]
    refine ⟨W, ⟨hoh [] hnil, hA⟩, ?_, ?_⟩
    · intro x hx
      have hxP : x ∈ wordPrefixes (Cpos ∪ Cneg) := ⟨x, Or.inl hx, List.prefix_refl x⟩
      rw [W.eval_eq_vecMul, ← hα_eq x hxP]
      exact hpos x hx
    · intro x hx
      have hxP : x ∈ wordPrefixes (Cpos ∪ Cneg) := ⟨x, Or.inr hx, List.prefix_refl x⟩
      rw [W.eval_eq_vecMul, ← hα_eq x hxP]
      exact hneg x hx
  · rintro ⟨W, hW, hpos, hneg⟩
    let αvec : List α → Fin n → BoolSemiring := fun x ↦ W.init ᵥ* W.wordMatrix x
    have htrans : ∀ x a, x ++ [a] ∈ wordPrefixes (Cpos ∪ Cneg) →
        αvec (x ++ [a]) = αvec x ᵥ* W.trans a := by
      intro x a _
      simp [αvec, W.wordMatrix_append_singleton, Matrix.vecMul_vecMul]
    have h0 : IsOneHotBool (αvec []) := by simpa [αvec] using hW.1
    refine ⟨αvec, W.final, W.trans,
      forwardHV_oneHot_redundant h0 hW.2 htrans, hW.2, htrans, ?_, ?_⟩
    · intro x hx
      simpa [αvec, W.eval_eq_vecMul] using hpos x hx
    · intro x hx
      simpa [αvec, W.eval_eq_vecMul] using hneg x hx

/-- Backward Heule–Verwer encoding `eq:back` (`main.tex:654-662`). -/
@[expose]
def BackwardHVSat (Cpos Cneg : Set (List α)) (n : ℕ) : Prop :=
  let S := wordSuffixes (Cpos ∪ Cneg)
  ∃ (α₁ αinf : Fin n → BoolSemiring) (A : α → Matrix (Fin n) (Fin n) BoolSemiring)
    (βvec : List α → Fin n → BoolSemiring),
    IsOneHotBool α₁ ∧
    (∀ a i, IsOneHotBool (A a i)) ∧
    βvec [] = αinf ∧
    (∀ a x, a :: x ∈ S → βvec (a :: x) = A a *ᵥ βvec x) ∧
    (∀ x ∈ Cpos, dotProduct α₁ (βvec x) = 1) ∧
    (∀ x ∈ Cneg, dotProduct α₁ (βvec x) = 0)

private lemma backward_vec_eq_wordMatrix {S : Set (List α)}
    {αinf : Fin n → BoolSemiring} {A : α → Matrix (Fin n) (Fin n) BoolSemiring}
    {βvec : List α → Fin n → BoolSemiring}
    (h0 : βvec [] = αinf)
    (htrans : ∀ a x, a :: x ∈ wordSuffixes S → βvec (a :: x) = A a *ᵥ βvec x) :
    ∀ x ∈ wordSuffixes S, βvec x = (WFA.mk (fun _ ↦ 0) αinf A).wordMatrix x *ᵥ αinf := by
  intro x
  induction x with
  | nil =>
    intro _
    simp [h0]
  | cons a xs ih =>
    intro hax
    have hxs : xs ∈ wordSuffixes S := by
      rcases hax with ⟨w, hw, hsuff⟩
      exact ⟨w, hw, (List.suffix_cons a xs).trans hsuff⟩
    rw [htrans a xs hax, ih hxs, WFA.wordMatrix_cons, Matrix.mulVec_mulVec]

/-- Soundness and completeness of the novel backward Heule–Verwer encoding `eq:back`
(`main.tex:641-667`). -/
theorem backwardHVSat_iff_exists_dfa (Cpos Cneg : Set (List α)) (n : ℕ) :
    BackwardHVSat Cpos Cneg n ↔
      ∃ M : DFA α (Fin n), (∀ x ∈ Cpos, x ∈ M.accepts) ∧ (∀ x ∈ Cneg, x ∉ M.accepts) := by
  rw [← exactConsistencySat_iff_exists_dfa]
  constructor
  · rintro ⟨α₁, αinf, A, βvec, hα₁, hA, h0, htrans, hpos, hneg⟩
    let W : WFA α BoolSemiring n := { init := α₁, final := αinf, trans := A }
    have hβ := backward_vec_eq_wordMatrix h0 htrans
    refine ⟨W, ⟨hα₁, hA⟩, ?_, ?_⟩
    · intro x hx
      have hxS : x ∈ wordSuffixes (Cpos ∪ Cneg) := ⟨x, Or.inl hx, List.suffix_refl x⟩
      have hmat : W.wordMatrix x = (WFA.mk (fun _ ↦ 0) αinf A).wordMatrix x := by
        clear hpos hneg hβ hxS hx
        induction x with
        | nil => rfl
        | cons a xs ih => simp [WFA.wordMatrix_cons, ih, W]
      rw [WFA.eval, hmat, ← hβ x hxS]
      exact hpos x hx
    · intro x hx
      have hxS : x ∈ wordSuffixes (Cpos ∪ Cneg) := ⟨x, Or.inr hx, List.suffix_refl x⟩
      have hmat : W.wordMatrix x = (WFA.mk (fun _ ↦ 0) αinf A).wordMatrix x := by
        clear hpos hneg hβ hxS hx
        induction x with
        | nil => rfl
        | cons a xs ih => simp [WFA.wordMatrix_cons, ih, W]
      rw [WFA.eval, hmat, ← hβ x hxS]
      exact hneg x hx
  · rintro ⟨W, hW, hpos, hneg⟩
    let βvec : List α → Fin n → BoolSemiring := fun x ↦ W.wordMatrix x *ᵥ W.final
    refine ⟨W.init, W.final, W.trans, βvec, hW.1, hW.2, by simp [βvec], ?_, ?_, ?_⟩
    · intro a x _
      simp [βvec, WFA.wordMatrix_cons, Matrix.mulVec_mulVec]
    · intro x hx
      exact hpos x hx
    · intro x hx
      exact hneg x hx

end HeuleVerwerEncodings

section SMTAndMIPEncodings

variable {α : Type*} {n : ℕ}

/-- Embedding `h : 𝔹 → ℝ` mapping `⊤ ↦ 1` and `⊥ ↦ 0` (`main.tex:675`). -/
@[expose]
def boolToReal (b : BoolSemiring) : ℝ :=
  if b.val then 1 else 0

/-- `h(0) = 0`. -/
@[simp]
theorem boolToReal_zero : boolToReal 0 = 0 := rfl

/-- `h(1) = 1`. -/
@[simp]
theorem boolToReal_one : boolToReal 1 = 1 := rfl

/-- `boolToReal` takes values in `{0, 1}`. -/
theorem boolToReal_zero_or_one (b : BoolSemiring) : boolToReal b = 0 ∨ boolToReal b = 1 := by
  rcases b.eq_zero_or_one with rfl | rfl <;> simp

/-- `boolToReal` is injective. -/
theorem boolToReal_injective : Function.Injective boolToReal := by
  intro a b h
  rcases a.eq_zero_or_one with rfl | rfl <;> rcases b.eq_zero_or_one with rfl | rfl
  · rfl
  · simp at h
  · simp at h
  · rfl

/-- Positive finite sample set `C_+ = α^{≤ k} ∩ L_Q` (`main.tex:671-687`). -/
@[expose]
noncomputable def posSamples [Fintype α] (Q : ConfidenceOracle α) (k : ℕ) : Finset (List α) :=
  by classical
  exact (wordsLeLen α k).filter (fun x ↦ x ∈ oracleLanguage Q)

/-- Negative finite sample set `C_- = α^{≤ k} \ L_Q` (`main.tex:671-687`). -/
@[expose]
noncomputable def negSamples [Fintype α] (Q : ConfidenceOracle α) (k : ℕ) : Finset (List α) :=
  by classical
  exact (wordsLeLen α k).filter (fun x ↦ x ∉ oracleLanguage Q)

/-- Weighted deviation objective of the SMT constraint `eq:smt` (`main.tex:684-687`). -/
@[expose]
noncomputable def smtEtaObjective [Fintype α] (Q : ConfidenceOracle α) (k : ℕ)
    (α₁ : Fin n → BoolSemiring) (βvec : List α → Fin n → BoolSemiring) : ℝ :=
  (∑ x ∈ posSamples Q k, |Q.score x| * (1 - boolToReal (dotProduct α₁ (βvec x)))) +
    ∑ x ∈ negSamples Q k, |Q.score x| * boolToReal (dotProduct α₁ (βvec x))

/-- For any Boolean WFA `W` representing DFA `M`, the SMT objective `eq:smt` equals the truncated
distance `d_Q^{≤ k}(L_Q, L_M)` identically (`main.tex:684-687`). -/
theorem smtEtaObjective_eq_truncDist [Fintype α] (Q : ConfidenceOracle α) (k : ℕ)
    (W : WFA α BoolSemiring n) (hW : IsDFAWFA W) :
    smtEtaObjective Q k W.init (fun x ↦ W.wordMatrix x *ᵥ W.final) =
      truncDist Q k (oracleLanguage Q) (boolWFAToDFA W hW).accepts := by
  classical
  let M := boolWFAToDFA W hW
  have hacc : ∀ x : List α, x ∈ M.accepts ↔ W.eval x = 1 := fun x ↦ by
    rw [boolWFAToDFA_accepts]; rfl
  unfold smtEtaObjective posSamples negSamples
  rw [truncDist_eq_sum_indicator,
    ← Finset.sum_filter_add_sum_filter_not (wordsLeLen α k) (fun x ↦ x ∈ oracleLanguage Q)]
  congr 1
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxQ : x ∈ oracleLanguage Q := (Finset.mem_filter.mp hx).2
    change |Q.score x| * (1 - boolToReal (W.eval x)) =
      (symmDiff (langSet (oracleLanguage Q)) (langSet M.accepts)).indicator (fun y ↦ |Q.score y|) x
    rcases (W.eval x).eq_zero_or_one with h0 | h1
    · have hnot : x ∉ M.accepts := by
        rw [hacc, h0]
        intro h
        exact Bool.false_ne_true (congrArg BoolSemiring.val h)
      have hmem : x ∈ symmDiff (langSet (oracleLanguage Q)) (langSet M.accepts) :=
        Or.inl ⟨hxQ, hnot⟩
      simp [h0, Set.indicator_of_mem hmem]
    · have hmemA : x ∈ M.accepts := (hacc x).mpr h1
      have hnot : x ∉ symmDiff (langSet (oracleLanguage Q)) (langSet M.accepts) := by
        rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact h hmemA
        · exact h hxQ
      simp [h1, Set.indicator_of_notMem hnot]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxQ : x ∉ oracleLanguage Q := (Finset.mem_filter.mp hx).2
    change |Q.score x| * boolToReal (W.eval x) =
      (symmDiff (langSet (oracleLanguage Q)) (langSet M.accepts)).indicator (fun y ↦ |Q.score y|) x
    rcases (W.eval x).eq_zero_or_one with h0 | h1
    · have hnotA : x ∉ M.accepts := by
        rw [hacc, h0]
        intro h
        exact Bool.false_ne_true (congrArg BoolSemiring.val h)
      have hnot : x ∉ symmDiff (langSet (oracleLanguage Q)) (langSet M.accepts) := by
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hxQ h
        · exact hnotA h
      simp [h0, Set.indicator_of_notMem hnot]
    · have hmemA : x ∈ M.accepts := (hacc x).mpr h1
      have hmem : x ∈ symmDiff (langSet (oracleLanguage Q)) (langSet M.accepts) :=
        Or.inr ⟨hmemA, hxQ⟩
      simp [h1, Set.indicator_of_mem hmem]

/-- Backward SMT encoding `eq:smt` for the `η`-distance problem on `α^{≤ k}`
(`main.tex:669-687`). -/
@[expose]
def SMTEtaSat [Fintype α] (Q : ConfidenceOracle α) (k n : ℕ) (η : ℝ) : Prop :=
  let S := wordSuffixes (wordsLeLen α k : Set (List α))
  ∃ (α₁ αinf : Fin n → BoolSemiring) (A : α → Matrix (Fin n) (Fin n) BoolSemiring)
    (βvec : List α → Fin n → BoolSemiring),
    IsOneHotBool α₁ ∧
    (∀ a i, IsOneHotBool (A a i)) ∧
    βvec [] = αinf ∧
    (∀ a x, a :: x ∈ S → βvec (a :: x) = A a *ᵥ βvec x) ∧
    smtEtaObjective Q k α₁ βvec ≤ η

/-- Soundness and completeness of the SMT `η`-distance encoding `eq:smt` (`main.tex:669-692`). -/
theorem smtEtaSat_iff_exists_dfa [Fintype α] (Q : ConfidenceOracle α) (k n : ℕ) (η : ℝ) :
    SMTEtaSat Q k n η ↔
      ∃ M : DFA α (Fin n), truncDist Q k (oracleLanguage Q) M.accepts ≤ η := by
  classical
  constructor
  · rintro ⟨α₁, αinf, A, βvec, hα₁, hA, h0, htrans, hobj⟩
    let W : WFA α BoolSemiring n := { init := α₁, final := αinf, trans := A }
    have hW : IsDFAWFA W := ⟨hα₁, hA⟩
    have hβ := backward_vec_eq_wordMatrix h0 htrans
    have hobj_eq : smtEtaObjective Q k α₁ βvec =
        smtEtaObjective Q k W.init (fun x ↦ W.wordMatrix x *ᵥ W.final) := by
      unfold smtEtaObjective
      have hagree : ∀ x ∈ wordsLeLen α k, βvec x = W.wordMatrix x *ᵥ W.final := by
        intro x hx
        have hxS : x ∈ wordSuffixes (wordsLeLen α k : Set (List α)) :=
          ⟨x, hx, List.suffix_refl x⟩
        have hmat : W.wordMatrix x = (WFA.mk (fun _ ↦ 0) αinf A).wordMatrix x := by
          clear hobj hβ hxS hx
          induction x with
          | nil => rfl
          | cons a xs ih => simp [WFA.wordMatrix_cons, ih, W]
        rw [hmat]
        exact hβ x hxS
      congr 1
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hagree x (Finset.mem_filter.mp hx).1]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hagree x (Finset.mem_filter.mp hx).1]
    rw [hobj_eq, smtEtaObjective_eq_truncDist Q k W hW] at hobj
    exact ⟨boolWFAToDFA W hW, hobj⟩
  · rintro ⟨M, hM⟩
    let W := dfaToBoolWFA M
    have hW : IsDFAWFA W := dfaToBoolWFA_isDFAWFA M
    have hacc_eq : (boolWFAToDFA W hW).accepts = M.accepts := by
      rw [boolWFAToDFA_accepts]
      ext x
      exact dfaToBoolWFA_eval_eq_one_iff M x
    let βvec : List α → Fin n → BoolSemiring := fun x ↦ W.wordMatrix x *ᵥ W.final
    refine ⟨W.init, W.final, W.trans, βvec, hW.1, hW.2, by simp [βvec], ?_, ?_⟩
    · intro a x _
      simp [βvec, WFA.wordMatrix_cons, Matrix.mulVec_mulVec]
    · rw [smtEtaObjective_eq_truncDist Q k W hW, hacc_eq]
      exact hM

/-- Lift a Boolean WFA to a `0/1` real WFA via `h : 𝔹 → ℝ` (`main.tex:693-700`). -/
@[expose]
def boolToRealWFA (W : WFA α BoolSemiring n) : WFA α ℝ n where
  init i := boolToReal (W.init i)
  final i := boolToReal (W.final i)
  trans a i j := boolToReal (W.trans a i j)

private lemma boolToReal_mulVec_of_oneHotRows
    (A : Matrix (Fin n) (Fin n) BoolSemiring) (hA : ∀ i, IsOneHotBool (A i))
    (v : Fin n → BoolSemiring) :
    (Matrix.of fun i j ↦ boolToReal (A i j)) *ᵥ (fun j ↦ boolToReal (v j)) =
      fun i ↦ boolToReal ((A *ᵥ v) i) := by
  ext i
  rcases isOneHotBool_iff_existsUnique.mp (hA i) with ⟨j₀, hj₀, huniq⟩
  have hzero : ∀ j : Fin n, j ≠ j₀ → A i j = 0 := fun j hj ↦
    (BoolSemiring.ne_one_iff _).mp fun h1 ↦ hj (huniq j h1)
  have hlhs : ((Matrix.of fun r c ↦ boolToReal (A r c)) *ᵥ (fun c ↦ boolToReal (v c))) i =
      boolToReal (v j₀) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro j _ hj
      simp [hzero j hj]
    · intro h
      exact False.elim (h (Finset.mem_univ j₀))
  have hrhs : (A *ᵥ v) i = v j₀ := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro j _ hj
      simp [hzero j hj]
    · intro h
      exact False.elim (h (Finset.mem_univ j₀))
  rw [hlhs, hrhs]

private lemma boolToReal_dotProduct_of_oneHot
    (u : Fin n → BoolSemiring) (hu : IsOneHotBool u) (v : Fin n → BoolSemiring) :
    dotProduct (fun i ↦ boolToReal (u i)) (fun i ↦ boolToReal (v i)) =
      boolToReal (dotProduct u v) := by
  rcases isOneHotBool_iff_existsUnique.mp hu with ⟨i₀, hi₀, huniq⟩
  have hzero : ∀ i : Fin n, i ≠ i₀ → u i = 0 := fun i hi ↦
    (BoolSemiring.ne_one_iff _).mp fun h1 ↦ hi (huniq i h1)
  have hlhs : dotProduct (fun i ↦ boolToReal (u i)) (fun i ↦ boolToReal (v i)) =
      boolToReal (v i₀) := by
    simp only [dotProduct]
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hi
      simp [hzero i hi]
    · intro h
      exact False.elim (h (Finset.mem_univ i₀))
  have hrhs : dotProduct u v = v i₀ := by
    simp only [dotProduct]
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hi
      simp [hzero i hi]
    · intro h
      exact False.elim (h (Finset.mem_univ i₀))
  rw [hlhs, hrhs]

/-- Compatibility of `h : 𝔹 → ℝ` with DFA matrix multiplication (`main.tex:695-697`):
no `1 + 1` addition ever occurs when multiplying DFA matrices, so
`(boolToRealWFA W).eval x = boolToReal (W.eval x)` for every word `x`. -/
theorem boolToRealWFA_eval (W : WFA α BoolSemiring n) (hW : IsDFAWFA W) (x : List α) :
    (boolToRealWFA W).eval x = boolToReal (W.eval x) := by
  have hvec : (boolToRealWFA W).wordMatrix x *ᵥ (boolToRealWFA W).final =
      fun i ↦ boolToReal ((W.wordMatrix x *ᵥ W.final) i) := by
    induction x with
    | nil =>
      simp [boolToRealWFA]
    | cons a xs ih =>
      rw [WFA.wordMatrix_cons, ← Matrix.mulVec_mulVec, ih, WFA.wordMatrix_cons,
        ← Matrix.mulVec_mulVec]
      exact boolToReal_mulVec_of_oneHotRows (W.trans a) (hW.2 a) (W.wordMatrix xs *ᵥ W.final)
  rw [WFA.eval, hvec, WFA.eval]
  exact boolToReal_dotProduct_of_oneHot W.init hW.1 (W.wordMatrix x *ᵥ W.final)

/-- Weighted deviation objective of the `0/1` real MIP encoding (`main.tex:693-700`). -/
@[expose]
noncomputable def mipEtaObjective [Fintype α] (Q : ConfidenceOracle α) (k : ℕ)
    (α₁ : Fin n → ℝ) (βvec : List α → Fin n → ℝ) : ℝ :=
  (∑ x ∈ posSamples Q k, |Q.score x| * (1 - dotProduct α₁ (βvec x))) +
    ∑ x ∈ negSamples Q k, |Q.score x| * dotProduct α₁ (βvec x)

/-- Backward `0/1` real MIP encoding for the `η`-distance problem on `α^{≤ k}`
(`main.tex:693-700`). -/
@[expose]
def MIPEtaSat [Fintype α] (Q : ConfidenceOracle α) (k n : ℕ) (η : ℝ) : Prop :=
  let S := wordSuffixes (wordsLeLen α k : Set (List α))
  ∃ (α₁ αinf : Fin n → ℝ) (A : α → Matrix (Fin n) (Fin n) ℝ)
    (βvec : List α → Fin n → ℝ),
    IsOneHotReal α₁ ∧
    (∀ i, αinf i = 0 ∨ αinf i = 1) ∧
    (∀ a i, IsOneHotReal (A a i)) ∧
    (∀ x ∈ S, ∀ i, βvec x i = 0 ∨ βvec x i = 1) ∧
    βvec [] = αinf ∧
    (∀ a x, a :: x ∈ S → βvec (a :: x) = A a *ᵥ βvec x) ∧
    mipEtaObjective Q k α₁ βvec ≤ η

/-- Soundness and completeness of the `0/1` real MIP encoding (`main.tex:693-700`). -/
theorem mipEtaSat_iff_exists_dfa [Fintype α] (Q : ConfidenceOracle α) (k n : ℕ) (η : ℝ) :
    MIPEtaSat Q k n η ↔
      ∃ M : DFA α (Fin n), truncDist Q k (oracleLanguage Q) M.accepts ≤ η := by
  classical
  rw [← smtEtaSat_iff_exists_dfa]
  constructor
  · rintro ⟨α₁, αinf, A, βvec, hα₁, hαinf, hA, _, h0, htrans, hobj⟩
    let toB : ℝ → BoolSemiring := fun r ↦ ⟨decide (r = 1)⟩
    have htoB : ∀ r : ℝ, (r = 0 ∨ r = 1) → boolToReal (toB r) = r := by
      intro r hr
      rcases hr with rfl | rfl <;> simp [toB, boolToReal]
    let α₁B : Fin n → BoolSemiring := fun i ↦ toB (α₁ i)
    let αinfB : Fin n → BoolSemiring := fun i ↦ toB (αinf i)
    let AB : α → Matrix (Fin n) (Fin n) BoolSemiring := fun a i j ↦ toB (A a i j)
    have hα₁B : IsOneHotBool α₁B := by
      rcases isOneHotReal_iff_existsUnique.mp hα₁ with ⟨i₀, hi₀, hrest⟩
      refine isOneHotBool_iff_existsUnique.mpr ⟨i₀, ?_, fun j hj ↦ ?_⟩
      · simp [α₁B, toB, hi₀]
      · by_contra hne
        simp [α₁B, toB, hrest j hne] at hj
    have hAB : ∀ a i, IsOneHotBool (AB a i) := by
      intro a i
      rcases isOneHotReal_iff_existsUnique.mp (hA a i) with ⟨j₀, hj₀, hrest⟩
      refine isOneHotBool_iff_existsUnique.mpr ⟨j₀, ?_, fun j hj ↦ ?_⟩
      · simp [AB, toB, hj₀]
      · by_contra hne
        simp [AB, toB, hrest j hne] at hj
    let W : WFA α BoolSemiring n := { init := α₁B, final := αinfB, trans := AB }
    let βB : List α → Fin n → BoolSemiring := fun x ↦ W.wordMatrix x *ᵥ W.final
    have hβ_eq : ∀ x ∈ wordSuffixes (wordsLeLen α k : Set (List α)),
        βvec x = fun i ↦ boolToReal (βB x i) := by
      intro x
      induction x with
      | nil =>
        intro _
        ext i
        rw [h0]
        simp only [βB, WFA.wordMatrix_nil, Matrix.one_mulVec, W]
        exact (htoB (αinf i) (hαinf i)).symm
      | cons a xs ih =>
        intro hax
        have hxs : xs ∈ wordSuffixes (wordsLeLen α k : Set (List α)) := by
          rcases hax with ⟨w, hw, hsuff⟩
          exact ⟨w, hw, (List.suffix_cons a xs).trans hsuff⟩
        rw [htrans a xs hax, ih hxs]
        have hA_eq : A a = Matrix.of fun i j ↦ boolToReal (AB a i j) := by
          ext i j
          exact (htoB (A a i j) ((hA a i).1 j)).symm
        rw [hA_eq]
        simpa [βB, W, WFA.wordMatrix_cons, Matrix.mulVec_mulVec] using
          boolToReal_mulVec_of_oneHotRows (AB a) (hAB a) (βB xs)
    have hα₁_eq : α₁ = fun i ↦ boolToReal (α₁B i) := by
      ext i
      exact (htoB (α₁ i) (hα₁.1 i)).symm
    have hobj_eq : smtEtaObjective Q k α₁B βB = mipEtaObjective Q k α₁ βvec := by
      unfold smtEtaObjective mipEtaObjective
      have hdot : ∀ x ∈ wordsLeLen α k,
          dotProduct α₁ (βvec x) = boolToReal (dotProduct α₁B (βB x)) := by
        intro x hx
        have hxS : x ∈ wordSuffixes (wordsLeLen α k : Set (List α)) :=
          ⟨x, hx, List.suffix_refl x⟩
        rw [hα₁_eq, hβ_eq x hxS]
        exact boolToReal_dotProduct_of_oneHot α₁B hα₁B (βB x)
      congr 1
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hdot x (Finset.mem_filter.mp hx).1]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [hdot x (Finset.mem_filter.mp hx).1]
    refine ⟨α₁B, αinfB, AB, βB, hα₁B, hAB, by simp [βB, W], ?_, by linarith⟩
    intro a x _
    simp [βB, W, WFA.wordMatrix_cons, Matrix.mulVec_mulVec]
  · rintro ⟨α₁, αinf, A, βvec, hα₁, hA, h0, htrans, hobj⟩
    have hα₁R : IsOneHotReal (fun i ↦ boolToReal (α₁ i)) := by
      rcases isOneHotBool_iff_existsUnique.mp hα₁ with ⟨i₀, hi₀, huniq⟩
      refine isOneHotReal_iff_existsUnique.mpr ⟨i₀, by simp [hi₀], fun j hj ↦ ?_⟩
      have h0j : α₁ j = 0 := (BoolSemiring.ne_one_iff _).mp fun h1 ↦ hj (huniq j h1)
      simp [h0j]
    have hAR : ∀ a i, IsOneHotReal (fun j ↦ boolToReal (A a i j)) := by
      intro a i
      rcases isOneHotBool_iff_existsUnique.mp (hA a i) with ⟨j₀, hj₀, huniq⟩
      refine isOneHotReal_iff_existsUnique.mpr ⟨j₀, by simp [hj₀], fun j hj ↦ ?_⟩
      have h0j : A a i j = 0 := (BoolSemiring.ne_one_iff _).mp fun h1 ↦ hj (huniq j h1)
      simp [h0j]
    let α₁R : Fin n → ℝ := fun i ↦ boolToReal (α₁ i)
    let αinfR : Fin n → ℝ := fun i ↦ boolToReal (αinf i)
    let AR : α → Matrix (Fin n) (Fin n) ℝ := fun a i j ↦ boolToReal (A a i j)
    let βR : List α → Fin n → ℝ := fun x i ↦ boolToReal (βvec x i)
    have hobj_eq : mipEtaObjective Q k α₁R βR = smtEtaObjective Q k α₁ βvec := by
      unfold mipEtaObjective smtEtaObjective
      have hdot : ∀ x : List α, dotProduct α₁R (βR x) = boolToReal (dotProduct α₁ (βvec x)) :=
        fun x ↦ boolToReal_dotProduct_of_oneHot α₁ hα₁ (βvec x)
      simp only [hdot]
    refine ⟨α₁R, αinfR, AR, βR, hα₁R, fun i ↦ boolToReal_zero_or_one (αinf i), hAR,
      fun x _ i ↦ boolToReal_zero_or_one (βvec x i), ?_, ?_, by linarith⟩
    · ext i; simp [βR, αinfR, h0]
    · intro a x hax
      rw [show βR (a :: x) = fun i ↦ boolToReal ((A a *ᵥ βvec x) i) by
        ext i; simp [βR, htrans a x hax]]
      exact (boolToReal_mulVec_of_oneHotRows (A a) (hA a) (βvec x)).symm

/-- Direct equivalence between the Boolean SMT encoding and `0/1` real MIP encoding
(`main.tex:693-700`). -/
theorem mipEtaSat_iff_smtEtaSat [Fintype α] (Q : ConfidenceOracle α) (k n : ℕ) (η : ℝ) :
    MIPEtaSat Q k n η ↔ SMTEtaSat Q k n η :=
  (mipEtaSat_iff_exists_dfa Q k n η).trans (smtEtaSat_iff_exists_dfa Q k n η).symm

end SMTAndMIPEncodings

section ModLanguages

variable {α : Type*} [DecidableEq α]

/-- Benchmark modular language family `L_n = {x ∈ α* | #{i : x_i = one} ≡ 0 (mod n)}`
(`eq:mod`, `main.tex:735-739`). -/
@[expose]
def modLanguage (one : α) (n : ℕ) : Language α :=
  {x : List α | x.count one % n = 0}

/-- Canonical `n`-state DFA recognizing `L_n` (`main.tex:739`). -/
@[expose, simps]
def modDFA (one : α) (n : ℕ) (hn : 0 < n) : DFA α (Fin n) where
  step s a := if a = one then ⟨(s.val + 1) % n, Nat.mod_lt _ hn⟩ else s
  start := ⟨0, hn⟩
  accept := {⟨0, hn⟩}

private lemma modDFA_eval_val (one : α) (n : ℕ) (hn : 0 < n) (x : List α) :
    ((modDFA one n hn).eval x).val = x.count one % n := by
  induction x using List.reverseRecOn with
  | nil => simp [DFA.eval_nil, modDFA]
  | append_singleton xs a ih =>
    rw [DFA.eval_append_singleton, List.count_append]
    by_cases ha : a = one
    · subst ha
      have hstep : ((modDFA a n hn).step ((modDFA a n hn).eval xs) a).val =
          (((modDFA a n hn).eval xs).val + 1) % n := by
        simp [modDFA]
      rw [hstep, ih, List.count_singleton_self]
      exact Nat.mod_add_mod _ _ _
    · have hstep : ((modDFA one n hn).step ((modDFA one n hn).eval xs) a).val =
          ((modDFA one n hn).eval xs).val := by
        simp [modDFA, ha]
      have hcnt : [a].count one = 0 := by
        simp [ha]
      rw [hstep, ih, hcnt, add_zero]

/-- `modDFA one n hn` recognizes `modLanguage one n`. -/
theorem modDFA_accepts (one : α) (n : ℕ) (hn : 0 < n) :
    (modDFA one n hn).accepts = modLanguage one n := by
  ext x
  change (modDFA one n hn).eval x = ⟨0, hn⟩ ↔ x.count one % n = 0
  rw [Fin.ext_iff, modDFA_eval_val]

/-- Exact Myhill–Nerode minimality (`main.tex:739`): the minimal DFA for `L_n` has exactly `n`
states, and every finite DFA accepting `L_n` has at least `n` states. -/
theorem modLanguage_minDFAStateCount (one : α) {n : ℕ} (hn : 0 < n) :
    minDFAStateCount (modLanguage one n) = n := by
  have hle : minDFAStateCount (modLanguage one n) ≤ n := by
    have h := minDFAStateCount_le_card (modDFA one n hn)
    rw [modDFA_accepts, Fintype.card_fin] at h
    exact h
  have hge : n ≤ minDFAStateCount (modLanguage one n) := by
    let f : Fin n → Set.range (modLanguage one n).leftQuotient :=
      fun i ↦ ⟨(modLanguage one n).leftQuotient (List.replicate i.val one),
        ⟨List.replicate i.val one, rfl⟩⟩
    have hinj : Function.Injective f := by
      intro i j hij
      have hlang : (modLanguage one n).leftQuotient (List.replicate i.val one) =
          (modLanguage one n).leftQuotient (List.replicate j.val one) :=
        congrArg Subtype.val hij
      let suf : List α := List.replicate (n - i.val) one
      have hmem_i : suf ∈ (modLanguage one n).leftQuotient (List.replicate i.val one) := by
        rw [Language.mem_leftQuotient]
        change (List.replicate i.val one ++ suf).count one % n = 0
        have hi : i.val ≤ n := le_of_lt i.isLt
        rw [List.count_append, List.count_replicate_self, List.count_replicate_self]
        have hsum : i.val + (n - i.val) = n := Nat.add_sub_of_le hi
        rw [hsum, Nat.mod_self]
      have hmem_j : suf ∈ (modLanguage one n).leftQuotient (List.replicate j.val one) :=
        hlang ▸ hmem_i
      rw [Language.mem_leftQuotient] at hmem_j
      change (List.replicate j.val one ++ suf).count one % n = 0 at hmem_j
      rw [List.count_append, List.count_replicate_self, List.count_replicate_self] at hmem_j
      have hi_lt : i.val < n := i.isLt
      have hj_lt : j.val < n := j.isLt
      have hsum_pos : 0 < j.val + (n - i.val) := by omega
      have hsum_lt : j.val + (n - i.val) < 2 * n := by omega
      have hdvd : n ∣ j.val + (n - i.val) := Nat.dvd_of_mod_eq_zero hmem_j
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      apply Fin.ext
      omega
    have hreg : (modLanguage one n).IsRegular := by
      rw [Language.isRegular_iff.{_, 0}]
      exact ⟨Fin n, inferInstance, modDFA one n hn, modDFA_accepts one n hn⟩
    exact minDFAStateCount_ge_of_injective hreg f hinj
  exact le_antisymm hle hge

/-- Every finite DFA accepting `L_n` has at least `n` states (`main.tex:739`). -/
theorem modLanguage_card_ge {σ : Type*} [Fintype σ] (one : α) {n : ℕ} (hn : 0 < n)
    (M : DFA α σ) (hM : M.accepts = modLanguage one n) :
    n ≤ Fintype.card σ := by
  have h := minDFAStateCount_le_card M
  rw [hM, modLanguage_minDFAStateCount one hn] at h
  exact h

end ModLanguages

end Papers.arxiv_2311_10963
