module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.EncodedGames
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vardi–Wolper Translation from LTL to Nondeterministic Büchi Word Automata

Formalizes finite nondeterministic Büchi word automata (`NBW`) over finite alphabets `Fin A`,
implements the Vardi–Wolper subformula-closure translation `ltlToNBW` with `2^|φ| * (|φ| + 1)`
states, and proves exact language equivalence `ltlToNBW_accepts_iff`.

## Main definitions

* `Papers.arxiv_2307_05076.NBW`, `NBW.IsRun`, `NBW.Accepts`: finite nondeterministic Büchi
  word automata and Büchi acceptance.
* `Papers.arxiv_2307_05076.RawNBW`, `encRawNBW`: concrete flat-table NBW representation and
  binary encoding.
* `Papers.arxiv_2307_05076.ltlToNBW`: Vardi–Wolper LTL-to-NBW translation.

## Main results

* `Papers.arxiv_2307_05076.ltlToNBW_accepts_iff`: exact equivalence between Büchi acceptance
  of `ltlToNBW A val φ` and LTL satisfaction of `φ`.
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Finite Nondeterministic Büchi Word Automata (`NBW`) -/

/-- A finite nondeterministic Büchi word automaton over finite alphabet `Fin A`. -/
@[ext]
structure NBW (A : ℕ) where
  /-- Number of automaton states. -/
  numStates : ℕ
  /-- Initial-state predicate. -/
  init : Fin numStates → Bool
  /-- Nondeterministic transition relation `step q a q'`. -/
  step : Fin numStates → Fin A → Fin numStates → Bool
  /-- Büchi accepting-state predicate. -/
  accept : Fin numStates → Bool

/-- `r` is a valid infinite run of `B` on word `w`. -/
@[expose] def NBW.IsRun {A : ℕ} (B : NBW A) (w : ℕ → Fin A) (r : ℕ → Fin B.numStates) : Prop :=
  B.init (r 0) = true ∧ ∀ t, B.step (r t) (w t) (r (t + 1)) = true

/-- `B` accepts infinite word `w` iff it admits a run visiting `B.accept` infinitely often. -/
@[expose] def NBW.Accepts {A : ℕ} (B : NBW A) (w : ℕ → Fin A) : Prop :=
  ∃ r : ℕ → Fin B.numStates, B.IsRun w r ∧ ∀ n, ∃ t ≥ n, B.accept (r t) = true

theorem NBW.accepts_iff {A : ℕ} (B : NBW A) (w : ℕ → Fin A) :
    B.Accepts w ↔
      ∃ r : ℕ → Fin B.numStates, B.IsRun w r ∧ ∀ n, ∃ t ≥ n, B.accept (r t) = true :=
  Iff.rfl

/-- Concrete list-backed representation of a finite NBW for polynomial-time manipulation. -/
@[ext]
structure RawNBW where
  /-- Number of states. -/
  numStates : ℕ
  /-- Initial-state bitvector of length `numStates`. -/
  init : List Bool
  /-- Transition cube indexed `[q][a][q']`. -/
  step : List (List (List Bool))
  /-- Accepting-state bitvector of length `numStates`. -/
  accept : List Bool

namespace RawNBW

/-- Interpret a `RawNBW` as a mathematical `NBW A`. -/
@[expose] def toNBW (A : ℕ) (R : RawNBW) : NBW A where
  numStates := R.numStates
  init := fun q => R.init.getD q.val false
  step := fun q a q' => ((R.step.getD q.val []).getD a.val []).getD q'.val false
  accept := fun q => R.accept.getD q.val false

theorem toNBW_numStates (A : ℕ) (R : RawNBW) : (R.toNBW A).numStates = R.numStates := rfl

theorem toNBW_init (A : ℕ) (R : RawNBW) (q : Fin (R.toNBW A).numStates) :
    (R.toNBW A).init q = R.init.getD q.val false := rfl

theorem toNBW_step (A : ℕ) (R : RawNBW) (q : Fin (R.toNBW A).numStates) (a : Fin A)
    (q' : Fin (R.toNBW A).numStates) :
    (R.toNBW A).step q a q' = ((R.step.getD q.val []).getD a.val []).getD q'.val false := rfl

theorem toNBW_accept (A : ℕ) (R : RawNBW) (q : Fin (R.toNBW A).numStates) :
    (R.toNBW A).accept q = R.accept.getD q.val false := rfl

/-- Tuple representation of `RawNBW` for canonical binary encoding. -/
abbrev Rep : Type := ℕ × List Bool × List (List (List Bool)) × List Bool

/-- Convert a `RawNBW` to its tuple representation. -/
@[expose] def toRep (R : RawNBW) : Rep := (R.numStates, R.init, R.step, R.accept)

theorem toRep_eq (R : RawNBW) : R.toRep = (R.numStates, R.init, R.step, R.accept) := rfl

/-- Reconstruct a `RawNBW` from its tuple representation. -/
@[expose] def ofRep (r : Rep) : RawNBW := ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩

theorem toRep_ofRep (r : Rep) : (ofRep r).toRep = r := by rfl

theorem ofRep_toRep (R : RawNBW) : ofRep R.toRep = R := by rfl

theorem toRep_injective : Function.Injective toRep := fun _ _ h => by
  have := congrArg ofRep h; simpa only [ofRep_toRep] using this

/-- Canonical binary encoding of `RawNBW.Rep`. -/
@[expose] def encRep : Rep ↪ List Bool :=
  encPair encUnary
    (encPair encBits
      (encPair (encList (encList encBits)) encBits))

theorem encRep_eq :
    encRep = encPair encUnary (encPair encBits (encPair (encList (encList encBits)) encBits)) := rfl

end RawNBW

/-- Canonical binary encoding of `RawNBW`. -/
def encRawNBW : RawNBW ↪ List Bool :=
  Function.Embedding.trans ⟨RawNBW.toRep, RawNBW.toRep_injective⟩ RawNBW.encRep

theorem encRawNBW_apply (R : RawNBW) : encRawNBW R = RawNBW.encRep R.toRep := by rfl

theorem computableInPolyTime_rawNBW_toRep :
    ComputableInPolyTime RawNBW.toRep encRawNBW RawNBW.encRep :=
  ComputableInPolyTime.of_eq fun R => (encRawNBW_apply R).symm

theorem computableInPolyTime_rawNBW_ofRep {α : Type} {encIn : α ↪ List Bool} {f : α → RawNBW}
    (hf : ComputableInPolyTime (fun a => (f a).toRep) encIn RawNBW.encRep) :
    ComputableInPolyTime f encIn encRawNBW := by
  have hof : ComputableInPolyTime RawNBW.ofRep RawNBW.encRep encRawNBW :=
    ComputableInPolyTime.of_eq fun r => by rw [encRawNBW_apply, RawNBW.toRep_ofRep]
  simpa only [Function.comp_def, RawNBW.ofRep_toRep] using hof.comp hf

/-! ### Bit Extraction and Budgeted Power of Two on Unary Naturals -/

/-- Extract bit `i` of `mask` via `i` divisions by 2 (polynomial-time in unary `mask, i`). -/
@[expose] def bitAt (mask i : ℕ) : Bool :=
  ((fun x => x / 2)^[i] mask) % 2 == 1

theorem bitAt_zero (mask : ℕ) : bitAt mask 0 = (mask % 2 == 1) := rfl

theorem bitAt_succ (mask i : ℕ) : bitAt mask (i + 1) = bitAt (mask / 2) i :=
  congrArg (fun x => x % 2 == 1) (Function.iterate_succ_apply (fun x => x / 2) i mask)

theorem iterate_div_two (mask i : ℕ) : (fun x => x / 2)^[i] mask = mask / 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, pow_succ]

theorem bitAt_eq_testBit (mask i : ℕ) : bitAt mask i = mask.testBit i := by
  unfold bitAt
  rw [iterate_div_two, Nat.testBit_eq_decide_div_mod_eq]
  cases h : mask / 2 ^ i % 2 == 1 <;> simp_all

/-- Compute `min (2 ^ m) M` iteratively in `m` steps without exceeding `M`. -/
@[expose] def pow2Bounded (m M : ℕ) : ℕ :=
  (fun x => min (2 * x) M)^[m] (min 1 M)

theorem pow2Bounded_zero (M : ℕ) : pow2Bounded 0 M = min 1 M := rfl

theorem pow2Bounded_succ (m M : ℕ) : pow2Bounded (m + 1) M = min (2 * pow2Bounded m M) M :=
  Function.iterate_succ_apply' (fun x => min (2 * x) M) m (min 1 M)

theorem pow2Bounded_le (m M : ℕ) : pow2Bounded m M ≤ M := by
  unfold pow2Bounded
  induction m with
  | zero => exact min_le_right 1 M
  | succ m _ => rw [Function.iterate_succ_apply']; exact min_le_right _ M

theorem pow2Bounded_eq_two_pow {m M : ℕ} (h : 2 ^ m ≤ M) : pow2Bounded m M = 2 ^ m := by
  unfold pow2Bounded
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero] at h ⊢
    exact min_eq_left h
  | succ m ih =>
    have hm : 2 ^ m ≤ M := (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)).trans h
    rw [Function.iterate_succ_apply', ih hm, ← pow_succ']
    exact min_eq_left h

/-! ### Subformula Enumeration and Preorder AST Indexing -/

/-- Preorder enumeration of all subformulas of `φ` (length `φ.size`, index `0` is `φ`). -/
def subformulas : LTL ℕ → List (LTL ℕ)
  | .top => [.top]
  | .var p => [.var p]
  | .neg φ => .neg φ :: subformulas φ
  | .or φ ψ => .or φ ψ :: (subformulas φ ++ subformulas ψ)
  | .next φ => .next φ :: subformulas φ
  | .unt φ ψ => .unt φ ψ :: (subformulas φ ++ subformulas ψ)

theorem ltl_size_pos (φ : LTL ℕ) : 0 < φ.size := by
  cases φ <;> simp

theorem subformulas_length (φ : LTL ℕ) : (subformulas φ).length = φ.size := by
  induction φ with
  | top => simp [subformulas]
  | var _ => simp [subformulas]
  | neg φ ih => simp [subformulas, ih, Nat.add_comm]
  | or φ ψ ih₁ ih₂ => simp [subformulas, ih₁, ih₂]; omega
  | next φ ih => simp [subformulas, ih, Nat.add_comm]
  | unt φ ψ ih₁ ih₂ => simp [subformulas, ih₁, ih₂]; omega

theorem subformulas_getElem_zero (φ : LTL ℕ) :
    (subformulas φ)[0]'(by rw [subformulas_length]; exact ltl_size_pos φ) = φ := by
  cases φ <;> rfl

/-- Flat preorder AST nodes `(tag, arg1, arg2)` with indices shifted by `base`. -/
def ltlToAst (base : ℕ) : LTL ℕ → List (ℕ × ℕ × ℕ)
  | .top => [(0, 0, 0)]
  | .var p => [(1, p, 0)]
  | .neg φ => (2, base + 1, 0) :: ltlToAst (base + 1) φ
  | .or φ ψ => (3, base + 1, base + 1 + φ.size) ::
      (ltlToAst (base + 1) φ ++ ltlToAst (base + 1 + φ.size) ψ)
  | .next φ => (4, base + 1, 0) :: ltlToAst (base + 1) φ
  | .unt φ ψ => (5, base + 1, base + 1 + φ.size) ::
      (ltlToAst (base + 1) φ ++ ltlToAst (base + 1 + φ.size) ψ)

theorem ltlToAst_length (base : ℕ) (φ : LTL ℕ) : (ltlToAst base φ).length = φ.size := by
  induction φ generalizing base with
  | top => simp [ltlToAst]
  | var _ => simp [ltlToAst]
  | neg φ ih => simp [ltlToAst, ih, Nat.add_comm]
  | or φ ψ ih₁ ih₂ => simp [ltlToAst, ih₁, ih₂]; omega
  | next φ ih => simp [ltlToAst, ih, Nat.add_comm]
  | unt φ ψ ih₁ ih₂ => simp [ltlToAst, ih₁, ih₂]; omega

/-- Structural correspondence between `(ltlToAst base φ)[i]` and `(subformulas φ)[i]`. -/
theorem ltlToAst_get_spec (base : ℕ) (φ : LTL ℕ) (i : ℕ) (hi : i < φ.size) :
    let sub := subformulas φ
    let ast := ltlToAst base φ
    have hsub : i < sub.length := by rwa [subformulas_length]
    have hast : i < ast.length := by rwa [ltlToAst_length]
    match sub[i]'hsub with
    | .top => ast[i]'hast = (0, 0, 0)
    | .var p => ast[i]'hast = (1, p, 0)
    | .neg ψ =>
      ∃ c1 : ℕ, ast[i]'hast = (2, base + c1, 0) ∧ i < c1 ∧ ∃ hc1 : c1 < sub.length,
        sub[c1]'hc1 = ψ
    | .or ψ₁ ψ₂ =>
      ∃ c1 c2 : ℕ, ast[i]'hast = (3, base + c1, base + c2) ∧ i < c1 ∧ i < c2 ∧
        ∃ (hc1 : c1 < sub.length) (hc2 : c2 < sub.length), sub[c1]'hc1 = ψ₁ ∧ sub[c2]'hc2 = ψ₂
    | .next ψ =>
      ∃ c1 : ℕ, ast[i]'hast = (4, base + c1, 0) ∧ i < c1 ∧ ∃ hc1 : c1 < sub.length,
        sub[c1]'hc1 = ψ
    | .unt ψ₁ ψ₂ =>
      ∃ c1 c2 : ℕ, ast[i]'hast = (5, base + c1, base + c2) ∧ i < c1 ∧ i < c2 ∧
        ∃ (hc1 : c1 < sub.length) (hc2 : c2 < sub.length), sub[c1]'hc1 = ψ₁ ∧ sub[c2]'hc2 = ψ₂ := by
  induction φ generalizing base i with
  | top =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  | var p =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  | neg φ ih =>
    cases i with
    | zero =>
      refine ⟨1, rfl, Nat.zero_lt_one, ?_, ?_⟩
      · rw [subformulas_length]; simp only [LTL.size_neg]; have := ltl_size_pos φ; omega
      · simp only [subformulas, List.getElem_cons_succ]; exact subformulas_getElem_zero φ
    | succ j =>
      have hj : j < φ.size := by simp at hi; omega
      have hrec := ih (base + 1) j hj
      dsimp only at hrec ⊢
      have hsubEq : (subformulas (.neg φ))[j + 1]'(by rw [subformulas_length]; exact hi) =
          (subformulas φ)[j]'(by rw [subformulas_length]; exact hj) := rfl
      have hastEq : (ltlToAst base (.neg φ))[j + 1]'(by rw [ltlToAst_length]; exact hi) =
          (ltlToAst (base + 1) φ)[j]'(by rw [ltlToAst_length]; exact hj) := rfl
      rw [hsubEq, hastEq]
      cases hsf : (subformulas φ)[j]'(by rw [subformulas_length]; exact hj) <;>
        rw [hsf] at hrec
      · exact hrec
      · exact hrec
      · obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hrec
        refine ⟨c1 + 1, ?_, by omega, by rw [subformulas_length] at hc1 ⊢; simp; omega,
          by simpa [subformulas] using hs1⟩
        rw [ha]; congr 1; exact Prod.ext (by omega) rfl
      · obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hrec
        refine ⟨c1 + 1, c2 + 1, ?_, by omega, by omega,
          by rw [subformulas_length] at hc1 ⊢; simp; omega,
          by rw [subformulas_length] at hc2 ⊢; simp; omega,
          by simpa [subformulas] using hs1, by simpa [subformulas] using hs2⟩
        rw [ha]; congr 1; exact Prod.ext (by omega) (by omega)
      · obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hrec
        refine ⟨c1 + 1, ?_, by omega, by rw [subformulas_length] at hc1 ⊢; simp; omega,
          by simpa [subformulas] using hs1⟩
        rw [ha]; congr 1; exact Prod.ext (by omega) rfl
      · obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hrec
        refine ⟨c1 + 1, c2 + 1, ?_, by omega, by omega,
          by rw [subformulas_length] at hc1 ⊢; simp; omega,
          by rw [subformulas_length] at hc2 ⊢; simp; omega,
          by simpa [subformulas] using hs1, by simpa [subformulas] using hs2⟩
        rw [ha]; congr 1; exact Prod.ext (by omega) (by omega)
  | next φ ih =>
    cases i with
    | zero =>
      refine ⟨1, rfl, Nat.zero_lt_one, ?_, ?_⟩
      · rw [subformulas_length]; simp only [LTL.size_next]; have := ltl_size_pos φ; omega
      · simp only [subformulas, List.getElem_cons_succ]; exact subformulas_getElem_zero φ
    | succ j =>
      have hj : j < φ.size := by simp at hi; omega
      have hrec := ih (base + 1) j hj
      dsimp only at hrec ⊢
      have hsubEq : (subformulas (.next φ))[j + 1]'(by rw [subformulas_length]; exact hi) =
          (subformulas φ)[j]'(by rw [subformulas_length]; exact hj) := rfl
      have hastEq : (ltlToAst base (.next φ))[j + 1]'(by rw [ltlToAst_length]; exact hi) =
          (ltlToAst (base + 1) φ)[j]'(by rw [ltlToAst_length]; exact hj) := rfl
      rw [hsubEq, hastEq]
      cases hsf : (subformulas φ)[j]'(by rw [subformulas_length]; exact hj) <;>
        rw [hsf] at hrec
      · exact hrec
      · exact hrec
      · obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hrec
        refine ⟨c1 + 1, ?_, by omega, by rw [subformulas_length] at hc1 ⊢; simp; omega,
          by simpa [subformulas] using hs1⟩
        rw [ha]; congr 1; exact Prod.ext (by omega) rfl
      · obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hrec
        refine ⟨c1 + 1, c2 + 1, ?_, by omega, by omega,
          by rw [subformulas_length] at hc1 ⊢; simp; omega,
          by rw [subformulas_length] at hc2 ⊢; simp; omega,
          by simpa [subformulas] using hs1, by simpa [subformulas] using hs2⟩
        rw [ha]; congr 1; exact Prod.ext (by omega) (by omega)
      · obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hrec
        refine ⟨c1 + 1, ?_, by omega, by rw [subformulas_length] at hc1 ⊢; simp; omega,
          by simpa [subformulas] using hs1⟩
        rw [ha]; congr 1; exact Prod.ext (by omega) rfl
      · obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hrec
        refine ⟨c1 + 1, c2 + 1, ?_, by omega, by omega,
          by rw [subformulas_length] at hc1 ⊢; simp; omega,
          by rw [subformulas_length] at hc2 ⊢; simp; omega,
          by simpa [subformulas] using hs1, by simpa [subformulas] using hs2⟩
        rw [ha]; congr 1; exact Prod.ext (by omega) (by omega)
  | or φ ψ ih₁ ih₂ =>
    cases i with
    | zero =>
      refine ⟨1, φ.size + 1, ?_, Nat.zero_lt_one, by omega, ?_, ?_, ?_, ?_⟩
      · simp only [ltlToAst, List.getElem_cons_zero]; congr 1; exact Prod.ext rfl (by omega)
      · rw [subformulas_length]; simp only [LTL.size_or]; have := ltl_size_pos φ; omega
      · rw [subformulas_length]; simp only [LTL.size_or]; have := ltl_size_pos ψ; omega
      · simp only [subformulas, List.getElem_cons_succ]
        rw [List.getElem_append_left (by rw [subformulas_length]; exact ltl_size_pos φ)]
        exact subformulas_getElem_zero φ
      · simp only [subformulas, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [subformulas_length])]
        simp only [subformulas_length, Nat.sub_self]
        exact subformulas_getElem_zero ψ
    | succ j =>
      by_cases hj : j < φ.size
      · have hrec := ih₁ (base + 1) j hj
        dsimp only at hrec ⊢
        have hsubEq : (subformulas (.or φ ψ))[j + 1]'(by rw [subformulas_length]; exact hi) =
            (subformulas φ)[j]'(by rw [subformulas_length]; exact hj) := by
          simp only [subformulas, List.getElem_cons_succ]
          exact List.getElem_append_left (by rw [subformulas_length]; exact hj)
        have hastEq : (ltlToAst base (.or φ ψ))[j + 1]'(by rw [ltlToAst_length]; exact hi) =
            (ltlToAst (base + 1) φ)[j]'(by rw [ltlToAst_length]; exact hj) := by
          simp only [ltlToAst, List.getElem_cons_succ]
          exact List.getElem_append_left (by rw [ltlToAst_length]; exact hj)
        rw [hsubEq, hastEq]
        have hlift : ∀ c (hc : c < (subformulas φ).length),
            ∃ hc' : c + 1 < (subformulas (.or φ ψ)).length,
              (subformulas (.or φ ψ))[c + 1]'hc' = (subformulas φ)[c]'hc := by
          intro c hc
          refine ⟨by rw [subformulas_length] at hc ⊢; simp; omega, ?_⟩
          simp only [subformulas, List.getElem_cons_succ]
          exact List.getElem_append_left hc
        cases hsf : (subformulas φ)[j]'(by rw [subformulas_length]; exact hj) <;>
          rw [hsf] at hrec
        · exact hrec
        · exact hrec
        · obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          exact ⟨c1 + 1, by rw [ha]; congr 1; exact Prod.ext (by omega) rfl,
            by omega, hc1', hs1'.trans hs1⟩
        · obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          obtain ⟨hc2', hs2'⟩ := hlift c2 hc2
          exact ⟨c1 + 1, c2 + 1, by rw [ha]; congr 1; exact Prod.ext (by omega) (by omega),
            by omega, by omega, hc1', hc2', hs1'.trans hs1, hs2'.trans hs2⟩
        · obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          exact ⟨c1 + 1, by rw [ha]; congr 1; exact Prod.ext (by omega) rfl,
            by omega, hc1', hs1'.trans hs1⟩
        · obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          obtain ⟨hc2', hs2'⟩ := hlift c2 hc2
          exact ⟨c1 + 1, c2 + 1, by rw [ha]; congr 1; exact Prod.ext (by omega) (by omega),
            by omega, by omega, hc1', hc2', hs1'.trans hs1, hs2'.trans hs2⟩
      · have hj' : j - φ.size < ψ.size := by simp at hi; omega
        have hrec := ih₂ (base + 1 + φ.size) (j - φ.size) hj'
        dsimp only at hrec ⊢
        have hsubEq : (subformulas (.or φ ψ))[j + 1]'(by rw [subformulas_length]; exact hi) =
            (subformulas ψ)[j - φ.size]'(by rw [subformulas_length]; exact hj') := by
          simp only [subformulas, List.getElem_cons_succ]
          rw [List.getElem_append_right (by rw [subformulas_length]; omega)]
          simp only [subformulas_length]
        have hastEq : (ltlToAst base (.or φ ψ))[j + 1]'(by rw [ltlToAst_length]; exact hi) =
            (ltlToAst (base + 1 + φ.size) ψ)[j - φ.size]'(by rw [ltlToAst_length]; exact hj') := by
          simp only [ltlToAst, List.getElem_cons_succ]
          rw [List.getElem_append_right (by rw [ltlToAst_length]; omega)]
          simp only [ltlToAst_length]
        rw [hsubEq, hastEq]
        have hlift : ∀ c (hc : c < (subformulas ψ).length),
            ∃ hc' : c + φ.size + 1 < (subformulas (.or φ ψ)).length,
              (subformulas (.or φ ψ))[c + φ.size + 1]'hc' = (subformulas ψ)[c]'hc := by
          intro c hc
          refine ⟨by rw [subformulas_length] at hc ⊢; simp; omega, ?_⟩
          simp only [subformulas, List.getElem_cons_succ]
          rw [List.getElem_append_right (by rw [subformulas_length]; omega)]
          simp only [subformulas_length, Nat.add_sub_cancel]
        cases hsf : (subformulas ψ)[j - φ.size]'(by rw [subformulas_length]; exact hj') <;>
          rw [hsf] at hrec
        · exact hrec
        · exact hrec
        · obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          exact ⟨c1 + φ.size + 1, by rw [ha]; congr 1; exact Prod.ext (by omega) rfl,
            by omega, hc1', hs1'.trans hs1⟩
        · obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          obtain ⟨hc2', hs2'⟩ := hlift c2 hc2
          exact ⟨c1 + φ.size + 1, c2 + φ.size + 1,
            by rw [ha]; congr 1; exact Prod.ext (by omega) (by omega),
            by omega, by omega, hc1', hc2', hs1'.trans hs1, hs2'.trans hs2⟩
        · obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          exact ⟨c1 + φ.size + 1, by rw [ha]; congr 1; exact Prod.ext (by omega) rfl,
            by omega, hc1', hs1'.trans hs1⟩
        · obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          obtain ⟨hc2', hs2'⟩ := hlift c2 hc2
          exact ⟨c1 + φ.size + 1, c2 + φ.size + 1,
            by rw [ha]; congr 1; exact Prod.ext (by omega) (by omega),
            by omega, by omega, hc1', hc2', hs1'.trans hs1, hs2'.trans hs2⟩
  | unt φ ψ ih₁ ih₂ =>
    cases i with
    | zero =>
      refine ⟨1, φ.size + 1, ?_, Nat.zero_lt_one, by omega, ?_, ?_, ?_, ?_⟩
      · simp only [ltlToAst, List.getElem_cons_zero]; congr 1; exact Prod.ext rfl (by omega)
      · rw [subformulas_length]; simp only [LTL.size_unt]; have := ltl_size_pos φ; omega
      · rw [subformulas_length]; simp only [LTL.size_unt]; have := ltl_size_pos ψ; omega
      · simp only [subformulas, List.getElem_cons_succ]
        rw [List.getElem_append_left (by rw [subformulas_length]; exact ltl_size_pos φ)]
        exact subformulas_getElem_zero φ
      · simp only [subformulas, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [subformulas_length])]
        simp only [subformulas_length, Nat.sub_self]
        exact subformulas_getElem_zero ψ
    | succ j =>
      by_cases hj : j < φ.size
      · have hrec := ih₁ (base + 1) j hj
        dsimp only at hrec ⊢
        have hsubEq : (subformulas (.unt φ ψ))[j + 1]'(by rw [subformulas_length]; exact hi) =
            (subformulas φ)[j]'(by rw [subformulas_length]; exact hj) := by
          simp only [subformulas, List.getElem_cons_succ]
          exact List.getElem_append_left (by rw [subformulas_length]; exact hj)
        have hastEq : (ltlToAst base (.unt φ ψ))[j + 1]'(by rw [ltlToAst_length]; exact hi) =
            (ltlToAst (base + 1) φ)[j]'(by rw [ltlToAst_length]; exact hj) := by
          simp only [ltlToAst, List.getElem_cons_succ]
          exact List.getElem_append_left (by rw [ltlToAst_length]; exact hj)
        rw [hsubEq, hastEq]
        have hlift : ∀ c (hc : c < (subformulas φ).length),
            ∃ hc' : c + 1 < (subformulas (.unt φ ψ)).length,
              (subformulas (.unt φ ψ))[c + 1]'hc' = (subformulas φ)[c]'hc := by
          intro c hc
          refine ⟨by rw [subformulas_length] at hc ⊢; simp; omega, ?_⟩
          simp only [subformulas, List.getElem_cons_succ]
          exact List.getElem_append_left hc
        cases hsf : (subformulas φ)[j]'(by rw [subformulas_length]; exact hj) <;>
          rw [hsf] at hrec
        · exact hrec
        · exact hrec
        · obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          exact ⟨c1 + 1, by rw [ha]; congr 1; exact Prod.ext (by omega) rfl,
            by omega, hc1', hs1'.trans hs1⟩
        · obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          obtain ⟨hc2', hs2'⟩ := hlift c2 hc2
          exact ⟨c1 + 1, c2 + 1, by rw [ha]; congr 1; exact Prod.ext (by omega) (by omega),
            by omega, by omega, hc1', hc2', hs1'.trans hs1, hs2'.trans hs2⟩
        · obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          exact ⟨c1 + 1, by rw [ha]; congr 1; exact Prod.ext (by omega) rfl,
            by omega, hc1', hs1'.trans hs1⟩
        · obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          obtain ⟨hc2', hs2'⟩ := hlift c2 hc2
          exact ⟨c1 + 1, c2 + 1, by rw [ha]; congr 1; exact Prod.ext (by omega) (by omega),
            by omega, by omega, hc1', hc2', hs1'.trans hs1, hs2'.trans hs2⟩
      · have hj' : j - φ.size < ψ.size := by simp at hi; omega
        have hrec := ih₂ (base + 1 + φ.size) (j - φ.size) hj'
        dsimp only at hrec ⊢
        have hsubEq : (subformulas (.unt φ ψ))[j + 1]'(by rw [subformulas_length]; exact hi) =
            (subformulas ψ)[j - φ.size]'(by rw [subformulas_length]; exact hj') := by
          simp only [subformulas, List.getElem_cons_succ]
          rw [List.getElem_append_right (by rw [subformulas_length]; omega)]
          simp only [subformulas_length]
        have hastEq : (ltlToAst base (.unt φ ψ))[j + 1]'(by rw [ltlToAst_length]; exact hi) =
            (ltlToAst (base + 1 + φ.size) ψ)[j - φ.size]'(by rw [ltlToAst_length]; exact hj') := by
          simp only [ltlToAst, List.getElem_cons_succ]
          rw [List.getElem_append_right (by rw [ltlToAst_length]; omega)]
          simp only [ltlToAst_length]
        rw [hsubEq, hastEq]
        have hlift : ∀ c (hc : c < (subformulas ψ).length),
            ∃ hc' : c + φ.size + 1 < (subformulas (.unt φ ψ)).length,
              (subformulas (.unt φ ψ))[c + φ.size + 1]'hc' = (subformulas ψ)[c]'hc := by
          intro c hc
          refine ⟨by rw [subformulas_length] at hc ⊢; simp; omega, ?_⟩
          simp only [subformulas, List.getElem_cons_succ]
          rw [List.getElem_append_right (by rw [subformulas_length]; omega)]
          simp only [subformulas_length, Nat.add_sub_cancel]
        cases hsf : (subformulas ψ)[j - φ.size]'(by rw [subformulas_length]; exact hj') <;>
          rw [hsf] at hrec
        · exact hrec
        · exact hrec
        · obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          exact ⟨c1 + φ.size + 1, by rw [ha]; congr 1; exact Prod.ext (by omega) rfl,
            by omega, hc1', hs1'.trans hs1⟩
        · obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          obtain ⟨hc2', hs2'⟩ := hlift c2 hc2
          exact ⟨c1 + φ.size + 1, c2 + φ.size + 1,
            by rw [ha]; congr 1; exact Prod.ext (by omega) (by omega),
            by omega, by omega, hc1', hc2', hs1'.trans hs1, hs2'.trans hs2⟩
        · obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          exact ⟨c1 + φ.size + 1, by rw [ha]; congr 1; exact Prod.ext (by omega) rfl,
            by omega, hc1', hs1'.trans hs1⟩
        · obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hrec
          obtain ⟨hc1', hs1'⟩ := hlift c1 hc1
          obtain ⟨hc2', hs2'⟩ := hlift c2 hc2
          exact ⟨c1 + φ.size + 1, c2 + φ.size + 1,
            by rw [ha]; congr 1; exact Prod.ext (by omega) (by omega),
            by omega, by omega, hc1', hc2', hs1'.trans hs1, hs2'.trans hs2⟩

/-- One right-to-left stack step parsing `ltlToTokens φ` into `ltlToAst 0 φ`. -/
@[expose] def tokensToAstStep (st : ℕ × List ℕ × List (ℕ × ℕ × ℕ)) (tok : ℕ × ℕ) :
    ℕ × List ℕ × List (ℕ × ℕ × ℕ) :=
  let pos := st.1 - 1
  let stk := st.2.1
  let acc := st.2.2
  if tok.1 == 0 then (pos, (pos + 1) :: stk, (0, 0, 0) :: acc)
  else if tok.1 == 1 then (pos, (pos + 1) :: stk, (1, tok.2, 0) :: acc)
  else if tok.1 == 2 then (pos, stk, (2, pos + 1, 0) :: acc)
  else if tok.1 == 3 then (pos, stk.tail, (3, pos + 1, stk.headD 0) :: acc)
  else if tok.1 == 4 then (pos, stk, (4, pos + 1, 0) :: acc)
  else (pos, stk.tail, (5, pos + 1, stk.headD 0) :: acc)

theorem tokensToAstStep_eq (st : ℕ × List ℕ × List (ℕ × ℕ × ℕ)) (tok : ℕ × ℕ) :
    tokensToAstStep st tok =
      let pos := st.1 - 1
      let stk := st.2.1
      let acc := st.2.2
      if tok.1 == 0 then (pos, (pos + 1) :: stk, (0, 0, 0) :: acc)
      else if tok.1 == 1 then (pos, (pos + 1) :: stk, (1, tok.2, 0) :: acc)
      else if tok.1 == 2 then (pos, stk, (2, pos + 1, 0) :: acc)
      else if tok.1 == 3 then (pos, stk.tail, (3, pos + 1, stk.headD 0) :: acc)
      else if tok.1 == 4 then (pos, stk, (4, pos + 1, 0) :: acc)
      else (pos, stk.tail, (5, pos + 1, stk.headD 0) :: acc) := rfl

/-- Parse preorder tokens into a flat indexed AST table in linear time. -/
@[expose] def tokensToAst (toks : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (toks.reverse.foldl tokensToAstStep (toks.length, [], [])).2.2

theorem foldl_tokensToAstStep (φ : LTL ℕ) (base : ℕ) (stk : List ℕ)
    (acc : List (ℕ × ℕ × ℕ)) :
    (ltlToTokens φ).reverse.foldl tokensToAstStep (base + φ.size, stk, acc) =
      (base, (base + φ.size) :: stk, ltlToAst base φ ++ acc) := by
  induction φ generalizing base stk acc with
  | top => simp [ltlToTokens_top, tokensToAstStep, ltlToAst]
  | var p => simp [ltlToTokens_var, tokensToAstStep, ltlToAst]
  | neg φ ih =>
    simp only [ltlToTokens_neg, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, LTL.size_neg, ltlToAst]
    rw [show base + (1 + φ.size) = (base + 1) + φ.size by omega, ih (base + 1) stk acc]
    simp [tokensToAstStep, Nat.add_assoc]
  | next φ ih =>
    simp only [ltlToTokens_next, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, LTL.size_next, ltlToAst]
    rw [show base + (1 + φ.size) = (base + 1) + φ.size by omega, ih (base + 1) stk acc]
    simp [tokensToAstStep, Nat.add_assoc]
  | or φ ψ ih₁ ih₂ =>
    simp only [ltlToTokens_or, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, LTL.size_or, ltlToAst, List.cons_append, List.append_assoc]
    rw [show base + (1 + φ.size + ψ.size) = (base + 1 + φ.size) + ψ.size by omega,
      ih₂ (base + 1 + φ.size) stk acc,
      show base + 1 + φ.size = (base + 1) + φ.size by omega,
      ih₁ (base + 1) ((base + 1 + φ.size + ψ.size) :: stk)
        (ltlToAst (base + 1 + φ.size) ψ ++ acc)]
    simp only [tokensToAstStep, beq_iff_eq, show ¬ ((3 : ℕ) = 0) by omega,
      show ¬ ((3 : ℕ) = 1) by omega, show ¬ ((3 : ℕ) = 2) by omega, ↓reduceIte,
      Nat.add_sub_cancel, List.tail_cons, List.headD_cons]
  | unt φ ψ ih₁ ih₂ =>
    simp only [ltlToTokens_unt, List.reverse_cons, List.reverse_append, List.foldl_append,
      List.foldl_cons, List.foldl_nil, LTL.size_unt, ltlToAst, List.cons_append, List.append_assoc]
    rw [show base + (1 + φ.size + ψ.size) = (base + 1 + φ.size) + ψ.size by omega,
      ih₂ (base + 1 + φ.size) stk acc,
      show base + 1 + φ.size = (base + 1) + φ.size by omega,
      ih₁ (base + 1) ((base + 1 + φ.size + ψ.size) :: stk)
        (ltlToAst (base + 1 + φ.size) ψ ++ acc)]
    simp only [tokensToAstStep, beq_iff_eq, show ¬ ((5 : ℕ) = 0) by omega,
      show ¬ ((5 : ℕ) = 1) by omega, show ¬ ((5 : ℕ) = 2) by omega,
      show ¬ ((5 : ℕ) = 3) by omega, show ¬ ((5 : ℕ) = 4) by omega, ↓reduceIte,
      Nat.add_sub_cancel, List.tail_cons, List.headD_cons]

theorem tokensToAst_ltlToTokens (φ : LTL ℕ) : tokensToAst (ltlToTokens φ) = ltlToAst 0 φ := by
  unfold tokensToAst
  rw [ltlToTokens_length, ← Nat.zero_add φ.size, foldl_tokensToAstStep]
  simp

/-! ### Vardi–Wolper Closure NBW -/

/-- Local propositional consistency of AST node `i` under valuation `valA` and bitmask `mask`. -/
@[expose] def propNodeOk (valA : ℕ → Bool) (mask i : ℕ) (node : ℕ × ℕ × ℕ) : Bool :=
  if node.1 == 0 then bitAt mask i
  else if node.1 == 1 then bitAt mask i == valA node.2.1
  else if node.1 == 2 then bitAt mask i == !(bitAt mask node.2.1)
  else if node.1 == 3 then bitAt mask i == (bitAt mask node.2.1 || bitAt mask node.2.2)
  else true

/-- Propositional consistency of `mask` across all AST nodes under `valA`. -/
@[expose] def propOk (ast : List (ℕ × ℕ × ℕ)) (valA : ℕ → Bool) (mask : ℕ) : Bool :=
  ast.zipIdx.foldl (fun acc p => acc && propNodeOk valA mask p.2 p.1) true

/-- Temporal consistency of AST node `i` between `mask` (now) and `mask'` (next). -/
@[expose] def stepNodeOk (mask mask' i : ℕ) (node : ℕ × ℕ × ℕ) : Bool :=
  if node.1 == 4 then bitAt mask i == bitAt mask' node.2.1
  else if node.1 == 5 then
    bitAt mask i == (bitAt mask node.2.2 || (bitAt mask node.2.1 && bitAt mask' i))
  else true

/-- Temporal consistency across all AST nodes between `mask` and `mask'`. -/
@[expose] def stepOk (ast : List (ℕ × ℕ × ℕ)) (mask mask' : ℕ) : Bool :=
  ast.zipIdx.foldl (fun acc p => acc && stepNodeOk mask mask' p.2 p.1) true

theorem stepOk_eq (ast : List (ℕ × ℕ × ℕ)) (mask mask' : ℕ) :
    stepOk ast mask mask' =
      ast.zipIdx.foldl (fun acc p => acc && stepNodeOk mask mask' p.2 p.1) true := rfl

/-- Büchi acceptance-obligation counter step on `c ∈ {0, …, m}`. -/
@[expose] def nextCounter (ast : List (ℕ × ℕ × ℕ)) (mask c : ℕ) : ℕ :=
  if ast.length ≤ c then 0
  else
    let node := ast.getD c (0, 0, 0)
    if node.1 == 5 then
      if !(bitAt mask c) || bitAt mask node.2.2 then c + 1 else c
    else c + 1

theorem nextCounter_eq (ast : List (ℕ × ℕ × ℕ)) (mask c : ℕ) :
    nextCounter ast mask c =
      if ast.length ≤ c then 0
      else
        let node := ast.getD c (0, 0, 0)
        if node.1 == 5 then
          if !(bitAt mask c) || bitAt mask node.2.2 then c + 1 else c
        else c + 1 := rfl

private theorem foldl_and_eq_true_iff {α : Type*} (l : List α) (f : α → Bool) :
    l.foldl (fun acc x => acc && f x) true = true ↔ ∀ x ∈ l, f x = true := by
  have hgen : ∀ (b : Bool),
      l.foldl (fun acc x => acc && f x) b = true ↔ b = true ∧ ∀ x ∈ l, f x = true := by
    induction l with
    | nil => intro b; simp
    | cons a ls ih =>
      intro b
      simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      tauto
  simpa using hgen true

theorem propOk_eq_true_iff (ast : List (ℕ × ℕ × ℕ)) (valA : ℕ → Bool) (mask : ℕ) :
    propOk ast valA mask = true ↔
      ∀ i (hi : i < ast.length), propNodeOk valA mask i ast[i] = true := by
  unfold propOk
  rw [foldl_and_eq_true_iff]
  constructor
  · intro h i hi
    exact h (ast[i], i) (by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simpa using hi, by simp⟩)
  · intro h p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hi' : i < ast.length := by simpa using hi
    simpa [List.getElem_zipIdx] using h i hi'

theorem stepOk_eq_true_iff (ast : List (ℕ × ℕ × ℕ)) (mask mask' : ℕ) :
    stepOk ast mask mask' = true ↔
      ∀ i (hi : i < ast.length), stepNodeOk mask mask' i ast[i] = true := by
  unfold stepOk
  rw [foldl_and_eq_true_iff]
  constructor
  · intro h i hi
    exact h (ast[i], i) (by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simpa using hi, by simp⟩)
  · intro h p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hi' : i < ast.length := by simpa using hi
    simpa [List.getElem_zipIdx] using h i hi'

/-- **Vardi–Wolper NBW** for `φ : LTL ℕ` over finite alphabet `Fin A` with valuation `val`.
States are pairs `(mask, c)` with `mask < 2^|φ|` and `c ≤ |φ|`, packed as `mask * (|φ| + 1) + c`. -/
@[expose] def ltlToNBW (A : ℕ) (val : Fin A → ℕ → Bool) (φ : LTL ℕ) : NBW A where
  numStates := 2 ^ φ.size * (φ.size + 1)
  init := fun q =>
    let m := φ.size
    bitAt (q.val / (m + 1)) 0 && (q.val % (m + 1) == 0)
  step := fun q a q' =>
    let ast := ltlToAst 0 φ
    let m := φ.size
    let mask := q.val / (m + 1)
    let c := q.val % (m + 1)
    let mask' := q'.val / (m + 1)
    let c' := q'.val % (m + 1)
    propOk ast (val a) mask && stepOk ast mask mask' && (c' == nextCounter ast mask c)
  accept := fun q => q.val % (φ.size + 1) == φ.size

theorem ltlToNBW_numStates (A : ℕ) (val : Fin A → ℕ → Bool) (φ : LTL ℕ) :
    (ltlToNBW A val φ).numStates = 2 ^ φ.size * (φ.size + 1) := rfl

theorem ltlToNBW_init (A : ℕ) (val : Fin A → ℕ → Bool) (φ : LTL ℕ)
    (q : Fin (ltlToNBW A val φ).numStates) :
    (ltlToNBW A val φ).init q =
      (bitAt (q.val / (φ.size + 1)) 0 && (q.val % (φ.size + 1) == 0)) := rfl

theorem ltlToNBW_step (A : ℕ) (val : Fin A → ℕ → Bool) (φ : LTL ℕ)
    (q : Fin (ltlToNBW A val φ).numStates) (a : Fin A)
    (q' : Fin (ltlToNBW A val φ).numStates) :
    (ltlToNBW A val φ).step q a q' =
      (propOk (ltlToAst 0 φ) (val a) (q.val / (φ.size + 1)) &&
        stepOk (ltlToAst 0 φ) (q.val / (φ.size + 1)) (q'.val / (φ.size + 1)) &&
        (q'.val % (φ.size + 1) ==
          nextCounter (ltlToAst 0 φ) (q.val / (φ.size + 1)) (q.val % (φ.size + 1)))) := rfl

theorem ltlToNBW_accept (A : ℕ) (val : Fin A → ℕ → Bool) (φ : LTL ℕ)
    (q : Fin (ltlToNBW A val φ).numStates) :
    (ltlToNBW A val φ).accept q = (q.val % (φ.size + 1) == φ.size) := rfl

/-- Build a natural number `< 2 ^ n` whose `i`-th bit equals `f i` for all `i < n`. -/
private def natOfBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => natOfBits f n + if f n then 2 ^ n else 0

private theorem natOfBits_lt (f : ℕ → Bool) (n : ℕ) : natOfBits f n < 2 ^ n := by
  induction n with
  | zero => simp [natOfBits]
  | succ n ih =>
    unfold natOfBits
    rw [pow_succ']
    split_ifs <;> omega

private theorem natOfBits_testBit (f : ℕ → Bool) (n i : ℕ) (hi : i < n) :
    (natOfBits f n).testBit i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold natOfBits
    have hlt := natOfBits_lt f n
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
    · cases hf : f n
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih h
      · simp only [↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq] at ih ⊢
        have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' h.le]
        have hdiv : (natOfBits f n + 2 ^ n) / 2 ^ i = natOfBits f n / 2 ^ i + 2 ^ (n - i) := by
          rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
        have heven : 2 ^ (n - i) % 2 = 0 := by
          have hpos : 0 < n - i := by omega
          rw [show n - i = (n - i - 1) + 1 by omega, pow_succ]
          omega
        rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
        exact ih h
    · cases hf : f i
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
        rfl
      · simp only [↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (natOfBits f i + 2 ^ i) / 2 ^ i = 1 := by
          have : (natOfBits f i + 1 * 2 ^ i) / 2 ^ i = natOfBits f i / 2 ^ i + 1 :=
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)
          rw [one_mul] at this
          rw [this, Nat.div_eq_of_lt hlt]
        rw [hdiv]
        rfl

/-- **Soundness and completeness of the Vardi–Wolper NBW**: `ltlToNBW A val φ` accepts `w` iff
`φ` holds at time `0` on the trace induced by `val ∘ w`. -/
theorem ltlToNBW_accepts_iff {A : ℕ} (val : Fin A → ℕ → Bool) (φ : LTL ℕ)
    (w : ℕ → Fin A) :
    (ltlToNBW A val φ).Accepts w ↔
      LTL.Sat (fun t => { p : ℕ | val (w t) p = true }) 0 φ := by
  classical
  let trace : ℕ → Set ℕ := fun t => { p : ℕ | val (w t) p = true }
  let ast := ltlToAst 0 φ
  let sub := subformulas φ
  let m := φ.size
  have hm_pos : 0 < m := ltl_size_pos φ
  have hsub_len : sub.length = m := subformulas_length φ
  have hast_len : ast.length = m := ltlToAst_length 0 φ
  constructor
  · -- (⇒) Accepting run → LTL satisfaction.
    rintro ⟨r, ⟨hinit, hstep⟩, hinf⟩
    let mask : ℕ → ℕ := fun t => (r t).val / (m + 1)
    let cnt : ℕ → ℕ := fun t => (r t).val % (m + 1)
    have hstep' : ∀ t, propOk ast (val (w t)) (mask t) = true ∧
        stepOk ast (mask t) (mask (t + 1)) = true ∧
        cnt (t + 1) = nextCounter ast (mask t) (cnt t) := by
      intro t
      have hs := hstep t
      dsimp only [ltlToNBW] at hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      exact ⟨hs.1.1, hs.1.2, hs.2⟩
    have hcnt_le : ∀ t, cnt t ≤ m := fun t => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m))
    -- Every counter value `i < m` must eventually advance from `i` to `i + 1` after any time `t`.
    have hcounter_pass : ∀ (t i : ℕ), i < m →
        ∃ s ≥ t, cnt s = i ∧ cnt (s + 1) = i + 1 := by
      intro t i hi
      obtain ⟨t1, ht1Ge, ht1Acc⟩ := hinf t
      have hc1 : cnt t1 = m := by
        dsimp only [ltlToNBW] at ht1Acc; exact beq_iff_eq.mp ht1Acc
      have hc1_next : cnt (t1 + 1) = 0 := by
        rw [(hstep' t1).2.2, nextCounter, hast_len]
        simp only [show m ≤ cnt t1 by omega, ↓reduceIte]
      obtain ⟨t2, ht2Ge, ht2Acc⟩ := hinf (t1 + 1)
      have hc2 : cnt t2 = m := by
        dsimp only [ltlToNBW] at ht2Acc; exact beq_iff_eq.mp ht2Acc
      -- Find the last time in `[t1 + 1, t2]` where `cnt ≤ i`.
      have hreach : ∀ d, cnt (t1 + 1 + d) ≥ i + 1 →
          ∃ s, t1 + 1 ≤ s ∧ s < t1 + 1 + d ∧ cnt s = i ∧ cnt (s + 1) = i + 1 := by
        intro d
        induction d with
        | zero =>
          intro hge; rw [Nat.add_zero, hc1_next] at hge; omega
        | succ d ih =>
          intro hge
          by_cases hprev : cnt (t1 + 1 + d) ≥ i + 1
          · obtain ⟨s, hs1, hs2, hcs, hcs1⟩ := ih hprev
            exact ⟨s, hs1, by omega, hcs, hcs1⟩
          · have hstepC : cnt (t1 + 1 + d + 1) ≤ cnt (t1 + 1 + d) + 1 := by
              rw [(hstep' (t1 + 1 + d)).2.2]
              unfold nextCounter
              dsimp only
              split_ifs <;> omega
            rw [show t1 + 1 + (d + 1) = t1 + 1 + d + 1 by omega] at hge
            have hcur : cnt (t1 + 1 + d) = i := by omega
            have hnxt : cnt (t1 + 1 + d + 1) = i + 1 := by omega
            exact ⟨t1 + 1 + d, by omega, by omega, hcur, hnxt⟩
      obtain ⟨s, hs1, -, hcs, hcs1⟩ := hreach (t2 - (t1 + 1)) (by
        rw [Nat.add_sub_cancel' ht2Ge, hc2]; omega)
      exact ⟨s, by omega, hcs, hcs1⟩
    -- Prove `(mask t).testBit i = true ↔ LTL.Sat trace t sub[i]` by decreasing induction on `i`.
    have hbit_iff : ∀ k, ∀ i (hi : i < m), m - i ≤ k →
        ∀ t, (mask t).testBit i = true ↔ LTL.Sat trace t (sub[i]'(by omega)) := by
      intro k
      induction k with
      | zero => intro i hi hle; omega
      | succ k ih =>
        intro i hi hle
        have hspec := ltlToAst_get_spec 0 φ i hi
        dsimp only at hspec
        have hsubi : i < sub.length := by omega
        have hasti : i < ast.length := by omega
        cases hsf : sub[i]'hsubi with
        | top =>
          rw [hsf] at hspec
          intro t
          have hp := (propOk_eq_true_iff ast (val (w t)) (mask t)).mp (hstep' t).1 i hasti
          change propNodeOk (val (w t)) (mask t) i ast[i] = true at hp
          rw [hspec] at hp
          simp only [propNodeOk, beq_self_eq_true, ↓reduceIte, bitAt_eq_testBit] at hp
          simp [hp]
        | var p =>
          rw [hsf] at hspec
          intro t
          have hp := (propOk_eq_true_iff ast (val (w t)) (mask t)).mp (hstep' t).1 i hasti
          change propNodeOk (val (w t)) (mask t) i ast[i] = true at hp
          rw [hspec] at hp
          simp only [propNodeOk, beq_iff_eq, show ¬ ((1 : ℕ) = 0) by omega, ↓reduceIte,
            bitAt_eq_testBit] at hp
          simp [trace, hp]
        | neg ψ =>
          rw [hsf] at hspec
          obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hspec
          have hc1m : c1 < m := by rw [subformulas_length] at hc1; exact hc1
          intro t
          have hp := (propOk_eq_true_iff ast (val (w t)) (mask t)).mp (hstep' t).1 i hasti
          change propNodeOk (val (w t)) (mask t) i ast[i] = true at hp
          rw [ha] at hp
          simp only [propNodeOk, beq_iff_eq, show ¬ ((2 : ℕ) = 0) by omega,
            show ¬ ((2 : ℕ) = 1) by omega, ↓reduceIte, Nat.zero_add, bitAt_eq_testBit] at hp
          have ih1 := ih c1 hc1m (by omega) t
          rw [hs1] at ih1
          rw [LTL.sat_neg, ← ih1, hp]
          cases (mask t).testBit c1 <;> simp
        | or ψ₁ ψ₂ =>
          rw [hsf] at hspec
          obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hspec
          have hc1m : c1 < m := by rw [subformulas_length] at hc1; exact hc1
          have hc2m : c2 < m := by rw [subformulas_length] at hc2; exact hc2
          intro t
          have hp := (propOk_eq_true_iff ast (val (w t)) (mask t)).mp (hstep' t).1 i hasti
          change propNodeOk (val (w t)) (mask t) i ast[i] = true at hp
          rw [ha] at hp
          simp only [propNodeOk, beq_iff_eq, show ¬ ((3 : ℕ) = 0) by omega,
            show ¬ ((3 : ℕ) = 1) by omega, show ¬ ((3 : ℕ) = 2) by omega, ↓reduceIte,
            Nat.zero_add, bitAt_eq_testBit] at hp
          have ih1 := ih c1 hc1m (by omega) t
          have ih2 := ih c2 hc2m (by omega) t
          rw [hs1] at ih1; rw [hs2] at ih2
          rw [LTL.sat_or, ← ih1, ← ih2, hp, Bool.or_eq_true]
        | next ψ =>
          rw [hsf] at hspec
          obtain ⟨c1, ha, hlt, hc1, hs1⟩ := hspec
          have hc1m : c1 < m := by rw [subformulas_length] at hc1; exact hc1
          intro t
          have hs := (stepOk_eq_true_iff ast (mask t) (mask (t + 1))).mp (hstep' t).2.1 i hasti
          change stepNodeOk (mask t) (mask (t + 1)) i ast[i] = true at hs
          rw [ha] at hs
          simp only [stepNodeOk, beq_iff_eq, ↓reduceIte, Nat.zero_add, bitAt_eq_testBit] at hs
          have ih1 := ih c1 hc1m (by omega) (t + 1)
          rw [hs1] at ih1
          rw [LTL.sat_next, ← ih1, hs]
        | unt ψ₁ ψ₂ =>
          rw [hsf] at hspec
          obtain ⟨c1, c2, ha, hlt1, hlt2, hc1, hc2, hs1, hs2⟩ := hspec
          have hc1m : c1 < m := by rw [subformulas_length] at hc1; exact hc1
          have hc2m : c2 < m := by rw [subformulas_length] at hc2; exact hc2
          have hstepUnt : ∀ u, (mask u).testBit i =
              ((mask u).testBit c2 || ((mask u).testBit c1 && (mask (u + 1)).testBit i)) := by
            intro u
            have hs := (stepOk_eq_true_iff ast (mask u) (mask (u + 1))).mp (hstep' u).2.1 i hasti
            change stepNodeOk (mask u) (mask (u + 1)) i ast[i] = true at hs
            rw [ha] at hs
            simp only [stepNodeOk, beq_iff_eq, show ¬ ((5 : ℕ) = 4) by omega, ↓reduceIte,
              Nat.zero_add, bitAt_eq_testBit] at hs
            exact hs
          intro t
          rw [LTL.sat_unt_iff]
          constructor
          · intro hbit
            obtain ⟨s, hsGe, hcs, hcs1⟩ := hcounter_pass t i hi
            have hsOk : (mask s).testBit i = false ∨ (mask s).testBit c2 = true := by
              have hnc := (hstep' s).2.2
              rw [hcs, hcs1] at hnc
              unfold nextCounter at hnc
              simp only [show ¬ ast.length ≤ i by omega, ↓reduceIte] at hnc
              have hget : ast.getD i (0, 0, 0) = ast[i]'hasti := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hasti, Option.getD_some]
              rw [hget, ha] at hnc
              simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add, bitAt_eq_testBit] at hnc
              split_ifs at hnc with hok
              · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hok
                exact hok
              · omega
            let P : ℕ → Prop := fun d =>
              (mask (t + d)).testBit i = false ∨ (mask (t + d)).testBit c2 = true
            have hexP : ∃ d, P d := ⟨s - t, by dsimp only [P]; rwa [Nat.add_sub_cancel' hsGe]⟩
            set d0 := Nat.find hexP
            have hd0 : P d0 := Nat.find_spec hexP
            have hd0Min : ∀ d < d0, ¬ P d := fun d hd => Nat.find_min hexP hd
            have hprefix : ∀ d ≤ d0, (mask (t + d)).testBit i = true ∧
                (d < d0 → (mask (t + d)).testBit c1 = true) := by
              intro d hd
              induction d with
              | zero =>
                refine ⟨by simpa using hbit, fun hlt0 => ?_⟩
                have hnp := hd0Min 0 hlt0
                dsimp only [P] at hnp
                have hstep0 := hstepUnt (t + 0)
                have hb0 : (mask (t + 0)).testBit i = true := by simpa using hbit
                have hc2f : (mask (t + 0)).testBit c2 = false := by
                  cases h2 : (mask (t + 0)).testBit c2
                  · rfl
                  · exact (hnp (Or.inr h2)).elim
                rw [hb0, hc2f, Bool.false_or] at hstep0
                exact (Bool.and_eq_true ..).mp hstep0.symm |>.1
              | succ d ihd =>
                obtain ⟨hbi, hbc1⟩ := ihd (by omega)
                have hnp := hd0Min d (by omega)
                dsimp only [P] at hnp
                have hc2f : (mask (t + d)).testBit c2 = false := by
                  cases h2 : (mask (t + d)).testBit c2
                  · rfl
                  · exact (hnp (Or.inr h2)).elim
                have hstepD := hstepUnt (t + d)
                rw [hbi, hc2f, Bool.false_or] at hstepD
                have hnextI : (mask (t + (d + 1))).testBit i = true := by
                  rw [show t + (d + 1) = (t + d) + 1 by omega]
                  exact (Bool.and_eq_true ..).mp hstepD.symm |>.2
                refine ⟨hnextI, fun hlt1 => ?_⟩
                have hnp1 := hd0Min (d + 1) hlt1
                dsimp only [P] at hnp1
                have hc2f1 : (mask (t + (d + 1))).testBit c2 = false := by
                  cases h2 : (mask (t + (d + 1))).testBit c2
                  · rfl
                  · exact (hnp1 (Or.inr h2)).elim
                have hstepD1 := hstepUnt (t + (d + 1))
                rw [hnextI, hc2f1, Bool.false_or] at hstepD1
                exact (Bool.and_eq_true ..).mp hstepD1.symm |>.1
            have hc2True : (mask (t + d0)).testBit c2 = true := by
              rcases hd0 with hf | ht
              · exact absurd (hprefix d0 le_rfl).1 (by rw [hf]; decide)
              · exact ht
            refine ⟨t + d0, Nat.le_add_right t d0, ?_, fun u hu1 hu2 => ?_⟩
            · have ih2 := ih c2 hc2m (by omega) (t + d0)
              rw [hs2] at ih2; exact ih2.mp hc2True
            · have ih1 := ih c1 hc1m (by omega) u
              rw [hs1] at ih1
              have hu' := (hprefix (u - t) (by omega)).2 (by omega)
              rw [Nat.add_sub_cancel' hu1] at hu'
              exact ih1.mp hu'
          · rintro ⟨j, hjGe, hψ₂, hψ₁⟩
            have hback : ∀ d, d ≤ j - t → (mask (j - d)).testBit i = true := by
              intro d
              induction d with
              | zero =>
                intro _
                rw [Nat.sub_zero, hstepUnt j]
                have ih2 := ih c2 hc2m (by omega) j
                rw [hs2] at ih2
                rw [ih2.mpr hψ₂, Bool.true_or]
              | succ d ihd =>
                intro hleD
                have hprev := ihd (by omega)
                rw [hstepUnt (j - (d + 1))]
                have hsucc : j - (d + 1) + 1 = j - d := by omega
                rw [hsucc, hprev, Bool.and_true]
                have ih1 := ih c1 hc1m (by omega) (j - (d + 1))
                rw [hs1] at ih1
                rw [ih1.mpr (hψ₁ (j - (d + 1)) (by omega) (by omega)), Bool.or_true]
            have h0 := hback (j - t) le_rfl
            rwa [Nat.sub_sub_self hjGe] at h0
    have h0 := hbit_iff m 0 hm_pos (by omega) 0
    have hsub0 : sub[0]'(by omega) = φ := subformulas_getElem_zero φ
    rw [hsub0] at h0
    dsimp only [ltlToNBW] at hinit
    simp only [Bool.and_eq_true, bitAt_eq_testBit] at hinit
    exact h0.mp hinit.1
  · -- (⇐) LTL satisfaction → accepting run.
    intro hsat0
    let mask : ℕ → ℕ := fun t =>
      natOfBits (fun i =>
        if hi : i < m then
          decide (LTL.Sat trace t ((subformulas φ)[i]'(by rw [subformulas_length]; exact hi)))
        else false) m
    have hmask_lt : ∀ t, mask t < 2 ^ m := fun t => natOfBits_lt _ m
    have hmask_bit : ∀ t i (hi : i < m),
        (mask t).testBit i =
          decide (LTL.Sat trace t ((subformulas φ)[i]'(by rw [subformulas_length]; exact hi))) := by
      intro t i hi
      dsimp only [mask]
      rw [natOfBits_testBit _ m i hi]
      simp only [hi, ↓reduceDIte]
    let cnt : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun t c => nextCounter ast (mask t) c)
    have hcnt_le : ∀ t, cnt t ≤ m := by
      intro t
      induction t with
      | zero => exact Nat.zero_le m
      | succ t ih =>
        change nextCounter ast (mask t) (cnt t) ≤ m
        unfold nextCounter
        rcases le_or_gt ast.length (cnt t) with hle | hlt
        · simp only [hle, ↓reduceIte]; exact Nat.zero_le m
        · simp only [Nat.not_le_of_gt hlt, ↓reduceIte]
          split_ifs <;> omega
    let r : ℕ → Fin (ltlToNBW A val φ).numStates := fun t =>
      ⟨mask t * (m + 1) + cnt t, by
        change mask t * (m + 1) + cnt t < 2 ^ m * (m + 1)
        have hmLt := hmask_lt t
        have hcLe := hcnt_le t
        have : (mask t + 1) * (m + 1) ≤ 2 ^ m * (m + 1) :=
          Nat.mul_le_mul_right (m + 1) hmLt
        nlinarith⟩
    have hr_div : ∀ t, (r t).val / (m + 1) = mask t := by
      intro t
      change (mask t * (m + 1) + cnt t) / (m + 1) = mask t
      rw [Nat.mul_comm (mask t) (m + 1), Nat.mul_add_div (Nat.succ_pos m),
        Nat.div_eq_of_lt (Nat.lt_succ_of_le (hcnt_le t)), Nat.add_zero]
    have hr_mod : ∀ t, (r t).val % (m + 1) = cnt t := by
      intro t
      change (mask t * (m + 1) + cnt t) % (m + 1) = cnt t
      rw [Nat.mul_comm (mask t) (m + 1), Nat.mul_add_mod,
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hcnt_le t))]
    refine ⟨r, ⟨?_, ?_⟩, ?_⟩
    · -- `init (r 0) = true`.
      dsimp only [ltlToNBW]
      rw [hr_div 0, hr_mod 0, bitAt_eq_testBit, hmask_bit 0 0 hm_pos, subformulas_getElem_zero]
      simp [cnt, trace, hsat0]
    · -- `step (r t) (w t) (r (t + 1)) = true`.
      intro t
      dsimp only [ltlToNBW]
      rw [hr_div t, hr_mod t, hr_div (t + 1), hr_mod (t + 1)]
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · rw [propOk_eq_true_iff]
        intro i hi
        have him : i < m := by rwa [← hast_len]
        have hspec := ltlToAst_get_spec 0 φ i him
        dsimp only at hspec
        have hsubi : i < sub.length := by omega
        split at hspec
        · rename_i hsf
          change propNodeOk (val (w t)) (mask t) i ast[i] = true
          rw [hspec]
          simp only [propNodeOk, beq_self_eq_true, ↓reduceIte, bitAt_eq_testBit,
            hmask_bit t i him, hsf, LTL.sat_top, decide_true]
        · rename_i p hsf
          change propNodeOk (val (w t)) (mask t) i ast[i] = true
          rw [hspec]
          simp only [propNodeOk, beq_iff_eq, show ¬ ((1 : ℕ) = 0) by omega, ↓reduceIte,
            bitAt_eq_testBit, hmask_bit t i him, hsf, LTL.sat_var]
          change decide (val (w t) p = true) = val (w t) p
          cases val (w t) p <;> rfl
        · rename_i ψ hsf
          obtain ⟨c1, ha, -, hc1, hs1⟩ := hspec
          have hc1m : c1 < m := by rw [subformulas_length] at hc1; exact hc1
          change propNodeOk (val (w t)) (mask t) i ast[i] = true
          rw [ha]
          simp only [propNodeOk, beq_iff_eq, show ¬ ((2 : ℕ) = 0) by omega,
            show ¬ ((2 : ℕ) = 1) by omega, ↓reduceIte, Nat.zero_add, bitAt_eq_testBit,
            hmask_bit t i him, hmask_bit t c1 hc1m, hsf, hs1, LTL.sat_neg]
          by_cases h : LTL.Sat trace t ψ <;> simp [h]
        · rename_i ψ₁ ψ₂ hsf
          obtain ⟨c1, c2, ha, -, -, hc1, hc2, hs1, hs2⟩ := hspec
          have hc1m : c1 < m := by rw [subformulas_length] at hc1; exact hc1
          have hc2m : c2 < m := by rw [subformulas_length] at hc2; exact hc2
          change propNodeOk (val (w t)) (mask t) i ast[i] = true
          rw [ha]
          simp only [propNodeOk, beq_iff_eq, show ¬ ((3 : ℕ) = 0) by omega,
            show ¬ ((3 : ℕ) = 1) by omega, show ¬ ((3 : ℕ) = 2) by omega, ↓reduceIte,
            Nat.zero_add, bitAt_eq_testBit, hmask_bit t i him, hmask_bit t c1 hc1m,
            hmask_bit t c2 hc2m, hsf, hs1, hs2, LTL.sat_or]
          by_cases h1 : LTL.Sat trace t ψ₁ <;> by_cases h2 : LTL.Sat trace t ψ₂ <;> simp [h1, h2]
        · rename_i ψ _
          obtain ⟨c1, ha, -, -, -⟩ := hspec
          change propNodeOk (val (w t)) (mask t) i ast[i] = true
          rw [ha]; simp [propNodeOk]
        · rename_i ψ₁ ψ₂ _
          obtain ⟨c1, c2, ha, -, -, -, -, -, -⟩ := hspec
          change propNodeOk (val (w t)) (mask t) i ast[i] = true
          rw [ha]; simp [propNodeOk]
      · rw [stepOk_eq_true_iff]
        intro i hi
        have him : i < m := by rwa [← hast_len]
        have hspec := ltlToAst_get_spec 0 φ i him
        dsimp only at hspec
        split at hspec
        · change stepNodeOk (mask t) (mask (t + 1)) i ast[i] = true
          rw [hspec]; simp [stepNodeOk]
        · change stepNodeOk (mask t) (mask (t + 1)) i ast[i] = true
          rw [hspec]; simp [stepNodeOk]
        · obtain ⟨c1, ha, -, -, -⟩ := hspec
          change stepNodeOk (mask t) (mask (t + 1)) i ast[i] = true
          rw [ha]; simp [stepNodeOk]
        · obtain ⟨c1, c2, ha, -, -, -, -, -, -⟩ := hspec
          change stepNodeOk (mask t) (mask (t + 1)) i ast[i] = true
          rw [ha]; simp [stepNodeOk]
        · rename_i ψ hsf
          obtain ⟨c1, ha, -, hc1, hs1⟩ := hspec
          have hc1m : c1 < m := by rw [subformulas_length] at hc1; exact hc1
          change stepNodeOk (mask t) (mask (t + 1)) i ast[i] = true
          rw [ha]
          simp only [stepNodeOk, beq_iff_eq, ↓reduceIte, Nat.zero_add, bitAt_eq_testBit,
            hmask_bit t i him, hmask_bit (t + 1) c1 hc1m, hsf, hs1, LTL.sat_next]
        · rename_i ψ₁ ψ₂ hsf
          obtain ⟨c1, c2, ha, -, -, hc1, hc2, hs1, hs2⟩ := hspec
          have hc1m : c1 < m := by rw [subformulas_length] at hc1; exact hc1
          have hc2m : c2 < m := by rw [subformulas_length] at hc2; exact hc2
          change stepNodeOk (mask t) (mask (t + 1)) i ast[i] = true
          rw [ha]
          simp only [stepNodeOk, beq_iff_eq, show ¬ ((5 : ℕ) = 4) by omega, ↓reduceIte,
            Nat.zero_add, bitAt_eq_testBit, hmask_bit t i him, hmask_bit t c1 hc1m,
            hmask_bit t c2 hc2m, hmask_bit (t + 1) i him, hsf, hs1, hs2]
          have huf : LTL.Sat trace t (.unt ψ₁ ψ₂) ↔
              LTL.Sat trace t ψ₂ ∨ (LTL.Sat trace t ψ₁ ∧ LTL.Sat trace (t + 1) (.unt ψ₁ ψ₂)) := by
            simp only [LTL.sat_unt_iff]
            constructor
            · rintro ⟨j, hjGe, h2, h1⟩
              rcases Nat.eq_or_lt_of_le hjGe with rfl | hlt
              · exact Or.inl h2
              · exact Or.inr ⟨h1 t le_rfl hlt, j, hlt, h2, fun k hk1 hk2 => h1 k (by omega) hk2⟩
            · rintro (h2 | ⟨h1, j, hjGe, h2, h1'⟩)
              · exact ⟨t, le_rfl, h2, fun _ hk1 hk2 => by omega⟩
              · refine ⟨j, by omega, h2, fun k hk1 hk2 => ?_⟩
                rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
                · exact h1
                · exact h1' k hlt hk2
          by_cases h2 : LTL.Sat trace t ψ₂ <;> by_cases h1 : LTL.Sat trace t ψ₁ <;>
            by_cases hu : LTL.Sat trace (t + 1) (.unt ψ₁ ψ₂) <;> simp [huf, h1, h2, hu]
    · -- Accepting infinitely often: `∀ n, ∃ t ≥ n, cnt t = m`.
      intro n
      by_contra hno
      push Not at hno
      have hneM : ∀ t ≥ n, cnt t < m := by
        intro t ht
        have hna := hno t ht
        dsimp only [ltlToNBW] at hna
        rw [hr_mod t] at hna
        have hne : cnt t ≠ m := fun h => hna (beq_iff_eq.mpr h)
        have hle := hcnt_le t
        omega
      -- On `t ≥ n`, `cnt t` is weakly increasing and bounded by `m - 1`, so it reaches a maximum.
      have hmono : ∀ t ≥ n, cnt t ≤ cnt (t + 1) := by
        intro t ht
        have hlt := hneM t ht
        change cnt t ≤ nextCounter ast (mask t) (cnt t)
        unfold nextCounter
        dsimp only
        rw [hast_len]
        simp only [show ¬ m ≤ cnt t by omega, ↓reduceIte]
        split_ifs <;> omega
      have hge : ∀ t₁ t₂, n ≤ t₁ → t₁ ≤ t₂ → cnt t₁ ≤ cnt t₂ := by
        intro t₁ t₂ h1 h12
        induction h12 with
        | refl => exact le_rfl
        | @step k hle ih => exact ih.trans (hmono k (le_trans h1 hle))
      -- Find a step `T₀ ≥ n` maximizing `cnt` (equivalently, minimizing `m - cnt t`).
      let Q : ℕ → Prop := fun d => ∃ t ≥ n, m - cnt t = d
      have hexQ : ∃ d, Q d := ⟨m - cnt n, n, le_rfl, rfl⟩
      set dMin := Nat.find hexQ
      obtain ⟨T₀, hT₀Ge, hT₀Eq⟩ := Nat.find_spec hexQ
      have hstab : ∀ t ≥ T₀, cnt t = cnt T₀ := by
        intro t ht
        have hgeT := hge T₀ t hT₀Ge ht
        have hleT : dMin ≤ m - cnt t := Nat.find_min' hexQ ⟨t, by omega, rfl⟩
        have hltT := hneM t (by omega)
        have hltT0 := hneM T₀ hT₀Ge
        omega
      set c₀ := cnt T₀
      have hc₀Lt : c₀ < m := hneM T₀ hT₀Ge
      have hastc₀ : c₀ < ast.length := by omega
      have hstuck : ∀ t ≥ T₀, nextCounter ast (mask t) c₀ = c₀ := by
        intro t ht
        have h1 : cnt (t + 1) = c₀ := hstab (t + 1) (by omega)
        have h2 : cnt t = c₀ := hstab t ht
        change nextCounter ast (mask t) (cnt t) = c₀ at h1
        rwa [h2] at h1
      have hspec := ltlToAst_get_spec 0 φ c₀ hc₀Lt
      dsimp only at hspec
      have hget : ast.getD c₀ (0, 0, 0) = ast[c₀]'hastc₀ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hastc₀, Option.getD_some]
      have hnotUnt : ∀ t ≥ T₀, (ast[c₀]'hastc₀).1 = 5 ∧
          (mask t).testBit c₀ = true ∧ (mask t).testBit (ast[c₀]'hastc₀).2.2 = false := by
        intro t ht
        have hs := hstuck t ht
        unfold nextCounter at hs
        simp only [show ¬ ast.length ≤ c₀ by omega, ↓reduceIte] at hs
        rw [hget] at hs
        split_ifs at hs with h5 hok
        · omega
        · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, bitAt_eq_testBit] at hok
          refine ⟨beq_iff_eq.mp h5, ?_, ?_⟩
          · cases hb : (mask t).testBit c₀ <;> simp_all
          · cases hb : (mask t).testBit (ast[c₀]'hastc₀).2.2 <;> simp_all
        · omega
      have htag5 := (hnotUnt T₀ le_rfl).1
      split at hspec
      · rw [hspec] at htag5; omega
      · rw [hspec] at htag5; omega
      · obtain ⟨_, ha, -⟩ := hspec; rw [ha] at htag5; omega
      · obtain ⟨_, _, ha, -⟩ := hspec; rw [ha] at htag5; omega
      · obtain ⟨_, ha, -⟩ := hspec; rw [ha] at htag5; omega
      · rename_i ψ₁ ψ₂ hsf
        obtain ⟨c1, c2, ha, -, -, hc1, hc2, -, hs2⟩ := hspec
        have hc2m : c2 < m := by rw [subformulas_length] at hc2; exact hc2
        have hsatUnt : LTL.Sat trace T₀ (.unt ψ₁ ψ₂) := by
          have hb := (hnotUnt T₀ le_rfl).2.1
          rw [hmask_bit T₀ c₀ hc₀Lt, hsf, decide_eq_true_eq] at hb
          exact hb
        rw [LTL.sat_unt_iff] at hsatUnt
        obtain ⟨j, hjGe, hψ₂, -⟩ := hsatUnt
        have hnot2 := (hnotUnt j hjGe).2.2
        rw [ha] at hnot2
        simp only [Nat.zero_add] at hnot2
        rw [hmask_bit j c2 hc2m, hs2] at hnot2
        exact absurd (decide_eq_true hψ₂) (by rw [hnot2]; decide)

end

end Papers.arxiv_2307_05076
