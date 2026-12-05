module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Inapproximability
   of sufficient reasons for decision trees", arXiv:2304.02781,
   https://arxiv.org/abs/2304.02781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02781.Intermediate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inapproximability of Minimum `δ`-Sufficient Reasons (`arXiv:2304.02781`, Sections 1 & 3)

Proves **Theorem `\ref{minimum}`** (`theorem_minimum`, `main.tex:60-67`) by formalizing the
polynomial-time reduction from the intermediate problem of Theorem `\ref{fix}` (`main.tex:128-153`).

## Main definitions

* `MinSuffReasonYes`, `MinSuffReasonNo`, `MinSuffReasonPromise`: yes-instances, no-instances, and
  promise problem for Theorem `\ref{minimum}`.
* `padVars`, `conjTree`, `attachConj`, `suffReasonReduction`: the polynomial-time reduction
  `T ↦ (T ∨ (x_{n+1} ∧ … ∧ x_{n+m}), e^{n+m})`.

## Main results

* `isPolyTime_suffReasonReduction`: polynomial-time computability of `suffReasonReduction`.
* `suffReasonReduction_completeness`, `suffReasonReduction_soundness`: completeness and soundness
  of the reduction (`main.tex:134-153`).
* `theorem_minimum`, `theorem_minimum_set`, `theorem_minimum_promise`:
  **Theorem `\ref{minimum}`** (`main.tex:60-67`).
* `exists_nondegenerate_minSuffReason`: unconditional non-vacuity witnesses on multi-variable
  decision trees.
-/

public section

namespace Papers.arxiv_2304_02781

open Cslib Cslib.BitString Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM

/-! ### Part 1: Problem statement and overlap / promise properties (`main.tex:60-67`) -/

/-- Yes-instances of the minimum sufficient reason approximation problem (`main.tex:64`):
pairs `(T, x)` over `n` variables admitting a `(1 - ε)`-sufficient reason `S` for `x` under `T`
of size `|S| ≤ n^ε`. -/
@[expose] def MinSuffReasonYes (ε : ℝ) : Set FinDecisionTreeInput :=
  {I | ∃ S : Finset (Fin I.numVars),
    (S.card : ℝ) ≤ (I.numVars : ℝ) ^ ε ∧ IsSufficientReason I.tree I.input (1 - ε) S}

/-- No-instances of the minimum sufficient reason approximation problem (`main.tex:65`):
pairs `(T, x)` over `n` variables admitting no `ε`-sufficient reason `S` for `x` under `T`
of size `< n - n^ε`. -/
@[expose] def MinSuffReasonNo (ε : ℝ) : Set FinDecisionTreeInput :=
  {I | ¬∃ S : Finset (Fin I.numVars),
    (S.card : ℝ) < (I.numVars : ℝ) - (I.numVars : ℝ) ^ ε ∧
      IsSufficientReason I.tree I.input ε S}

/-- Pointwise characterization of `MinSuffReasonNo ε`. -/
theorem mem_minSuffReasonNo_iff {ε : ℝ} {I : FinDecisionTreeInput} :
    I ∈ MinSuffReasonNo ε ↔
      ∀ S : Finset (Fin I.numVars), IsSufficientReason I.tree I.input ε S →
        (I.numVars : ℝ) - (I.numVars : ℝ) ^ ε ≤ (S.card : ℝ) := by
  simp only [MinSuffReasonNo, Set.mem_ofPred_eq, not_exists, not_and]
  exact ⟨fun h S hS => not_lt.1 fun hlt => h S hlt hS,
    fun h S hlt hS => not_le_of_gt hlt (h S hS)⟩

/-- At `n ≥ 5` and `0 < ε ≤ 1 / 2`, `2 * n^ε < n` strictly, so `MinSuffReasonYes ε` and
`MinSuffReasonNo ε` are disjoint on `numVars ≥ 5`. -/
private theorem two_mul_rpow_lt_self {n : ℕ} (hn : 5 ≤ n) {ε : ℝ} (_hε0 : 0 < ε)
    (hε_half : ε ≤ 1 / 2) :
    2 * (n : ℝ) ^ ε < (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hle_half : (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hε_half
  have hsqrt : (n : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
  rw [hsqrt] at hle_half
  have hlt : 2 * Real.sqrt (n : ℝ) < (n : ℝ) := by
    have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 < (n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  linarith

/-- The disjoint promise problem for minimum `δ`-sufficient reason inapproximability on instances
with `5 ≤ numVars` (`0 < ε ≤ 1 / 2`). -/
@[expose] def MinSuffReasonPromise (ε : ℝ) (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    PromiseProblem FinDecisionTreeInput where
  yes := {I ∈ MinSuffReasonYes ε | 5 ≤ I.numVars}
  no := {I ∈ MinSuffReasonNo ε | 5 ≤ I.numVars}
  disjoint := Set.disjoint_left.2 fun I ⟨⟨S, hScard, hS⟩, hn5⟩ ⟨hno, _⟩ => by
    have hgap := two_mul_rpow_lt_self hn5 hε0 hε_half
    have hlt_card : (S.card : ℝ) < (I.numVars : ℝ) - (I.numVars : ℝ) ^ ε := by linarith
    exact hno ⟨S, hlt_card, hS.mono (by linarith)⟩

/-! ### Part 2: Section 3 reduction `suffReasonReduction` (`main.tex:128-153`) -/

/-- Number of fresh conjunction variables `m = (n + C₀) ^ d` (`main.tex:130`). -/
@[expose] def padVars (d C₀ n : ℕ) : ℕ := (n + C₀) ^ d

/-- Decision tree over `ℕ` computing `x_start ∧ x_{start+1} ∧ … ∧ x_{start+k-1}`. -/
@[expose] def conjTree (start : ℕ) : ℕ → DecisionTree ℕ Bool
  | 0 => .leaf true
  | k + 1 => .node start (.leaf false) (conjTree (start + 1) k)

/-- Decision tree `T₁(x₁, …, x_{n+m}) = T(x₁, …, xₙ) ∨ (x_{n+1} ∧ … ∧ x_{n+m})` (`main.tex:132`). -/
@[expose] def attachConj (T : FinDecisionTree) (m : ℕ) : DecisionTree (Fin (T.numVars + m)) Bool :=
  dtBind (T.tree.mapQueries (Fin.castAdd m)) fun b =>
    if b then .leaf true else toFinTree (T.numVars + m) (conjTree T.numVars m)

/-- The polynomial-time reduction `T ↦ (T₁, e^{n+m})` (`main.tex:131-133`). -/
@[expose] def suffReasonReduction (d C₀ : ℕ) (T : FinDecisionTree) : FinDecisionTreeInput :=
  let m := padVars d C₀ T.numVars
  ⟨T.numVars + m, attachConj T m, fun _ => true⟩

private theorem queriesSet_conjTree_lt (start k : ℕ) :
    ∀ v ∈ queriesSet (conjTree start k), v < start + k := by
  induction k generalizing start with
  | zero => simp [conjTree]
  | succ k ih =>
    intro v hv
    simp only [conjTree, queriesSet_node, Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | h0 | h1
    · omega
    · simp at h0
    · have := ih (start + 1) v h1; omega

private theorem dtToPreorder_conjTree (start m : ℕ) :
    dtToPreorder (conjTree start m) =
      ((List.range m).flatMap fun j => [(true, start + j), (false, 0)]) ++ [(false, 1)] := by
  induction m generalizing start with
  | zero => simp [conjTree]
  | succ m ih =>
    rw [@List.range_succ_eq_map m, List.flatMap_cons, List.flatMap_map]
    simp only [conjTree, dtToPreorder_node, dtToPreorder_leaf, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, List.cons_append, List.nil_append]
    congr 2
    rw [ih (start + 1)]
    congr 1
    refine List.flatMap_congr fun j _ => ?_
    simp only [Nat.succ_eq_add_one]
    rw [show start + 1 + j = start + (j + 1) by omega]

private theorem mapQueries_comp {α β γ : Type*} (t : DecisionTree α Bool) (f : α → β) (g : β → γ) :
    (t.mapQueries f).mapQueries g = t.mapQueries (g ∘ f) := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [DecisionTree.mapQueries, ih₀, ih₁]

private theorem mapQueries_dtBind {α β : Type*} (t : DecisionTree α Bool)
    (g : Bool → DecisionTree α Bool) (f : α → β) :
    (dtBind t g).mapQueries f = dtBind (t.mapQueries f) (fun b => (g b).mapQueries f) := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [DecisionTree.mapQueries, ih₀, ih₁]

private theorem dtToPreorder_dtBind_or (u cTree : DecisionTree ℕ Bool) :
    dtToPreorder (dtBind u fun b => if b then .leaf true else cTree) =
      (dtToPreorder u).flatMap fun tok =>
        if !tok.1 && (tok.2 == 0) then dtToPreorder cTree else [tok] := by
  induction u with
  | leaf b => cases b <;> simp
  | node i u₀ u₁ ih₀ ih₁ =>
    simp [List.flatMap_append, ih₀, ih₁]

/-- `suffReasonReduction d C₀` is computable in polynomial time (`main.tex:133`). -/
theorem isPolyTime_suffReasonReduction (d C₀ : ℕ) :
    ComputableInPolyTime (suffReasonReduction d C₀)
      encFinDecisionTree encFinDecisionTreeInput := by
  let encTok := encPair encBool encNat
  let encRawTree := encPair encUnary (encList encTok)
  have hunpack : ComputableInPolyTime
      (fun T : FinDecisionTree => (T.numVars, dtToPreorder (T.tree.mapQueries Fin.val)))
      encFinDecisionTree encRawTree :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun T : FinDecisionTree => T.numVars)
      encFinDecisionTree encUnary :=
    hunpack.fst'
  have htokT : ComputableInPolyTime
      (fun T : FinDecisionTree => dtToPreorder (T.tree.mapQueries Fin.val))
      encFinDecisionTree (encList encTok) :=
    hunpack.snd'
  have hm : ComputableInPolyTime (fun T : FinDecisionTree => padVars d C₀ T.numVars)
      encFinDecisionTree encUnary :=
    (ComputableInPolyTime.unary_pow d).comp'
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const (encOut := encUnary) C₀))
  have hnm : ComputableInPolyTime
      (fun T : FinDecisionTree => T.numVars + padVars d C₀ T.numVars)
      encFinDecisionTree encUnary :=
    ComputableInPolyTime.unary_add' hn hm
  have htokConj : ComputableInPolyTime
      (fun T : FinDecisionTree => dtToPreorder (conjTree T.numVars (padVars d C₀ T.numVars)))
      encFinDecisionTree (encList encTok) := by
    have hrng := ComputableInPolyTime.range.comp' hm
    have hstep : ComputableInPolyTime
        (fun p : ℕ × ℕ => ([(true, p.1 + p.2), (false, 0)] : List (Bool × ℕ)))
        (encPair encUnary encUnary) (encList encTok) := by
      have hsum := ComputableInPolyTime.unary_to_binary.comp'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encUnary)
          (ComputableInPolyTime.snd encUnary encUnary))
      exact ((ComputableInPolyTime.const (encOut := encBool) true).prod hsum).cons'
        (ComputableInPolyTime.const (encOut := encList encTok) [(false, 0)])
    have hfm := ComputableInPolyTime.flatMapWith hstep hn hrng
    have hap : ComputableInPolyTime
        (fun T : FinDecisionTree =>
          ((List.range (padVars d C₀ T.numVars)).flatMap fun j =>
            [(true, T.numVars + j), (false, 0)]) ++ [(false, 1)])
        encFinDecisionTree (encList encTok) :=
      (ComputableInPolyTime.listAppend encTok).comp'
        (hfm.prod (ComputableInPolyTime.const (encOut := encList encTok) [(false, 1)]))
    refine hap.of_enc_eq fun T => ?_
    rw [dtToPreorder_conjTree]
  have htokT1 : ComputableInPolyTime
      (fun T : FinDecisionTree =>
        dtToPreorder ((attachConj T (padVars d C₀ T.numVars)).mapQueries Fin.val))
      encFinDecisionTree (encList encTok) := by
    have hstep : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × (Bool × ℕ) =>
          if !p.2.1 && (p.2.2 == 0) then p.1 else [p.2])
        (encPair (encList encTok) encTok) (encList encTok) := by
      have hb := (ComputableInPolyTime.snd (encList encTok) encTok).fst'
      have hv := (ComputableInPolyTime.snd (encList encTok) encTok).snd'
      have hcond : ComputableInPolyTime
          (fun p : List (Bool × ℕ) × (Bool × ℕ) => !p.2.1 && (p.2.2 == 0))
          (encPair (encList encTok) encTok) encBool := by
        have hnot := ComputableInPolyTime.bool_not.comp' hb
        have heq0 := ComputableInPolyTime.beq hv (ComputableInPolyTime.const (encOut := encNat) 0)
        have hand : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
            (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
        exact hand.comp' (hnot.prod heq0)
      exact hcond.ite' (ComputableInPolyTime.fst (encList encTok) encTok)
        ((ComputableInPolyTime.snd (encList encTok) encTok).cons'
          (ComputableInPolyTime.const (encOut := encList encTok) []))
    have hfm := ComputableInPolyTime.flatMapWith hstep htokConj htokT
    refine hfm.of_enc_eq fun T => ?_
    set m := padVars d C₀ T.numVars
    have h1 : (attachConj T m).mapQueries Fin.val =
        dtBind (T.tree.mapQueries Fin.val)
          (fun b => if b then .leaf true else conjTree T.numVars m) := by
      unfold attachConj
      rw [mapQueries_dtBind, mapQueries_comp]
      have hcast : (Fin.val ∘ Fin.castAdd m : Fin T.numVars → ℕ) = Fin.val := rfl
      rw [hcast]
      congr 1
      funext b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact mapQueries_toFinTree _ (queriesSet_conjTree_lt T.numVars m)
      · rfl
    rw [h1, dtToPreorder_dtBind_or]
  have hall1 : ComputableInPolyTime
      (fun T : FinDecisionTree => List.replicate (T.numVars + padVars d C₀ T.numVars) true)
      encFinDecisionTree encBits :=
    hnm.of_enc_eq fun _ => rfl
  have hOutTree : ComputableInPolyTime
      (fun T : FinDecisionTree =>
        (⟨T.numVars + padVars d C₀ T.numVars,
          attachConj T (padVars d C₀ T.numVars)⟩ : FinDecisionTree))
      encFinDecisionTree encFinDecisionTree :=
    (hnm.prod htokT1).of_enc_eq fun _ => rfl
  refine (hOutTree.prod hall1).of_enc_eq fun T => ?_
  rw [encFinDecisionTreeInput_eq]
  dsimp only [suffReasonReduction]
  rw [List.ofFn_const]

/-! ### Part 3: Completeness and soundness of `suffReasonReduction` (`main.tex:134-153`) -/

private theorem eval_conjTree {N : ℕ} (start k : ℕ) (hlt : start + k ≤ N) (x : Fin N → Bool) :
    (toFinTree N (conjTree start k)).eval x =
      decide (∀ j : Fin k, x ⟨start + j.val, by omega⟩ = true) := by
  induction k generalizing start with
  | zero => simp [conjTree]
  | succ k ih =>
    have hs : start < N := by omega
    simp only [conjTree, toFinTree_node, toFinTree_leaf, hs, ↓reduceDIte, DecisionTree.eval_node]
    cases hx0 : x ⟨start, hs⟩
    · simp only [Bool.cond_false, DecisionTree.eval_leaf]
      symm
      rw [decide_eq_false_iff_not, not_forall]
      exact ⟨⟨0, Nat.succ_pos k⟩, by simp [hx0]⟩
    · simp only [Bool.cond_true]
      rw [ih (start + 1) (by omega)]
      congr 1
      apply propext
      constructor
      · intro h j
        refine Fin.cases ?_ (fun j' => ?_) j
        · simpa using hx0
        · have := h j'
          simpa [Nat.add_assoc, Nat.add_comm 1 j'.val] using this
      · intro h j'
        have := h j'.succ
        simpa [Nat.add_assoc, Nat.add_comm 1 j'.val] using this

private theorem eval_attachConj (T : FinDecisionTree) (m : ℕ)
    (z : Fin (T.numVars + m) → Bool) :
    (attachConj T m).eval z =
      (T.tree.eval (fun i => z (Fin.castAdd m i)) ||
        decide (∀ j : Fin m, z (Fin.natAdd T.numVars j) = true)) := by
  unfold attachConj
  rw [eval_dtBind, DecisionTree.eval_mapQueries]
  have hfn : (z ∘ Fin.castAdd m) = fun i => z (Fin.castAdd m i) := rfl
  rw [hfn]
  cases hT : T.tree.eval (fun i => z (Fin.castAdd m i))
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    exact eval_conjTree T.numVars m le_rfl z
  · simp

/-- Exact disjoint-block formula for `evalProb (attachConj T m) y`:
`evalProb (attachConj T m) y = evalProb T.tree y₁ + (1 - evalProb T.tree y₁) * evalProb conj y₂`,
which holds for *every* `FinDecisionTree` `T` (without requiring `T` to be read-once!). -/
private theorem evalProb_attachConj_eq (T : FinDecisionTree) (m : ℕ)
    (y : PartialAssignment (Fin (T.numVars + m))) :
    let y₁ : PartialAssignment (Fin T.numVars) := fun i => y (Fin.castAdd m i)
    let y₂ : PartialAssignment (Fin m) := fun j => y (Fin.natAdd T.numVars j)
    evalProb (attachConj T m) y =
      evalProb T.tree y₁ +
        (1 - evalProb T.tree y₁) *
          evalProb (toFinTree m (conjTree 0 m)) y₂ := by
  classical
  intro y₁ y₂
  let n := T.numVars
  let toSplit (z : Fin (n + m) → Bool) : (Fin n → Bool) × (Fin m → Bool) :=
    (fun i => z (Fin.castAdd m i), fun j => z (Fin.natAdd n j))
  let ofSplit (p : (Fin n → Bool) × (Fin m → Bool)) : Fin (n + m) → Bool := fun k =>
    if h : k.val < n then p.1 ⟨k.val, h⟩
    else p.2 ⟨k.val - n, by omega⟩
  have hleft : ∀ z, ofSplit (toSplit z) = z := fun z => by
    funext k
    dsimp only [ofSplit, toSplit]
    split_ifs with h
    · congr 1
    · congr 1; exact Fin.ext (by simp; omega)
  have hright : ∀ p, toSplit (ofSplit p) = p := fun ⟨u, v⟩ => by
    apply Prod.ext
    · funext i; simp [toSplit, ofSplit, i.isLt]
    · funext j
      have hnot : ¬((Fin.natAdd n j).val < n) := by simp
      simp only [toSplit, ofSplit, hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
  have hcons_iff : ∀ z, z ∈ completions y ↔
      (toSplit z).1 ∈ completions y₁ ∧ (toSplit z).2 ∈ completions y₂ := fun z => by
    simp only [mem_completions_iff]
    constructor
    · intro h
      exact ⟨consistent_of_forall fun i b hb => h.eq_of_eq_some hb,
        consistent_of_forall fun j b hb => h.eq_of_eq_some hb⟩
    · rintro ⟨h1, h2⟩
      refine consistent_of_forall fun k b hb => ?_
      by_cases hk : k.val < n
      · have heq : Fin.castAdd m ⟨k.val, hk⟩ = k := Fin.ext rfl
        rw [← heq] at hb ⊢
        exact h1.eq_of_eq_some hb
      · have heq : Fin.natAdd n ⟨k.val - n, by omega⟩ = k := Fin.ext (by simp; omega)
        rw [← heq] at hb ⊢
        exact h2.eq_of_eq_some hb
  have hcard_tot : (completions y).card = (completions y₁).card * (completions y₂).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun z _ => toSplit z)
      (fun z hz => Finset.mem_product.2 (hcons_iff z |>.1 hz))
      (fun z₁ _ z₂ _ h => by rw [← hleft z₁, ← hleft z₂, h])
      (fun p hp => ⟨ofSplit p, (hcons_iff _).2 (by rwa [hright p, ← Finset.mem_product]),
        hright p⟩)
  let A₁ := (completions y₁).filter fun u => T.tree.eval u = true
  let B₁ := (completions y₁).filter fun u => T.tree.eval u = false
  let A₂ := (completions y₂).filter fun v => (toFinTree m (conjTree 0 m)).eval v = true
  have hpart₁ : (completions y₁).card = A₁.card + B₁.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := completions y₁)
      (fun u => T.tree.eval u = true)]
    congr 2
  have hcard_good : ((completions y).filter fun z => (attachConj T m).eval z = true).card =
      A₁.card * (completions y₂).card + B₁.card * A₂.card := by
    have hdisj_prod : Disjoint (A₁ ×ˢ completions y₂) (B₁ ×ˢ A₂) := by
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      have hu1 := (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2
      have hu2 := (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2
      rw [hu1] at hu2; cases hu2
    rw [← Finset.card_product, ← Finset.card_product,
      ← Finset.card_union_of_disjoint hdisj_prod]
    refine Finset.card_bij (fun z _ => toSplit z)
      (fun z hz => ?_)
      (fun z₁ _ z₂ _ h => by rw [← hleft z₁, ← hleft z₂, h])
      (fun p hp => ⟨ofSplit p, ?_, hright p⟩)
    · obtain ⟨hzy, hze⟩ := Finset.mem_filter.1 hz
      obtain ⟨hz1, hz2⟩ := (hcons_iff z).1 hzy
      rw [eval_attachConj] at hze
      cases hTu : T.tree.eval (toSplit z).1
      · have hTu' : T.tree.eval (fun i => z (Fin.castAdd m i)) = false := hTu
        rw [hTu', Bool.false_or] at hze
        refine Finset.mem_union.2 (Or.inr (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hz1, hTu⟩,
          Finset.mem_filter.2 ⟨hz2, ?_⟩⟩))
        rw [eval_conjTree (N := m) 0 m (by omega)]
        simpa [toSplit] using hze
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hz1, hTu⟩,
          hz2⟩))
    · refine Finset.mem_filter.2 ⟨(hcons_iff _).2 ?_, ?_⟩
      · rw [hright p]
        rcases Finset.mem_union.1 hp with h1 | h2
        · exact ⟨(Finset.mem_filter.1 (Finset.mem_product.1 h1).1).1,
            (Finset.mem_product.1 h1).2⟩
        · exact ⟨(Finset.mem_filter.1 (Finset.mem_product.1 h2).1).1,
            (Finset.mem_filter.1 (Finset.mem_product.1 h2).2).1⟩
      · rw [eval_attachConj]
        have hp1 : (fun i => ofSplit p (Fin.castAdd m i)) = p.1 :=
          congrArg Prod.fst (hright p)
        have hp2 : ∀ j : Fin m, ofSplit p (Fin.natAdd T.numVars j) = p.2 j :=
          congrFun (congrArg Prod.snd (hright p))
        rw [hp1]
        rcases Finset.mem_union.1 hp with h1 | h2
        · rw [(Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2]; simp
        · obtain ⟨hb1, ha2⟩ := Finset.mem_product.1 h2
          rw [(Finset.mem_filter.1 hb1).2, Bool.false_or]
          have hconj := (Finset.mem_filter.1 ha2).2
          rw [eval_conjTree (N := m) 0 m (by omega)] at hconj
          simpa [hp2] using hconj
  have hB1_eq : (B₁.card : ℝ) = (completions y₁).card - (A₁.card : ℝ) := by
    have hR : ((completions y₁).card : ℝ) = (A₁.card : ℝ) + (B₁.card : ℝ) := by
      exact_mod_cast hpart₁
    linarith
  rw [evalProb_eq_iff, hcard_good, hcard_tot]
  push_cast
  rw [hB1_eq]
  have h1 := evalProb_mul_card_completions T.tree y₁
  have h2 := evalProb_mul_card_completions (toFinTree m (conjTree 0 m)) y₂
  dsimp only [A₁, A₂] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

/-- Key padding inequality (`main.tex:139, 152`): when `1 ≤ n + C₀`, `Real.logb 2 (2 / ε) ≤ C₀`,
and `1 / ε ≤ d`, we have `n + log₂(2 / ε) ≤ (n + padVars d C₀ n) ^ ε`. -/
private theorem padVars_rpow_ge {d C₀ n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hC₀1 : 1 ≤ C₀) (hC₀_log : Real.logb 2 (2 / ε) ≤ (C₀ : ℝ))
    (hd : 1 / ε ≤ (d : ℝ)) :
    (n : ℝ) + Real.logb 2 (2 / ε) ≤ ((n + padVars d C₀ n : ℕ) : ℝ) ^ ε := by
  let u : ℝ := (n : ℝ) + (C₀ : ℝ)
  have hu1 : 1 ≤ u := by
    have : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀1
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp [u]; linarith
  have hdε : 1 ≤ (d : ℝ) * ε := by
    have := mul_le_mul_of_nonneg_right hd hε.le
    rw [one_div, inv_mul_cancel₀ hε.ne'] at this
    exact this
  have hstep1 : (n : ℝ) + Real.logb 2 (2 / ε) ≤ u := by dsimp [u]; linarith
  have hstep2 : u ≤ ((padVars d C₀ n : ℕ) : ℝ) ^ ε := by
    calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
      _ ≤ u ^ ((d : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le hu1 hdε
      _ = (u ^ (d : ℝ)) ^ ε := Real.rpow_mul (by positivity) (d : ℝ) ε
      _ = ((padVars d C₀ n : ℕ) : ℝ) ^ ε := by
          rw [Real.rpow_natCast]
          dsimp [padVars, u]
          push_cast; rfl
  have hstep3 : ((padVars d C₀ n : ℕ) : ℝ) ^ ε ≤ ((n + padVars d C₀ n : ℕ) : ℝ) ^ ε :=
    Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hε.le
  exact hstep1.trans (hstep2.trans hstep3)

/-- **Completeness of `suffReasonReduction` (`main.tex:135, 139`)**:
if `T ∈ FixYes (ε / 2)`, then `suffReasonReduction d C₀ T ∈ MinSuffReasonYes ε`. -/
theorem suffReasonReduction_completeness {d C₀ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hC₀1 : 1 ≤ C₀) (hd : 1 / ε ≤ (d : ℝ))
    {T : FinDecisionTree} (hT : T ∈ FixYes (ε / 2)) :
    suffReasonReduction d C₀ T ∈ MinSuffReasonYes ε := by
  classical
  obtain ⟨y, hy1, hy_prob⟩ := hT
  rw [MinSuffReasonYes, Set.mem_ofPred_eq]
  dsimp only [suffReasonReduction]
  let n := T.numVars
  let m := padVars d C₀ n
  let S : Finset (Fin (n + m)) :=
    (Finset.univ.filter fun i : Fin n => y i = some true).image (Fin.castAdd m)
  refine ⟨S, ?_, ?_⟩
  · have hcard_le : S.card ≤ n := by
      calc S.card ≤ (Finset.univ.filter fun i : Fin n => y i = some true).card :=
            Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := Finset.card_fin n
    let u : ℝ := (n : ℝ) + (C₀ : ℝ)
    have hu1 : 1 ≤ u := by
      have : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀1
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      dsimp [u]; linarith
    have hdε : 1 ≤ (d : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right hd hε.le
      rw [one_div, inv_mul_cancel₀ hε.ne'] at this
      exact this
    have hu_le : u ≤ ((n + m : ℕ) : ℝ) ^ ε := by
      calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
        _ ≤ u ^ ((d : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le hu1 hdε
        _ = (u ^ (d : ℝ)) ^ ε := Real.rpow_mul (by positivity) (d : ℝ) ε
        _ = ((m : ℕ) : ℝ) ^ ε := by
            rw [Real.rpow_natCast]; dsimp [m, padVars, u]; push_cast; rfl
        _ ≤ ((n + m : ℕ) : ℝ) ^ ε :=
            Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hε.le
    have hn_le_u : (S.card : ℝ) ≤ u := by
      have hR : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard_le
      dsimp [u]; linarith
    exact hn_le_u.trans hu_le
  · -- `IsSufficientReason`
    have heval1 : (attachConj T m).eval (fun _ => true) = true := by
      rw [eval_attachConj]; simp
    rw [isSufficientReason_iff_evalProb heval1]
    have hform := evalProb_attachConj_eq T m (restrictToSet (fun _ => true) S)
    have hy1_eq : (fun i : Fin n => restrictToSet (fun _ : Fin (n + m) => true) S
        (Fin.castAdd m i)) = y := by
      funext i
      by_cases hi : Fin.castAdd m i ∈ S
      · rw [restrictToSet_of_mem _ hi]
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨j, hyj, hj⟩ := hi
        have hji : j = i := Fin.ext (congrArg (Fin.val : Fin (n + m) → ℕ) hj)
        rw [← hji, hyj]
      · rw [restrictToSet_of_not_mem _ hi]
        cases hyi : y i with
        | none => rfl
        | some b =>
          cases b
          · exact absurd hyi (hy1 i)
          · exfalso
            apply hi
            exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyi⟩, rfl⟩
    rw [hy1_eq] at hform
    have hnonneg : 0 ≤ (1 - evalProb T.tree y) *
        evalProb (toFinTree m (conjTree 0 m))
          (fun j => restrictToSet (fun _ => true) S (Fin.natAdd n j)) :=
      mul_nonneg (by linarith [evalProb_le_one T.tree y]) (evalProb_nonneg _ _)
    linarith

/-- **Soundness of `suffReasonReduction` (`main.tex:137, 145-153`)**:
if `T ∈ FixNo (ε / 2)`, then `suffReasonReduction d C₀ T ∈ MinSuffReasonNo ε`. -/
theorem suffReasonReduction_soundness {d C₀ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hC₀1 : 1 ≤ C₀) (hC₀_log : Real.logb 2 (2 / ε) ≤ (C₀ : ℝ)) (hd : 1 / ε ≤ (d : ℝ))
    {T : FinDecisionTree} (hT : T ∈ FixNo (ε / 2)) :
    suffReasonReduction d C₀ T ∈ MinSuffReasonNo ε := by
  classical
  rw [mem_minSuffReasonNo_iff]
  intro S hS
  let n := T.numVars
  let m := padVars d C₀ n
  have heval1 : (suffReasonReduction d C₀ T).tree.eval
      (suffReasonReduction d C₀ T).input = true := by
    dsimp only [suffReasonReduction]
    rw [eval_attachConj]; simp
  rw [isSufficientReason_iff_evalProb heval1] at hS
  dsimp only [suffReasonReduction] at hS ⊢
  let y := restrictToSet (fun _ : Fin (n + m) => true) S
  let y₁ : PartialAssignment (Fin n) := fun i => y (Fin.castAdd m i)
  let y₂ : PartialAssignment (Fin m) := fun j => y (Fin.natAdd n j)
  have hy1_oneBot : IsOneBot y₁ := fun i => isOneBot_restrictToSet_true S (Fin.castAdd m i)
  have hT_lt : evalProb T.tree y₁ < ε / 2 := (mem_fixNo_iff.1 hT) y₁ hy1_oneBot
  have hform := evalProb_attachConj_eq T m y
  have hunion : evalProb (attachConj T m) y ≤
      evalProb T.tree y₁ + evalProb (toFinTree m (conjTree 0 m)) y₂ := by
    have hle1 : 1 - evalProb T.tree y₁ ≤ 1 := by linarith [evalProb_nonneg T.tree y₁]
    have hnn : 0 ≤ evalProb (toFinTree m (conjTree 0 m)) y₂ := evalProb_nonneg _ _
    have hmul : (1 - evalProb T.tree y₁) * evalProb (toFinTree m (conjTree 0 m)) y₂ ≤
        1 * evalProb (toFinTree m (conjTree 0 m)) y₂ :=
      mul_le_mul_of_nonneg_right hle1 hnn
    linarith
  -- Compute `evalProb (toFinTree m (conjTree 0 m)) y₂ = 1 / 2 ^ u`
  let freeM := Finset.univ.filter fun j : Fin m => Fin.natAdd n j ∉ S
  have hconj_prob : evalProb (toFinTree m (conjTree 0 m)) y₂ = 1 / ((2 : ℝ) ^ freeM.card) := by
    have hgood1 : ((completions y₂).filter fun v =>
        (toFinTree m (conjTree 0 m)).eval v = true) = {fun _ => true} := by
      ext v
      rw [Finset.mem_filter, mem_completions_iff, Finset.mem_singleton,
        eval_conjTree (N := m) 0 m (by omega), decide_eq_true_eq]
      constructor
      · intro ⟨_, hall⟩
        funext j
        simpa using hall j
      · rintro rfl
        refine ⟨consistent_of_forall fun j b hb => ?_, fun _ => rfl⟩
        exact ((restrictToSet_eq_some_iff _ S (Fin.natAdd n j) b).1 hb).2
    have hfree_eq : (Finset.univ.filter fun j : Fin m => y₂ j = none) = freeM := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, freeM]
      exact restrictToSet_eq_none_iff _ S (Fin.natAdd n j)
    rw [evalProb_eq_iff, hgood1, Finset.card_singleton, card_completions_eq_two_pow, hfree_eq]
    push_cast
    field_simp
  have hgt_half : ε / 2 < 1 / ((2 : ℝ) ^ freeM.card) := by
    rw [← hconj_prob]
    linarith
  have hpow_lt : (2 : ℝ) ^ freeM.card < 2 / ε := by
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ freeM.card := by positivity
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hp2] at hgt_half
    rw [lt_div_iff₀ hε]
    linarith
  have hu_lt : (freeM.card : ℝ) < Real.logb 2 (2 / ε) := by
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_lt
    have hpow_eq : (2 : ℝ) ^ freeM.card = (2 : ℝ) ^ (freeM.card : ℝ) :=
      (Real.rpow_natCast 2 freeM.card).symm
    rw [hpow_eq, Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
    exact hlog
  -- Count coordinates of `S` in `{n, …, n + m - 1}`
  let fixedM := Finset.univ.filter fun j : Fin m => Fin.natAdd n j ∈ S
  have hpartM : fixedM.card + freeM.card = m := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun j : Fin m => Fin.natAdd n j ∈ S)
    simpa [fixedM, freeM] using this
  have hfixed_le_S : fixedM.card ≤ S.card := by
    have hsub : fixedM.image (Fin.natAdd n) ⊆ S := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      exact (Finset.mem_filter.1 hj).2
    have hinj : Function.Injective (Fin.natAdd n : Fin m → Fin (n + m)) :=
      fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    calc fixedM.card = (fixedM.image (Fin.natAdd n)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hm_sub : (m : ℝ) - (freeM.card : ℝ) ≤ (S.card : ℝ) := by
    have h1 : (m : ℝ) = (fixedM.card : ℝ) + (freeM.card : ℝ) := by exact_mod_cast hpartM.symm
    have h2 : (fixedM.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hfixed_le_S
    linarith
  have hpad : (n : ℝ) + Real.logb 2 (2 / ε) ≤ ((n + m : ℕ) : ℝ) ^ ε :=
    padVars_rpow_ge hε hC₀1 hC₀_log hd
  have hnm : ((n + m : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) := by push_cast; rfl
  change ((n + m : ℕ) : ℝ) - ((n + m : ℕ) : ℝ) ^ ε ≤ (S.card : ℝ)
  rw [hnm] at hpad ⊢
  linarith

/-! ### Part 4: Proof of Theorem `\ref{minimum}` (`main.tex:60-67`) -/

/-- **Theorem `\ref{minimum}` (`main.tex:60-67`, restricted to `numVars ≥ n₀` for any `n₀`)**:
Unless `SAT ∈ QuasiP encCNF`, for every `ε > 0` and every threshold `n₀ : ℕ`, no polynomial-time
algorithm distinguishes `(T, x)` with `numVars ≥ n₀` in `MinSuffReasonYes ε` from `(T, x)` with
`numVars ≥ n₀` in `MinSuffReasonNo ε` (proved via Section 3's polynomial-time reduction from
Theorem `\ref{fix}` with `κ = ε / 2`). -/
theorem theorem_minimum_of_ge (hSAT : SAT ∉ QuasiP encCNF) {ε : ℝ} (hε : 0 < ε) (n₀ : ℕ) :
    ¬∃ alg : FinDecisionTreeInput → Bool,
      ComputableInPolyTime alg encFinDecisionTreeInput encBool ∧
      (∀ I ∈ MinSuffReasonYes ε, n₀ ≤ I.numVars → alg I = true) ∧
      (∀ I ∈ MinSuffReasonNo ε, n₀ ≤ I.numVars → alg I = false) := by
  rintro ⟨alg, halg, hyes, hno⟩
  let d : ℕ := Nat.ceil (1 / ε) + 1
  let C₀ : ℕ := max (n₀ + 5) (Nat.ceil (Real.logb 2 (2 / ε)) + 1)
  have hd : 1 / ε ≤ (d : ℝ) := by
    have : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    dsimp [d]; push_cast; linarith
  have hC₀1 : 1 ≤ C₀ := by have : n₀ + 5 ≤ C₀ := le_max_left _ _; omega
  have hC₀_log : Real.logb 2 (2 / ε) ≤ (C₀ : ℝ) := by
    have h1 : Real.logb 2 (2 / ε) ≤ (Nat.ceil (Real.logb 2 (2 / ε)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.logb 2 (2 / ε)) + 1 : ℕ) ≤ C₀ := le_max_right _ _
    have h2R : (Nat.ceil (Real.logb 2 (2 / ε)) : ℝ) + 1 ≤ (C₀ : ℝ) := by exact_mod_cast h2
    linarith
  have hn₀_le : ∀ T : FinDecisionTree, n₀ ≤ (suffReasonReduction d C₀ T).numVars := fun T => by
    dsimp only [suffReasonReduction, padVars]
    have hc_ge : n₀ + 5 ≤ T.numVars + C₀ := by
      have : n₀ + 5 ≤ C₀ := le_max_left _ _
      omega
    have hp : T.numVars + C₀ ≤ (T.numVars + C₀) ^ d :=
      Nat.le_self_pow (by dsimp [d]; omega) (T.numVars + C₀)
    omega
  let algFix : FinDecisionTree → Bool := alg ∘ suffReasonReduction d C₀
  have halgFix : ComputableInPolyTime algFix encFinDecisionTree encBool :=
    halg.comp (isPolyTime_suffReasonReduction d C₀)
  exact theorem_fix hSAT (by positivity : 0 < ε / 2) ⟨algFix, halgFix,
    fun T hT => hyes _ (suffReasonReduction_completeness hε hC₀1 hd hT) (hn₀_le T),
    fun T hT => hno _ (suffReasonReduction_soundness hε hC₀1 hC₀_log hd hT) (hn₀_le T)⟩

/-- **Theorem `\ref{minimum}` (`main.tex:60-67`)**:
Unless `SAT` can be solved in quasi-polynomial time (`SAT ∈ QuasiP encCNF`), for every `ε > 0`
there exists no polynomial-time algorithm that, given a decision tree `T` over `n` variables and
an input `x ∈ {0, 1}^n` to it, distinguishes between:
* there exists a `(1 - ε)`-sufficient reason for `x` under `T` of size at most `n^ε`;
* there exists no `ε`-sufficient reason for `x` under `T` of size less than `n - n^ε`. -/
theorem theorem_minimum (hSAT : SAT ∉ QuasiP encCNF) {ε : ℝ} (hε : 0 < ε) :
    ¬∃ alg : FinDecisionTreeInput → Bool,
      ComputableInPolyTime alg encFinDecisionTreeInput encBool ∧
      (∀ I ∈ MinSuffReasonYes ε, alg I = true) ∧
      (∀ I ∈ MinSuffReasonNo ε, alg I = false) := by
  rintro ⟨alg, halg, hyes, hno⟩
  exact theorem_minimum_of_ge hSAT hε 0 ⟨alg, halg,
    fun I hI _ => hyes I hI,
    fun I hI _ => hno I hI⟩

/-- Set-theoretic formulation of **Theorem `\ref{minimum}`** (`main.tex:60-67`) in terms of `P`. -/
theorem theorem_minimum_set (hSAT : SAT ∉ QuasiP encCNF) {ε : ℝ} (hε : 0 < ε) :
    ¬∃ B ∈ P encFinDecisionTreeInput,
      MinSuffReasonYes ε ⊆ B ∧ Disjoint B (MinSuffReasonNo ε) := by
  rintro ⟨B, hBP, hyes, hno⟩
  obtain ⟨alg, halg, hB_iff⟩ := mem_P.1 hBP
  exact theorem_minimum hSAT hε ⟨alg, halg,
    fun I hI => (hB_iff I).1 (hyes hI),
    fun I hI => Bool.eq_false_iff.2 fun htrue =>
      Set.disjoint_left.1 hno ((hB_iff I).2 htrue) hI⟩

/-- Promise-problem formulation of **Theorem `\ref{minimum}`** on disjoint yes/no instances
(`5 ≤ numVars`, `0 < ε ≤ 1 / 2`): `MinSuffReasonPromise ε hε0 hε_half ∉ PromiseP`. -/
theorem theorem_minimum_promise (hSAT : SAT ∉ QuasiP encCNF) {ε : ℝ} (hε0 : 0 < ε)
    (hε_half : ε ≤ 1 / 2) :
    MinSuffReasonPromise ε hε0 hε_half ∉ PromiseP encFinDecisionTreeInput := by
  intro hmem
  obtain ⟨alg, halg, hyes, hno⟩ := mem_PromiseP_iff.1 hmem
  exact theorem_minimum_of_ge hSAT hε0 5 ⟨alg, halg,
    fun I hI hn5 => hyes I ⟨hI, hn5⟩,
    fun I hI hn5 => hno I ⟨hI, hn5⟩⟩

/-! ### Part 5: Unconditional non-degenerate witnesses on `numVars ≥ 5` -/

/-- **Non-vacuity witness**: for every `0 < ε ≤ 1 / 2`, the disjoint promise problem
`MinSuffReasonPromise ε hε0 hε_half` has concrete multi-variable yes-instances and no-instances
with `numVars ≥ 5`. -/
theorem exists_nondegenerate_minSuffReason {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    (MinSuffReasonPromise ε hε0 hε_half).yes.Nonempty ∧
      (MinSuffReasonPromise ε hε0 hε_half).no.Nonempty := by
  obtain ⟨⟨T_yes, hY, _⟩, ⟨T_no, hN, _⟩⟩ :=
    exists_nondegenerate_fixYes_and_fixNo (by positivity : 0 < ε / 2)
  let d : ℕ := Nat.ceil (1 / ε) + 1
  let C₀ : ℕ := max 5 (Nat.ceil (Real.logb 2 (2 / ε)) + 1)
  have hd : 1 / ε ≤ (d : ℝ) := by
    have : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    dsimp [d]; push_cast; linarith
  have hC₀1 : 1 ≤ C₀ := by have : 5 ≤ C₀ := le_max_left _ _; omega
  have hC₀_log : Real.logb 2 (2 / ε) ≤ (C₀ : ℝ) := by
    have h1 : Real.logb 2 (2 / ε) ≤ (Nat.ceil (Real.logb 2 (2 / ε)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.logb 2 (2 / ε)) + 1 : ℕ) ≤ C₀ := le_max_right _ _
    have h2R : (Nat.ceil (Real.logb 2 (2 / ε)) : ℝ) + 1 ≤ (C₀ : ℝ) := by exact_mod_cast h2
    linarith
  have hn5 : ∀ T : FinDecisionTree, 5 ≤ (suffReasonReduction d C₀ T).numVars := fun T => by
    dsimp only [suffReasonReduction, padVars]
    have hc5 : 5 ≤ T.numVars + C₀ := by have : 5 ≤ C₀ := le_max_left _ _; omega
    have hp : T.numVars + C₀ ≤ (T.numVars + C₀) ^ d :=
      Nat.le_self_pow (by dsimp [d]; omega) (T.numVars + C₀)
    omega
  exact ⟨⟨suffReasonReduction d C₀ T_yes,
      suffReasonReduction_completeness hε0 hC₀1 hd hY, hn5 T_yes⟩,
    ⟨suffReasonReduction d C₀ T_no,
      suffReasonReduction_soundness hε0 hC₀1 hC₀_log hd hN, hn5 T_no⟩⟩

end Papers.arxiv_2304_02781
