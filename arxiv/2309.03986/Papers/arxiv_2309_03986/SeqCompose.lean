module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03986.QueryTreeBind
public import Papers.arxiv_2309_03986.SequentialPolicy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Sequential Strategy Composition Combinators

This module defines sequential composition combinators on `SeqStrategy` (`pure`, `query`, `map`,
`liftSingleQuery`, `splitHist`, `bind`, `seqFinM`) together with exact output-distribution and
expected-query composition laws via finite-horizon `QueryTree.bindOpt` sandwiches.

## Main declarations

- **Sequential strategy combinators**: `SeqStrategy.pure`, `SeqStrategy.query`, `SeqStrategy.map`,
  `SeqStrategy.liftSingleQuery`, `SeqStrategy.splitHist`, `SeqStrategy.bind`, `SeqStrategy.seqFinM`.
- **Exact sequential composition laws**: `SeqStrategy.ennrealOutputProb_bind`,
  `SeqStrategy.outputProb_bind`, `SeqStrategy.ennrealExpectedTotalQueries_bind`,
  `SeqStrategy.expectedTotalQueries_bind`, `SeqStrategy.ennrealExpectedQueryCount_bind`,
  `SeqStrategy.sum_ennrealOutputProb_le_one`,
  `SeqStrategy.sum_ennrealOutputProb_eq_one_of_tendsto_none`,
  `SeqStrategy.ennrealOutputProb_seqFinM`, `SeqStrategy.outputProb_seqFinM`,
  `SeqStrategy.ennrealExpectedTotalQueries_seqFinM_le`,
  `SeqStrategy.expectedTotalQueries_seqFinM_le`.

## Source correspondence

- `journal_paper.tex`:
  - Composition infrastructure supporting Algorithms 1–6 in Sections 3.2 and 4.2.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_03986

namespace SeqStrategy

variable {Q α β : Type*}

/-- Constant deterministic strategy making zero queries and immediately returning `a`. -/
def pure (a : α) : SeqStrategy Q α where
  step := fun _ ↦ Sum.inr a

theorem pure_step (a : α) (hist : List (Q × Bool)) :
    (pure a : SeqStrategy Q α).step hist = Sum.inr a := (rfl)

theorem evalTreeAux_pure (a : α) (hist : List (Q × Bool)) (n : ℕ) :
    (pure a : SeqStrategy Q α).evalTreeAux hist (n + 1) = QueryTree.leaf (some a) := by
  rw [evalTreeAux_succ, pure_step]

theorem ennrealOutputProb_pure [DecidableEq α] (a b : α) (ν : Q → ℝ) :
    (pure a : SeqStrategy Q α).ennrealOutputProb ν b = if a = b then 1 else 0 := by
  rw [ennrealOutputProb_def]
  have hconst : ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (((pure a : SeqStrategy Q α).evalTree n).outputProb ν (some b)) =
        if a = b then 1 else 0 := fun n hn ↦ by
    cases n with
    | zero => omega
    | succ m =>
      rw [evalTree_def, evalTreeAux_pure, QueryTree.outputProb_leaf]
      split_ifs with h <;> simp_all
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ?_
    cases n with
    | zero => simp [evalTree_def]
    | succ m => exact (hconst (m + 1) (by omega)).le
  · exact le_trans (hconst 1 le_rfl).symm.le
      (le_iSup (fun n ↦ ENNReal.ofReal (((pure a).evalTree n).outputProb ν (some b))) 1)

theorem outputProb_pure [DecidableEq α] (a b : α) (ν : Q → ℝ) :
    (pure a : SeqStrategy Q α).outputProb ν b = if a = b then 1 else 0 := by
  rw [outputProb_def, ennrealOutputProb_pure]
  split_ifs <;> simp

theorem ennrealExpectedTotalQueries_pure (a : α) (ν : Q → ℝ) :
    (pure a : SeqStrategy Q α).ennrealExpectedTotalQueries ν = 0 := by
  rw [ennrealExpectedTotalQueries_def]
  refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
  cases n with
  | zero => simp [evalTree_def]
  | succ m => simp [evalTree_def, evalTreeAux_pure]

theorem expectedTotalQueries_pure (a : α) (ν : Q → ℝ) :
    (pure a : SeqStrategy Q α).expectedTotalQueries ν = 0 := by
  rw [expectedTotalQueries_def, ennrealExpectedTotalQueries_pure, ENNReal.toReal_zero]

theorem ennrealExpectedQueryCount_pure [DecidableEq Q] (a : α) (ν : Q → ℝ) (q : Q) :
    (pure a : SeqStrategy Q α).ennrealExpectedQueryCount ν q = 0 := by
  rw [ennrealExpectedQueryCount_def]
  refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
  cases n with
  | zero => simp [evalTree_def]
  | succ m => simp [evalTree_def, evalTreeAux_pure]

/-- Single-query deterministic strategy that queries `q` once and returns its boolean response. -/
def query (q : Q) : SeqStrategy Q Bool where
  step := fun
    | [] => Sum.inl q
    | (_, b) :: _ => Sum.inr b

theorem ennrealOutputProb_query (q : Q) (ν : Q → ℝ) (b : Bool) :
    (query q).ennrealOutputProb ν b = ENNReal.ofReal (if b then ν q else 1 - ν q) := by
  rw [ennrealOutputProb_def]
  have hstep : ∀ n : ℕ, 2 ≤ n →
      ((query q).evalTree n).outputProb ν (some b) = if b then ν q else 1 - ν q := fun n hn ↦ by
    rcases n with _ | _ | m
    · omega
    · omega
    · simp only [evalTree_def, evalTreeAux_succ, query, QueryTree.outputProb_node]
      cases b <;> simp
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ?_
    rcases n with _ | _ | m
    · simp [evalTree_def]
    · simp [evalTree_def, evalTreeAux_succ, query, QueryTree.outputProb_node,
        QueryTree.outputProb_leaf]
    · exact (congrArg ENNReal.ofReal (hstep (m + 2) (by omega))).le
  · exact le_trans (congrArg ENNReal.ofReal (hstep 2 le_rfl).symm).le
      (le_iSup (fun n ↦ ENNReal.ofReal (((query q).evalTree n).outputProb ν (some b))) 2)

/-- Maps outputs of `s` along `f : α → β`. -/
def map (f : α → β) (s : SeqStrategy Q α) : SeqStrategy Q β where
  step := fun hist ↦ (s.step hist).map id f

/-- Lifts a single-oracle strategy `s : SeqStrategy Unit α` to query `q : Q` repeatedly. -/
def liftSingleQuery (q : Q) (s : SeqStrategy Unit α) : SeqStrategy Q α where
  step := fun hist ↦
    match s.step (hist.map fun p ↦ ((), p.snd)) with
    | Sum.inl _ => Sum.inl q
    | Sum.inr a => Sum.inr a

private lemma evalTreeAux_liftSingleQuery (q : Q) (s : SeqStrategy Unit α) :
    ∀ (n : ℕ) (hist : List (Q × Bool)),
      (liftSingleQuery q s).evalTreeAux hist n =
        (s.evalTreeAux (hist.map fun p ↦ ((), p.snd)) n).mapQuery (fun _ ↦ q)
  | 0, hist => by
    rw [evalTreeAux_zero, evalTreeAux_zero, QueryTree.mapQuery_leaf]
  | n + 1, hist => by
    rw [evalTreeAux_succ, evalTreeAux_succ]
    cases hst : s.step (hist.map fun p ↦ ((), p.snd)) with
    | inr a =>
      have hstep : (liftSingleQuery q s).step hist = Sum.inr a := by simp [liftSingleQuery, hst]
      rw [hstep, QueryTree.mapQuery_leaf]
    | inl u =>
      cases u
      have hstep : (liftSingleQuery q s).step hist = Sum.inl q := by simp [liftSingleQuery, hst]
      rw [hstep]
      dsimp only
      rw [QueryTree.mapQuery_node, evalTreeAux_liftSingleQuery, evalTreeAux_liftSingleQuery]
      simp [List.map_append]

theorem evalTree_liftSingleQuery (q : Q) (s : SeqStrategy Unit α) (n : ℕ) :
    (liftSingleQuery q s).evalTree n = (s.evalTree n).mapQuery (fun _ ↦ q) := by
  simpa [evalTree_def] using evalTreeAux_liftSingleQuery q s n []

theorem ennrealOutputProb_liftSingleQuery [DecidableEq α] (q : Q) (s : SeqStrategy Unit α)
    (ν : Q → ℝ) (a : α) :
    (liftSingleQuery q s).ennrealOutputProb ν a = s.ennrealOutputProb (fun _ ↦ ν q) a := by
  rw [ennrealOutputProb_def, ennrealOutputProb_def]
  congr 1; ext n
  rw [evalTree_liftSingleQuery, QueryTree.mapQuery_outputProb]; rfl

theorem outputProb_liftSingleQuery [DecidableEq α] (q : Q) (s : SeqStrategy Unit α)
    (ν : Q → ℝ) (a : α) :
    (liftSingleQuery q s).outputProb ν a = s.outputProb (fun _ ↦ ν q) a := by
  rw [outputProb_def, outputProb_def, ennrealOutputProb_liftSingleQuery]

theorem ennrealExpectedTotalQueries_liftSingleQuery (q : Q) (s : SeqStrategy Unit α)
    (ν : Q → ℝ) :
    (liftSingleQuery q s).ennrealExpectedTotalQueries ν =
      s.ennrealExpectedTotalQueries (fun _ ↦ ν q) := by
  rw [ennrealExpectedTotalQueries_def, ennrealExpectedTotalQueries_def]
  congr 1; ext n
  rw [evalTree_liftSingleQuery, QueryTree.mapQuery_expectedTotalQueries]; rfl

theorem expectedTotalQueries_liftSingleQuery (q : Q) (s : SeqStrategy Unit α) (ν : Q → ℝ) :
    (liftSingleQuery q s).expectedTotalQueries ν = s.expectedTotalQueries (fun _ ↦ ν q) := by
  rw [expectedTotalQueries_def, expectedTotalQueries_def,
    ennrealExpectedTotalQueries_liftSingleQuery]

theorem ennrealExpectedQueryCount_liftSingleQuery_self [DecidableEq Q] (q : Q)
    (s : SeqStrategy Unit α) (ν : Q → ℝ) :
    (liftSingleQuery q s).ennrealExpectedQueryCount ν q =
      s.ennrealExpectedTotalQueries (fun _ ↦ ν q) := by
  rw [ennrealExpectedQueryCount_def, ennrealExpectedTotalQueries_def]
  congr 1; ext n
  rw [evalTree_liftSingleQuery, QueryTree.mapQuery_expectedQueryCount_const]

theorem ennrealExpectedQueryCount_liftSingleQuery_of_ne [DecidableEq Q] (q q' : Q)
    (hne : q ≠ q') (s : SeqStrategy Unit α) (ν : Q → ℝ) :
    (liftSingleQuery q s).ennrealExpectedQueryCount ν q' = 0 := by
  rw [ennrealExpectedQueryCount_def]
  simp_rw [evalTree_liftSingleQuery,
    QueryTree.mapQuery_expectedQueryCount_of_notMem _ ν (fun _ ↦ hne)]
  simp

/-- Splits a chronological query history into either the active prefix of `s` (when `s` has not yet
terminated) or the output value `a` of `s` paired with the remaining history after `s` halted. -/
def splitHist (s : SeqStrategy Q α) (pref : List (Q × Bool)) :
    List (Q × Bool) → List (Q × Bool) ⊕ (α × List (Q × Bool))
  | [] =>
    match s.step pref with
    | Sum.inr a => Sum.inr (a, [])
    | Sum.inl _ => Sum.inl pref
  | qb :: rest =>
    match s.step pref with
    | Sum.inr a => Sum.inr (a, qb :: rest)
    | Sum.inl _ => s.splitHist (pref ++ [qb]) rest

/-- Sequential monadic bind on `SeqStrategy`: executes `s` to termination, then passes its output
`a` to continuation `k a`. -/
def bind (s : SeqStrategy Q α) (k : α → SeqStrategy Q β) : SeqStrategy Q β where
  step := fun hist ↦
    match s.splitHist [] hist with
    | Sum.inl pref =>
      match s.step pref with
      | Sum.inl q => Sum.inl q
      | Sum.inr a => (k a).step []
    | Sum.inr (a, suf) => (k a).step suf

private lemma splitHist_append_inl (s : SeqStrategy Q α) :
    ∀ (xs ys pref pref' : List (Q × Bool)),
      s.splitHist pref xs = Sum.inl pref' →
        pref' = pref ++ xs ∧ (∃ q, s.step (pref ++ xs) = Sum.inl q) ∧
          s.splitHist pref (xs ++ ys) = s.splitHist (pref ++ xs) ys
  | [], ys, pref, pref', h => by
    dsimp only [splitHist] at h
    cases hst : s.step pref with
    | inr a => rw [hst] at h; simp at h
    | inl q =>
      rw [hst] at h
      have hp : pref' = pref := Sum.inl.inj h.symm
      exact ⟨by simpa using hp, ⟨q, by simpa using hst⟩, by simp⟩
  | qb :: rest, ys, pref, pref', h => by
    dsimp only [splitHist] at h
    cases hst : s.step pref with
    | inr a => rw [hst] at h; simp at h
    | inl q =>
      rw [hst] at h
      obtain ⟨hp, hstep, hrec⟩ := splitHist_append_inl s rest ys (pref ++ [qb]) pref' h
      refine ⟨by simpa [List.append_assoc] using hp,
        by simpa [List.append_assoc] using hstep, ?_⟩
      change s.splitHist pref (qb :: (rest ++ ys)) = _
      dsimp only [splitHist]
      rw [hst, hrec]
      simp [List.append_assoc]

private lemma splitHist_append_inr (s : SeqStrategy Q α) :
    ∀ (xs ys pref suf : List (Q × Bool)) (a : α),
      s.splitHist pref xs = Sum.inr (a, suf) →
        s.splitHist pref (xs ++ ys) = Sum.inr (a, suf ++ ys)
  | [], ys, pref, suf, a, h => by
    dsimp only [splitHist] at h
    cases hst : s.step pref with
    | inl q => rw [hst] at h; simp at h
    | inr a' =>
      rw [hst] at h
      rcases Prod.ext_iff.mp (Sum.inr.inj h) with ⟨rfl, rfl⟩
      cases ys with
      | nil => simp [splitHist, hst]
      | cons qb rest => simp [splitHist, hst]
  | qb :: rest, ys, pref, suf, a, h => by
    dsimp only [splitHist] at h
    cases hst : s.step pref with
    | inr a' =>
      rw [hst] at h
      rcases Prod.ext_iff.mp (Sum.inr.inj h) with ⟨rfl, rfl⟩
      change s.splitHist pref (qb :: (rest ++ ys)) = _
      simp [splitHist, hst]
    | inl q =>
      rw [hst] at h
      have hrec := splitHist_append_inr s rest ys (pref ++ [qb]) suf a h
      change s.splitHist pref (qb :: (rest ++ ys)) = _
      dsimp only [splitHist]
      rw [hst, hrec]

private lemma evalTreeAux_bind_of_splitHist_inr (s : SeqStrategy Q α)
    (k : α → SeqStrategy Q β) (a : α) :
    ∀ (m : ℕ) (hist suf : List (Q × Bool)),
      s.splitHist [] hist = Sum.inr (a, suf) →
        (s.bind k).evalTreeAux hist m = (k a).evalTreeAux suf m
  | 0, _, _, _ => by rw [evalTreeAux_zero, evalTreeAux_zero]
  | m + 1, hist, suf, hsp => by
    rw [evalTreeAux_succ, evalTreeAux_succ]
    have hbind_step : (s.bind k).step hist = (k a).step suf := by
      dsimp only [bind]; rw [hsp]
    rw [hbind_step]
    cases hk : (k a).step suf with
    | inr b => rfl
    | inl q =>
      dsimp only
      have hF := splitHist_append_inr s hist [(q, false)] [] suf a hsp
      have hT := splitHist_append_inr s hist [(q, true)] [] suf a hsp
      rw [evalTreeAux_bind_of_splitHist_inr s k a m _ _ hF,
        evalTreeAux_bind_of_splitHist_inr s k a m _ _ hT]

private lemma bind_lower_sandwich [DecidableEq β] [DecidableEq Q]
    (s : SeqStrategy Q α) (k : α → SeqStrategy Q β) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) :
    ∀ (n₁ n₂ : ℕ) (hist : List (Q × Bool)) (q₀ : Q),
      s.splitHist [] hist = Sum.inl hist →
        (∀ b : β,
          ((s.evalTreeAux hist n₁).bindOpt fun a ↦ (k a).evalTree n₂).outputProb ν (some b) ≤
            ((s.bind k).evalTreeAux hist (n₁ + n₂)).outputProb ν (some b)) ∧
        ((s.evalTreeAux hist n₁).bindOpt fun a ↦ (k a).evalTree n₂).expectedTotalQueries ν ≤
          ((s.bind k).evalTreeAux hist (n₁ + n₂)).expectedTotalQueries ν ∧
        ((s.evalTreeAux hist n₁).bindOpt fun a ↦ (k a).evalTree n₂).expectedQueryCount ν q₀ ≤
          ((s.bind k).evalTreeAux hist (n₁ + n₂)).expectedQueryCount ν q₀
  | 0, n₂, hist, q₀, _ => by
    simp only [evalTreeAux_zero, QueryTree.bindOpt_leaf_none, QueryTree.outputProb_leaf,
      QueryTree.expectedTotalQueries_leaf, QueryTree.expectedQueryCount_leaf]
    exact ⟨fun b ↦ by
        have hne : (none : Option β) ≠ some b := (Option.some_ne_none b).symm
        simp only [hne, ↓reduceIte]
        exact ((s.bind k).evalTreeAux hist _).outputProb_nonneg hν (some b),
      ((s.bind k).evalTreeAux hist _).expectedTotalQueries_nonneg hν,
      ((s.bind k).evalTreeAux hist _).expectedQueryCount_nonneg hν q₀⟩
  | n₁ + 1, n₂, hist, q₀, hsp => by
    obtain ⟨_, ⟨q, hsq⟩, _⟩ := splitHist_append_inl s hist [] [] hist hsp
    rw [List.nil_append] at hsq
    have hstep_bind : (s.bind k).step hist = Sum.inl q := by simp [bind, hsp, hsq]
    have hs_eq : s.evalTreeAux hist (n₁ + 1) =
        QueryTree.node q
          (s.evalTreeAux (hist ++ [(q, false)]) n₁)
          (s.evalTreeAux (hist ++ [(q, true)]) n₁) := by
      rw [evalTreeAux_succ, hsq]
    have hbk_eq : (s.bind k).evalTreeAux hist (n₁ + 1 + n₂) =
        QueryTree.node q
          ((s.bind k).evalTreeAux (hist ++ [(q, false)]) (n₁ + n₂))
          ((s.bind k).evalTreeAux (hist ++ [(q, true)]) (n₁ + n₂)) := by
      rw [show n₁ + 1 + n₂ = (n₁ + n₂) + 1 by omega, evalTreeAux_succ, hstep_bind]
    rw [hs_eq, QueryTree.bindOpt_node, hbk_eq]
    have branch (r : Bool) :
        (∀ b : β,
          ((s.evalTreeAux (hist ++ [(q, r)]) n₁).bindOpt fun a ↦
              (k a).evalTree n₂).outputProb ν (some b) ≤
            ((s.bind k).evalTreeAux (hist ++ [(q, r)]) (n₁ + n₂)).outputProb ν (some b)) ∧
        ((s.evalTreeAux (hist ++ [(q, r)]) n₁).bindOpt fun a ↦
            (k a).evalTree n₂).expectedTotalQueries ν ≤
          ((s.bind k).evalTreeAux (hist ++ [(q, r)]) (n₁ + n₂)).expectedTotalQueries ν ∧
        ((s.evalTreeAux (hist ++ [(q, r)]) n₁).bindOpt fun a ↦
            (k a).evalTree n₂).expectedQueryCount ν q₀ ≤
          ((s.bind k).evalTreeAux (hist ++ [(q, r)]) (n₁ + n₂)).expectedQueryCount ν q₀ := by
      obtain ⟨_, _, happ⟩ := splitHist_append_inl s hist [(q, r)] [] hist hsp
      rw [List.nil_append] at happ
      cases hr' : s.step (hist ++ [(q, r)]) with
      | inl q' =>
        have hsp_r : s.splitHist [] (hist ++ [(q, r)]) = Sum.inl (hist ++ [(q, r)]) := by
          rw [happ]; simp [splitHist, hsq, hr']
        exact bind_lower_sandwich s k hν n₁ n₂ (hist ++ [(q, r)]) q₀ hsp_r
      | inr a =>
        have hsp_r : s.splitHist [] (hist ++ [(q, r)]) = Sum.inr (a, []) := by
          rw [happ]; simp [splitHist, hsq, hr']
        have hbk_r : (s.bind k).evalTreeAux (hist ++ [(q, r)]) (n₁ + n₂) =
            (k a).evalTree (n₁ + n₂) := by
          rw [evalTreeAux_bind_of_splitHist_inr s k a (n₁ + n₂) (hist ++ [(q, r)]) [] hsp_r,
            evalTree_def]
        cases n₁ with
        | zero =>
          simp only [evalTreeAux_zero, QueryTree.bindOpt_leaf_none, QueryTree.outputProb_leaf,
            QueryTree.expectedTotalQueries_leaf, QueryTree.expectedQueryCount_leaf]
          exact ⟨fun b ↦ by
              have hne : (none : Option β) ≠ some b := (Option.some_ne_none b).symm
              simp only [hne, ↓reduceIte]
              exact ((s.bind k).evalTreeAux _ _).outputProb_nonneg hν (some b),
            ((s.bind k).evalTreeAux _ _).expectedTotalQueries_nonneg hν,
            ((s.bind k).evalTreeAux _ _).expectedQueryCount_nonneg hν q₀⟩
        | succ m₁ =>
          rw [evalTreeAux_succ, hr', QueryTree.bindOpt_leaf_some, hbk_r]
          have hle_n : n₂ ≤ (m₁ + 1) + n₂ := by omega
          exact ⟨fun b ↦ (k a).evalTree_outputProb_mono hν b hle_n,
            (k a).evalTree_expectedTotalQueries_mono hν hle_n,
            (k a).evalTree_expectedQueryCount_mono hν q₀ hle_n⟩
    obtain ⟨hF_out, hF_tot, hF_cnt⟩ := branch false
    obtain ⟨hT_out, hT_tot, hT_cnt⟩ := branch true
    have h1ν : 0 ≤ 1 - ν q := sub_nonneg.mpr (hν q).right
    have h0ν : 0 ≤ ν q := (hν q).left
    refine ⟨fun b ↦ ?_, ?_, ?_⟩
    · simp only [QueryTree.outputProb_node]
      exact add_le_add (mul_le_mul_of_nonneg_left (hF_out b) h1ν)
        (mul_le_mul_of_nonneg_left (hT_out b) h0ν)
    · simp only [QueryTree.expectedTotalQueries_node]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hF_tot h1ν))
        (mul_le_mul_of_nonneg_left hT_tot h0ν)
    · simp only [QueryTree.expectedQueryCount_node]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hF_cnt h1ν))
        (mul_le_mul_of_nonneg_left hT_cnt h0ν)

private lemma bind_upper_sandwich [DecidableEq β] [DecidableEq Q]
    (s : SeqStrategy Q α) (k : α → SeqStrategy Q β) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) :
    ∀ (N : ℕ) (hist : List (Q × Bool)) (q₀ : Q),
      s.splitHist [] hist = Sum.inl hist →
        (∀ b : β,
          ((s.bind k).evalTreeAux hist N).outputProb ν (some b) ≤
            ((s.evalTreeAux hist N).bindOpt fun a ↦ (k a).evalTree N).outputProb ν (some b)) ∧
        ((s.bind k).evalTreeAux hist N).expectedTotalQueries ν ≤
          ((s.evalTreeAux hist N).bindOpt fun a ↦ (k a).evalTree N).expectedTotalQueries ν ∧
        ((s.bind k).evalTreeAux hist N).expectedQueryCount ν q₀ ≤
          ((s.evalTreeAux hist N).bindOpt fun a ↦ (k a).evalTree N).expectedQueryCount ν q₀
  | 0, hist, q₀, _ => by
    simp only [evalTreeAux_zero, QueryTree.bindOpt_leaf_none]
    exact ⟨fun _ ↦ le_rfl, le_rfl, le_rfl⟩
  | N + 1, hist, q₀, hsp => by
    obtain ⟨_, ⟨q, hsq⟩, _⟩ := splitHist_append_inl s hist [] [] hist hsp
    rw [List.nil_append] at hsq
    have hstep_bind : (s.bind k).step hist = Sum.inl q := by simp [bind, hsp, hsq]
    have hs_eq : s.evalTreeAux hist (N + 1) =
        QueryTree.node q
          (s.evalTreeAux (hist ++ [(q, false)]) N)
          (s.evalTreeAux (hist ++ [(q, true)]) N) := by
      rw [evalTreeAux_succ, hsq]
    have hbk_eq : (s.bind k).evalTreeAux hist (N + 1) =
        QueryTree.node q
          ((s.bind k).evalTreeAux (hist ++ [(q, false)]) N)
          ((s.bind k).evalTreeAux (hist ++ [(q, true)]) N) := by
      rw [evalTreeAux_succ, hstep_bind]
    rw [hs_eq, QueryTree.bindOpt_node, hbk_eq]
    have branch (r : Bool) :
        (∀ b : β,
          ((s.bind k).evalTreeAux (hist ++ [(q, r)]) N).outputProb ν (some b) ≤
            ((s.evalTreeAux (hist ++ [(q, r)]) N).bindOpt fun a ↦
                (k a).evalTree (N + 1)).outputProb ν (some b)) ∧
        ((s.bind k).evalTreeAux (hist ++ [(q, r)]) N).expectedTotalQueries ν ≤
          ((s.evalTreeAux (hist ++ [(q, r)]) N).bindOpt fun a ↦
              (k a).evalTree (N + 1)).expectedTotalQueries ν ∧
        ((s.bind k).evalTreeAux (hist ++ [(q, r)]) N).expectedQueryCount ν q₀ ≤
          ((s.evalTreeAux (hist ++ [(q, r)]) N).bindOpt fun a ↦
              (k a).evalTree (N + 1)).expectedQueryCount ν q₀ := by
      obtain ⟨_, _, happ⟩ := splitHist_append_inl s hist [(q, r)] [] hist hsp
      rw [List.nil_append] at happ
      cases hr' : s.step (hist ++ [(q, r)]) with
      | inl q' =>
        have hsp_r : s.splitHist [] (hist ++ [(q, r)]) = Sum.inl (hist ++ [(q, r)]) := by
          rw [happ]; simp [splitHist, hsq, hr']
        obtain ⟨ih_out, ih_tot, ih_cnt⟩ :=
          bind_upper_sandwich s k hν N (hist ++ [(q, r)]) q₀ hsp_r
        exact ⟨fun b ↦ (ih_out b).trans (QueryTree.bindOpt_outputProb_mono _ hν b fun a ↦
          (k a).evalTree_outputProb_mono hν b (Nat.le_succ N)),
          ih_tot.trans (QueryTree.bindOpt_expectedTotalQueries_mono _ hν fun a ↦
            (k a).evalTree_expectedTotalQueries_mono hν (Nat.le_succ N)),
          ih_cnt.trans (QueryTree.bindOpt_expectedQueryCount_mono _ hν q₀ fun a ↦
            (k a).evalTree_expectedQueryCount_mono hν q₀ (Nat.le_succ N))⟩
      | inr a =>
        have hsp_r : s.splitHist [] (hist ++ [(q, r)]) = Sum.inr (a, []) := by
          rw [happ]; simp [splitHist, hsq, hr']
        have hbk_r : (s.bind k).evalTreeAux (hist ++ [(q, r)]) N = (k a).evalTree N := by
          rw [evalTreeAux_bind_of_splitHist_inr s k a N (hist ++ [(q, r)]) [] hsp_r, evalTree_def]
        rw [hbk_r]
        cases N with
        | zero =>
          simp only [evalTreeAux_zero, QueryTree.bindOpt_leaf_none, evalTree_def,
            QueryTree.outputProb_leaf, QueryTree.expectedTotalQueries_leaf,
            QueryTree.expectedQueryCount_leaf]
          exact ⟨fun b ↦ by simp, le_rfl, le_rfl⟩
        | succ M =>
          rw [evalTreeAux_succ, hr', QueryTree.bindOpt_leaf_some]
          exact ⟨fun b ↦ (k a).evalTree_outputProb_mono hν b (Nat.le_succ _),
            (k a).evalTree_expectedTotalQueries_mono hν (Nat.le_succ _),
            (k a).evalTree_expectedQueryCount_mono hν q₀ (Nat.le_succ _)⟩
    obtain ⟨hF_out, hF_tot, hF_cnt⟩ := branch false
    obtain ⟨hT_out, hT_tot, hT_cnt⟩ := branch true
    have h1ν : 0 ≤ 1 - ν q := sub_nonneg.mpr (hν q).right
    have h0ν : 0 ≤ ν q := (hν q).left
    refine ⟨fun b ↦ ?_, ?_, ?_⟩
    · simp only [QueryTree.outputProb_node]
      exact add_le_add (mul_le_mul_of_nonneg_left (hF_out b) h1ν)
        (mul_le_mul_of_nonneg_left (hT_out b) h0ν)
    · simp only [QueryTree.expectedTotalQueries_node]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hF_tot h1ν))
        (mul_le_mul_of_nonneg_left hT_tot h0ν)
    · simp only [QueryTree.expectedQueryCount_node]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hF_cnt h1ν))
        (mul_le_mul_of_nonneg_left hT_cnt h0ν)

private lemma ennreal_iSup_of_monotone_add {f g : ℕ → ℝ≥0∞}
    (hf : Monotone f) (hg : Monotone g) :
    (⨆ n : ℕ, f n + g n) = (⨆ n : ℕ, f n) + ⨆ n : ℕ, g n := by
  refine le_antisymm (iSup_le fun n ↦ add_le_add (le_iSup f n) (le_iSup g n)) ?_
  rw [ENNReal.iSup_add]
  refine iSup_le fun n ↦ ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun m ↦ ?_
  exact le_trans (add_le_add (hf (le_max_left n m)) (hg (le_max_right n m)))
    (le_iSup (fun k ↦ f k + g k) (max n m))

private lemma ennreal_iSup_finset_sum {ι : Type*} (t : Finset ι)
    (f : ι → ℕ → ℝ≥0∞) (hf : ∀ i ∈ t, Monotone (f i)) :
    (⨆ n : ℕ, ∑ i ∈ t, f i n) = ∑ i ∈ t, ⨆ n : ℕ, f i n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, Monotone (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmono : Monotone (fun n ↦ ∑ i ∈ s, f i n) := fun _ _ h ↦
      Finset.sum_le_sum fun i hi ↦ hfs i hi h
    simp only [Finset.sum_insert ha]
    rw [ennreal_iSup_of_monotone_add (hf a (Finset.mem_insert_self a s)) hmono, ih hfs]

private lemma ennreal_iSup_sandwich [Fintype α] [DecidableEq α]
    (s : SeqStrategy Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (lhs base : ℕ → ℝ) (cont : α → ℕ → ℝ)
    (hbase_nn : ∀ n, 0 ≤ base n) (hbase_mono : Monotone base)
    (hcont_nn : ∀ a n, 0 ≤ cont a n) (hcont_mono : ∀ a, Monotone (cont a))
    (hup : ∀ N, lhs N ≤ base N + ∑ a : α, (s.evalTree N).outputProb ν (some a) * cont a N)
    (hlo : ∀ n₁ n₂,
      base n₁ + ∑ a : α, (s.evalTree n₁).outputProb ν (some a) * cont a n₂ ≤ lhs (n₁ + n₂)) :
    (⨆ n : ℕ, ENNReal.ofReal (lhs n)) =
      (⨆ n : ℕ, ENNReal.ofReal (base n)) +
        ∑ a : α, s.ennrealOutputProb ν a * ⨆ n : ℕ, ENNReal.ofReal (cont a n) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun N ↦ ?_
    calc ENNReal.ofReal (lhs N)
      _ ≤ ENNReal.ofReal
            (base N + ∑ a : α, (s.evalTree N).outputProb ν (some a) * cont a N) :=
          ENNReal.ofReal_le_ofReal (hup N)
      _ = ENNReal.ofReal (base N) +
            ∑ a : α, ENNReal.ofReal ((s.evalTree N).outputProb ν (some a)) *
              ENNReal.ofReal (cont a N) := by
          rw [ENNReal.ofReal_add (hbase_nn N)
            (Finset.sum_nonneg fun a _ ↦ mul_nonneg (QueryTree.outputProb_nonneg _ hν _)
              (hcont_nn a N)),
            ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ mul_nonneg
              (QueryTree.outputProb_nonneg _ hν _) (hcont_nn a N))]
          congr 1; refine Finset.sum_congr rfl fun a _ ↦
            ENNReal.ofReal_mul (QueryTree.outputProb_nonneg _ hν _)
      _ ≤ (⨆ n : ℕ, ENNReal.ofReal (base n)) +
            ∑ a : α, s.ennrealOutputProb ν a * ⨆ n : ℕ, ENNReal.ofReal (cont a n) := by
          refine add_le_add (le_iSup (fun n ↦ ENNReal.ofReal (base n)) N)
            (Finset.sum_le_sum fun a _ ↦ mul_le_mul' ?_ ?_)
          · rw [ennrealOutputProb_def]
            exact le_iSup (fun n ↦ ENNReal.ofReal ((s.evalTree n).outputProb ν (some a))) N
          · exact le_iSup (fun n ↦ ENNReal.ofReal (cont a n)) N
  · have hstep1 : ∀ n₁ : ℕ,
        ENNReal.ofReal (base n₁) +
            ∑ a : α, ENNReal.ofReal ((s.evalTree n₁).outputProb ν (some a)) *
              (⨆ n : ℕ, ENNReal.ofReal (cont a n)) ≤ ⨆ n : ℕ, ENNReal.ofReal (lhs n) := by
      intro n₁
      have hstep2 : ∀ n₂ : ℕ,
          ENNReal.ofReal (base n₁) +
              ∑ a : α, ENNReal.ofReal ((s.evalTree n₁).outputProb ν (some a)) *
                ENNReal.ofReal (cont a n₂) ≤ ⨆ n : ℕ, ENNReal.ofReal (lhs n) := by
        intro n₂
        calc ENNReal.ofReal (base n₁) +
              ∑ a : α, ENNReal.ofReal ((s.evalTree n₁).outputProb ν (some a)) *
                ENNReal.ofReal (cont a n₂)
          _ = ENNReal.ofReal
                (base n₁ + ∑ a : α, (s.evalTree n₁).outputProb ν (some a) * cont a n₂) := by
              rw [ENNReal.ofReal_add (hbase_nn n₁)
                (Finset.sum_nonneg fun a _ ↦ mul_nonneg (QueryTree.outputProb_nonneg _ hν _)
                  (hcont_nn a n₂)),
                ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ mul_nonneg
                  (QueryTree.outputProb_nonneg _ hν _) (hcont_nn a n₂))]
              congr 1; refine Finset.sum_congr rfl fun a _ ↦
                (ENNReal.ofReal_mul (QueryTree.outputProb_nonneg _ hν _)).symm
          _ ≤ ENNReal.ofReal (lhs (n₁ + n₂)) := ENNReal.ofReal_le_ofReal (hlo n₁ n₂)
          _ ≤ ⨆ n : ℕ, ENNReal.ofReal (lhs n) := le_iSup (fun n ↦ ENNReal.ofReal (lhs n)) _
      have hsup2 :
          (⨆ n₂ : ℕ, ENNReal.ofReal (base n₁) +
            ∑ a : α, ENNReal.ofReal ((s.evalTree n₁).outputProb ν (some a)) *
              ENNReal.ofReal (cont a n₂)) ≤ ⨆ n : ℕ, ENNReal.ofReal (lhs n) := iSup_le hstep2
      have heq2 :
          (⨆ n₂ : ℕ, ENNReal.ofReal (base n₁) +
            ∑ a : α, ENNReal.ofReal ((s.evalTree n₁).outputProb ν (some a)) *
              ENNReal.ofReal (cont a n₂)) =
          ENNReal.ofReal (base n₁) +
            ∑ a : α, ENNReal.ofReal ((s.evalTree n₁).outputProb ν (some a)) *
              (⨆ n : ℕ, ENNReal.ofReal (cont a n)) := by
        rw [← ENNReal.add_iSup]
        congr 1
        rw [ennreal_iSup_finset_sum Finset.univ
          (fun a n ↦ ENNReal.ofReal ((s.evalTree n₁).outputProb ν (some a)) *
            ENNReal.ofReal (cont a n))
          (fun a _ _ _ h ↦ mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hcont_mono a h)))]
        refine Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.mul_iSup]
      rwa [heq2] at hsup2
    have hsup1 :
        (⨆ n₁ : ℕ, ENNReal.ofReal (base n₁) +
          ∑ a : α, ENNReal.ofReal ((s.evalTree n₁).outputProb ν (some a)) *
            (⨆ n : ℕ, ENNReal.ofReal (cont a n))) ≤ ⨆ n : ℕ, ENNReal.ofReal (lhs n) :=
      iSup_le hstep1
    have heq1 :
        (⨆ n₁ : ℕ, ENNReal.ofReal (base n₁) +
          ∑ a : α, ENNReal.ofReal ((s.evalTree n₁).outputProb ν (some a)) *
            (⨆ n : ℕ, ENNReal.ofReal (cont a n))) =
        (⨆ n : ℕ, ENNReal.ofReal (base n)) +
          ∑ a : α, s.ennrealOutputProb ν a * (⨆ n : ℕ, ENNReal.ofReal (cont a n)) := by
      rw [ennreal_iSup_of_monotone_add
        (f := fun n ↦ ENNReal.ofReal (base n))
        (g := fun n ↦ ∑ a : α, ENNReal.ofReal ((s.evalTree n).outputProb ν (some a)) *
          (⨆ k : ℕ, ENNReal.ofReal (cont a k)))
        (fun _ _ h ↦ ENNReal.ofReal_le_ofReal (hbase_mono h))
        (fun _ _ h ↦ Finset.sum_le_sum fun a _ ↦
          mul_le_mul' (ENNReal.ofReal_le_ofReal (s.evalTree_outputProb_mono hν a h)) le_rfl)]
      congr 1
      rw [ennreal_iSup_finset_sum Finset.univ
        (fun a n ↦ ENNReal.ofReal ((s.evalTree n).outputProb ν (some a)) *
          (⨆ k : ℕ, ENNReal.ofReal (cont a k)))
        (fun a _ _ _ h ↦
          mul_le_mul' (ENNReal.ofReal_le_ofReal (s.evalTree_outputProb_mono hν a h)) le_rfl)]
      refine Finset.sum_congr rfl fun a _ ↦ by rw [← ENNReal.iSup_mul, ← ennrealOutputProb_def]
    rwa [heq1] at hsup1

private lemma ennrealOutputProb_of_step_inr [DecidableEq α] (s : SeqStrategy Q α)
    {a₀ : α} (h0 : s.step [] = Sum.inr a₀) (ν : Q → ℝ) (a : α) :
    s.ennrealOutputProb ν a = if a = a₀ then 1 else 0 := by
  rw [ennrealOutputProb_def]
  have hterm : ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal ((s.evalTree n).outputProb ν (some a)) = if a = a₀ then 1 else 0 :=
    fun n hn ↦ by
      cases n with
      | zero => omega
      | succ m =>
        rw [evalTree_def, evalTreeAux_succ, h0, QueryTree.outputProb_leaf]
        split_ifs with h <;> simp_all [eq_comm]
  refine le_antisymm (iSup_le fun n ↦ ?_) ?_
  · cases n with
    | zero => simp [evalTree_def]
    | succ m => exact (hterm (m + 1) (by omega)).le
  · exact le_trans (hterm 1 le_rfl).symm.le
      (le_iSup (fun n ↦ ENNReal.ofReal ((s.evalTree n).outputProb ν (some a))) 1)

/-- Exact output-distribution composition law for `SeqStrategy.bind`. -/
theorem ennrealOutputProb_bind [Fintype α] [DecidableEq α] [DecidableEq β]
    (s : SeqStrategy Q α) (k : α → SeqStrategy Q β) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (b : β) :
    (s.bind k).ennrealOutputProb ν b =
      ∑ a : α, s.ennrealOutputProb ν a * (k a).ennrealOutputProb ν b := by
  classical
  cases h0 : s.step [] with
  | inr a₀ =>
    have hsp0 : s.splitHist [] [] = Sum.inr (a₀, []) := by simp [splitHist, h0]
    have hbk : ∀ n : ℕ, (s.bind k).evalTree n = (k a₀).evalTree n := fun n ↦ by
      simpa [evalTree_def] using evalTreeAux_bind_of_splitHist_inr s k a₀ n [] [] hsp0
    have hsb : (s.bind k).ennrealOutputProb ν b = (k a₀).ennrealOutputProb ν b := by
      rw [ennrealOutputProb_def, ennrealOutputProb_def]; simp_rw [hbk]
    simp [hsb, ennrealOutputProb_of_step_inr s h0 ν]
  | inl q₀ =>
    have hsp0 : s.splitHist [] [] = Sum.inl [] := by simp [splitHist, h0]
    have h := ennreal_iSup_sandwich s hν
      (fun n ↦ ((s.bind k).evalTree n).outputProb ν (some b)) (fun _ ↦ 0)
      (fun a n ↦ ((k a).evalTree n).outputProb ν (some b))
      (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
      (fun a n ↦ ((k a).evalTree n).outputProb_nonneg hν (some b))
      (fun a ↦ (k a).evalTree_outputProb_mono hν b)
      (fun N ↦ by
        obtain ⟨hup, _, _⟩ := bind_upper_sandwich s k hν N [] q₀ hsp0
        have hupb := hup b
        rw [← evalTree_def, ← evalTree_def, QueryTree.bindOpt_outputProb] at hupb
        simpa using hupb)
      (fun n₁ n₂ ↦ by
        obtain ⟨hlo, _, _⟩ := bind_lower_sandwich s k hν n₁ n₂ [] q₀ hsp0
        have hlob := hlo b
        rw [← evalTree_def, ← evalTree_def, QueryTree.bindOpt_outputProb] at hlob
        simpa using hlob)
    simpa [ennrealOutputProb_def] using h

/-- Real-valued output-distribution composition law for `SeqStrategy.bind`. -/
theorem outputProb_bind [Fintype α] [DecidableEq α] [DecidableEq β]
    (s : SeqStrategy Q α) (k : α → SeqStrategy Q β) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (b : β) :
    (s.bind k).outputProb ν b =
      ∑ a : α, s.outputProb ν a * (k a).outputProb ν b := by
  rw [outputProb_def, ennrealOutputProb_bind s k hν b,
    ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (s.ennrealOutputProb_ne_top hν a)
      ((k a).ennrealOutputProb_ne_top hν b))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, outputProb_def, outputProb_def]

/-- Exact expected total queries composition law for `SeqStrategy.bind` in `ℝ≥0∞`. -/
theorem ennrealExpectedTotalQueries_bind [Fintype α] [DecidableEq α]
    (s : SeqStrategy Q α) (k : α → SeqStrategy Q β) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) :
    (s.bind k).ennrealExpectedTotalQueries ν =
      s.ennrealExpectedTotalQueries ν +
        ∑ a : α, s.ennrealOutputProb ν a * (k a).ennrealExpectedTotalQueries ν := by
  classical
  cases h0 : s.step [] with
  | inr a₀ =>
    have hsp0 : s.splitHist [] [] = Sum.inr (a₀, []) := by simp [splitHist, h0]
    have hbk : ∀ n : ℕ, (s.bind k).evalTree n = (k a₀).evalTree n := fun n ↦ by
      simpa [evalTree_def] using evalTreeAux_bind_of_splitHist_inr s k a₀ n [] [] hsp0
    have hsb : (s.bind k).ennrealExpectedTotalQueries ν = (k a₀).ennrealExpectedTotalQueries ν := by
      rw [ennrealExpectedTotalQueries_def, ennrealExpectedTotalQueries_def]; simp_rw [hbk]
    have hsz : s.ennrealExpectedTotalQueries ν = 0 := by
      rw [ennrealExpectedTotalQueries_def]
      refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
      cases n with
      | zero => simp [evalTree_def]
      | succ m => simp [evalTree_def, evalTreeAux_succ, h0]
    simp [hsb, hsz, ennrealOutputProb_of_step_inr s h0 ν]
  | inl q₀ =>
    have hsp0 : s.splitHist [] [] = Sum.inl [] := by simp [splitHist, h0]
    have h := ennreal_iSup_sandwich s hν
      (fun n ↦ ((s.bind k).evalTree n).expectedTotalQueries ν)
      (fun n ↦ (s.evalTree n).expectedTotalQueries ν)
      (fun a n ↦ ((k a).evalTree n).expectedTotalQueries ν)
      (fun n ↦ (s.evalTree n).expectedTotalQueries_nonneg hν)
      (s.evalTree_expectedTotalQueries_mono hν)
      (fun a n ↦ ((k a).evalTree n).expectedTotalQueries_nonneg hν)
      (fun a ↦ (k a).evalTree_expectedTotalQueries_mono hν)
      (fun N ↦ by
        obtain ⟨_, hup, _⟩ := bind_upper_sandwich s k hν N [] q₀ hsp0
        rwa [← evalTree_def, ← evalTree_def, QueryTree.bindOpt_expectedTotalQueries] at hup)
      (fun n₁ n₂ ↦ by
        obtain ⟨_, hlo, _⟩ := bind_lower_sandwich s k hν n₁ n₂ [] q₀ hsp0
        rwa [← evalTree_def, ← evalTree_def, QueryTree.bindOpt_expectedTotalQueries] at hlo)
    simpa [ennrealExpectedTotalQueries_def] using h

/-- Real-valued expected total queries composition law for `SeqStrategy.bind` when finite. -/
theorem expectedTotalQueries_bind [Fintype α] [DecidableEq α]
    (s : SeqStrategy Q α) (k : α → SeqStrategy Q β) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (hs_fin : s.ennrealExpectedTotalQueries ν ≠ ⊤)
    (hk_fin : ∀ a : α, (k a).ennrealExpectedTotalQueries ν ≠ ⊤) :
    (s.bind k).ennrealExpectedTotalQueries ν ≠ ⊤ ∧
    (s.bind k).expectedTotalQueries ν =
      s.expectedTotalQueries ν +
        ∑ a : α, s.outputProb ν a * (k a).expectedTotalQueries ν := by
  have hterm_fin : ∀ a ∈ (Finset.univ : Finset α),
      s.ennrealOutputProb ν a * (k a).ennrealExpectedTotalQueries ν ≠ ⊤ := fun a _ ↦
    ENNReal.mul_ne_top (s.ennrealOutputProb_ne_top hν a) (hk_fin a)
  have hsum_fin : (∑ a : α, s.ennrealOutputProb ν a * (k a).ennrealExpectedTotalQueries ν) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hterm_fin
  have htot_fin : (s.bind k).ennrealExpectedTotalQueries ν ≠ ⊤ := by
    rw [ennrealExpectedTotalQueries_bind s k hν]
    exact ENNReal.add_ne_top.mpr ⟨hs_fin, hsum_fin⟩
  refine ⟨htot_fin, ?_⟩
  rw [expectedTotalQueries_def, expectedTotalQueries_def, ennrealExpectedTotalQueries_bind s k hν,
    ENNReal.toReal_add hs_fin hsum_fin, ENNReal.toReal_sum hterm_fin]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, outputProb_def, expectedTotalQueries_def]

/-- Exact per-query expected count composition law for `SeqStrategy.bind` in `ℝ≥0∞`. -/
theorem ennrealExpectedQueryCount_bind [Fintype α] [DecidableEq α] [DecidableEq Q]
    (s : SeqStrategy Q α) (k : α → SeqStrategy Q β) {ν : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (q : Q) :
    (s.bind k).ennrealExpectedQueryCount ν q =
      s.ennrealExpectedQueryCount ν q +
        ∑ a : α, s.ennrealOutputProb ν a * (k a).ennrealExpectedQueryCount ν q := by
  classical
  cases h0 : s.step [] with
  | inr a₀ =>
    have hsp0 : s.splitHist [] [] = Sum.inr (a₀, []) := by simp [splitHist, h0]
    have hbk : ∀ n : ℕ, (s.bind k).evalTree n = (k a₀).evalTree n := fun n ↦ by
      simpa [evalTree_def] using evalTreeAux_bind_of_splitHist_inr s k a₀ n [] [] hsp0
    have hsb : (s.bind k).ennrealExpectedQueryCount ν q = (k a₀).ennrealExpectedQueryCount ν q := by
      rw [ennrealExpectedQueryCount_def, ennrealExpectedQueryCount_def]; simp_rw [hbk]
    have hsz : s.ennrealExpectedQueryCount ν q = 0 := by
      rw [ennrealExpectedQueryCount_def]
      refine le_antisymm (iSup_le fun n ↦ ?_) bot_le
      cases n with
      | zero => simp [evalTree_def]
      | succ m => simp [evalTree_def, evalTreeAux_succ, h0]
    simp [hsb, hsz, ennrealOutputProb_of_step_inr s h0 ν]
  | inl q₀ =>
    have hsp0 : s.splitHist [] [] = Sum.inl [] := by simp [splitHist, h0]
    have h := ennreal_iSup_sandwich s hν
      (fun n ↦ ((s.bind k).evalTree n).expectedQueryCount ν q)
      (fun n ↦ (s.evalTree n).expectedQueryCount ν q)
      (fun a n ↦ ((k a).evalTree n).expectedQueryCount ν q)
      (fun n ↦ (s.evalTree n).expectedQueryCount_nonneg hν q)
      (s.evalTree_expectedQueryCount_mono hν q)
      (fun a n ↦ ((k a).evalTree n).expectedQueryCount_nonneg hν q)
      (fun a ↦ (k a).evalTree_expectedQueryCount_mono hν q)
      (fun N ↦ by
        obtain ⟨_, _, hup⟩ := bind_upper_sandwich s k hν N [] q hsp0
        rwa [← evalTree_def, ← evalTree_def, QueryTree.bindOpt_expectedQueryCount] at hup)
      (fun n₁ n₂ ↦ by
        obtain ⟨_, _, hlo⟩ := bind_lower_sandwich s k hν n₁ n₂ [] q hsp0
        rwa [← evalTree_def, ← evalTree_def, QueryTree.bindOpt_expectedQueryCount] at hlo)
    simpa [ennrealExpectedQueryCount_def] using h

/-- Total output probability mass across `[Fintype α]` is at most `1`. -/
theorem sum_ennrealOutputProb_le_one [Fintype α] [DecidableEq α] (s : SeqStrategy Q α)
    {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) :
    ∑ a : α, s.ennrealOutputProb ν a ≤ 1 := by
  have heq : (∑ a : α, s.ennrealOutputProb ν a) =
      ⨆ n : ℕ, ∑ a : α, ENNReal.ofReal ((s.evalTree n).outputProb ν (some a)) := by
    simp_rw [ennrealOutputProb_def]
    exact (ennreal_iSup_finset_sum Finset.univ _ (fun a _ _ _ h ↦
      ENNReal.ofReal_le_ofReal (s.evalTree_outputProb_mono hν a h))).symm
  rw [heq]
  refine iSup_le fun n ↦ ?_
  have hsum : ∑ a : α, (s.evalTree n).outputProb ν (some a) ≤ 1 := by
    have htot := (s.evalTree n).outputProb_none_add_sum_some ν
    have hnone := (s.evalTree n).outputProb_nonneg hν none
    linarith
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ (s.evalTree n).outputProb_nonneg hν (some a))]
  simpa using ENNReal.ofReal_le_ofReal hsum

/-- Total output probability mass equals `1` whenever non-termination probability converges to
`0`. -/
theorem sum_ennrealOutputProb_eq_one_of_tendsto_none [Fintype α] [DecidableEq α]
    (s : SeqStrategy Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (hnone : Tendsto (fun n : ℕ ↦ (s.evalTree n).outputProb ν none) atTop (nhds 0)) :
    ∑ a : α, s.ennrealOutputProb ν a = 1 := by
  refine le_antisymm (s.sum_ennrealOutputProb_le_one hν) ?_
  have heq : (∑ a : α, s.ennrealOutputProb ν a) =
      ⨆ n : ℕ, ENNReal.ofReal (1 - (s.evalTree n).outputProb ν none) := by
    simp_rw [ennrealOutputProb_def]
    rw [← ennreal_iSup_finset_sum Finset.univ _ (fun a _ _ _ h ↦
      ENNReal.ofReal_le_ofReal (s.evalTree_outputProb_mono hν a h))]
    congr 1; ext n
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ (s.evalTree n).outputProb_nonneg hν (some a))]
    congr 1
    linarith [(s.evalTree n).outputProb_none_add_sum_some ν]
  rw [heq]
  have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - (s.evalTree n).outputProb ν none))
      atTop (nhds 1) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub hnone)
  exact le_of_tendsto ht (Eventually.of_forall fun n ↦
    le_iSup (fun k ↦ ENNReal.ofReal (1 - (s.evalTree k).outputProb ν none)) n)

/-- Executes `m` independent sequential strategies `f 0, ..., f (m - 1)` in sequence and
returns the vector of outputs `Fin m → α`. -/
def seqFinM : (m : ℕ) → (Fin m → SeqStrategy Q α) → SeqStrategy Q (Fin m → α)
  | 0, _ => pure Fin.elim0
  | m + 1, f => (f 0).bind fun a₀ ↦ (seqFinM m (f ∘ Fin.succ)).bind fun y ↦ pure (Fin.cons a₀ y)

/-- Exact product formula for the output distribution of `seqFinM`. -/
theorem ennrealOutputProb_seqFinM [Finite α] [DecidableEq α] :
    ∀ (m : ℕ) (f : Fin m → SeqStrategy Q α) {ν : Q → ℝ} (_hν : ∀ q, ν q ∈ Set.Icc 0 1)
      (y : Fin m → α),
      (seqFinM m f).ennrealOutputProb ν y = ∏ i : Fin m, (f i).ennrealOutputProb ν (y i)
  | 0, f, _, _, y => by
    have hy : Fin.elim0 = y := Subsingleton.elim _ _
    simp [seqFinM, ennrealOutputProb_pure, hy]
  | m + 1, f, ν, hν, y => by
    let _ : Fintype α := Fintype.ofFinite α
    have ih := ennrealOutputProb_seqFinM m (f ∘ Fin.succ) hν (Fin.tail y)
    dsimp only [seqFinM]
    rw [ennrealOutputProb_bind (f 0) _ hν]
    have hinner : ∀ a₀ : α,
        ((seqFinM m (f ∘ Fin.succ)).bind fun y' ↦ pure (Fin.cons a₀ y')).ennrealOutputProb ν y =
          if a₀ = y 0 then (seqFinM m (f ∘ Fin.succ)).ennrealOutputProb ν (Fin.tail y) else 0 := by
      intro a₀
      rw [ennrealOutputProb_bind _ _ hν]
      simp_rw [ennrealOutputProb_pure]
      by_cases ha : a₀ = y 0
      · subst ha
        simp only [↓reduceIte]
        have heq_y' : ∀ y' : Fin m → α,
            (Fin.cons (y 0) y' = y) ↔ y' = Fin.tail y := fun y' ↦ by
          constructor
          · intro h; ext i; exact congrFun h i.succ
          · intro h; subst h; exact Fin.cons_self_tail y
        rw [Finset.sum_eq_single (Fin.tail y)]
        · simp [Fin.cons_self_tail]
        · intro y' _ hy'
          have hne : Fin.cons (y 0) y' ≠ y := fun h ↦ hy' ((heq_y' y').mp h)
          simp [hne]
        · simp
      · simp only [ha, ↓reduceIte]
        refine Finset.sum_eq_zero fun y' _ ↦ ?_
        have hne : Fin.cons a₀ y' ≠ y := fun h ↦ ha (by simpa using congrFun h 0)
        simp [hne]
    simp_rw [hinner]
    rw [Finset.sum_eq_single (y 0)]
    · simp only [↓reduceIte]
      rw [ih, Fin.prod_univ_succ]
      rfl
    · intro a _ ha; simp [ha]
    · simp

/-- Real-valued product formula for the output distribution of `seqFinM`. -/
theorem outputProb_seqFinM [Finite α] [DecidableEq α]
    (m : ℕ) (f : Fin m → SeqStrategy Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (y : Fin m → α) :
    (seqFinM m f).outputProb ν y = ∏ i : Fin m, (f i).outputProb ν (y i) := by
  simp_rw [outputProb_def]
  rw [ennrealOutputProb_seqFinM m f hν y, ENNReal.toReal_prod]

/-- Expected total queries upper bound for `seqFinM` by summing per-coordinate expectations. -/
theorem ennrealExpectedTotalQueries_seqFinM_le [Finite α] :
    ∀ (m : ℕ) (f : Fin m → SeqStrategy Q α) {ν : Q → ℝ} (_hν : ∀ q, ν q ∈ Set.Icc 0 1),
      (seqFinM m f).ennrealExpectedTotalQueries ν ≤
        ∑ i : Fin m, (f i).ennrealExpectedTotalQueries ν
  | 0, _, _, _ => by simp [seqFinM, ennrealExpectedTotalQueries_pure]
  | m + 1, f, ν, hν => by
    let _ : Fintype α := Fintype.ofFinite α
    classical
    have ih := ennrealExpectedTotalQueries_seqFinM_le m (f ∘ Fin.succ) hν
    dsimp only [seqFinM]
    rw [ennrealExpectedTotalQueries_bind (f 0) _ hν]
    have hinner : ∀ a₀ : α,
        ((seqFinM m (f ∘ Fin.succ)).bind fun y : Fin m → α ↦
            (pure (Fin.cons a₀ y) : SeqStrategy Q (Fin (m + 1) → α))).ennrealExpectedTotalQueries
            ν = (seqFinM m (f ∘ Fin.succ)).ennrealExpectedTotalQueries ν := fun a₀ ↦ by
      rw [ennrealExpectedTotalQueries_bind _ _ hν]
      simp [ennrealExpectedTotalQueries_pure]
    simp_rw [hinner, ← Finset.sum_mul]
    rw [Fin.sum_univ_succ]
    exact add_le_add le_rfl (le_trans (mul_le_of_le_one_left bot_le
      ((f 0).sum_ennrealOutputProb_le_one hν)) ih)

/-- Real-valued expected total queries upper bound for `seqFinM` when each step has finite
expected queries. -/
theorem expectedTotalQueries_seqFinM_le [Finite α]
    (m : ℕ) (f : Fin m → SeqStrategy Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (hfin : ∀ i : Fin m, (f i).ennrealExpectedTotalQueries ν ≠ ⊤) :
    (seqFinM m f).ennrealExpectedTotalQueries ν ≠ ⊤ ∧
    (seqFinM m f).expectedTotalQueries ν ≤ ∑ i : Fin m, (f i).expectedTotalQueries ν := by
  have hle := ennrealExpectedTotalQueries_seqFinM_le m f hν
  have hsum_fin : (∑ i : Fin m, (f i).ennrealExpectedTotalQueries ν) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ hfin i
  have hseq_fin : (seqFinM m f).ennrealExpectedTotalQueries ν ≠ ⊤ :=
    (hle.trans_lt (lt_top_iff_ne_top.mpr hsum_fin)).ne
  refine ⟨hseq_fin, ?_⟩
  simp_rw [expectedTotalQueries_def]
  rw [← ENNReal.toReal_sum fun i _ ↦ hfin i]
  exact ENNReal.toReal_mono hsum_fin hle

end SeqStrategy

end Papers.arxiv_2309_03986
