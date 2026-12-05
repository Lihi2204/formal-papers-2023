module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqi Wang, Gregory Gutin, Yaping Mao,
   Donglei Du, Xiaoyan Zhang, "Streaming Algorithms for the $k$-Submodular Cover Problem",
   arXiv:2312.03593, https://arxiv.org/abs/2312.03593. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Papers.arxiv_2312_03593.Preliminaries
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: Streaming Algorithm with Known Guess of Optimal Value (Algorithm 1)

This module formalizes Section 3 of `arXiv:2312.03593` (`main.tex`,
lines 361–601):

* **Algorithm 1** (`AL1`, lines 386–411) instantiated as a deterministic one-pass streaming
  algorithm `Cslib.Streaming.Algorithm` (`alg1Streaming`) together with a `Cslib.FreeM`
  value-oracle query implementation (`alg1StepQueryWithSingleton`, `alg1StepQuery`).
* **Lemma 2** (`lem2`, lines 435–458): performance guarantee when the output contains a `big`
  element (`lemma2_monotone`, `lemma2_nonmonotone`).
* **Lemma 3** (`lem3`, lines 473–485; citing Pham et al. 2022a): greedy override bound
  `g v - g v^m ≤ g x` (monotone) and `g v - g v^m ≤ 2 * g x` (non-monotone, `k ≥ 2`), proved
  unconditionally under standard Lean axioms (`lemma3_monotone`, `lemma3_nonmonotone`), plus a
  `k = 1` non-monotone sharpness witness (`lemma3_nonmonotone_k1_counterexample`).
* **Lemma 4** (`lem4`, lines 514–585): utility lower bound when `X` contains no `big` element
  (`lemma4_monotone`, `lemma4_nonmonotone`), together with the prefix-skipped suffix lemma
  `alg1_suffix_utility_ge` reused in Section 5 (Theorem 3).
* **Theorem 1** (`thm1`, lines 587–600): full cost and utility guarantee of Algorithm 1
  (`theorem1_monotone`, `theorem1_nonmonotone`).
-/

public section

namespace Papers.arxiv_2312_03593

universe u

/-! ## Parameters and Algorithm 1 (`AL1`) -/

section Alg1Def

variable {α : Type u} {k : ℕ}

/-- Denominator `r`: `2` in the monotone case, `3` in the non-monotone case. -/
@[expose] def alg1RatioDenom (isMonotone : Bool) : ℝ :=
  if isMonotone then 2 else 3

@[simp]
theorem alg1RatioDenom_true : alg1RatioDenom true = 2 := rfl

@[simp]
theorem alg1RatioDenom_false : alg1RatioDenom false = 3 := rfl

/-- The denominator `r ∈ {2, 3}` is always at least `1`. -/
theorem one_le_alg1RatioDenom (isMonotone : Bool) : 1 ≤ alg1RatioDenom isMonotone := by
  cases isMonotone <;> norm_num

/-- Cost multiplier `(3 - ε) / (2 * ε)` (monotone) or `(4 - ε) / (3 * ε)` (non-monotone). -/
@[expose] noncomputable def alg1CostFactor (isMonotone : Bool) (ε : ℝ) : ℝ :=
  if isMonotone then (3 - ε) / (2 * ε) else (4 - ε) / (3 * ε)

@[simp]
theorem alg1CostFactor_true (ε : ℝ) : alg1CostFactor true ε = (3 - ε) / (2 * ε) := rfl

@[simp]
theorem alg1CostFactor_false (ε : ℝ) : alg1CostFactor false ε = (4 - ε) / (3 * ε) := rfl

/-- Threshold `θ = ε * τ / wBar` (`main.tex`, line 392). -/
@[expose] noncomputable def alg1Threshold (τ wBar ε : ℝ) : ℝ :=
  ε * τ / wBar

/-- Cost upper bound `A` (`main.tex`, line 393). -/
@[expose] noncomputable def alg1CostBound (isMonotone : Bool) (wBar ε : ℝ) : ℝ :=
  alg1CostFactor isMonotone ε * wBar

/-- Key identity `θ * A - τ = (1 - ε) * τ / r`. -/
theorem alg1Threshold_mul_costBound_sub (isMonotone : Bool) {τ wBar ε : ℝ}
    (hwBar : wBar ≠ 0) (hε : ε ≠ 0) :
    alg1Threshold τ wBar ε * alg1CostBound isMonotone wBar ε - τ =
      (1 - ε) * τ / alg1RatioDenom isMonotone := by
  cases isMonotone <;>
    simp only [alg1Threshold, alg1CostBound, alg1CostFactor, alg1RatioDenom,
      Bool.false_eq_true, ↓reduceIte] <;>
    field_simp <;> ring

/-- For `ε ∈ (0, 1]`, the cost factor is at least `1`, so `wBar ≤ A`. -/
theorem one_le_alg1CostFactor (isMonotone : Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ alg1CostFactor isMonotone ε := by
  cases isMonotone <;>
    simp only [alg1CostFactor, Bool.false_eq_true, ↓reduceIte]
  · rw [one_le_div (by positivity)]; linarith
  · rw [one_le_div (by positivity)]; linarith

/-- For `ε ∈ (0, 1]` and `0 ≤ wBar`, `wBar ≤ alg1CostBound isMonotone wBar ε`. -/
theorem le_alg1CostBound (isMonotone : Bool) {wBar ε : ℝ} (hwBar : 0 ≤ wBar)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    wBar ≤ alg1CostBound isMonotone wBar ε := by
  dsimp only [alg1CostBound]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (one_le_alg1CostFactor isMonotone hε0 hε1) hwBar

/-- An element `x` is **big** (`main.tex`, line 424) if `w(x) ≤ A` and
`max_{i ∈ [k]} g((x, i)) ≥ τ`. -/
@[expose] def IsBig [DecidableEq α] (g : KSet α k → ℝ) (w : α → ℝ) (τ A : ℝ) (x : α) : Prop :=
  w x ≤ A ∧ ∃ i : Fin k, τ ≤ g (KSet.single x i)

/-- `IsBig` holds iff `w x ≤ A` and the maximizing singleton coordinate achieves at least `τ`. -/
theorem isBig_iff_argmax [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ) (w : α → ℝ)
    (τ A : ℝ) (x : α) :
    IsBig g w τ A x ↔
      w x ≤ A ∧ τ ≤ g (KSet.single x (argmaxFin hk (fun i ↦ g (KSet.single x i)))) := by
  constructor
  · rintro ⟨hw, i, hi⟩
    exact ⟨hw, hi.trans (le_argmaxFin hk (fun j ↦ g (KSet.single x j)) i)⟩
  · rintro ⟨hw, hmax⟩
    exact ⟨hw, argmaxFin hk (fun j ↦ g (KSet.single x j)), hmax⟩

/-- One-element transition of Algorithm 1 (`AL1`, `main.tex`, lines 394–406). -/
noncomputable def alg1Step [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ wBar ε : ℝ) (isMonotone : Bool) (s : KSet α k) (x : α) : KSet α k := by
  classical
  let A := alg1CostBound isMonotone wBar ε
  let θ := alg1Threshold τ wBar ε
  let i₁ := argmaxFin hk (fun i ↦ g (KSet.single x i))
  exact if w x ≤ A ∧ τ ≤ g (KSet.single x i₁) then
    KSet.single x i₁
  else
    let i₂ := argmaxFin hk (fun i ↦ g (s.insert x i))
    if θ ≤ marginalGain g s x i₂ / w x ∧ s.weight w + w x ≤ A then
      s.insert x i₂
    else
      s

/-- Algorithm 1 (`AL1`, `main.tex`, lines 386–411) as a deterministic one-pass streaming algorithm
`Cslib.Streaming.Algorithm`. -/
noncomputable def alg1Streaming [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ wBar ε : ℝ) (isMonotone : Bool) :
    Cslib.Streaming.Algorithm (KSet α k) α (KSet α k) where
  init := ⊥
  update := alg1Step hk g w τ wBar ε isMonotone
  output := id

@[simp]
theorem alg1Streaming_init [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ wBar ε : ℝ) (isMonotone : Bool) :
    (alg1Streaming hk g w τ wBar ε isMonotone).init = ⊥ := by rfl

@[simp]
theorem alg1Streaming_update [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ wBar ε : ℝ) (isMonotone : Bool) :
    (alg1Streaming hk g w τ wBar ε isMonotone).update =
      alg1Step hk g w τ wBar ε isMonotone := by rfl

@[simp]
theorem alg1Streaming_output [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ wBar ε : ℝ) (isMonotone : Bool) :
    (alg1Streaming hk g w τ wBar ε isMonotone).output = id := by rfl

end Alg1Def

/-! ## `Cslib.FreeM` query implementation of Algorithm 1 -/

section Alg1Query

variable {α : Type} {k : ℕ}

private noncomputable def propBool (P : Prop) : Bool := by
  classical
  exact decide P

private theorem propBool_eq_true (P : Prop) : propBool P = true ↔ P := by
  classical
  simp only [propBool, decide_eq_true_eq]

/-- Query-monad one-element transition of Algorithm 1 given a pre-queried singleton optimum
`(i₁, v₁) = (argmax_i g((x, i)), max_i g((x, i)))` and cached current value `sVal = g s`.
Makes at most `k` oracle queries (`0` if `x` is big, `k` otherwise). -/
noncomputable def alg1StepQueryWithSingleton [Fintype α] [DecidableEq α] (hk : 0 < k)
    (w : α → ℝ) (τ wBar ε : ℝ) (isMonotone : Bool) (s : KSet α k) (sVal : ℝ)
    (x : α) (i₁ : Fin k) (v₁ : ℝ) :
    Cslib.FreeM (KValueQuery α k ℝ) (KSet α k × ℝ) :=
  let A := alg1CostBound isMonotone wBar ε
  let θ := alg1Threshold τ wBar ε
  match propBool (w x ≤ A ∧ τ ≤ v₁) with
  | true => pure (KSet.single x i₁, v₁)
  | false => do
    let (i₂, v₂) ← argmaxQuery hk (fun i ↦ s.insert x i)
    match propBool (θ ≤ (v₂ - sVal) / w x ∧ s.weight w + w x ≤ A) with
    | true => pure (s.insert x i₂, v₂)
    | false => pure (s, sVal)

/-- Evaluation of `alg1StepQueryWithSingleton` matches `alg1Step` and maintains the cached value. -/
theorem eval_alg1StepQueryWithSingleton [Fintype α] [DecidableEq α] (hk : 0 < k)
    (g : KSet α k → ℝ) (w : α → ℝ) (τ wBar ε : ℝ) (isMonotone : Bool)
    (s : KSet α k) (x : α) :
    let i₁ := argmaxFin hk (fun i ↦ g (KSet.single x i))
    (alg1StepQueryWithSingleton hk w τ wBar ε isMonotone s (g s) x i₁
      (g (KSet.single x i₁))).eval (KValueQuery.oracleOf g) =
      (alg1Step hk g w τ wBar ε isMonotone s x,
        g (alg1Step hk g w τ wBar ε isMonotone s x)) := by
  classical
  dsimp only
  unfold alg1StepQueryWithSingleton alg1Step
  dsimp only
  set i₁ := argmaxFin hk (fun i ↦ g (KSet.single x i))
  by_cases hbig : w x ≤ alg1CostBound isMonotone wBar ε ∧ τ ≤ g (KSet.single x i₁)
  · have hb : propBool (w x ≤ alg1CostBound isMonotone wBar ε ∧ τ ≤ g (KSet.single x i₁)) = true :=
      (propBool_eq_true _).mpr hbig
    rw [hb, ite_eq_left hbig]
    rfl
  · have hb :
        propBool (w x ≤ alg1CostBound isMonotone wBar ε ∧ τ ≤ g (KSet.single x i₁)) = false := by
      cases h' : propBool (w x ≤ alg1CostBound isMonotone wBar ε ∧ τ ≤ g (KSet.single x i₁)) with
      | false => rfl
      | true => exact (hbig ((propBool_eq_true _).mp h')).elim
    rw [hb, ite_eq_right hbig]
    simp only [Cslib.FreeM.eval_bind, eval_argmaxQuery]
    set i₂ := argmaxFin hk (fun i ↦ g (s.insert x i))
    by_cases hadd :
        alg1Threshold τ wBar ε ≤ (g (s.insert x i₂) - g s) / w x ∧
          s.weight w + w x ≤ alg1CostBound isMonotone wBar ε
    · have hb2 :
          propBool (alg1Threshold τ wBar ε ≤ (g (s.insert x i₂) - g s) / w x ∧
            s.weight w + w x ≤ alg1CostBound isMonotone wBar ε) = true :=
        (propBool_eq_true _).mpr hadd
      have hadd' :
          alg1Threshold τ wBar ε ≤ marginalGain g s x i₂ / w x ∧
            s.weight w + w x ≤ alg1CostBound isMonotone wBar ε := hadd
      rw [hb2, ite_eq_left hadd']
      rfl
    · have hb2 :
          propBool (alg1Threshold τ wBar ε ≤ (g (s.insert x i₂) - g s) / w x ∧
            s.weight w + w x ≤ alg1CostBound isMonotone wBar ε) = false := by
        cases h' : propBool (alg1Threshold τ wBar ε ≤ (g (s.insert x i₂) - g s) / w x ∧
            s.weight w + w x ≤ alg1CostBound isMonotone wBar ε) with
        | false => rfl
        | true => exact (hadd ((propBool_eq_true _).mp h')).elim
      have hadd' :
          ¬(alg1Threshold τ wBar ε ≤ marginalGain g s x i₂ / w x ∧
            s.weight w + w x ≤ alg1CostBound isMonotone wBar ε) := hadd
      rw [hb2, ite_eq_right hadd']
      rfl

/-- `alg1StepQueryWithSingleton` makes at most `k` oracle queries. -/
theorem countQueries_alg1StepQueryWithSingleton_le [Fintype α] [DecidableEq α] (hk : 0 < k)
    (oracle : {ι : Type} → KValueQuery α k ℝ ι → ι) (w : α → ℝ) (τ wBar ε : ℝ)
    (isMonotone : Bool) (s : KSet α k) (sVal : ℝ) (x : α) (i₁ : Fin k) (v₁ : ℝ) :
    (alg1StepQueryWithSingleton hk w τ wBar ε isMonotone s sVal x i₁ v₁).countQueries oracle ≤
      k := by
  unfold alg1StepQueryWithSingleton
  dsimp only
  cases propBool (w x ≤ alg1CostBound isMonotone wBar ε ∧ τ ≤ v₁) with
  | true => simp only [Cslib.FreeM.countQueries_pure, Nat.zero_le]
  | false =>
    simp only [Cslib.FreeM.countQueries_bind, countQueries_argmaxQuery]
    set res := (argmaxQuery hk (fun i ↦ s.insert x i)).eval oracle
    cases propBool (alg1Threshold τ wBar ε ≤ (res.2 - sVal) / w x ∧
        s.weight w + w x ≤ alg1CostBound isMonotone wBar ε) <;>
      simp only [Cslib.FreeM.countQueries_pure, add_zero, le_refl]

/-- Standalone query-monad one-element step for Algorithm 1 (queries singletons + marginals,
at most `2 * k` queries per element). -/
noncomputable def alg1StepQuery [Fintype α] [DecidableEq α] (hk : 0 < k) (w : α → ℝ)
    (τ wBar ε : ℝ) (isMonotone : Bool) (s : KSet α k) (sVal : ℝ) (x : α) :
    Cslib.FreeM (KValueQuery α k ℝ) (KSet α k × ℝ) := do
  let (i₁, v₁) ← argmaxQuery hk (fun i ↦ KSet.single x i)
  alg1StepQueryWithSingleton hk w τ wBar ε isMonotone s sVal x i₁ v₁

/-- Standalone `alg1StepQuery` matches `alg1Step` under `KValueQuery.oracleOf g`. -/
theorem eval_alg1StepQuery [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ wBar ε : ℝ) (isMonotone : Bool) (s : KSet α k) (x : α) :
    (alg1StepQuery hk w τ wBar ε isMonotone s (g s) x).eval (KValueQuery.oracleOf g) =
      (alg1Step hk g w τ wBar ε isMonotone s x,
        g (alg1Step hk g w τ wBar ε isMonotone s x)) := by
  simp only [alg1StepQuery, Cslib.FreeM.eval_bind, eval_argmaxQuery]
  exact eval_alg1StepQueryWithSingleton hk g w τ wBar ε isMonotone s x

/-- Standalone `alg1StepQuery` makes at most `2 * k` oracle queries per element. -/
theorem countQueries_alg1StepQuery_le [Fintype α] [DecidableEq α] (hk : 0 < k)
    (oracle : {ι : Type} → KValueQuery α k ℝ ι → ι) (w : α → ℝ) (τ wBar ε : ℝ)
    (isMonotone : Bool) (s : KSet α k) (sVal : ℝ) (x : α) :
    (alg1StepQuery hk w τ wBar ε isMonotone s sVal x).countQueries oracle ≤ 2 * k := by
  simp only [alg1StepQuery, Cslib.FreeM.countQueries_bind, countQueries_argmaxQuery]
  have h := countQueries_alg1StepQueryWithSingleton_le hk oracle w τ wBar ε isMonotone s sVal x
    ((argmaxQuery hk (fun i ↦ KSet.single x i)).eval oracle).1
    ((argmaxQuery hk (fun i ↦ KSet.single x i)).eval oracle).2
  omega

end Alg1Query

/-! ## Structural invariants of Algorithm 1 and Lemma 2 -/

section Alg1Invariants

variable {α : Type u} {k : ℕ}

/-- Single step of Algorithm 1 preserves the cost bound `w(s) ≤ A` when `s x = none`. -/
theorem alg1Step_weight_le [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ wBar ε : ℝ) (isMonotone : Bool) {s : KSet α k} {x : α}
    (hx : s x = none) (hs : s.weight w ≤ alg1CostBound isMonotone wBar ε) :
    (alg1Step hk g w τ wBar ε isMonotone s x).weight w ≤ alg1CostBound isMonotone wBar ε := by
  classical
  unfold alg1Step
  dsimp only
  split_ifs with h1 h2
  · rw [KSet.weight_single]
    exact h1.1
  · rw [KSet.weight_insert_of_none w hx]
    exact h2.2
  · exact hs

/-- Support grows by at most `{x}` in one step of Algorithm 1. -/
theorem alg1Step_support_subset [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ wBar ε : ℝ) (isMonotone : Bool) (s : KSet α k) (x : α) :
    (alg1Step hk g w τ wBar ε isMonotone s x).support ⊆ Insert.insert x s.support := by
  classical
  unfold alg1Step
  dsimp only
  split_ifs with h1 h2
  · rw [KSet.support_single]
    intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    exact Finset.mem_insert_self y s.support
  · intro y hy
    by_cases hyx : y = x
    · subst hyx
      exact Finset.mem_insert_self y s.support
    · rw [KSet.mem_support, KSet.insert_apply_ne s hyx] at hy
      exact Finset.mem_insert_of_mem ((KSet.mem_support s y).mpr hy)
  · exact Finset.subset_insert x s.support

/-- Over any stream `l`, the support of `stateFrom s l` stays inside `s.support ∪ l.toFinset`. -/
theorem alg1_stateFrom_support_subset [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ wBar ε : ℝ) (isMonotone : Bool) (s : KSet α k) (l : List α) :
    ((alg1Streaming hk g w τ wBar ε isMonotone).stateFrom s l).support ⊆
      s.support ∪ l.toFinset := by
  induction l generalizing s with
  | nil =>
    simp only [Cslib.Streaming.Algorithm.stateFrom_nil, List.toFinset_nil, Finset.union_empty,
      Finset.Subset.rfl]
  | cons a rest ih =>
    simp only [Cslib.Streaming.Algorithm.stateFrom_cons, alg1Streaming, List.toFinset_cons]
    refine (ih (alg1Step hk g w τ wBar ε isMonotone s a)).trans ?_
    intro y hy
    rw [Finset.mem_union] at hy ⊢
    rcases hy with h1 | h2
    · have hsub := alg1Step_support_subset hk g w τ wBar ε isMonotone s a h1
      rw [Finset.mem_insert] at hsub
      rcases hsub with rfl | hs
      · exact Or.inr (Finset.mem_insert_self y rest.toFinset)
      · exact Or.inl hs
    · exact Or.inr (Finset.mem_insert_of_mem h2)

/-- Over a duplicate-free list `l` disjoint from `s.support`, `stateFrom s l` preserves
`weight w ≤ A`. -/
theorem alg1_stateFrom_weight_le [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) (τ wBar ε : ℝ) (isMonotone : Bool) {s : KSet α k} {l : List α}
    (hnd : l.Nodup) (hdisj : ∀ x ∈ l, s x = none)
    (hs : s.weight w ≤ alg1CostBound isMonotone wBar ε) :
    ((alg1Streaming hk g w τ wBar ε isMonotone).stateFrom s l).weight w ≤
      alg1CostBound isMonotone wBar ε := by
  induction l generalizing s with
  | nil => simpa only [Cslib.Streaming.Algorithm.stateFrom_nil] using hs
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [Cslib.Streaming.Algorithm.stateFrom_cons, alg1Streaming]
    have ha : s a = none := hdisj a (List.mem_cons_self ..)
    have hstep := alg1Step_weight_le hk g w τ wBar ε isMonotone ha hs
    refine ih hnd.2 (fun x hx ↦ ?_) hstep
    rw [← KSet.not_mem_support_iff]
    intro hmem
    have hsub := alg1Step_support_subset hk g w τ wBar ε isMonotone s a hmem
    rw [Finset.mem_insert] at hsub
    rcases hsub with rfl | hsx
    · exact hnd.1 hx
    · exact (KSet.not_mem_support_iff s x).mpr (hdisj x (List.mem_cons_of_mem a hx)) hsx

/-- Algorithm 1 always returns a solution of cost at most `A` on any duplicate-free list. -/
theorem alg1_weight_le [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    (w : α → ℝ) {τ wBar ε : ℝ} (isMonotone : Bool) (hA : 0 ≤ alg1CostBound isMonotone wBar ε)
    {xs : List α} (hnd : xs.Nodup) :
    ((alg1Streaming hk g w τ wBar ε isMonotone).run xs).weight w ≤
      alg1CostBound isMonotone wBar ε := by
  change ((alg1Streaming hk g w τ wBar ε isMonotone).stateFrom ⊥ xs).weight w ≤ _
  refine alg1_stateFrom_weight_le hk g w τ wBar ε isMonotone hnd (fun _ _ ↦ rfl) ?_
  rwa [KSet.weight_bot]

/-- A single step of Algorithm 1 preserves any utility lower bound `b ≤ τ` whenever `0 ≤ θ` and
`w x > 0`. -/
theorem alg1Step_ge_of_le_tau [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    {w : α → ℝ} {τ wBar ε b : ℝ} (isMonotone : Bool) (hθ : 0 ≤ alg1Threshold τ wBar ε)
    (hb : b ≤ τ) {s : KSet α k} {x : α} (hwx : 0 < w x) (hs : b ≤ g s) :
    b ≤ g (alg1Step hk g w τ wBar ε isMonotone s x) := by
  classical
  unfold alg1Step
  dsimp only
  split_ifs with h1 h2
  · exact hb.trans h1.2
  · have hgain : 0 ≤ marginalGain g s x (argmaxFin hk fun i ↦ g (s.insert x i)) := by
      have hmul : alg1Threshold τ wBar ε * w x ≤
          marginalGain g s x (argmaxFin hk fun i ↦ g (s.insert x i)) :=
        (le_div_iff₀ hwx).mp h2.1
      have h0 : 0 ≤ alg1Threshold τ wBar ε * w x := mul_nonneg hθ (le_of_lt hwx)
      linarith
    have hadd := add_marginalGain g s x (argmaxFin hk fun i ↦ g (s.insert x i))
    linarith
  · exact hs

/-- A single step of Algorithm 1 preserves `τ ≤ g s` whenever `0 ≤ θ` and `w x > 0`. -/
theorem alg1Step_ge_tau [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    {w : α → ℝ} {τ wBar ε : ℝ} (isMonotone : Bool) (hθ : 0 ≤ alg1Threshold τ wBar ε)
    {s : KSet α k} {x : α} (hwx : 0 < w x) (hs : τ ≤ g s) :
    τ ≤ g (alg1Step hk g w τ wBar ε isMonotone s x) :=
  alg1Step_ge_of_le_tau hk g isMonotone hθ le_rfl hwx hs

/-- `τ ≤ g s` is preserved over any stream suffix when `0 ≤ θ` and `w > 0`. -/
theorem alg1_stateFrom_ge_tau [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    {w : α → ℝ} {τ wBar ε : ℝ} (isMonotone : Bool) (hθ : 0 ≤ alg1Threshold τ wBar ε)
    (hw : ∀ x, 0 < w x) {s : KSet α k} (hs : τ ≤ g s) (l : List α) :
    τ ≤ g ((alg1Streaming hk g w τ wBar ε isMonotone).stateFrom s l) := by
  induction l generalizing s with
  | nil => simpa only [Cslib.Streaming.Algorithm.stateFrom_nil] using hs
  | cons a rest ih =>
    simp only [Cslib.Streaming.Algorithm.stateFrom_cons, alg1Streaming]
    exact ih (alg1Step_ge_tau hk g isMonotone hθ (hw a) hs)

/-- If a `big` element appears in `xs`, Algorithm 1 outputs a solution with `w(x) ≤ A` and
`g(x) ≥ τ`. -/
theorem alg1_of_exists_big [Fintype α] [DecidableEq α] (hk : 0 < k) (g : KSet α k → ℝ)
    {w : α → ℝ} {τ wBar ε : ℝ} (isMonotone : Bool)
    (hA : 0 ≤ alg1CostBound isMonotone wBar ε) (hθ : 0 ≤ alg1Threshold τ wBar ε)
    (hw : ∀ x, 0 < w x) {xs : List α} (hnd : xs.Nodup)
    (hbig : ∃ x ∈ xs, IsBig g w τ (alg1CostBound isMonotone wBar ε) x) :
    ((alg1Streaming hk g w τ wBar ε isMonotone).run xs).weight w ≤
        alg1CostBound isMonotone wBar ε ∧
      τ ≤ g ((alg1Streaming hk g w τ wBar ε isMonotone).run xs) := by
  refine ⟨alg1_weight_le hk g w isMonotone hA hnd, ?_⟩
  obtain ⟨x, hx_mem, hx_big⟩ := hbig
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx_mem
  change τ ≤ g ((alg1Streaming hk g w τ wBar ε isMonotone).state (pre ++ x :: post))
  rw [Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.stateFrom_cons]
  have hstep_ge : τ ≤ g (alg1Step hk g w τ wBar ε isMonotone
      ((alg1Streaming hk g w τ wBar ε isMonotone).state pre) x) := by
    classical
    unfold alg1Step
    dsimp only
    have hbig' := (isBig_iff_argmax hk g w τ (alg1CostBound isMonotone wBar ε) x).mp hx_big
    rw [ite_eq_left hbig']
    exact hbig'.2
  exact alg1_stateFrom_ge_tau hk g isMonotone hθ hw hstep_ge post

/-- **Lemma 2 (Monotone case)** (`lem2` in `main.tex`, lines 435–437): if the output of
Algorithm 1 contains a `big` element, then `w(x) ≤ (3 - ε) / (2 * ε) * wBar` and `g(x) ≥ τ`. -/
theorem lemma2_monotone [Fintype α] [DecidableEq α] {hk : 0 < k} {g : KSet α k → ℝ}
    {w : α → ℝ} {τ wBar ε : ℝ} (hτ : 0 ≤ τ) (hwBar : 0 < wBar) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hw : ∀ x, 0 < w x) {xs : List α} (hnd : xs.Nodup)
    (hbig : ∃ xb ∈ ((alg1Streaming hk g w τ wBar ε true).run xs).support,
      IsBig g w τ ((3 - ε) / (2 * ε) * wBar) xb) :
    ((alg1Streaming hk g w τ wBar ε true).run xs).weight w ≤ (3 - ε) / (2 * ε) * wBar ∧
      τ ≤ g ((alg1Streaming hk g w τ wBar ε true).run xs) := by
  have hA : 0 ≤ alg1CostBound true wBar ε :=
    (le_of_lt hwBar).trans (le_alg1CostBound true (le_of_lt hwBar) hε0 hε1)
  have hθ : 0 ≤ alg1Threshold τ wBar ε :=
    div_nonneg (mul_nonneg (le_of_lt hε0) hτ) (le_of_lt hwBar)
  obtain ⟨xb, hxb_supp, hxb_big⟩ := hbig
  have hxb_mem : xb ∈ xs := by
    have hsub := alg1_stateFrom_support_subset hk g w τ wBar ε true ⊥ xs hxb_supp
    simpa only [KSet.support_bot, Finset.empty_union, List.mem_toFinset] using hsub
  simpa only [alg1CostBound, alg1CostFactor, ↓reduceIte] using
    alg1_of_exists_big hk g true hA hθ hw hnd ⟨xb, hxb_mem, hxb_big⟩

/-- **Lemma 2 (Non-monotone case)** (`lem2` in `main.tex`, lines 435–437): if the output of
Algorithm 1 contains a `big` element, then `w(x) ≤ (4 - ε) / (3 * ε) * wBar` and `g(x) ≥ τ`. -/
theorem lemma2_nonmonotone [Fintype α] [DecidableEq α] {hk : 0 < k} {g : KSet α k → ℝ}
    {w : α → ℝ} {τ wBar ε : ℝ} (hτ : 0 ≤ τ) (hwBar : 0 < wBar) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hw : ∀ x, 0 < w x) {xs : List α} (hnd : xs.Nodup)
    (hbig : ∃ xb ∈ ((alg1Streaming hk g w τ wBar ε false).run xs).support,
      IsBig g w τ ((4 - ε) / (3 * ε) * wBar) xb) :
    ((alg1Streaming hk g w τ wBar ε false).run xs).weight w ≤ (4 - ε) / (3 * ε) * wBar ∧
      τ ≤ g ((alg1Streaming hk g w τ wBar ε false).run xs) := by
  have hA : 0 ≤ alg1CostBound false wBar ε :=
    (le_of_lt hwBar).trans (le_alg1CostBound false (le_of_lt hwBar) hε0 hε1)
  have hθ : 0 ≤ alg1Threshold τ wBar ε :=
    div_nonneg (mul_nonneg (le_of_lt hε0) hτ) (le_of_lt hwBar)
  obtain ⟨xb, hxb_supp, hxb_big⟩ := hbig
  have hxb_mem : xb ∈ xs := by
    have hsub := alg1_stateFrom_support_subset hk g w τ wBar ε false ⊥ xs hxb_supp
    simpa only [KSet.support_bot, Finset.empty_union, List.mem_toFinset] using hsub
  simpa only [alg1CostBound, alg1CostFactor, Bool.false_eq_true, ↓reduceIte] using
    alg1_of_exists_big hk g false hA hθ hw hnd ⟨xb, hxb_mem, hxb_big⟩

end Alg1Invariants

/-! ## Lemma 3 (`lem3`, citing Pham et al. 2022a) -/

section Lemma3

variable {α : Type u} {k : ℕ}

/-- Build the $k$-set `x^p` by successively inserting a sequence of `(element, position)` pairs
(`main.tex`, line 465). -/
def buildGreedy [DecidableEq α] : List (α × Fin k) → KSet α k
  | [] => ⊥
  | (x, i) :: rest => (buildGreedy rest).insert x i

/-- A sequence of `(x_p, i_p)` pairs (stored in reverse insertion order: head is most recent) is
**greedily constructed** if each newly added `x` was unassigned and its coordinate `i` maximizes
marginal gain at that stage. -/
def IsGreedyTrace [DecidableEq α] (g : KSet α k → ℝ) : List (α × Fin k) → Prop
  | [] => True
  | (x, i) :: rest =>
    buildGreedy rest x = none ∧
      (∀ j : Fin k, marginalGain g (buildGreedy rest) x j ≤
        marginalGain g (buildGreedy rest) x i) ∧
      IsGreedyTrace g rest

/-- Single-step inequality underlying Lemma 3(a) (monotone case). -/
theorem override_step_le_monotone [DecidableEq α] {g : KSet α k → ℝ} (hg : IsKSubmodular g)
    (hmono : Monotone g) (v s : KSet α k) {x : α} (hsx : s x = none) {i : Fin k}
    (hmax : ∀ j : Fin k, marginalGain g s x j ≤ marginalGain g s x i) :
    g (v.override s) - g (v.override (s.insert x i)) ≤ marginalGain g s x i := by
  let u : KSet α k := (v.override s).erase x
  have hsu : s ≤ u := by
    intro y j hy
    change (if y = x then none else v.override s y) = some j
    have hyx : y ≠ x := by
      rintro rfl
      have h := hsx.symm.trans hy
      cases h
    simp only [hyx, ite_false]
    exact KSet.le_override_right v s y j hy
  have hux : u x = none := by simp only [u, KSet.erase_apply, ite_true]
  have hnext : v.override (s.insert x i) = u.insert x i := by
    apply KSet.ext
    intro y
    rw [KSet.override_apply, KSet.insert_apply_of_none hsx, KSet.insert_apply_of_none hux]
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true]
    · simp only [hyx, ite_false, u, KSet.erase_apply, KSet.override_apply]
  have hstep1 : g (v.override s) - g (v.override (s.insert x i)) ≤ g (v.override s) - g u := by
    rw [hnext]
    have := hmono (KSet.le_insert_of_none hux i)
    linarith
  have hstep2 : g (v.override s) - g u ≤ marginalGain g s x i := by
    cases hvx : v x with
    | none =>
      have heq : v.override s = u := by
        apply KSet.ext
        intro y
        by_cases hyx : y = x
        · subst hyx
          simp only [u, KSet.erase_apply, ite_true, KSet.override_apply, hsx, hvx]
        · simp only [u, KSet.erase_apply, hyx, ite_false]
      rw [heq, sub_self]
      exact marginalGain_nonneg_of_monotone hmono hsx i
    | some j =>
      have hvs : v.override s = u.insert x j := by
        apply KSet.ext
        intro y
        rw [KSet.insert_apply_of_none hux]
        by_cases hyx : y = x
        · subst hyx
          simp only [ite_true, KSet.override_apply, hsx, hvx]
        · simp only [hyx, ite_false, u, KSet.erase_apply]
      rw [hvs]
      exact (hg.orthant_submodular hsu hux j).trans (hmax j)
  exact hstep1.trans hstep2

/-- Single-step inequality underlying Lemma 3(b) (non-monotone case, `k ≥ 2`). -/
theorem override_step_le_nonmonotone [DecidableEq α] (hk2 : 2 ≤ k) {g : KSet α k → ℝ}
    (hg : IsKSubmodular g) (v s : KSet α k) {x : α} (hsx : s x = none) {i : Fin k}
    (hmax : ∀ j : Fin k, marginalGain g s x j ≤ marginalGain g s x i) :
    g (v.override s) - g (v.override (s.insert x i)) ≤ 2 * marginalGain g s x i := by
  let u : KSet α k := (v.override s).erase x
  have hsu : s ≤ u := by
    intro y j hy
    change (if y = x then none else v.override s y) = some j
    have hyx : y ≠ x := by
      rintro rfl
      have h := hsx.symm.trans hy
      cases h
    simp only [hyx, ite_false]
    exact KSet.le_override_right v s y j hy
  have hux : u x = none := by simp only [u, KSet.erase_apply, ite_true]
  have hnext : v.override (s.insert x i) = u.insert x i := by
    apply KSet.ext
    intro y
    rw [KSet.override_apply, KSet.insert_apply_of_none hsx, KSet.insert_apply_of_none hux]
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true]
    · simp only [hyx, ite_false, u, KSet.erase_apply, KSet.override_apply]
  -- Pick `i' ≠ i` using `2 ≤ k`.
  have hex : ∃ i' : Fin k, i' ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq
      have := congrArg Fin.val (heq.trans h0)
      simp only at this
      omega
    · exact ⟨⟨0, by omega⟩, fun h ↦ h0 h.symm⟩
  obtain ⟨i', hi'⟩ := hex
  have hneg : -marginalGain g u x i ≤ marginalGain g s x i := by
    have hpm := hg.pairwise_monotone hux hi'
    have horth := hg.orthant_submodular hsu hux i'
    have hm := hmax i'
    linarith
  have hmax_nonneg : 0 ≤ marginalGain g s x i := by
    have hpm := hg.pairwise_monotone hsx hi'
    have hm := hmax i'
    linarith
  have hfirst : g (v.override s) - g u ≤ marginalGain g s x i := by
    cases hvx : v x with
    | none =>
      have heq : v.override s = u := by
        apply KSet.ext
        intro y
        by_cases hyx : y = x
        · subst hyx
          simp only [u, KSet.erase_apply, ite_true, KSet.override_apply, hsx, hvx]
        · simp only [u, KSet.erase_apply, hyx, ite_false]
      rw [heq, sub_self]
      exact hmax_nonneg
    | some j =>
      have hvs : v.override s = u.insert x j := by
        apply KSet.ext
        intro y
        rw [KSet.insert_apply_of_none hux]
        by_cases hyx : y = x
        · subst hyx
          simp only [ite_true, KSet.override_apply, hsx, hvx]
        · simp only [hyx, ite_false, u, KSet.erase_apply]
      rw [hvs]
      exact (hg.orthant_submodular hsu hux j).trans (hmax j)
  rw [hnext]
  have h1 := add_marginalGain g u x i
  linarith

/-- **Lemma 3(a)** (`lem3` in `main.tex`, lines 473–479; Pham et al. 2022a): for a normalized
monotone $k$-submodular function `g` and any greedily constructed $k$-set `x = buildGreedy trace`,
`g v - g ((v ⊔ x) ⊔ x) ≤ g x`. -/
theorem lemma3_monotone [DecidableEq α] {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0)
    (hmono : Monotone g) (v : KSet α k) {trace : List (α × Fin k)}
    (htrace : IsGreedyTrace g trace) :
    g v - g (v.override (buildGreedy trace)) ≤ g (buildGreedy trace) := by
  induction trace with
  | nil =>
    simp only [buildGreedy, KSet.override_bot, sub_self, hg0, le_refl]
  | cons p rest ih =>
    rcases p with ⟨x, i⟩
    rcases htrace with ⟨hnone, hmax, hrest⟩
    have hstep := override_step_le_monotone hg hmono v (buildGreedy rest) hnone hmax
    have hih := ih hrest
    have hadd := add_marginalGain g (buildGreedy rest) x i
    simp only [buildGreedy] at hstep ⊢
    linarith

/-- **Lemma 3(b)** (`lem3` in `main.tex`, lines 480–484; Pham et al. 2022a): for a normalized
(possibly non-monotone) $k$-submodular function `g` with `k ≥ 2` and any greedily constructed
$k$-set `x = buildGreedy trace`, `g v - g ((v ⊔ x) ⊔ x) ≤ 2 * g x`. -/
theorem lemma3_nonmonotone [DecidableEq α] (hk2 : 2 ≤ k) {g : KSet α k → ℝ} (hg : IsKSubmodular g)
    (hg0 : g ⊥ = 0) (v : KSet α k) {trace : List (α × Fin k)}
    (htrace : IsGreedyTrace g trace) :
    g v - g (v.override (buildGreedy trace)) ≤ 2 * g (buildGreedy trace) := by
  induction trace with
  | nil =>
    simp only [buildGreedy, KSet.override_bot, sub_self, hg0, mul_zero, le_refl]
  | cons p rest ih =>
    rcases p with ⟨x, i⟩
    rcases htrace with ⟨hnone, hmax, hrest⟩
    have hstep := override_step_le_nonmonotone hk2 hg v (buildGreedy rest) hnone hmax
    have hih := ih hrest
    have hadd := add_marginalGain g (buildGreedy rest) x i
    simp only [buildGreedy] at hstep ⊢
    linarith

/-- Sharpness witness for `k ≥ 2` in Lemma 3(b): for `k = 1`, a normalized non-negative
non-monotone `1`-submodular function on `Fin 2` can violate `g v - g (v.override x) ≤ 2 * g x`
even for a single greedy addition. -/
theorem lemma3_nonmonotone_k1_counterexample :
    ∃ (g : KSet (Fin 2) 1 → ℝ) (v : KSet (Fin 2) 1) (trace : List (Fin 2 × Fin 1)),
      IsKSubmodular g ∧ g ⊥ = 0 ∧ (∀ s, 0 ≤ g s) ∧ IsGreedyTrace g trace ∧
      2 * g (buildGreedy trace) < g v - g (v.override (buildGreedy trace)) := by
  let g : KSet (Fin 2) 1 → ℝ := fun s ↦
    match (s 0).isSome, (s 1).isSome with
    | false, false => 0
    | true, false => 10
    | false, true => 1
    | true, true => 0
  have hg : IsKSubmodular g := by
    intro s t
    have h0 : ((s ⊓ t) 0).isSome = ((s 0).isSome && (t 0).isSome) := by
      simp only [KSet.inf_apply]
      cases hs : s 0 with
      | none => simp only [Option.isSome_none, Bool.false_and]; split_ifs <;> rfl
      | some i =>
        cases ht : t 0 with
        | none => simp only [Option.isSome_some, Option.isSome_none, Bool.and_false, reduceCtorEq,
            ite_false]
        | some j =>
          rw [Fin.eq_zero i, Fin.eq_zero j]
          simp only [ite_true, Option.isSome_some, Bool.and_self]
    have h1 : ((s ⊓ t) 1).isSome = ((s 1).isSome && (t 1).isSome) := by
      simp only [KSet.inf_apply]
      cases hs : s 1 with
      | none => simp only [Option.isSome_none, Bool.false_and]; split_ifs <;> rfl
      | some i =>
        cases ht : t 1 with
        | none => simp only [Option.isSome_some, Option.isSome_none, Bool.and_false, reduceCtorEq,
            ite_false]
        | some j =>
          rw [Fin.eq_zero i, Fin.eq_zero j]
          simp only [ite_true, Option.isSome_some, Bool.and_self]
    have hj0 : ((s.kJoin t) 0).isSome = ((s 0).isSome || (t 0).isSome) := by
      simp only [KSet.kJoin_apply]
      cases hs : s 0 with
      | none => cases t 0 <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_or]
      | some i =>
        cases ht : t 0 with
        | none => simp only [Option.isSome_some, Option.isSome_none, Bool.or_false]
        | some j =>
          rw [Fin.eq_zero i, Fin.eq_zero j]
          simp only [ite_true, Option.isSome_some, Bool.or_self]
    have hj1 : ((s.kJoin t) 1).isSome = ((s 1).isSome || (t 1).isSome) := by
      simp only [KSet.kJoin_apply]
      cases hs : s 1 with
      | none => cases t 1 <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_or]
      | some i =>
        cases ht : t 1 with
        | none => simp only [Option.isSome_some, Option.isSome_none, Bool.or_false]
        | some j =>
          rw [Fin.eq_zero i, Fin.eq_zero j]
          simp only [ite_true, Option.isSome_some, Bool.or_self]
    dsimp only [g]
    rw [h0, h1, hj0, hj1]
    cases (s 0).isSome <;> cases (s 1).isSome <;> cases (t 0).isSome <;> cases (t 1).isSome <;>
      norm_num
  refine ⟨g, KSet.single 0 0, [(1, 0)], hg, rfl, fun s ↦ ?_, ?_, ?_⟩
  · dsimp only [g]
    cases (s 0).isSome <;> cases (s 1).isSome <;> norm_num
  · refine ⟨rfl, fun j ↦ ?_, trivial⟩
    rw [Fin.eq_zero j]
  · have hgv : g (KSet.single 0 0) = 10 := by
      dsimp only [g]
      simp only [KSet.single_apply, ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false,
        Option.isSome_some, Option.isSome_none]
    have hgx : g (buildGreedy [(1, 0)]) = 1 := by
      dsimp only [g, buildGreedy]
      simp only [KSet.bot_insert, KSet.single_apply, Fin.zero_eq_one_iff, Nat.reduceEqDiff,
        ite_false, ite_true, Option.isSome_none, Option.isSome_some]
    have hgov : g ((KSet.single 0 0).override (buildGreedy [(1, 0)])) = 0 := by
      dsimp only [g, buildGreedy]
      simp only [KSet.bot_insert, KSet.override_apply, KSet.single_apply, Fin.zero_eq_one_iff,
        Nat.reduceEqDiff, ite_false, ite_true, Option.isSome_some]
    rw [hgv, hgx, hgov]
    norm_num

end Lemma3

/-! ## No-big-element invariants, Lemma 4, and Theorem 1 -/

section Lemma4AndTheorem1

variable {α : Type u} {k : ℕ}

/-- When a stream suffix contains no `big` element, `alg1Streaming` is coordinatewise monotone,
maintains non-decreasing `g`-value, maintains `θ * w(s) ≤ g s` (starting from `⊥`), and satisfies
the Lemma 3 override inequality. -/
private theorem alg1_nobig_invariants [Fintype α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) {w : α → ℝ} {τ wBar ε : ℝ} (isMonotone : Bool)
    (hmode : (isMonotone = true ∧ Monotone g) ∨ (isMonotone = false ∧ 2 ≤ k))
    (hθ : 0 ≤ alg1Threshold τ wBar ε) (hw : ∀ x, 0 < w x) (v : KSet α k)
    {s₀ : KSet α k} {l : List α} (hnd : l.Nodup) (hdisj : ∀ x ∈ l, s₀ x = none)
    (hnobig : ∀ x ∈ l, ¬IsBig g w τ (alg1CostBound isMonotone wBar ε) x)
    (hdens₀ : alg1Threshold τ wBar ε * s₀.weight w ≤ g s₀)
    (hlem3₀ : g v - g (v.override s₀) ≤ (alg1RatioDenom isMonotone - 1) * g s₀) :
    let s₁ := (alg1Streaming hk g w τ wBar ε isMonotone).stateFrom s₀ l
    s₀ ≤ s₁ ∧
      g s₀ ≤ g s₁ ∧
      alg1Threshold τ wBar ε * s₁.weight w ≤ g s₁ ∧
      g v - g (v.override s₁) ≤ (alg1RatioDenom isMonotone - 1) * g s₁ := by
  induction l generalizing s₀ with
  | nil =>
    exact ⟨le_rfl, le_rfl, hdens₀, hlem3₀⟩
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have ha_none : s₀ a = none := hdisj a (List.mem_cons_self ..)
    have ha_nobig : ¬IsBig g w τ (alg1CostBound isMonotone wBar ε) a :=
      hnobig a (List.mem_cons_self ..)
    have hstep_eq : alg1Step hk g w τ wBar ε isMonotone s₀ a =
        (by
          classical
          let i₂ := argmaxFin hk (fun i ↦ g (s₀.insert a i))
          exact if alg1Threshold τ wBar ε ≤ marginalGain g s₀ a i₂ / w a ∧
              s₀.weight w + w a ≤ alg1CostBound isMonotone wBar ε then
            s₀.insert a i₂
          else s₀) := by
      classical
      unfold alg1Step
      dsimp only
      rw [ite_eq_right (mt (isBig_iff_argmax hk g w τ _ a).mpr ha_nobig)]
    set s' := alg1Step hk g w τ wBar ε isMonotone s₀ a
    have hstep_props :
        s₀ ≤ s' ∧ g s₀ ≤ g s' ∧
        alg1Threshold τ wBar ε * s'.weight w ≤ g s' ∧
        g v - g (v.override s') ≤ (alg1RatioDenom isMonotone - 1) * g s' := by
      classical
      rw [hstep_eq]
      dsimp only
      set i₂ := argmaxFin hk (fun i ↦ g (s₀.insert a i))
      split_ifs with hadd
      · have hle : s₀ ≤ s₀.insert a i₂ := KSet.le_insert_of_none ha_none i₂
        have hgain_ge : alg1Threshold τ wBar ε * w a ≤ marginalGain g s₀ a i₂ :=
          (le_div_iff₀ (hw a)).mp hadd.1
        have hgain_nonneg : 0 ≤ marginalGain g s₀ a i₂ :=
          (mul_nonneg hθ (le_of_lt (hw a))).trans hgain_ge
        have hmax : ∀ j : Fin k, marginalGain g s₀ a j ≤ marginalGain g s₀ a i₂ := by
          intro j
          exact marginalGain_le_iff.mpr (le_argmaxFin hk (fun i ↦ g (s₀.insert a i)) j)
        have hadd := add_marginalGain g s₀ a i₂
        have hdens' : alg1Threshold τ wBar ε * (s₀.insert a i₂).weight w ≤ g (s₀.insert a i₂) := by
          rw [KSet.weight_insert_of_none w ha_none]
          linarith
        have hlem3' : g v - g (v.override (s₀.insert a i₂)) ≤
            (alg1RatioDenom isMonotone - 1) * g (s₀.insert a i₂) := by
          rcases hmode with ⟨rfl, hmono⟩ | ⟨rfl, hk2⟩
          · have hst := override_step_le_monotone hg hmono v s₀ ha_none hmax
            simp only [alg1RatioDenom_true] at hlem3₀ ⊢
            linarith
          · have hst := override_step_le_nonmonotone hk2 hg v s₀ ha_none hmax
            simp only [alg1RatioDenom_false] at hlem3₀ ⊢
            linarith
        refine ⟨hle, ?_, hdens', hlem3'⟩
        linarith
      · exact ⟨le_rfl, le_rfl, hdens₀, hlem3₀⟩
    have hdisj' : ∀ x ∈ rest, s' x = none := by
      intro x hx
      rw [← KSet.not_mem_support_iff]
      intro hmem
      have hsub := alg1Step_support_subset hk g w τ wBar ε isMonotone s₀ a hmem
      rw [Finset.mem_insert] at hsub
      rcases hsub with rfl | hsx
      · exact hnd.1 hx
      · exact (KSet.not_mem_support_iff s₀ x).mpr (hdisj x (List.mem_cons_of_mem a hx)) hsx
    have hih := ih hnd.2 hdisj' (fun x hx ↦ hnobig x (List.mem_cons_of_mem a hx))
      hstep_props.2.2.1 hstep_props.2.2.2
    simp only [Cslib.Streaming.Algorithm.stateFrom_cons, alg1Streaming]
    exact ⟨hstep_props.1.trans hih.1, hstep_props.2.1.trans hih.2.1, hih.2.2.1, hih.2.2.2⟩

/-- **Generalized Lemma 4 (prefix-skipped suffix version)**: if `xs = xs₁ ++ xs₂` is a stream over
`α`, every element `y ∈ xs₁` satisfies `∀ i, g((y, i)) < θ * w(y)`, and `xs₂` contains no `big`
element for `A`, then running Algorithm 1 on `xs₂` yields utility at least `(1 - ε) * τ / r`.
Setting `xs₁ = []` gives Lemma 4; arbitrary `xs₁` powers Theorem 3. -/
theorem alg1_suffix_utility_ge [Fintype α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ wBar ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (isMonotone : Bool)
    (hmode : (isMonotone = true ∧ Monotone g) ∨ (isMonotone = false ∧ 2 ≤ k))
    {v : KSet α k} (hv_feas : IsFeasible g τ v) (hv_w : v.weight w ≤ wBar)
    {xs₁ xs₂ : List α} (hstream : IsStream (xs₁ ++ xs₂))
    (hskip : ∀ y ∈ xs₁, ∀ i : Fin k, g (KSet.single y i) < alg1Threshold τ wBar ε * w y)
    (hnobig : ∀ x ∈ xs₂, ¬IsBig g w τ (alg1CostBound isMonotone wBar ε) x) :
    (1 - ε) * τ / alg1RatioDenom isMonotone ≤
      g ((alg1Streaming hk g w τ wBar ε isMonotone).run xs₂) := by
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ le_of_lt (hw x)
  have hv_ne_bot : v ≠ ⊥ := hv_feas.ne_bot_of_pos hg0 hτ
  have hwv_pos : 0 < v.weight w := by
    have hsupp : v.support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hv_ne_bot
      apply KSet.ext
      intro x
      rw [KSet.bot_apply, ← KSet.not_mem_support_iff, hemp]
      exact Finset.notMem_empty x
    obtain ⟨x, hx⟩ := hsupp
    exact lt_of_lt_of_le (hw x) (KSet.le_weight_of_mem_support hw_nonneg hx)
  have hwBar_pos : 0 < wBar := lt_of_lt_of_le hwv_pos hv_w
  set A := alg1CostBound isMonotone wBar ε
  set θ := alg1Threshold τ wBar ε
  set r := alg1RatioDenom isMonotone
  have hθ_pos : 0 < θ := div_pos (mul_pos hε0 hτ) hwBar_pos
  have hθ_nonneg : 0 ≤ θ := le_of_lt hθ_pos
  have hnd2 : xs₂.Nodup := (List.nodup_append.mp hstream.1).2.1
  set alg := alg1Streaming hk g w τ wBar ε isMonotone
  set xFinal := alg.run xs₂
  have hinv := alg1_nobig_invariants (hk := hk) hg isMonotone hmode hθ_nonneg hw v (s₀ := ⊥) hnd2
    (fun _ _ ↦ rfl) hnobig (by simp only [KSet.weight_bot, mul_zero, hg0, le_refl])
    (by simp only [KSet.override_bot, sub_self, hg0, mul_zero, le_refl])
  have hlem3 : g v - g (v.override xFinal) ≤ (r - 1) * g xFinal := hinv.2.2.2
  -- Classify every `y ∈ v.support \ xFinal.support` lying in `xs₂`.
  -- Check whether there exists a `bad` element `y ∈ v.support \ xFinal.support` in `xs₂`.
  by_cases hbad : ∃ y ∈ v.support \ xFinal.support, ∃ pre post : List α,
      xs₂ = pre ++ y :: post ∧
      let sy := alg.state pre
      let i₂ := argmaxFin hk (fun i ↦ g (sy.insert y i))
      θ ≤ marginalGain g sy y i₂ / w y ∧ A < sy.weight w + w y
  · -- Case 2 of Lemma 4: a `bad` element exists (`main.tex`, lines 549–583).
    obtain ⟨y, hy_sdiff, pre, post, hsplit, hbad_gain, hbad_w⟩ := hbad
    have hy_v : y ∈ v.support := (Finset.mem_sdiff.mp hy_sdiff).1
    have hy_xs2 : y ∈ xs₂ := by rw [hsplit]; simp
    have hnd_pre : pre.Nodup := (List.nodup_append.mp (hsplit ▸ hnd2)).1
    have hnd_ypost : (y :: post).Nodup := (List.nodup_append.mp (hsplit ▸ hnd2)).2.1
    have hdisj_pre : ∀ z ∈ pre, z ≠ y ∧ ∀ u ∈ post, z ≠ u := by
      intro z hz
      have h := (List.nodup_append.mp (hsplit ▸ hnd2)).2.2 z hz
      exact ⟨h y (List.mem_cons_self ..), fun u hu ↦ h u (List.mem_cons_of_mem y hu)⟩
    have hnobig_pre : ∀ z ∈ pre, ¬IsBig g w τ A z :=
      fun z hz ↦ hnobig z (by rw [hsplit]; exact List.mem_append_left _ hz)
    have hnobig_ypost : ∀ z ∈ y :: post, ¬IsBig g w τ A z :=
      fun z hz ↦ hnobig z (by rw [hsplit]; exact List.mem_append_right _ hz)
    set sy := alg.state pre
    have hsy_inv := alg1_nobig_invariants (hk := hk) hg isMonotone hmode hθ_nonneg hw v (s₀ := ⊥)
      hnd_pre (fun _ _ ↦ rfl) hnobig_pre (by simp only [KSet.weight_bot, mul_zero, hg0, le_refl])
      (by simp only [KSet.override_bot, sub_self, hg0, mul_zero, le_refl])
    have hsy_y_none : sy y = none := by
      rw [← KSet.not_mem_support_iff]
      intro hmem
      have hsub := alg1_stateFrom_support_subset hk g w τ wBar ε isMonotone ⊥ pre hmem
      rw [KSet.support_bot, Finset.empty_union, List.mem_toFinset] at hsub
      exact (hdisj_pre y hsub).1 rfl
    have hsy_disj_ypost : ∀ z ∈ y :: post, sy z = none := by
      intro z hz
      rw [← KSet.not_mem_support_iff]
      intro hmem
      have hsub := alg1_stateFrom_support_subset hk g w τ wBar ε isMonotone ⊥ pre hmem
      rw [KSet.support_bot, Finset.empty_union, List.mem_toFinset] at hsub
      rcases List.mem_cons.mp hz with rfl | hzp
      · exact (hdisj_pre z hsub).1 rfl
      · exact (hdisj_pre z hsub).2 z hzp rfl
    have hpost_inv := alg1_nobig_invariants (hk := hk) hg isMonotone hmode hθ_nonneg hw v
      hnd_ypost hsy_disj_ypost hnobig_ypost hsy_inv.2.2.1 hsy_inv.2.2.2
    have hgsy_le_final : g sy ≤ g xFinal := by
      have hst : alg.stateFrom sy (y :: post) = xFinal := by
        change alg.stateFrom (alg.state pre) (y :: post) = alg.state xs₂
        rw [hsplit, Cslib.Streaming.Algorithm.state_append]
      rw [← hst]
      exact hpost_inv.2.1
    set i₂ := argmaxFin hk (fun i ↦ g (sy.insert y i))
    have hθA_lt : θ * A < g (sy.insert y i₂) := by
      have hgain_ge : θ * w y ≤ marginalGain g sy y i₂ := (le_div_iff₀ (hw y)).mp hbad_gain
      have hdens : θ * sy.weight w ≤ g sy := hsy_inv.2.2.1
      have h1 : θ * A < θ * (sy.weight w + w y) := mul_lt_mul_of_pos_left hbad_w hθ_pos
      have hadd := add_marginalGain g sy y i₂
      linarith
    have hins_le : g (sy.insert y i₂) ≤ g sy + g (KSet.single y i₂) := by
      have horth := hg.orthant_submodular (bot_le (a := sy)) hsy_y_none i₂
      rw [marginalGain_bot hg0] at horth
      have hadd := add_marginalGain g sy y i₂
      linarith
    have hsingle_lt_τ : g (KSet.single y i₂) < τ := by
      by_contra hge
      push Not at hge
      have hwy_le_A : w y ≤ A :=
        (KSet.le_weight_of_mem_support hw_nonneg hy_v).trans
          (hv_w.trans (le_alg1CostBound isMonotone (le_of_lt hwBar_pos) hε0 hε1))
      exact hnobig y hy_xs2 ⟨hwy_le_A, i₂, hge⟩
    have hid := alg1Threshold_mul_costBound_sub isMonotone (τ := τ) (ne_of_gt hwBar_pos)
      (ne_of_gt hε0)
    linarith
  · -- Case 1 of Lemma 4: every `y ∈ v.support \ xFinal.support` has marginal gain `< θ * w y`.
    have hsum_le : ∑ y ∈ v.support \ xFinal.support,
        (v y).elim 0 (fun i ↦ marginalGain g xFinal y i) ≤ θ * v.weight w := by
      calc ∑ y ∈ v.support \ xFinal.support,
            (v y).elim 0 (fun i ↦ marginalGain g xFinal y i)
          ≤ ∑ y ∈ v.support \ xFinal.support, θ * w y := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            have hy_v : y ∈ v.support := (Finset.mem_sdiff.mp hy).1
            have hy_not_x : y ∉ xFinal.support := (Finset.mem_sdiff.mp hy).2
            have hxFinal_y_none : xFinal y = none :=
              (KSet.not_mem_support_iff xFinal y).mp hy_not_x
            rw [KSet.mem_support, Option.isSome_iff_exists] at hy_v
            obtain ⟨j, hvj⟩ := hy_v
            rw [hvj, Option.elim_some]
            have hy_mem_all : y ∈ xs₁ ++ xs₂ := hstream.2 y
            rcases List.mem_append.mp hy_mem_all with hy1 | hy2
            · -- `y ∈ xs₁` (skipped prefix): bound via `⊥ ≤ xFinal`.
              have horth := hg.orthant_submodular (bot_le (a := xFinal)) hxFinal_y_none j
              rw [marginalGain_bot hg0] at horth
              exact horth.trans (le_of_lt (hskip y hy1 j))
            · -- `y ∈ xs₂`: split `xs₂ = pre ++ y :: post` and show `y` is `good`.
              obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hy2
              have hnd_pre : pre.Nodup := (List.nodup_append.mp (hsplit ▸ hnd2)).1
              have hnd_ypost : (y :: post).Nodup := (List.nodup_append.mp (hsplit ▸ hnd2)).2.1
              have hdisj_pre : ∀ z ∈ pre, z ≠ y ∧ ∀ u ∈ post, z ≠ u := by
                intro z hz
                have h := (List.nodup_append.mp (hsplit ▸ hnd2)).2.2 z hz
                exact ⟨h y (List.mem_cons_self ..), fun u hu ↦ h u (List.mem_cons_of_mem y hu)⟩
              have hnobig_pre : ∀ z ∈ pre, ¬IsBig g w τ A z :=
                fun z hz ↦ hnobig z (by rw [hsplit]; exact List.mem_append_left _ hz)
              have hnobig_ypost : ∀ z ∈ y :: post, ¬IsBig g w τ A z :=
                fun z hz ↦ hnobig z (by rw [hsplit]; exact List.mem_append_right _ hz)
              set sy := alg.state pre
              have hsy_inv := alg1_nobig_invariants (hk := hk) hg isMonotone hmode hθ_nonneg hw v
                (s₀ := ⊥) hnd_pre (fun _ _ ↦ rfl) hnobig_pre
                (by simp only [KSet.weight_bot, mul_zero, hg0, le_refl])
                (by simp only [KSet.override_bot, sub_self, hg0, mul_zero, le_refl])
              have hsy_disj_ypost : ∀ z ∈ y :: post, sy z = none := by
                intro z hz
                rw [← KSet.not_mem_support_iff]
                intro hmem
                have hsub := alg1_stateFrom_support_subset hk g w τ wBar ε isMonotone ⊥ pre hmem
                rw [KSet.support_bot, Finset.empty_union, List.mem_toFinset] at hsub
                rcases List.mem_cons.mp hz with rfl | hzp
                · exact (hdisj_pre z hsub).1 rfl
                · exact (hdisj_pre z hsub).2 z hzp rfl
              have hsy_y_none : sy y = none := hsy_disj_ypost y (List.mem_cons_self ..)
              have hpost_inv := alg1_nobig_invariants (hk := hk) hg isMonotone hmode hθ_nonneg hw v
                hnd_ypost hsy_disj_ypost hnobig_ypost hsy_inv.2.2.1 hsy_inv.2.2.2
              have hsy_le_final : sy ≤ xFinal := by
                have hst : alg.stateFrom sy (y :: post) = xFinal := by
                  change alg.stateFrom (alg.state pre) (y :: post) = alg.state xs₂
                  rw [hsplit, Cslib.Streaming.Algorithm.state_append]
                rw [← hst]
                exact hpost_inv.1
              -- Since `y ∉ xFinal.support`, `y` was NOT inserted at step `y`.
              set i₂ := argmaxFin hk (fun i ↦ g (sy.insert y i))
              have hnot_added : ¬(θ ≤ marginalGain g sy y i₂ / w y ∧ sy.weight w + w y ≤ A) := by
                intro hadd
                have hstep_eq : alg1Step hk g w τ wBar ε isMonotone sy y = sy.insert y i₂ := by
                  classical
                  unfold alg1Step
                  dsimp only
                  have hnb := hnobig y hy2
                  rw [ite_eq_right (mt (isBig_iff_argmax hk g w τ _ y).mpr hnb), ite_eq_left hadd]
                have hpost_nd : post.Nodup := (List.nodup_cons.mp hnd_ypost).2
                have hstep_disj : ∀ z ∈ post, (sy.insert y i₂) z = none := by
                  intro z hz
                  rw [KSet.insert_apply_of_none hsy_y_none]
                  have hzy : z ≠ y := fun h ↦ (List.nodup_cons.mp hnd_ypost).1 (h ▸ hz)
                  simp only [hzy, ite_false]
                  exact hsy_disj_ypost z (List.mem_cons_of_mem y hz)
                have hnobig_post : ∀ z ∈ post, ¬IsBig g w τ A z :=
                  fun z hz ↦ hnobig_ypost z (List.mem_cons_of_mem y hz)
                have hstep_le : sy.insert y i₂ ≤ xFinal := by
                  have hst : alg.stateFrom (sy.insert y i₂) post = xFinal := by
                    change alg.stateFrom (sy.insert y i₂) post = alg.state xs₂
                    rw [hsplit, Cslib.Streaming.Algorithm.state_append,
                      Cslib.Streaming.Algorithm.stateFrom_cons]
                    change alg.stateFrom (sy.insert y i₂) post =
                      alg.stateFrom (alg1Step hk g w τ wBar ε isMonotone sy y) post
                    rw [hstep_eq]
                  have hgain_ge : θ * w y ≤ marginalGain g sy y i₂ :=
                    (le_div_iff₀ (hw y)).mp hadd.1
                  have hadd_sy := add_marginalGain g sy y i₂
                  have hdens' : θ * (sy.insert y i₂).weight w ≤ g (sy.insert y i₂) := by
                    rw [KSet.weight_insert_of_none w hsy_y_none]
                    have hdens_sy : θ * sy.weight w ≤ g sy := hsy_inv.2.2.1
                    linarith
                  have hmax : ∀ q : Fin k, marginalGain g sy y q ≤ marginalGain g sy y i₂ :=
                    fun q ↦ marginalGain_le_iff.mpr (le_argmaxFin hk (fun i ↦ g (sy.insert y i)) q)
                  have hlem3' : g v - g (v.override (sy.insert y i₂)) ≤
                      (r - 1) * g (sy.insert y i₂) := by
                    have h0 : g v - g (v.override sy) ≤ (r - 1) * g sy := hsy_inv.2.2.2
                    rcases hmode with ⟨rfl, hmono⟩ | ⟨rfl, hk2⟩
                    · have hst' := override_step_le_monotone hg hmono v sy hsy_y_none hmax
                      simp only [r, alg1RatioDenom_true] at h0 ⊢
                      linarith
                    · have hst' := override_step_le_nonmonotone hk2 hg v sy hsy_y_none hmax
                      simp only [r, alg1RatioDenom_false] at h0 ⊢
                      linarith
                  rw [← hst]
                  exact (alg1_nobig_invariants (hk := hk) hg isMonotone hmode hθ_nonneg hw v
                    hpost_nd hstep_disj hnobig_post hdens' hlem3').1
                have hy_in : y ∈ xFinal.support := by
                  refine KSet.support_subset_support hstep_le ?_
                  rw [KSet.support_insert_of_none hsy_y_none]
                  exact Finset.mem_insert_self y sy.support
                exact hy_not_x hy_in
              -- Since `y` is not bad, it fails the threshold (`marginalGain / w y < θ`).
              have hgood : marginalGain g sy y i₂ / w y < θ := by
                by_contra hge
                push Not at hge
                have hgtA : A < sy.weight w + w y := by
                  by_contra hleA
                  push Not at hleA
                  exact hnot_added ⟨hge, hleA⟩
                exact hbad ⟨y, hy, pre, post, hsplit, hge, hgtA⟩
              have horth := hg.orthant_submodular hsy_le_final hxFinal_y_none j
              have hmax_j : marginalGain g sy y j ≤ marginalGain g sy y i₂ :=
                marginalGain_le_iff.mpr (le_argmaxFin hk (fun i ↦ g (sy.insert y i)) j)
              have hlt : marginalGain g sy y i₂ < θ * w y := (div_lt_iff₀ (hw y)).mp hgood
              linarith
        _ = θ * ∑ y ∈ v.support \ xFinal.support, w y := by rw [← Finset.mul_sum]
        _ ≤ θ * ∑ y ∈ v.support, w y := by
            refine mul_le_mul_of_nonneg_left ?_ hθ_nonneg
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun y _ _ ↦ hw_nonneg y
        _ = θ * v.weight w := by rw [KSet.weight_eq_sum_support]
    have hlem1 := lemma1_ksubmodular_upper hg (KSet.le_override_right v xFinal)
    have hdiff_eq : (v.override xFinal).support \ xFinal.support = v.support \ xFinal.support := by
      ext y
      simp only [Finset.mem_sdiff, KSet.mem_support, KSet.override_apply]
      cases hxy : xFinal y <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, not_false_eq_true, not_true_eq_false, and_true, and_false]
    have hsum_eq :
        ∑ y ∈ (v.override xFinal).support \ xFinal.support,
          (v.override xFinal y).elim 0 (fun i ↦ marginalGain g xFinal y i) =
        ∑ y ∈ v.support \ xFinal.support,
          (v y).elim 0 (fun i ↦ marginalGain g xFinal y i) := by
      rw [hdiff_eq]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hnone : xFinal y = none :=
        (KSet.not_mem_support_iff xFinal y).mp (Finset.mem_sdiff.mp hy).2
      rw [KSet.override_apply, hnone]
    rw [hsum_eq] at hlem1
    have hθv_le : θ * v.weight w ≤ ε * τ := by
      calc θ * v.weight w
          ≤ θ * wBar := mul_le_mul_of_nonneg_left hv_w hθ_nonneg
        _ = ε * τ := div_mul_cancel₀ (ε * τ) (ne_of_gt hwBar_pos)
    have hr_pos : 0 < r := by
      cases isMonotone <;> simp only [r, alg1RatioDenom, Bool.false_eq_true, ↓reduceIte] <;>
        norm_num
    rw [div_le_iff₀ hr_pos]
    have hτv : τ ≤ g v := hv_feas
    have hmul : g xFinal * r = (r - 1) * g xFinal + g xFinal := by ring
    have h1ετ : (1 - ε) * τ = τ - ε * τ := by ring
    linarith [hτv, hlem3, hlem1, hsum_le, hθv_le, hmul, h1ετ]

/-- **Lemma 4 (Monotone case)** (`lem4` in `main.tex`, lines 514–516): if `X` contains no `big`
element, then Algorithm 1 returns `x` with `g(x) ≥ (1 - ε) * τ / 2`. -/
theorem lemma4_monotone [Fintype α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0) (hmono : Monotone g)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ wBar ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {v : KSet α k} (hv_feas : IsFeasible g τ v) (hv_w : v.weight w ≤ wBar)
    {xs : List α} (hstream : IsStream xs)
    (hnobig : ∀ x ∈ xs, ¬IsBig g w τ ((3 - ε) / (2 * ε) * wBar) x) :
    (1 - ε) * τ / 2 ≤ g ((alg1Streaming hk g w τ wBar ε true).run xs) := by
  simpa only [alg1RatioDenom, ↓reduceIte] using
    alg1_suffix_utility_ge (hk := hk) hg hg0 hw hτ hε0 hε1 true (Or.inl ⟨rfl, hmono⟩)
      hv_feas hv_w (xs₁ := []) (xs₂ := xs) hstream (fun _ h ↦ nomatch h) hnobig

/-- **Lemma 4 (Non-monotone case)** (`lem4` in `main.tex`, lines 514–516): if `X` contains no
`big` element and `k ≥ 2`, then Algorithm 1 returns `x` with `g(x) ≥ (1 - ε) * τ / 3`. -/
theorem lemma4_nonmonotone [Fintype α] [DecidableEq α] (hk2 : 2 ≤ k)
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ wBar ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {v : KSet α k} (hv_feas : IsFeasible g τ v) (hv_w : v.weight w ≤ wBar)
    {xs : List α} (hstream : IsStream xs)
    (hnobig : ∀ x ∈ xs, ¬IsBig g w τ ((4 - ε) / (3 * ε) * wBar) x) :
    (1 - ε) * τ / 3 ≤ g ((alg1Streaming (by omega : 0 < k) g w τ wBar ε false).run xs) := by
  simpa only [alg1RatioDenom, Bool.false_eq_true, ↓reduceIte] using
    alg1_suffix_utility_ge (hk := by omega) hg hg0 hw hτ hε0 hε1 false (Or.inr ⟨rfl, hk2⟩)
      hv_feas hv_w (xs₁ := []) (xs₂ := xs) hstream (fun _ h ↦ nomatch h) hnobig

/-- Unified Theorem 1 helper covering both monotone (`isMonotone = true`) and non-monotone
(`isMonotone = false`, `k ≥ 2`) cases. -/
theorem alg1_guarantee [Fintype α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ wBar ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (isMonotone : Bool)
    (hmode : (isMonotone = true ∧ Monotone g) ∨ (isMonotone = false ∧ 2 ≤ k))
    {v : KSet α k} (hv_feas : IsFeasible g τ v) (hv_w : v.weight w ≤ wBar)
    {xs : List α} (hstream : IsStream xs) :
    ((alg1Streaming hk g w τ wBar ε isMonotone).run xs).weight w ≤
        alg1CostBound isMonotone wBar ε ∧
      (1 - ε) * τ / alg1RatioDenom isMonotone ≤
        g ((alg1Streaming hk g w τ wBar ε isMonotone).run xs) := by
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ le_of_lt (hw x)
  have hv_ne_bot : v ≠ ⊥ := hv_feas.ne_bot_of_pos hg0 hτ
  have hwBar_pos : 0 < wBar := by
    have hsupp : v.support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hv_ne_bot
      apply KSet.ext
      intro x
      rw [KSet.bot_apply, ← KSet.not_mem_support_iff, hemp]
      exact Finset.notMem_empty x
    obtain ⟨x, hx⟩ := hsupp
    exact lt_of_lt_of_le (hw x) ((KSet.le_weight_of_mem_support hw_nonneg hx).trans hv_w)
  have hA_nonneg : 0 ≤ alg1CostBound isMonotone wBar ε :=
    (le_of_lt hwBar_pos).trans (le_alg1CostBound isMonotone (le_of_lt hwBar_pos) hε0 hε1)
  have hθ_nonneg : 0 ≤ alg1Threshold τ wBar ε :=
    div_nonneg (mul_nonneg (le_of_lt hε0) (le_of_lt hτ)) (le_of_lt hwBar_pos)
  by_cases hbig : ∃ x ∈ xs, IsBig g w τ (alg1CostBound isMonotone wBar ε) x
  · obtain ⟨hw_le, hg_ge⟩ := alg1_of_exists_big hk g isMonotone hA_nonneg hθ_nonneg hw
      hstream.1 hbig
    refine ⟨hw_le, ?_⟩
    have hr_ge1 : 1 ≤ alg1RatioDenom isMonotone := by
      cases isMonotone <;> simp only [alg1RatioDenom, Bool.false_eq_true, ↓reduceIte] <;> norm_num
    have hratio : (1 - ε) * τ / alg1RatioDenom isMonotone ≤ τ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact hratio.trans hg_ge
  · push Not at hbig
    exact ⟨alg1_weight_le hk g w isMonotone hA_nonneg hstream.1,
      alg1_suffix_utility_ge (hk := hk) hg hg0 hw hτ hε0 hε1 isMonotone hmode
        hv_feas hv_w (xs₁ := []) (xs₂ := xs) hstream (fun _ h ↦ nomatch h) hbig⟩

/-- **Theorem 1 (Monotone case)** (`thm1` in `main.tex`, lines 587–589): for a normalized monotone
$k$-submodular function `g`, Algorithm 1 returns `x` with `w(x) ≤ (3 - ε) / (2 * ε) * wBar` and
`g(x) ≥ (1 - ε) * τ / 2`. -/
theorem theorem1_monotone [Fintype α] [DecidableEq α] {hk : 0 < k}
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0) (hmono : Monotone g)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ wBar ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {v : KSet α k} (hv_feas : IsFeasible g τ v) (hv_w : v.weight w ≤ wBar)
    {xs : List α} (hstream : IsStream xs) :
    ((alg1Streaming hk g w τ wBar ε true).run xs).weight w ≤ (3 - ε) / (2 * ε) * wBar ∧
      (1 - ε) * τ / 2 ≤ g ((alg1Streaming hk g w τ wBar ε true).run xs) := by
  simpa only [alg1CostBound, alg1CostFactor, alg1RatioDenom, ↓reduceIte] using
    alg1_guarantee (hk := hk) hg hg0 hw hτ hε0 hε1 true (Or.inl ⟨rfl, hmono⟩) hv_feas hv_w hstream

/-- **Theorem 1 (Non-monotone case)** (`thm1` in `main.tex`, lines 587–589): for a normalized
(possibly non-monotone) $k$-submodular function `g` with `k ≥ 2`, Algorithm 1 returns `x` with
`w(x) ≤ (4 - ε) / (3 * ε) * wBar` and `g(x) ≥ (1 - ε) * τ / 3`. -/
theorem theorem1_nonmonotone [Fintype α] [DecidableEq α] (hk2 : 2 ≤ k)
    {g : KSet α k → ℝ} (hg : IsKSubmodular g) (hg0 : g ⊥ = 0)
    {w : α → ℝ} (hw : ∀ x, 0 < w x) {τ wBar ε : ℝ} (hτ : 0 < τ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {v : KSet α k} (hv_feas : IsFeasible g τ v) (hv_w : v.weight w ≤ wBar)
    {xs : List α} (hstream : IsStream xs) :
    ((alg1Streaming (by omega : 0 < k) g w τ wBar ε false).run xs).weight w ≤
        (4 - ε) / (3 * ε) * wBar ∧
      (1 - ε) * τ / 3 ≤
        g ((alg1Streaming (by omega : 0 < k) g w τ wBar ε false).run xs) := by
  simpa only [alg1CostBound, alg1CostFactor, alg1RatioDenom, Bool.false_eq_true, ↓reduceIte] using
    alg1_guarantee (hk := by omega) hg hg0 hw hτ hε0 hε1 false (Or.inr ⟨rfl, hk2⟩)
      hv_feas hv_w hstream

end Lemma4AndTheorem1

end Papers.arxiv_2312_03593
