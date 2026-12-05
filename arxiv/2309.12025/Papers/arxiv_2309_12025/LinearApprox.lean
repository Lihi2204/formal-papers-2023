module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung T. K. Ha, Canh V. Pham, Tan D. Tran,
   Huan X. Hoang, "Robust Approximation Algorithms for Non-monotone $k$-Submodular Maximization
   under a Knapsack Constraint", arXiv:2309.12025 (v1), https://arxiv.org/abs/2309.12025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2309_12025.Defs
public import Papers.arxiv_2309_12025.Override
public import Papers.arxiv_2309_12025.Submodular
public import Papers.arxiv_2309_12025.Knapsack

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear Approximation Algorithm ($\mathsf{LAA}$) for Non-monotone $\mathsf{kSMK}$

This module formalizes Section IV.A (Algorithm 1 $\mathsf{LAA}$, Lemmas 1–4, and Theorem 1) of
Dung T. K. Ha, Canh V. Pham, Tan D. Tran, and Huan X. Hoang, *Robust Approximation Algorithms for
Non-monotone $k$-Submodular Maximization under a Knapsack Constraint* (`arXiv:2309.12025v1`) on
canonical `Optimization.KSubpartition` carriers.

## Main declarations & source correspondence

* `marginalGain_argmax_nonneg`, `override_step_le_two_gain`: one-step hybrid override bound.
* `laaSuffix`, `LaaState`, `LaaResult`, `laa`: repaired single-pass $\mathsf{LAA}$
  (`KSE.tex`, lines 302–329, 355–385, 570–678).
* `laa_lemma1`–`laa_lemma4`, `laa_theorem1`: $1/19$-approximation guarantee and $\le nk + 1$
  query bound (Line 3 maximizes $\Delta_{(e,i)} f(\mathbf{x})$ for $c(e) \le B/2$; evaluating
  $f(\mathbf{x}')$ adds at most $1$ query when $c(\mathbf{x}) > B$; Lemma 3 holds with factor $2$
  and hence $4$). See `ErrataCounterexamples.lean` for `laaLiteral_counterexample`.
-/

public section

namespace Papers.arxiv_2309_12025
open Finset Function Optimization
open scoped BigOperators

section OverrideStep
variable {k : ℕ} {V : Type*} [DecidableEq V]

private theorem exists_ne_fin (hk : 2 ≤ k) (i : Fin k) : ∃ l : Fin k, l ≠ i :=
  if hi : i.val = 0 then
    ⟨⟨1, by omega⟩, fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega⟩
  else ⟨⟨0, by omega⟩, fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega⟩

/-- Any coordinate $i$ maximizing marginal gain at $e \notin \mathrm{supp}(\mathbf{x})$ has
$\Delta_{(e,i)} f(\mathbf{x}) \ge 0$ when $f$ is $k$-submodular and $k \ge 2$. -/
theorem marginalGain_argmax_nonneg {f : KSet k V → ℝ} (hf : IsKSubmodular f) (hk : 2 ≤ k)
    {x : KSet k V} {e : V} (hex : e ∉ x.supp) (i : Fin k)
    (hmax : ∀ j : Fin k, marginalGain f e j x ≤ marginalGain f e i x) :
    0 ≤ marginalGain f e i x :=
  let ⟨j, hj⟩ := exists_marginalGain_nonneg hf.isPairwiseMonotone hk hex; hj.trans (hmax j)

/-- One-step hybrid override inequality: for $\mathbf{x}' = \mathbf{x} \sqcup (e, i)$ with
$e \notin \mathrm{supp}(\mathbf{x})$ and $i \in \arg\max_{j \in [k]} \Delta_{(e,j)} f(\mathbf{x})$,
$f((\mathbf{o} \sqcup \mathbf{x}) \sqcup \mathbf{x}) -
f((\mathbf{o} \sqcup \mathbf{x}') \sqcup \mathbf{x}') \le 2(f(\mathbf{x}') - f(\mathbf{x}))$. -/
theorem override_step_le_two_gain {f : KSet k V → ℝ} (hf : IsKSubmodular f) (hk : 2 ≤ k)
    (o x : KSet k V) {e : V} (hex : e ∉ x.supp) (i : Fin k)
    (hmax : ∀ j : Fin k, marginalGain f e j x ≤ marginalGain f e i x) :
    f ((o.sqcup x).sqcup x) -
        f ((o.sqcup (x.sqcup (kSingleton e i))).sqcup (x.sqcup (kSingleton e i))) ≤
      2 * (f (x.sqcup (kSingleton e i)) - f x) := by
  have hgain_nn : 0 ≤ f (x.sqcup (kSingleton e i)) - f x := by
    rw [← marginalGain_eq_sqcup_kSingleton hex i]
    exact marginalGain_argmax_nonneg hf hk hex i hmax
  by_cases heo : e ∈ o.supp
  · rcases KSubpartition.mem_supp_iff.mp heo with ⟨m, hm⟩; by_cases hmi : m = i
    · subst hmi; rw [sqcup_sqcup_kSingleton_of_mem_same o x hm hex]; linarith
    · rcases sqcup_sqcup_prev_rel o x hm hmi hex with ⟨he_mid, hx_le, hprev, hnext⟩
      have hpm := hf.isPairwiseMonotone ((o.sqcup (x.sqcup (kSingleton e i))).sqcup x) hmi he_mid
      change 0 ≤ marginalGain f e m _ + marginalGain f e i _ at hpm
      rw [marginalGain_eq_sqcup_kSingleton he_mid m, marginalGain_eq_sqcup_kSingleton he_mid i,
        ← hprev, ← hnext] at hpm
      have hos := hf.isOrthantSubmodular hx_le m he_mid
      change marginalGain f e m _ ≤ marginalGain f e m _ at hos
      rw [marginalGain_eq_sqcup_kSingleton he_mid m, ← hprev] at hos
      have hmax_m := hmax m; rw [marginalGain_eq_sqcup_kSingleton hex i] at hmax_m; linarith
  · rcases exists_ne_fin hk i with ⟨l, hli⟩
    have he_prev : e ∉ ((o.sqcup x).sqcup x).supp := by
      rw [supp_sqcup_sqcup_self, Finset.mem_union]; exact not_or.mpr ⟨heo, hex⟩
    have hpm := hf.isPairwiseMonotone ((o.sqcup x).sqcup x) hli.symm he_prev
    change 0 ≤ marginalGain f e i _ + marginalGain f e l _ at hpm
    rw [marginalGain_eq_sqcup_kSingleton he_prev i, marginalGain_eq_sqcup_kSingleton he_prev l,
      ← sqcup_sqcup_kSingleton_of_notMem_supp o x heo hex i] at hpm
    have hos := hf.isOrthantSubmodular (le_sqcup_sqcup_self o x) l he_prev
    change marginalGain f e l _ ≤ marginalGain f e l _ at hos
    rw [marginalGain_eq_sqcup_kSingleton he_prev l] at hos
    have hmax_l := hmax l; rw [marginalGain_eq_sqcup_kSingleton hex i] at hmax_l; linarith
end OverrideStep

section LaaAlgorithm
variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Largest index `j ≤ n` for which the suffix of `ps` of length `j` has cost at most `B`. -/
@[expose] noncomputable def laaSuffixLenGo (c : V → ℝ) (B : ℝ) (ps : List (V × Fin k)) : ℕ → ℕ
  | 0 => 0
  | n + 1 => by
    classical
    exact if kCost c (kOfPairs (ps.drop (ps.length - (n + 1)))) ≤ B then n + 1
      else laaSuffixLenGo c B ps n

private theorem laaSuffixLenGo_le (c : V → ℝ) (B : ℝ) (ps : List (V × Fin k)) (n : ℕ) :
    laaSuffixLenGo c B ps n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [laaSuffixLenGo]; split_ifs <;> [exact le_rfl; exact ih.trans (Nat.le_succ n)]

private theorem laaSuffixLenGo_spec {c : V → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (ps : List (V × Fin k)) (n : ℕ) :
    kCost c (kOfPairs (ps.drop (ps.length - laaSuffixLenGo c B ps n))) ≤ B := by
  induction n with
  | zero => simpa [laaSuffixLenGo] using hB
  | succ n ih => rw [laaSuffixLenGo]; split_ifs with h <;> [exact h; exact ih]

private theorem le_laaSuffixLenGo (c : V → ℝ) (B : ℝ) (ps : List (V × Fin k)) {n j : ℕ}
    (hj : j ≤ n) (hPj : kCost c (kOfPairs (ps.drop (ps.length - j))) ≤ B) :
    j ≤ laaSuffixLenGo c B ps n := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hj]; exact le_rfl
  | succ n ih =>
    rw [laaSuffixLenGo]; split_ifs with h
    · exact hj
    · exact (Nat.eq_or_lt_of_le hj).elim (fun hEq ↦ False.elim (h (hEq ▸ hPj)))
        fun hlt ↦ ih (Nat.lt_succ_iff.mp hlt)

private theorem not_of_laaSuffixLenGo_lt {c : V → ℝ} {B : ℝ} {ps : List (V × Fin k)} {n : ℕ}
    (hlt : laaSuffixLenGo c B ps n < n) :
    ¬ kCost c (kOfPairs (ps.drop (ps.length - (laaSuffixLenGo c B ps n + 1)))) ≤ B := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hlt)
  | succ n ih =>
    rw [laaSuffixLenGo] at hlt ⊢; split_ifs at hlt ⊢ with h
    · exact False.elim (lt_irrefl _ hlt)
    · rcases Nat.eq_or_lt_of_le (laaSuffixLenGo_le c B ps n) with heq | hlt'
      · rw [heq]; exact h
      · exact ih hlt'

/-- Length of the longest suffix of `ps` whose $k$-set has cost at most $B$. -/
@[expose] noncomputable def laaSuffixLen (c : V → ℝ) (B : ℝ) (ps : List (V × Fin k)) : ℕ :=
  laaSuffixLenGo c B ps ps.length

theorem laaSuffixLen_le (c : V → ℝ) (B : ℝ) (ps : List (V × Fin k)) :
    laaSuffixLen c B ps ≤ ps.length := laaSuffixLenGo_le c B ps ps.length

/-- The suffix $k$-set $\mathbf{x}'$ selected at the end of Algorithm 1 ($\mathsf{LAA}$). -/
@[expose] noncomputable def laaSuffix (c : V → ℝ) (B : ℝ) (ps : List (V × Fin k)) : KSet k V :=
  kOfPairs (ps.drop (ps.length - laaSuffixLen c B ps))

theorem laaSuffix_def (c : V → ℝ) (B : ℝ) (ps : List (V × Fin k)) :
    laaSuffix c B ps = kOfPairs (ps.drop (ps.length - laaSuffixLen c B ps)) := rfl

/-- Whenever $B \ge 0$, the suffix $\mathbf{x}'$ selected by $\mathsf{LAA}$ is knapsack-feasible. -/
theorem laaSuffix_feasible (c : V → ℝ) {B : ℝ} (hB : 0 ≤ B) (ps : List (V × Fin k)) :
    IsKnapsackFeasible c B (laaSuffix c B ps) := by
  rw [laaSuffix_def, isKnapsackFeasible_iff]; exact laaSuffixLenGo_spec hB ps ps.length

/-- If the full sequence `ps` already has cost at most $B$, then $\mathbf{x}' = \mathbf{x}$. -/
theorem laaSuffix_eq_kOfPairs_of_feasible {c : V → ℝ} {B : ℝ} (ps : List (V × Fin k))
    (hfeas : IsKnapsackFeasible c B (kOfPairs ps)) : laaSuffix c B ps = kOfPairs ps := by
  have hle := le_antisymm (laaSuffixLen_le c B ps)
    (le_laaSuffixLenGo c B ps le_rfl (by simpa [isKnapsackFeasible_iff] using hfeas))
  rw [laaSuffix_def, hle, Nat.sub_self, List.drop_zero]

/-- Among all feasible suffixes of `ps`, `laaSuffix c B ps` maximizes cost for `0 ≤ c`. -/
theorem laaSuffix_max_cost {c : V → ℝ} (hc : ∀ e, 0 ≤ c e) {B : ℝ} {ps : List (V × Fin k)}
    {j : ℕ} (hj : j ≤ ps.length)
    (hfeas : IsKnapsackFeasible c B (kOfPairs (ps.drop (ps.length - j)))) :
    kCost c (kOfPairs (ps.drop (ps.length - j))) ≤ kCost c (laaSuffix c B ps) := by
  have hj_le : j ≤ laaSuffixLen c B ps :=
    le_laaSuffixLenGo c B ps hj (isKnapsackFeasible_iff.mp hfeas)
  have hsublist :
      (ps.drop (ps.length - j)).Sublist (ps.drop (ps.length - laaSuffixLen c B ps)) := by
    rw [show ps.length - j = (ps.length - laaSuffixLen c B ps) +
      ((ps.length - j) - (ps.length - laaSuffixLen c B ps)) by omega, ← List.drop_drop]
    exact List.drop_sublist _ _
  rw [laaSuffix_def]; apply kCost_le_of_supp_subset hc
  intro e he; rw [supp_kOfPairs, List.mem_toFinset, List.mem_map] at he ⊢
  rcases he with ⟨p, hp, rfl⟩; exact ⟨p, hsublist.mem hp, rfl⟩

private theorem laaSuffix_cost_gt_half {c : V → ℝ} {B : ℝ} (hB : 0 ≤ B)
    {ps : List (V × Fin k)} (hnodup : (ps.map Prod.fst).Nodup)
    (hsmall : ∀ p ∈ ps, c p.1 ≤ B / 2) (hgt : B < kCost c (kOfPairs ps)) :
    B / 2 < kCost c (laaSuffix c B ps) := by
  set T := laaSuffixLen c B ps
  have hT_lt : T < ps.length := by
    by_contra hge
    have hle : T = ps.length := le_antisymm (laaSuffixLen_le c B ps) (not_lt.mp hge)
    have hfeas := isKnapsackFeasible_iff.mp (laaSuffix_feasible c hB ps)
    rw [laaSuffix_def] at hfeas; change kCost c (kOfPairs (ps.drop (ps.length - T))) ≤ B at hfeas
    rw [hle, Nat.sub_self, List.drop_zero] at hfeas; linarith
  have hB_lt : B < kCost c (kOfPairs (ps.drop (ps.length - (T + 1)))) :=
    lt_of_not_ge (not_of_laaSuffixLenGo_lt hT_lt)
  set Q := ps.length - T; have hQ_lt : Q - 1 < ps.length := by omega
  have hdrop : ps.drop (Q - 1) = ps[Q - 1] :: ps.drop Q := by
    have h : ps[Q - 1] :: ps.drop (Q - 1 + 1) = ps.drop (Q - 1) := List.cons_getElem_drop_succ
    rw [← h, show Q - 1 + 1 = Q by omega]
  have hnd (m) : ((ps.drop m).map Prod.fst).Nodup :=
    hnodup.sublist ((List.drop_sublist _ _).map Prod.fst)
  rw [show ps.length - (T + 1) = Q - 1 by omega, kCost_kOfPairs_of_nodup c (hnd _), hdrop,
    List.map_cons, List.sum_cons, ← kCost_kOfPairs_of_nodup c (hnd _)] at hB_lt
  rw [laaSuffix_def]; change B / 2 < kCost c (kOfPairs (ps.drop Q))
  linarith [hsmall _ (List.getElem_mem hQ_lt)]

/-- State maintained during the single-pass loop of Algorithm 1 ($\mathsf{LAA}$). -/
@[ext] structure LaaState (k : ℕ) (V : Type*) where
  /-- Ordered list of `(element, coordinate)` pairs added to $\mathbf{x}$. -/
  pairs : List (V × Fin k)
  /-- Best singleton $k$-set seen so far in $V_1 = \{e \in V : c(e) > B/2\}$. -/
  s1 : KSet k V
  /-- Number of oracle queries to $f$ made during the loop. -/
  loopQueries : ℕ

/-- Output and query summary returned by Algorithm 1 ($\mathsf{LAA}$). -/
@[ext] structure LaaResult (k : ℕ) (V : Type*) where
  /-- Final ordered pair list of $\mathbf{x}$. -/
  finalPairs : List (V × Fin k)
  /-- Best singleton $k$-set found on $V_1$. -/
  s1 : KSet k V
  /-- Full small-item candidate $\mathbf{x} = \mathbf{x}^t$ at the end of the loop. -/
  x : KSet k V
  /-- Feasible suffix $\mathbf{x}'$ extracted from `finalPairs`. -/
  suffix : KSet k V
  /-- Returned solution $\mathbf{s} \in \{\mathbf{s}_1, \mathbf{x}'\}$ maximizing $f$. -/
  output : KSet k V
  /-- Oracle queries executed inside the single-pass loop. -/
  loopQueries : ℕ
  /-- Total oracle queries including the optional evaluation of $f(\mathbf{x}')$. -/
  totalQueries : ℕ

/-- One streaming step of repaired Algorithm 1 ($\mathsf{LAA}$) on incoming element `e : V`. -/
@[expose] noncomputable def laaStep (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (st : LaaState k V) (e : V) : LaaState k V := by
  classical
  exact if B / 2 < c e then
    let cand := kSingleton e (argmaxFin (by omega) fun j : Fin k ↦ f (kSingleton e j))
    { pairs := st.pairs, s1 := if f st.s1 < f cand then cand else st.s1,
      loopQueries := st.loopQueries + k }
  else
    let x := kOfPairs st.pairs
    let i := argmaxFin (by omega) fun j : Fin k ↦ marginalGain f e j x
    { pairs := if c e * f x / B ≤ marginalGain f e i x then st.pairs ++ [(e, i)] else st.pairs,
      s1 := st.s1, loopQueries := st.loopQueries + k }

@[simp] theorem laaStep_loopQueries (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (st : LaaState k V) (e : V) : (laaStep f c B hk st e).loopQueries = st.loopQueries + k := by
  dsimp only [laaStep]; split_ifs <;> rfl

theorem laaStep_of_gt {f : KSet k V → ℝ} {c : V → ℝ} {B : ℝ} (hk : 2 ≤ k)
    (st : LaaState k V) {e : V} (hgt : B / 2 < c e) :
    (laaStep f c B hk st e).pairs = st.pairs ∧
      ∃ i : Fin k, (∀ j : Fin k, f (kSingleton e j) ≤ f (kSingleton e i)) ∧
        ((laaStep f c B hk st e).s1 = kSingleton e i ∧ f st.s1 < f (kSingleton e i) ∨
          (laaStep f c B hk st e).s1 = st.s1 ∧ f (kSingleton e i) ≤ f st.s1) := by
  dsimp only [laaStep]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt))]
  refine ⟨rfl, _, fun j ↦ le_argmaxFin (by omega) (fun m : Fin k ↦ f (kSingleton e m)) j, ?_⟩
  dsimp only; split_ifs with hlt <;> [exact Or.inl ⟨rfl, hlt⟩; exact Or.inr ⟨rfl, le_of_not_gt hlt⟩]

theorem laaStep_of_le {f : KSet k V → ℝ} {c : V → ℝ} {B : ℝ} (hk : 2 ≤ k)
    (st : LaaState k V) {e : V} (hle : c e ≤ B / 2) :
    (laaStep f c B hk st e).s1 = st.s1 ∧ ∃ i : Fin k,
      (∀ j : Fin k, marginalGain f e j (kOfPairs st.pairs) ≤
        marginalGain f e i (kOfPairs st.pairs)) ∧
      ((laaStep f c B hk st e).pairs = st.pairs ++ [(e, i)] ∧
          c e * f (kOfPairs st.pairs) / B ≤ marginalGain f e i (kOfPairs st.pairs) ∨
        (laaStep f c B hk st e).pairs = st.pairs ∧
          marginalGain f e i (kOfPairs st.pairs) < c e * f (kOfPairs st.pairs) / B) := by
  dsimp only [laaStep]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_ge hle h))]
  refine ⟨rfl, _, fun j ↦ le_argmaxFin (by omega)
    (fun m : Fin k ↦ marginalGain f e m (kOfPairs st.pairs)) j, ?_⟩
  dsimp only; split_ifs with hc <;> [exact Or.inl ⟨rfl, hc⟩; exact Or.inr ⟨rfl, lt_of_not_ge hc⟩]

/-- Single-pass loop execution of repaired Algorithm 1 ($\mathsf{LAA}$) over `stream`. -/
@[expose] noncomputable def laaRun (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (stream : List V) : LaaState k V := stream.foldl (laaStep f c B hk) ⟨[], ⊥, 0⟩

theorem laaRun_def (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) (s : List V) :
    laaRun f c B hk s = s.foldl (laaStep f c B hk) ⟨[], ⊥, 0⟩ := rfl
@[simp] theorem laaRun_nil (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) :
    laaRun f c B hk [] = ⟨[], ⊥, 0⟩ := rfl
theorem laaRun_append_singleton (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (pref : List V) (e : V) :
    laaRun f c B hk (pref ++ [e]) = laaStep f c B hk (laaRun f c B hk pref) e := by
  simp [laaRun_def, List.foldl_append]

/-- Full repaired Algorithm 1 ($\mathsf{LAA}$). -/
@[expose] noncomputable def laa (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (stream : List V) : LaaResult k V := by
  classical
  exact let st := laaRun f c B hk stream; let x := kOfPairs st.pairs
    let x' := laaSuffix c B st.pairs
    { finalPairs := st.pairs, s1 := st.s1, x := x, suffix := x',
      output := if f st.s1 < f x' then x' else st.s1, loopQueries := st.loopQueries,
      totalQueries := st.loopQueries + if B < kCost c x then 1 else 0 }

@[simp] theorem laa_finalPairs (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) (s : List V) :
    (laa f c B hk s).finalPairs = (laaRun f c B hk s).pairs := rfl
@[simp] theorem laa_s1 (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) (s : List V) :
    (laa f c B hk s).s1 = (laaRun f c B hk s).s1 := rfl
@[simp] theorem laa_x (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) (s : List V) :
    (laa f c B hk s).x = kOfPairs (laaRun f c B hk s).pairs := rfl
@[simp] theorem laa_suffix (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) (s : List V) :
    (laa f c B hk s).suffix = laaSuffix c B (laaRun f c B hk s).pairs := rfl
@[simp] theorem laa_loopQueries (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) (s : List V) :
    (laa f c B hk s).loopQueries = (laaRun f c B hk s).loopQueries := rfl

theorem laa_output_mem (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) (s : List V) :
    (laa f c B hk s).output = (laa f c B hk s).s1 ∨
      (laa f c B hk s).output = (laa f c B hk s).suffix := by
  dsimp only [laa]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

theorem f_s1_le_f_output (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) (s : List V) :
    f (laa f c B hk s).s1 ≤ f (laa f c B hk s).output := by
  dsimp only [laa]; split_ifs with h <;> [exact h.le; exact le_rfl]

theorem f_suffix_le_f_output (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) (s : List V) :
    f (laa f c B hk s).suffix ≤ f (laa f c B hk s).output := by
  dsimp only [laa]; split_ifs with h <;> [exact le_rfl; exact le_of_not_gt h]

/-- Exact query count of the single-pass loop in $\mathsf{LAA}$. -/
theorem laa_loopQueries_eq (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (stream : List V) : (laa f c B hk stream).loopQueries = stream.length * k := by
  rw [laa_loopQueries]; induction stream using List.reverseRecOn with
  | nil => simp
  | append_singleton pref e ih =>
    rw [laaRun_append_singleton, laaStep_loopQueries, ih, List.length_append, List.length_singleton,
      Nat.add_mul, Nat.one_mul]

/-- Total oracle query bound for $\mathsf{LAA}$ ($\le nk + 1$). -/
theorem laa_totalQueries_le (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (stream : List V) : (laa f c B hk stream).totalQueries ≤ stream.length * k + 1 := by
  have hloop := laa_loopQueries_eq f c B hk stream; dsimp only [laa] at hloop ⊢; split_ifs <;> omega

private structure LaaInv (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ)
    (stream : List V) (st : LaaState k V) : Prop where
  pairs_sub : ∀ p ∈ st.pairs, p.1 ∈ stream ∧ c p.1 ≤ B / 2
  pairs_nodup : (st.pairs.map Prod.fst).Nodup
  pairs_step : ∀ j (hj : j < st.pairs.length),
    (∀ m : Fin k, marginalGain f st.pairs[j].1 m (kOfPairs (st.pairs.take j)) ≤
      marginalGain f st.pairs[j].1 st.pairs[j].2 (kOfPairs (st.pairs.take j))) ∧
    c st.pairs[j].1 * f (kOfPairs (st.pairs.take j)) / B ≤
      marginalGain f st.pairs[j].1 st.pairs[j].2 (kOfPairs (st.pairs.take j))
  rejected : ∀ e ∈ stream, c e ≤ B / 2 → e ∉ st.pairs.map Prod.fst →
    ∃ j ≤ st.pairs.length, ∀ m : Fin k,
      marginalGain f e m (kOfPairs (st.pairs.take j)) <
        c e * f (kOfPairs (st.pairs.take j)) / B
  s1_shape : st.s1 = ⊥ ∨ ∃ e ∈ stream, ∃ i : Fin k, B / 2 < c e ∧ st.s1 = kSingleton e i
  s1_max : ∀ e ∈ stream, B / 2 < c e → ∀ i : Fin k, f (kSingleton e i) ≤ f st.s1

private theorem laaRun_inv (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    {stream : List V} (hnodup : stream.Nodup) : LaaInv f c B stream (laaRun f c B hk stream) := by
  induction stream using List.reverseRecOn with
  | nil => exact ⟨by simp, by simp, by simp, by simp, Or.inl rfl, by simp⟩
  | append_singleton pref e ih =>
    rw [List.nodup_append] at hnodup; have hih := ih hnodup.1
    rw [laaRun_append_singleton]; set st := laaRun f c B hk pref
    have hsub_keep {ps : List (V × Fin k)} (hp : ps = st.pairs) (p : V × Fin k) (hm : p ∈ ps) :
        p.1 ∈ pref ++ [e] ∧ c p.1 ≤ B / 2 :=
      ⟨List.mem_append_left _ (hih.pairs_sub p (hp ▸ hm)).1, (hih.pairs_sub p (hp ▸ hm)).2⟩
    have hs1_keep {s : KSet k V} (heq : s = st.s1) :
        s = ⊥ ∨ ∃ a ∈ pref ++ [e], ∃ j : Fin k, B / 2 < c a ∧ s = kSingleton a j :=
      heq ▸ hih.s1_shape.imp id fun ⟨a, ha, j, hca, hseq⟩ ↦
        ⟨a, List.mem_append_left _ ha, j, hca, hseq⟩
    rcases lt_or_ge (B / 2) (c e) with hgt | hce_le
    · rcases laaStep_of_gt (f := f) hk st hgt with ⟨hpairs, i, himax, hs1_case⟩
      have hs1_le : f st.s1 ≤ f (laaStep f c B hk st e).s1 := by
        rcases hs1_case with ⟨heq, hlt⟩ | ⟨heq, _⟩ <;> [exact heq ▸ hlt.le; exact heq ▸ le_rfl]
      have hcand_le : f (kSingleton e i) ≤ f (laaStep f c B hk st e).s1 := by
        rcases hs1_case with ⟨heq, _⟩ | ⟨heq, hle⟩ <;> [exact heq ▸ le_rfl; exact heq ▸ hle]
      refine ⟨hsub_keep hpairs, by simpa [hpairs] using hih.pairs_nodup,
        by simpa [hpairs] using hih.pairs_step, fun a ha hca hanot ↦ ?_, ?_, fun a ha hca m ↦ ?_⟩
      · rw [hpairs] at hanot ⊢; rcases List.mem_append.mp ha with hap | hae
        · exact hih.rejected a hap hca hanot
        · rw [List.mem_singleton] at hae; subst hae; linarith
      · exact hs1_case.elim (fun ⟨heq, _⟩ ↦
          Or.inr ⟨e, List.mem_append_right _ (List.mem_singleton_self e), i, hgt, heq⟩)
          fun ⟨heq, _⟩ ↦ hs1_keep heq
      · rcases List.mem_append.mp ha with hap | hae
        · exact (hih.s1_max a hap hca m).trans hs1_le
        · rw [List.mem_singleton] at hae; subst hae; exact (himax m).trans hcand_le
    · rcases laaStep_of_le (f := f) hk st hce_le with ⟨hs1_eq, i, hmax, hpairs_case⟩
      have hs1_max' (a : V) (ha : a ∈ pref ++ [e]) (hca : B / 2 < c a) (m : Fin k) :
          f (kSingleton a m) ≤ f (laaStep f c B hk st e).s1 := by
        rw [hs1_eq]; rcases List.mem_append.mp ha with hap | hae
        · exact hih.s1_max a hap hca m
        · rw [List.mem_singleton] at hae; subst hae; linarith
      rcases hpairs_case with ⟨hpairs, hcond⟩ | ⟨hpairs, hrej⟩
      · have he_not : e ∉ st.pairs.map Prod.fst := fun h ↦ by
          rcases List.mem_map.mp h with ⟨p, hp, rfl⟩
          exact hnodup.2.2 p.1 (hih.pairs_sub p hp).1 p.1 (List.mem_singleton_self _) rfl
        refine ⟨fun p hp ↦ ?_, ?_, fun j hj ↦ ?_, fun a ha hca hanot ↦ ?_,
          hs1_keep hs1_eq, hs1_max'⟩
        · rw [hpairs] at hp; rcases List.mem_append.mp hp with hp' | hpe
          · exact ⟨List.mem_append_left _ (hih.pairs_sub p hp').1, (hih.pairs_sub p hp').2⟩
          · rw [List.mem_singleton] at hpe; subst hpe
            exact ⟨List.mem_append_right _ (List.mem_singleton_self e), hce_le⟩
        · rw [hpairs, List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hih.pairs_nodup, List.nodup_singleton e, fun a ha b hb hab ↦ ?_⟩
          rw [List.mem_singleton] at hb; subst hb; exact he_not (hab ▸ ha)
        · rw [hpairs, List.length_append, List.length_singleton] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
          · simp only [hpairs, List.getElem_append_left hjlt, List.take_append_of_le_length hjlt.le]
            exact hih.pairs_step j hjlt
          · simp only [hpairs, List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_singleton, List.take_left]; exact ⟨hmax, hcond⟩
        · rw [hpairs, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
            not_or] at hanot
          rcases List.mem_append.mp ha with hap | hae
          · rcases hih.rejected a hap hca hanot.1 with ⟨j, hj, hmj⟩
            exact ⟨j, by rw [hpairs, List.length_append]; omega,
              fun m ↦ by rw [hpairs, List.take_append_of_le_length hj]; exact hmj m⟩
          · rw [List.mem_singleton] at hae; exact False.elim (hanot.2 hae)
      · refine ⟨hsub_keep hpairs, by simpa [hpairs] using hih.pairs_nodup,
          by simpa [hpairs] using hih.pairs_step, fun a ha hca hanot ↦ ?_,
          hs1_keep hs1_eq, hs1_max'⟩
        rw [hpairs] at hanot ⊢; rcases List.mem_append.mp ha with hap | hae
        · exact hih.rejected a hap hca hanot
        · rw [List.mem_singleton] at hae; subst hae
          exact ⟨st.pairs.length, le_rfl, fun m ↦ by
            rw [List.take_length]; exact (hmax m).trans_lt hrej⟩

private theorem kOfPairs_take_succ {ps : List (V × Fin k)} (hnodup : (ps.map Prod.fst).Nodup)
    {j : ℕ} (hj : j < ps.length) :
    ps[j].1 ∉ (kOfPairs (ps.take j)).supp ∧
      kOfPairs (ps.take (j + 1)) =
        (kOfPairs (ps.take j)).sqcup (kSingleton ps[j].1 ps[j].2) := by
  have htake : ps.take (j + 1) = ps.take j ++ [ps[j]] := List.take_add_one.trans (by simp [hj])
  have hnot : ps[j].1 ∉ (ps.take j).map Prod.fst := by
    have hnd := hnodup.sublist ((List.take_sublist (j + 1) ps).map Prod.fst)
    rw [htake, List.map_append, List.map_singleton, List.nodup_append] at hnd
    exact fun hm ↦ hnd.2.2 ps[j].1 hm ps[j].1 (List.mem_singleton_self _) rfl
  exact ⟨by simpa [supp_kOfPairs] using hnot,
    by rw [htake, kOfPairs_append_singleton_of_notMem hnot]⟩

private theorem laa_prefix_f_mono {f : KSet k V → ℝ} (hf : IsKSubmodular f) (c : V → ℝ) (B : ℝ)
    (hk : 2 ≤ k) {stream : List V} (hnodup : stream.Nodup) {m n : ℕ} (hmn : m ≤ n)
    (hn : n ≤ (laaRun f c B hk stream).pairs.length) :
    f (kOfPairs ((laaRun f c B hk stream).pairs.take m)) ≤
      f (kOfPairs ((laaRun f c B hk stream).pairs.take n)) := by
  have hinv := laaRun_inv f c B hk hnodup
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hmn]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · have ih' := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_lt hn)
      rcases kOfPairs_take_succ hinv.pairs_nodup hn with ⟨hnot, hjoin⟩
      have hnn := marginalGain_argmax_nonneg hf hk hnot _ (hinv.pairs_step n hn).1
      rw [marginalGain_eq_sqcup_kSingleton hnot, ← hjoin] at hnn; linarith

/-- **Lemma 1**: For every $0 \le j \le t$ and any $k$-set $\mathbf{o}_2$,
$f(\mathbf{o}_2) - f((\mathbf{o}_2 \sqcup \mathbf{x}^j) \sqcup \mathbf{x}^j) \le
2 f(\mathbf{x}^j)$. -/
theorem laa_lemma1 {f : KSet k V → ℝ} (hf : IsKSubmodular f) (hf0 : f ⊥ = 0)
    (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) {stream : List V} (hnodup : stream.Nodup)
    (o₂ : KSet k V) {j : ℕ} (hj : j ≤ (laaRun f c B hk stream).pairs.length) :
    f o₂ -
        f ((o₂.sqcup (kOfPairs ((laaRun f c B hk stream).pairs.take j))).sqcup
          (kOfPairs ((laaRun f c B hk stream).pairs.take j))) ≤
      2 * f (kOfPairs ((laaRun f c B hk stream).pairs.take j)) := by
  have hinv := laaRun_inv f c B hk hnodup
  induction j with
  | zero => simp [hf0]
  | succ j ih =>
    have hih := ih (Nat.le_of_lt hj)
    rcases kOfPairs_take_succ hinv.pairs_nodup hj with ⟨hnot, hjoin⟩
    have hov := override_step_le_two_gain hf hk o₂
      (kOfPairs ((laaRun f c B hk stream).pairs.take j)) hnot _ (hinv.pairs_step j hj).1
    rw [← hjoin] at hov; linarith

/-- **Lemma 2**: The selected suffix $\mathbf{x}'$ satisfies
$f(\mathbf{x}^t) \le 3 f(\mathbf{x}')$, i.e., $f(\mathbf{x}') \ge f(\mathbf{x}^t) / 3$. -/
theorem laa_lemma2 {f : KSet k V → ℝ} (hf : IsKSubmodular f) (hf0 : f ⊥ = 0)
    (hf_nn : ∀ x, 0 ≤ f x) {c : V → ℝ} (hc : ∀ e, 0 ≤ c e) {B : ℝ} (hB : 0 < B)
    (hk : 2 ≤ k) {stream : List V} (hnodup : stream.Nodup) :
    f (laa f c B hk stream).x ≤ 3 * f (laa f c B hk stream).suffix := by
  rw [laa_x, laa_suffix]; set ps := (laaRun f c B hk stream).pairs
  by_cases hfeas : kCost c (kOfPairs ps) ≤ B
  · rw [laaSuffix_eq_kOfPairs_of_feasible ps (isKnapsackFeasible_iff.mpr hfeas)]
    linarith [hf_nn (kOfPairs ps)]
  · have hinv := laaRun_inv f c B hk hnodup
    have hsuff_gt := laaSuffix_cost_gt_half hB.le
      hinv.pairs_nodup (fun p hp ↦ (hinv.pairs_sub p hp).2) (lt_of_not_ge hfeas)
    set Q := ps.length - laaSuffixLen c B ps
    have hsplit : ps = ps.take Q ++ ps.drop Q := (List.take_append_drop Q ps).symm
    have hnd_split : ((ps.take Q ++ ps.drop Q).map Prod.fst).Nodup := by
      simpa [← hsplit] using hinv.pairs_nodup
    have hdisj : Disjoint (kOfPairs (ps.take Q)).supp (laaSuffix c B ps).supp := by
      rw [laaSuffix_def, supp_kOfPairs, supp_kOfPairs, Finset.disjoint_left]
      intro e he1 he2; rw [List.map_append, List.nodup_append] at hnd_split
      exact hnd_split.2.2 e (by simpa using he1) e (by simpa using he2) rfl
    have hsubadd : f (kOfPairs ps) ≤ f (kOfPairs (ps.take Q)) + f (laaSuffix c B ps) := by
      rw [show kOfPairs ps = (kOfPairs (ps.take Q)).sqcup (laaSuffix c B ps) by
        rw [laaSuffix_def]; conv_lhs => rw [hsplit]; exact kOfPairs_append_of_nodup hnd_split]
      exact join_le_add_of_disjoint hf hf0 hdisj
    have htele (n : ℕ) (hQn : Q ≤ n) (hn : n ≤ ps.length) :
        (((ps.drop Q).take (n - Q)).map (fun p ↦ c p.1)).sum * f (kOfPairs (ps.take Q)) / B ≤
          f (kOfPairs (ps.take n)) - f (kOfPairs (ps.take Q)) := by
      induction n with
      | zero => rw [Nat.eq_zero_of_le_zero hQn]; simp
      | succ n ih =>
        rcases Nat.eq_or_lt_of_le hQn with hEq | hlt
        · rw [← hEq]; simp
        · have hQn' : Q ≤ n := Nat.lt_succ_iff.mp hlt
          have ih' := ih hQn' (Nat.le_of_lt hn)
          rcases kOfPairs_take_succ hinv.pairs_nodup hn with ⟨hnot, hjoin_n⟩
          have hstep := (hinv.pairs_step n hn).2
          rw [marginalGain_eq_sqcup_kSingleton hnot, ← hjoin_n] at hstep
          have hmono := laa_prefix_f_mono hf c B hk hnodup hQn' (Nat.le_of_lt hn)
          have hidx : n - Q < (ps.drop Q).length := by rw [List.length_drop]; omega
          have hdrop_elem : (ps.drop Q)[n - Q] = ps[n] := by
            rw [List.getElem_drop]; congr 1; dsimp [Q]; omega
          have htake_drop : (ps.drop Q).take (n + 1 - Q) = (ps.drop Q).take (n - Q) ++ [ps[n]] := by
            rw [show n + 1 - Q = (n - Q) + 1 by omega, List.take_add_one,
              List.getElem?_eq_getElem hidx, Option.toList_some, hdrop_elem]
          have hc_step := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmono (hc ps[n].1)) hB.le
          rw [htake_drop, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, add_mul, add_div]; linarith
    have ht := htele ps.length (Nat.sub_le _ _) le_rfl
    have hnd_drop := hinv.pairs_nodup.sublist ((List.drop_sublist Q ps).map Prod.fst)
    rw [List.take_of_length_le (by rw [List.length_drop]),
      ← kCost_kOfPairs_of_nodup c hnd_drop, ← laaSuffix_def, List.take_length] at ht
    have hhalf := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsuff_gt.le (hf_nn (kOfPairs (ps.take Q)))) hB.le
    rw [show (B / 2) * f (kOfPairs (ps.take Q)) / B =
      f (kOfPairs (ps.take Q)) / 2 by field_simp [hB.ne']] at hhalf; linarith

private theorem sqcup_kRestrict_sdiff_eq (o x : KSet k V) :
    x.sqcup (kRestrict ((o.sqcup x).sqcup x) (((o.sqcup x).sqcup x).supp \ x.supp)) =
      (o.sqcup x).sqcup x := by
  set o' := (o.sqcup x).sqcup x
  have hdisj : Disjoint x.supp (kRestrict o' (o'.supp \ x.supp)).supp := by
    rw [supp_kRestrict, Finset.disjoint_left]
    exact fun e hex heD ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp heD).2).2 hex
  ext i e; rw [sqcup_parts_of_disjoint_supp hdisj, Finset.mem_union, kRestrict_parts,
    Finset.mem_inter, Finset.mem_sdiff]
  exact ⟨fun h ↦ h.elim (fun hxi ↦ le_sqcup_sqcup_self o x i hxi) fun ⟨hoi, _⟩ ↦ hoi,
    fun hoi ↦ if hxi : e ∈ x.parts i then Or.inl hxi
      else Or.inr ⟨hoi, o'.subset_supp i hoi, ((mem_sqcup_sqcup_self_parts o x i e).mp
        hoi |>.resolve_left hxi).2⟩⟩

private theorem sqcup_kRestrict_insert_eq (x y : KSet k V) {S : Finset V} {e : V} {i : Fin k}
    (hei : e ∈ y.parts i) (heS : e ∉ S) (hex : e ∉ x.supp)
    (hdisj : Disjoint x.supp (kRestrict y S).supp)
    (hdisj' : Disjoint x.supp (kRestrict y (insert e S)).supp) :
    (x.sqcup (kRestrict y S)).sqcup (kSingleton e i) = x.sqcup (kRestrict y (insert e S)) := by
  have he_not : e ∉ (x.sqcup (kRestrict y S)).supp := by
    rw [supp_sqcup_of_disjoint_supp hdisj, supp_kRestrict]; simp [hex, heS]
  ext j u; rw [sqcup_kSingleton_parts_of_notMem_supp he_not i j]
  by_cases hji : j = i
  · subst hji; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
      sqcup_parts_of_disjoint_supp hdisj j, sqcup_parts_of_disjoint_supp hdisj' j,
      kRestrict_parts, kRestrict_parts]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h ↦ h.elim (fun hu ↦ Or.inr ⟨hu ▸ hei, Or.inl hu⟩)
        fun h' ↦ h'.elim Or.inl fun ⟨hy, huS⟩ ↦ Or.inr ⟨hy, Or.inr huS⟩,
      fun h ↦ h.elim (Or.inr ∘ Or.inl) fun ⟨hy, h'⟩ ↦
        h'.elim Or.inl fun huS ↦ Or.inr (Or.inr ⟨hy, huS⟩)⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hji h),
      sqcup_parts_of_disjoint_supp hdisj j, sqcup_parts_of_disjoint_supp hdisj' j,
      kRestrict_parts, kRestrict_parts]
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun h ↦ h.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, Or.inr h2⟩, fun h ↦ h.elim Or.inl
      fun ⟨hy, h'⟩ ↦ h'.elim
        (fun h ↦ False.elim (y.notMem_parts_of_mem_of_ne (Ne.symm hji) hei (h ▸ hy)))
        fun huS ↦ Or.inr ⟨hy, huS⟩⟩

/-- **Lemma 3**: For any feasible $k$-set $\mathbf{o}_2$ supported on
$V_2 \cap \mathrm{stream}$, $f((\mathbf{o}_2 \sqcup \mathbf{x}^t) \sqcup \mathbf{x}^t) \le
2 f(\mathbf{x}^t)$ and $f((\mathbf{o}_2 \sqcup \mathbf{x}^t) \sqcup \mathbf{x}^t) \le
4 f(\mathbf{x}^t)$. -/
theorem laa_lemma3 {f : KSet k V → ℝ} (hf : IsKSubmodular f) (hf0 : f ⊥ = 0)
    {c : V → ℝ} (hc : ∀ e, 0 ≤ c e) {B : ℝ} (hB : 0 < B) (hk : 2 ≤ k)
    {stream : List V} (hnodup : stream.Nodup) {o₂ : KSet k V}
    (ho₂_feas : IsKnapsackFeasible c B o₂) (ho₂_sub : ∀ e ∈ o₂.supp, c e ≤ B / 2)
    (ho₂_mem : ∀ e ∈ o₂.supp, e ∈ stream) :
    let x := (laa f c B hk stream).x
    f ((o₂.sqcup x).sqcup x) ≤ 2 * f x ∧ f ((o₂.sqcup x).sqcup x) ≤ 4 * f x := by
  dsimp only; rw [laa_x]
  set st := laaRun f c B hk stream; set x := kOfPairs st.pairs
  set o₂' := (o₂.sqcup x).sqcup x; set D := o₂'.supp \ x.supp
  have hinv := laaRun_inv f c B hk hnodup
  have hx_nn : 0 ≤ f x := by
    simpa [st, x, hf0] using laa_prefix_f_mono hf c B hk hnodup (Nat.zero_le st.pairs.length) le_rfl
  have hD_sub : D ⊆ o₂.supp := fun e he ↦ by
    rw [Finset.mem_sdiff, supp_sqcup_sqcup_self, Finset.mem_union] at he
    exact he.1.resolve_right he.2
  have hstep_bound (e : V) (heD : e ∈ D) (m : Fin k) : marginalGain f e m x ≤ c e * f x / B := by
    have hex := (Finset.mem_sdiff.mp heD).2
    rcases hinv.rejected e (ho₂_mem e (hD_sub heD)) (ho₂_sub e (hD_sub heD))
      (by simpa [x, supp_kOfPairs] using hex) with ⟨j, hj, hmj⟩
    have hfm := laa_prefix_f_mono hf c B hk hnodup hj le_rfl; rw [List.take_length] at hfm
    exact ((hf.isOrthantSubmodular (by simpa [x] using kOfPairs_take_mono hinv.pairs_nodup hj)
      m hex).trans (hmj m).le).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfm (hc e)) hB.le)
  have hdisj_of_sub {S : Finset V} (hSD : S ⊆ D) : Disjoint x.supp (kRestrict o₂' S).supp := by
    rw [supp_kRestrict, Finset.disjoint_left]
    exact fun a ha1 ha2 ↦ (Finset.mem_sdiff.mp (hSD (Finset.mem_inter.mp ha2).2)).2 ha1
  have hsum_bound : ∀ S : Finset V, S ⊆ D →
      f (x.sqcup (kRestrict o₂' S)) - f x ≤ (∑ e ∈ S, c e) * f x / B := by
    intro S; induction S using Finset.induction with
    | empty => intro _; rw [kRestrict_empty]; simp
    | insert e S heS ih =>
      intro hSD; have hS_sub := (Finset.subset_insert e S).trans hSD
      have heD := hSD (Finset.mem_insert_self e S)
      rcases KSubpartition.mem_supp_iff.mp (Finset.mem_sdiff.mp heD).1 with ⟨m, hm⟩
      have hex := (Finset.mem_sdiff.mp heD).2; have hdisjS := hdisj_of_sub hS_sub
      have he_not_y : e ∉ (x.sqcup (kRestrict o₂' S)).supp := by
        rw [supp_sqcup_of_disjoint_supp hdisjS, supp_kRestrict]; simp [hex, heS]
      have hos := hf.isOrthantSubmodular (fun j a ha ↦ by
        rw [sqcup_parts_of_disjoint_supp hdisjS j, Finset.mem_union]; exact Or.inl ha) m he_not_y
      change marginalGain f e m _ ≤ marginalGain f e m _ at hos
      rw [marginalGain_eq_sqcup_kSingleton he_not_y m,
        sqcup_kRestrict_insert_eq x o₂' hm heS hex hdisjS (hdisj_of_sub hSD)] at hos
      have hgain := hos.trans (hstep_bound e heD m)
      rw [Finset.sum_insert heS, add_mul, add_div]; linarith [ih hS_sub]
  have hD_tele := hsum_bound D Subset.rfl; rw [sqcup_kRestrict_sdiff_eq o₂ x] at hD_tele
  have hcost_le : (∑ e ∈ D, c e) ≤ B :=
    (Finset.sum_le_sum_of_subset_of_nonneg hD_sub fun e _ _ ↦ hc e).trans
      (by rw [← kCost_def]; exact isKnapsackFeasible_iff.mp ho₂_feas)
  have hmul_le : (∑ e ∈ D, c e) * f x / B ≤ f x :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcost_le hx_nn) hB.le).trans_eq
      (by field_simp [hB.ne'])
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 4**: For any feasible $k$-set $\mathbf{o}_2$ supported on
$V_2 \cap \mathrm{stream}$, $f(\mathbf{o}_2) \le 18 f(\mathbf{x}')$, i.e.,
$f(\mathbf{x}') \ge f(\mathbf{o}_2) / 18$. -/
theorem laa_lemma4 {f : KSet k V → ℝ} (hf : IsKSubmodular f) (hf0 : f ⊥ = 0)
    (hf_nn : ∀ x, 0 ≤ f x) {c : V → ℝ} (hc : ∀ e, 0 ≤ c e) {B : ℝ} (hB : 0 < B)
    (hk : 2 ≤ k) {stream : List V} (hnodup : stream.Nodup) {o₂ : KSet k V}
    (ho₂_feas : IsKnapsackFeasible c B o₂) (ho₂_sub : ∀ e ∈ o₂.supp, c e ≤ B / 2)
    (ho₂_mem : ∀ e ∈ o₂.supp, e ∈ stream) :
    f o₂ ≤ 18 * f (laa f c B hk stream).suffix := by
  have h1 := laa_lemma1 hf hf0 c B hk hnodup o₂ le_rfl
  rw [List.take_length, ← laa_x f c B hk stream] at h1
  linarith [laa_lemma2 hf hf0 hf_nn hc hB hk hnodup,
    (laa_lemma3 hf hf0 hc hB hk hnodup ho₂_feas ho₂_sub ho₂_mem).2]

/-- **Theorem 1**: On any ground set $V$ enumerated by `stream` with
$k \ge 2$, positive element costs $0 < c(e) \le B$, and nonnegative normalized $k$-submodular $f$,
repaired Algorithm 1 ($\mathsf{LAA}$) returns a knapsack-feasible solution $\mathbf{s}$ satisfying
$f(\mathbf{o}) \le 19 f(\mathbf{s})$ in $nk$ loop queries and at most $nk + 1$ total oracle
queries. -/
theorem laa_theorem1 {f : KSet k V → ℝ} (hf : IsKSubmodular f) (hf0 : f ⊥ = 0)
    (hf_nn : ∀ x, 0 ≤ f x) {B : ℝ} (hB : 0 < B) {c : V → ℝ} (hc_pos : ∀ e, 0 < c e)
    (hc_le : ∀ e, c e ≤ B) (hk : 2 ≤ k) {stream : List V} (hnodup : stream.Nodup)
    (hcov : ∀ e, e ∈ stream) {o : KSet k V} (ho : IsKnapsackOptimal f c B o) :
    let res := laa f c B hk stream
    IsKnapsackFeasible c B res.output ∧ f o ≤ 19 * f res.output ∧
      res.loopQueries = stream.length * k ∧ res.totalQueries ≤ stream.length * k + 1 := by
  dsimp only; have hc_nn : ∀ e, 0 ≤ c e := fun e ↦ (hc_pos e).le
  have hinv := laaRun_inv f c B hk hnodup
  have hout_feas : IsKnapsackFeasible c B (laa f c B hk stream).output := by
    rcases laa_output_mem f c B hk stream with h | h <;> rw [h]
    · rw [laa_s1]; rcases hinv.s1_shape with h0 | ⟨e, _, i, _, hsing⟩
      · rw [h0]; exact isKnapsackFeasible_bot c hB.le
      · rw [hsing, isKnapsackFeasible_iff, kCost_kSingleton]; exact hc_le e
    · rw [laa_suffix]; exact laaSuffix_feasible c hB.le _
  let V₁ := stream.toFinset.filter fun e ↦ B / 2 < c e
  let V₂ := stream.toFinset.filter fun e ↦ c e ≤ B / 2
  have hdisj : Disjoint V₁ V₂ := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    rw [Finset.mem_filter] at h1 h2; linarith
  have hVcov : o.supp ⊆ V₁ ∪ V₂ := fun e _ ↦ Finset.mem_union.mpr <|
    (lt_or_ge (B / 2) (c e)).imp (fun h ↦ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hcov e), h⟩)
      fun h ↦ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hcov e), h⟩
  rcases exists_isKnapsackOptimalOn (k := k) f c hB.le V₁ with ⟨o₁, ho₁⟩
  rcases exists_isKnapsackOptimalOn (k := k) f c hB.le V₂ with ⟨o₂, ho₂⟩
  have hsplit := isKnapsackOptimal_le_add_split hf hf0 hc_nn hdisj hVcov
    ((isKnapsackOptimal_def f c B o).mp ho).1 ho₁ ho₂
  have ho₁_le : f o₁ ≤ f (laa f c B hk stream).s1 := by
    have hgt1 : ∀ e ∈ o₁.supp, B / 2 < c e := fun e he ↦
      (Finset.mem_filter.mp (((isKnapsackOptimalOn_def f c B V₁ o₁).mp ho₁).1 he)).2
    rcases eq_bot_or_kSingleton_of_card_supp_le_one
      (card_supp_le_one_of_gt_half_budget hB.le hgt1
        ((isKnapsackOptimalOn_def f c B V₁ o₁).mp ho₁).2.1) with h0 | ⟨e, he, i, hsing⟩
    · rw [h0, hf0]; exact hf_nn _
    · rw [hsing, laa_s1]; exact hinv.s1_max e (hcov e) (hgt1 e he) i
  have ho₂_le : f o₂ ≤ 18 * f (laa f c B hk stream).suffix :=
    laa_lemma4 hf hf0 hf_nn hc_nn hB hk hnodup ((isKnapsackOptimalOn_def f c B V₂ o₂).mp ho₂).2.1
      (fun e he ↦ (Finset.mem_filter.mp (((isKnapsackOptimalOn_def f c B V₂ o₂).mp ho₂).1 he)).2)
      fun e _ ↦ hcov e
  exact ⟨hout_feas, by
      linarith [f_s1_le_f_output f c B hk stream, f_suffix_le_f_output f c B hk stream],
    laa_loopQueries_eq f c B hk stream, laa_totalQueries_le f c B hk stream⟩
end LaaAlgorithm
end Papers.arxiv_2309_12025
