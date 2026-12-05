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

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2309_12025.Defs
public import Papers.arxiv_2309_12025.Override
public import Papers.arxiv_2309_12025.Submodular
public import Papers.arxiv_2309_12025.Knapsack
public import Papers.arxiv_2309_12025.LinearApprox

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Robust Linear Approximation Algorithm ($\mathsf{RLA}$) for Non-monotone $\mathsf{kSMK}$

This module formalizes Section IV.B (Algorithm 2 $\mathsf{RLA}$, Lemma 5, and Theorem 2) of
Dung T. K. Ha, Canh V. Pham, Tan D. Tran, and Huan X. Hoang, *Robust Approximation Algorithms for
Non-monotone $k$-Submodular Maximization under a Knapsack Constraint* (`arXiv:2309.12025v1`) on
canonical `Optimization.KSubpartition` carriers, under standard Lean axioms.

## Main declarations & source correspondence

* `rlaTau`, `rlaThresholds`, `RlaState`, `RlaResult`, `rla`: repaired Algorithm 2
  (`KSE.tex`, lines 386–425), using the $\Gamma$-scaled geometric
  grid $A = \{\Gamma (1+\varepsilon)^i : i \in \mathbb{N},\, \Gamma \le \Gamma (1+\varepsilon)^i
  \le 19\Gamma\}$ and selecting the best candidate among $\{\mathbf{s}_{\max}\} \cup
  \{\mathbf{s}_v : v \in A\}$ (matching Line 12, `KSE.tex:416`).
* `rla_lemma5` (`\label{lem:alg2.1}`, lines 437–439, 679–694) and `rla_theorem2`
  (`\label{theo:alg2}`, lines 442–447, 695–739): the $(1/5 - \varepsilon)$-approximation guarantee
  and explicit $O(nk/\varepsilon)$ query bound. See `ErrataCounterexamples.lean` for the literal
  counterexamples and `SensorPlacement.lean` for the joint non-monotone witness.
-/

public section

namespace Papers.arxiv_2309_12025
open Finset Function Optimization
open scoped BigOperators

section ThresholdGrid
/-- Density threshold $\tau_v = \frac{2v}{5B}$ for value guess $v$ and budget $B$ in
$\mathsf{RLA}$. -/
@[expose] noncomputable def rlaTau (v B : ℝ) : ℝ := 2 * v / (5 * B)

theorem rlaTau_def (v B : ℝ) : rlaTau v B = 2 * v / (5 * B) := rfl

theorem rlaTau_nonneg {v B : ℝ} (hv : 0 ≤ v) (hB : 0 < B) : 0 ≤ rlaTau v B := by
  rw [rlaTau_def]; exact div_nonneg (by linarith) (by linarith)

/-- Scaled geometric threshold grid
$A = \{\Gamma (1 + \varepsilon)^i : i \in \mathbb{N},\, \Gamma \le \Gamma (1 + \varepsilon)^i
\le 19 \Gamma\}$ for repaired Algorithm 2 ($\mathsf{RLA}$). -/
@[expose] noncomputable def rlaThresholds (Γ ε : ℝ) : List ℝ := by
  classical
  exact if 0 < Γ ∧ 0 < ε then
    (List.range (Nat.floor (Real.log 19 / Real.log (1 + ε)) + 1)).map fun i : ℕ ↦ Γ * (1 + ε) ^ i
  else []

/-- Explicit formula for `rlaThresholds Γ ε` when `0 < Γ` and `0 < ε`. -/
theorem rlaThresholds_eq_of_pos {Γ ε : ℝ} (hΓ : 0 < Γ) (hε : 0 < ε) :
    rlaThresholds Γ ε =
      (List.range (Nat.floor (Real.log 19 / Real.log (1 + ε)) + 1)).map
        fun i : ℕ ↦ Γ * (1 + ε) ^ i := by
  classical
  dsimp only [rlaThresholds]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hΓ, hε⟩)

private theorem pow_le_nineteen_iff {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    (1 + ε) ^ i ≤ 19 ↔ i ≤ Nat.floor (Real.log 19 / Real.log (1 + ε)) := by
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hquot_nn : 0 ≤ Real.log 19 / Real.log (1 + ε) :=
    div_nonneg (Real.log_nonneg (by norm_num)) hlog_pos.le
  rw [Nat.le_floor_iff hquot_nn, le_div_iff₀ hlog_pos, ← Real.log_pow,
    Real.log_le_log_iff (pow_pos (by linarith) i) (by norm_num)]

/-- Exact membership characterization of `rlaThresholds Γ ε` when `0 < Γ` and `0 < ε`. -/
theorem mem_rlaThresholds_iff {Γ ε v : ℝ} (hΓ : 0 < Γ) (hε : 0 < ε) :
    v ∈ rlaThresholds Γ ε ↔
      ∃ i : ℕ, Γ ≤ Γ * (1 + ε) ^ i ∧ Γ * (1 + ε) ^ i ≤ 19 * Γ ∧ v = Γ * (1 + ε) ^ i := by
  rw [rlaThresholds_eq_of_pos hΓ hε]
  simp only [List.mem_map, List.mem_range, Nat.lt_succ_iff, ← pow_le_nineteen_iff hε]
  refine ⟨?_, fun ⟨i, _, hi19, hv⟩ ↦ ⟨i, by nlinarith, hv.symm⟩⟩
  rintro ⟨i, hi, rfl⟩
  have hge1 : 1 ≤ (1 + ε) ^ i := one_le_pow₀ (by linarith)
  exact ⟨i, by nlinarith, by nlinarith, rfl⟩

/-- Every threshold $v \in \mathrm{rlaThresholds}\ \Gamma\ \varepsilon$ is strictly positive. -/
theorem rlaThresholds_pos {Γ ε v : ℝ} (hv : v ∈ rlaThresholds Γ ε) : 0 < v := by
  classical
  dsimp only [rlaThresholds] at hv; split_ifs at hv with h
  · rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
    exact mul_pos h.1 (pow_pos (by linarith [h.2]) i)
  · simp at hv

/-- Every threshold $v \in \mathrm{rlaThresholds}\ \Gamma\ \varepsilon$ is nonnegative. -/
theorem rlaThresholds_nonneg {Γ ε v : ℝ} (hv : v ∈ rlaThresholds Γ ε) : 0 ≤ v :=
  (rlaThresholds_pos hv).le

private theorem half_le_log_one_add {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have hu_pos : 0 < 1 - ε / 2 := by linarith
  have hinv_le : (1 - ε / 2)⁻¹ ≤ 1 + ε := (inv_le_iff_one_le_mul₀' hu_pos).mpr (by nlinarith)
  have hexp : 1 - ε / 2 ≤ Real.exp (-ε / 2) := by linarith [Real.add_one_le_exp (-ε / 2)]
  have hlog_u : Real.log (1 - ε / 2) ≤ -ε / 2 := by
    have h := (Real.log_le_log_iff hu_pos (Real.exp_pos _)).mpr hexp; rwa [Real.log_exp] at h
  have hlog_inv : -Real.log (1 - ε / 2) ≤ Real.log (1 + ε) := by
    rw [← Real.log_inv]
    exact (Real.log_le_log_iff (inv_pos.mpr hu_pos) (by linarith)).mpr hinv_le
  linarith

/-- Integer cardinality bound on `rlaThresholds Γ ε` for $0 < \varepsilon \le 1$. -/
theorem rlaThresholds_length_le_nat (Γ : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (rlaThresholds Γ ε).length ≤ Nat.floor (2 * Real.log 19 / ε) + 1 := by
  classical
  dsimp only [rlaThresholds]; split_ifs with h
  · rw [List.length_map, List.length_range]
    have hdiv : Real.log 19 / Real.log (1 + ε) ≤ 2 * Real.log 19 / ε :=
      (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by linarith)
        (half_le_log_one_add hε0 hε1)).trans_eq (by field_simp [hε0.ne'])
    exact Nat.add_le_add_right (Nat.floor_mono hdiv) 1
  · simp

/-- Real cardinality bound $|A| \le 1 + \frac{2 \ln 19}{\varepsilon}$
for $0 < \varepsilon \le 1$. -/
theorem rlaThresholds_length_le_real (Γ : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((rlaThresholds Γ ε).length : ℝ) ≤ 1 + 2 * Real.log 19 / ε := by
  have hnat : ((rlaThresholds Γ ε).length : ℝ) ≤
      ((Nat.floor (2 * Real.log 19 / ε) + 1 : ℕ) : ℝ) := by
    exact_mod_cast rlaThresholds_length_le_nat Γ hε0 hε1
  have hfl : (Nat.floor (2 * Real.log 19 / ε) : ℝ) ≤ 2 * Real.log 19 / ε :=
    Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) hε0.le)
  push_cast at hnat; linarith

/-- When $0 < \Gamma$, $0 < \varepsilon$, and $\Gamma \le \mathrm{opt} \le 19 \Gamma$, there exists
$v \in \mathrm{rlaThresholds}\ \Gamma\ \varepsilon$ satisfying
$\frac{\mathrm{opt}}{1 + \varepsilon} \le v \le \mathrm{opt}$ and
$\mathrm{opt} < (1 + \varepsilon) v$. -/
theorem exists_mem_rlaThresholds {Γ ε opt : ℝ} (hΓ : 0 < Γ) (hε : 0 < ε)
    (hlo : Γ ≤ opt) (hhi : opt ≤ 19 * Γ) :
    ∃ v ∈ rlaThresholds Γ ε,
      0 < v ∧ v ≤ opt ∧ opt < (1 + ε) * v ∧ opt / (1 + ε) ≤ v := by
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hratio_ge1 : 1 ≤ opt / Γ := (one_le_div hΓ).mpr hlo
  have hratio_pos : 0 < opt / Γ := by linarith
  have hq_nn : 0 ≤ Real.log (opt / Γ) / Real.log (1 + ε) :=
    div_nonneg (Real.log_nonneg hratio_ge1) hlog_pos.le
  let i : ℕ := Nat.floor (Real.log (opt / Γ) / Real.log (1 + ε))
  let v : ℝ := Γ * (1 + ε) ^ i
  have hpow_le : (1 + ε) ^ i ≤ opt / Γ := by
    rw [← Real.log_le_log_iff (pow_pos (by linarith) i) hratio_pos, Real.log_pow]
    exact (le_div_iff₀ hlog_pos).mp (Nat.floor_le hq_nn)
  have hpow_gt : opt / Γ < (1 + ε) ^ (i + 1) := by
    rw [← Real.log_lt_log_iff hratio_pos (pow_pos (by linarith) (i + 1)), Real.log_pow,
      Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hlog_pos).mp (Nat.lt_floor_add_one _)
  have hv_le : v ≤ opt := by
    have := mul_le_mul_of_nonneg_left hpow_le hΓ.le; rwa [mul_div_cancel₀ _ hΓ.ne'] at this
  have hopt_lt : opt < (1 + ε) * v := by
    have := mul_lt_mul_of_pos_left hpow_gt hΓ; rw [mul_div_cancel₀ _ hΓ.ne', pow_succ'] at this
    change opt < (1 + ε) * (Γ * (1 + ε) ^ i); linarith
  have hv_mem : v ∈ rlaThresholds Γ ε := by
    rw [mem_rlaThresholds_iff hΓ hε]
    have hge1 : 1 ≤ (1 + ε) ^ i := one_le_pow₀ (by linarith)
    exact ⟨i, by nlinarith, hv_le.trans hhi, rfl⟩
  exact ⟨v, hv_mem, rlaThresholds_pos hv_mem, hv_le, hopt_lt,
    (div_le_iff₀' (by linarith)).mpr hopt_lt.le⟩
end ThresholdGrid

section BestCandidate
variable {k : ℕ} {V : Type*}

/-- Deterministic selection of a $k$-set maximizing `f` across `init :: cands`. -/
@[expose] noncomputable def bestKSet (f : KSet k V → ℝ) (init : KSet k V)
    (cands : List (KSet k V)) : KSet k V := by
  classical
  exact cands.foldl (fun best s ↦ if f best < f s then s else best) init

@[simp] theorem bestKSet_nil (f : KSet k V → ℝ) (init : KSet k V) :
    bestKSet f init [] = init := rfl

theorem bestKSet_mem (f : KSet k V → ℝ) (init : KSet k V) (cands : List (KSet k V)) :
    bestKSet f init cands = init ∨ bestKSet f init cands ∈ cands := by
  classical
  dsimp only [bestKSet]; induction cands generalizing init with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    dsimp only [List.foldl_cons]
    rcases ih (if f init < f a then a else init) with h | h
    · rw [h]; split_ifs <;> [exact Or.inr List.mem_cons_self; exact Or.inl rfl]
    · exact Or.inr (List.mem_cons_of_mem a h)

theorem le_f_bestKSet (f : KSet k V → ℝ) (init : KSet k V) (cands : List (KSet k V)) :
    f init ≤ f (bestKSet f init cands) ∧ ∀ s ∈ cands, f s ≤ f (bestKSet f init cands) := by
  classical
  dsimp only [bestKSet]; induction cands generalizing init with
  | nil => simp
  | cons a as ih =>
    dsimp only [List.foldl_cons]; let next := if f init < f a then a else init
    have h1 : f init ≤ f next := by dsimp [next]; split_ifs with h <;> [exact h.le; exact le_rfl]
    have h2 : f a ≤ f next := by
      dsimp [next]; split_ifs with h <;> [exact le_rfl; exact le_of_not_gt h]
    rcases ih next with ⟨hinit, hmem⟩
    refine ⟨h1.trans hinit, fun s hs ↦ ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs' <;> [exact h2.trans hinit; exact hmem s hs']
end BestCandidate

section RlaAlgorithm
variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- State maintained during the single-pass outer loop of Algorithm 2 ($\mathsf{RLA}$). -/
@[ext] structure RlaState (k : ℕ) (V : Type*) where
  /-- Ordered pair lists of candidate solutions $\mathbf{s}_v$ aligned with `thresholds`. -/
  candPairs : List (List (V × Fin k))
  /-- Best singleton $k$-set $\mathbf{s}_{\max}$ seen so far in the stream. -/
  sMax : KSet k V
  /-- Number of oracle queries to $f$ executed during the outer loop of $\mathsf{RLA}$. -/
  loopQueries : ℕ

/-- Output and query summary returned by Algorithm 2 ($\mathsf{RLA}$). -/
@[ext] structure RlaResult (k : ℕ) (V : Type*) where
  /-- Result returned by the initial call to Algorithm 1 ($\mathsf{LAA}$). -/
  laaResult : LaaResult k V
  /-- Baseline value $\Gamma = f(\mathbf{s}_b)$ from $\mathsf{LAA}$. -/
  gamma : ℝ
  /-- Threshold grid $A$ constructed from $\Gamma$ and $\varepsilon$. -/
  thresholds : List ℝ
  /-- Final ordered pair lists of candidate solutions $\mathbf{s}_v$ for $v \in A$. -/
  candPairs : List (List (V × Fin k))
  /-- Candidate $k$-sets $\mathbf{s}_v$ for $v \in A$. -/
  candidates : List (KSet k V)
  /-- Best singleton $k$-set $\mathbf{s}_{\max}$ over the stream. -/
  sMax : KSet k V
  /-- Final solution $\mathbf{s}_{\mathrm{final}}$ returned by $\mathsf{RLA}$. -/
  output : KSet k V
  /-- Oracle queries executed inside the single-pass outer loop of $\mathsf{RLA}$. -/
  loopQueries : ℕ
  /-- Total oracle queries including the initial $\mathsf{LAA}$ subroutine call. -/
  totalQueries : ℕ

/-- One streaming update of the candidate pair list for threshold $v$ on incoming element `e`. -/
@[expose] noncomputable def rlaCandStep (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (v : ℝ) (ps : List (V × Fin k)) (e : V) : List (V × Fin k) := by
  classical
  exact
    let sv := kOfPairs ps
    let iv := argmaxFin (by omega) fun j : Fin k ↦ marginalGain f e j sv
    if kCost c sv + c e ≤ B ∧ rlaTau v B ≤ marginalGain f e iv sv / c e then ps ++ [(e, iv)] else ps

/-- Pair sequence $\mathbf{s}_v$ built for threshold $v$ after scanning `stream`. -/
@[expose] noncomputable def rlaCandPairs (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (v : ℝ) (stream : List V) : List (V × Fin k) :=
  stream.foldl (rlaCandStep f c B hk v) []

theorem rlaCandPairs_def (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (v : ℝ) (stream : List V) :
    rlaCandPairs f c B hk v stream = stream.foldl (rlaCandStep f c B hk v) [] := rfl
@[simp] theorem rlaCandPairs_nil (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (v : ℝ) : rlaCandPairs f c B hk v [] = [] := rfl
theorem rlaCandPairs_append_singleton (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (v : ℝ) (pref : List V) (e : V) :
    rlaCandPairs f c B hk v (pref ++ [e]) =
      rlaCandStep f c B hk v (rlaCandPairs f c B hk v pref) e := by
  simp [rlaCandPairs_def, List.foldl_append]

/-- Candidate $k$-set $\mathbf{s}_v$ constructed for threshold $v$ after scanning `stream`. -/
@[expose] noncomputable def rlaCand (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (v : ℝ) (stream : List V) : KSet k V :=
  kOfPairs (rlaCandPairs f c B hk v stream)

theorem rlaCand_def (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (v : ℝ) (stream : List V) :
    rlaCand f c B hk v stream = kOfPairs (rlaCandPairs f c B hk v stream) := rfl
@[simp] theorem rlaCand_nil (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) (v : ℝ) :
    rlaCand f c B hk v [] = ⊥ := by rw [rlaCand_def, rlaCandPairs_nil, kOfPairs_nil]

/-- Candidate $k$-set $\mathbf{s}_v^{< e}$ right before element `e` is processed in `stream`. -/
@[expose] noncomputable def rlaCandBefore (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (v : ℝ) (stream : List V) (e : V) : KSet k V :=
  rlaCand f c B hk v (stream.takeWhile (· ≠ e))

theorem rlaCandBefore_def (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (v : ℝ) (stream : List V) (e : V) :
    rlaCandBefore f c B hk v stream e = rlaCand f c B hk v (stream.takeWhile (· ≠ e)) := rfl

/-- One streaming step of Algorithm 2 ($\mathsf{RLA}$) on incoming element `e : V`. -/
@[expose] noncomputable def rlaStep (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (thresholds : List ℝ) (st : RlaState k V) (e : V) : RlaState k V := by
  classical
  exact
    let cand := kSingleton e (argmaxFin (by omega) fun j : Fin k ↦ f (kSingleton e j))
    { candPairs := (thresholds.zip st.candPairs).map fun vp ↦ rlaCandStep f c B hk vp.1 vp.2 e
      sMax := if f st.sMax < f cand then cand else st.sMax
      loopQueries := st.loopQueries + k + thresholds.length * k }

@[simp] theorem rlaStep_loopQueries (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (thresholds : List ℝ) (st : RlaState k V) (e : V) :
    (rlaStep f c B hk thresholds st e).loopQueries =
      st.loopQueries + k + thresholds.length * k := rfl

/-- Single-pass outer loop execution of Algorithm 2 ($\mathsf{RLA}$) over `stream`. -/
@[expose] noncomputable def rlaRun (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (thresholds : List ℝ) (stream : List V) : RlaState k V :=
  stream.foldl (rlaStep f c B hk thresholds)
    { candPairs := thresholds.map fun _ ↦ [], sMax := ⊥, loopQueries := 0 }

theorem rlaRun_def (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (thresholds : List ℝ) (stream : List V) :
    rlaRun f c B hk thresholds stream =
      stream.foldl (rlaStep f c B hk thresholds)
        { candPairs := thresholds.map fun _ ↦ [], sMax := ⊥, loopQueries := 0 } := rfl
@[simp] theorem rlaRun_nil (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (thresholds : List ℝ) : rlaRun f c B hk thresholds [] =
      { candPairs := thresholds.map fun _ ↦ [], sMax := ⊥, loopQueries := 0 } := rfl
theorem rlaRun_append_singleton (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (thresholds : List ℝ) (pref : List V) (e : V) :
    rlaRun f c B hk thresholds (pref ++ [e]) =
      rlaStep f c B hk thresholds (rlaRun f c B hk thresholds pref) e := by
  simp [rlaRun_def, List.foldl_append]

private theorem zip_map_map {α β γ : Type*} (ts : List α) (g : α → β) (h : α → β → γ) :
    (ts.zip (ts.map g)).map (fun vp ↦ h vp.1 vp.2) = ts.map (fun v ↦ h v (g v)) := by
  induction ts with | nil => rfl | cons a as ih => simp [ih]

theorem rlaRun_candPairs (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (thresholds : List ℝ) (stream : List V) :
    (rlaRun f c B hk thresholds stream).candPairs =
      thresholds.map fun v ↦ rlaCandPairs f c B hk v stream := by
  induction stream using List.reverseRecOn with
  | nil => rfl
  | append_singleton pref e ih =>
    rw [rlaRun_append_singleton]; dsimp only [rlaStep]; rw [ih]
    rw [zip_map_map thresholds (fun v ↦ rlaCandPairs f c B hk v pref)
      (fun v ps ↦ rlaCandStep f c B hk v ps e)]
    simp only [rlaCandPairs_append_singleton]

theorem rlaRun_loopQueries (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (thresholds : List ℝ) (stream : List V) :
    (rlaRun f c B hk thresholds stream).loopQueries =
      stream.length * k * (1 + thresholds.length) := by
  induction stream using List.reverseRecOn with
  | nil => simp
  | append_singleton pref e ih =>
    rw [rlaRun_append_singleton, rlaStep_loopQueries, ih, List.length_append,
      List.length_singleton]; ring

/-- Invariant on the best-singleton tracker `sMax` maintained by `rlaRun`. -/
theorem rlaRun_sMax_inv (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (thresholds : List ℝ) (stream : List V) :
    ((rlaRun f c B hk thresholds stream).sMax = ⊥ ∨
      ∃ e ∈ stream, ∃ i : Fin k,
        (rlaRun f c B hk thresholds stream).sMax = kSingleton e i) ∧
      ∀ e ∈ stream, ∀ i : Fin k,
        f (kSingleton e i) ≤ f (rlaRun f c B hk thresholds stream).sMax := by
  classical
  induction stream using List.reverseRecOn with
  | nil => simp
  | append_singleton pref e ih =>
    rw [rlaRun_append_singleton]; set st := rlaRun f c B hk thresholds pref
    let imax := argmaxFin (by omega) fun j : Fin k ↦ f (kSingleton e j)
    let cand := kSingleton e imax
    have himax : ∀ j : Fin k, f (kSingleton e j) ≤ f cand :=
      fun j ↦ le_argmaxFin (by omega) (fun m : Fin k ↦ f (kSingleton e m)) j
    dsimp only [rlaStep]
    change ((if f st.sMax < f cand then cand else st.sMax) = ⊥ ∨
        ∃ a ∈ pref ++ [e], ∃ i, (if f st.sMax < f cand then cand else st.sMax) =
          kSingleton a i) ∧
      ∀ a ∈ pref ++ [e], ∀ i : Fin k,
        f (kSingleton a i) ≤ f (if f st.sMax < f cand then cand else st.sMax)
    split_ifs with hlt
    · refine ⟨Or.inr ⟨e, List.mem_append_right _ (List.mem_singleton_self e), imax, rfl⟩,
        fun a ha i ↦ ?_⟩
      rcases List.mem_append.mp ha with hap | hae
      · exact (ih.2 a hap i).trans hlt.le
      · rw [List.mem_singleton] at hae; subst hae; exact himax i
    · refine ⟨ih.1.imp id fun ⟨a, ha, i, hseq⟩ ↦ ⟨a, List.mem_append_left _ ha, i, hseq⟩,
        fun a ha i ↦ ?_⟩
      rcases List.mem_append.mp ha with hap | hae
      · exact ih.2 a hap i
      · rw [List.mem_singleton] at hae; subst hae; exact (himax i).trans (le_of_not_gt hlt)

/-- Repaired Algorithm 2 ($\mathsf{RLA}$): invokes $\mathsf{LAA}$ to obtain
$\Gamma = f(\mathbf{s}_b)$, builds the scaled grid `rlaThresholds Γ ε`, runs a single pass
maintaining $\mathbf{s}_{\max}$ and $\mathbf{s}_v$ ($v \in A$), and returns a best candidate
among $\{\mathbf{s}_{\max}\} \cup \{\mathbf{s}_v : v \in A\}$ (Algorithm 2 Line 12). -/
@[expose] noncomputable def rla (f : KSet k V → ℝ) (c : V → ℝ) (B ε : ℝ) (hk : 2 ≤ k)
    (stream : List V) : RlaResult k V :=
  let laaRes := laa f c B hk stream
  let Γ := f laaRes.output
  let thresholds := rlaThresholds Γ ε
  let st := rlaRun f c B hk thresholds stream
  let cands := st.candPairs.map kOfPairs
  { laaResult := laaRes, gamma := Γ, thresholds := thresholds, candPairs := st.candPairs,
    candidates := cands, sMax := st.sMax, output := bestKSet f st.sMax cands,
    loopQueries := st.loopQueries, totalQueries := laaRes.totalQueries + st.loopQueries }

@[simp] theorem rla_laaResult (f : KSet k V → ℝ) (c : V → ℝ) (B ε : ℝ) (hk : 2 ≤ k) (s : List V) :
    (rla f c B ε hk s).laaResult = laa f c B hk s := rfl
@[simp] theorem rla_gamma (f : KSet k V → ℝ) (c : V → ℝ) (B ε : ℝ) (hk : 2 ≤ k) (s : List V) :
    (rla f c B ε hk s).gamma = f (laa f c B hk s).output := rfl
@[simp] theorem rla_thresholds (f : KSet k V → ℝ) (c : V → ℝ) (B ε : ℝ) (hk : 2 ≤ k) (s : List V) :
    (rla f c B ε hk s).thresholds = rlaThresholds (f (laa f c B hk s).output) ε := rfl
@[simp] theorem rla_sMax (f : KSet k V → ℝ) (c : V → ℝ) (B ε : ℝ) (hk : 2 ≤ k) (s : List V) :
    (rla f c B ε hk s).sMax =
      (rlaRun f c B hk (rlaThresholds (f (laa f c B hk s).output) ε) s).sMax := rfl
@[simp] theorem rla_totalQueries (f : KSet k V → ℝ) (c : V → ℝ) (B ε : ℝ) (hk : 2 ≤ k)
    (s : List V) : (rla f c B ε hk s).totalQueries = (laa f c B hk s).totalQueries +
      (rlaRun f c B hk (rlaThresholds (f (laa f c B hk s).output) ε) s).loopQueries := rfl
@[simp] theorem rla_candidates (f : KSet k V → ℝ) (c : V → ℝ) (B ε : ℝ) (hk : 2 ≤ k) (s : List V) :
    (rla f c B ε hk s).candidates =
      (rlaThresholds (f (laa f c B hk s).output) ε).map fun v ↦ rlaCand f c B hk v s := by
  change (rlaRun f c B hk (rlaThresholds (f (laa f c B hk s).output) ε) s).candPairs.map
      kOfPairs = _
  rw [rlaRun_candPairs, List.map_map]; rfl
theorem rla_output_def (f : KSet k V → ℝ) (c : V → ℝ) (B ε : ℝ) (hk : 2 ≤ k) (s : List V) :
    (rla f c B ε hk s).output = bestKSet f (rla f c B ε hk s).sMax
      (rla f c B ε hk s).candidates := rfl

/-- Integer upper bound on total oracle queries executed by $\mathsf{RLA}$ for
$0 < \varepsilon \le 1$. -/
theorem rla_totalQueries_le_nat (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hk : 2 ≤ k) (stream : List V) :
    (rla f c B ε hk stream).totalQueries ≤
      stream.length * k * (2 + Nat.floor (2 * Real.log 19 / ε)) + (stream.length * k + 1) := by
  rw [rla_totalQueries, rlaRun_loopQueries]
  have hlaa := laa_totalQueries_le f c B hk stream
  have hlen := rlaThresholds_length_le_nat (f (laa f c B hk stream).output) hε0 hε1
  have hmul : stream.length * k * (1 + (rlaThresholds (f (laa f c B hk stream).output) ε).length) ≤
      stream.length * k * (2 + Nat.floor (2 * Real.log 19 / ε)) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Explicit $O(nk/\varepsilon)$ real upper bound on total oracle queries of $\mathsf{RLA}$ for
$0 < \varepsilon \le 1$. -/
theorem rla_totalQueries_le_real (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hk : 2 ≤ k) (stream : List V) :
    ((rla f c B ε hk stream).totalQueries : ℝ) ≤
      (3 + 2 * Real.log 19 / ε) * (stream.length * k : ℝ) + 1 := by
  have hnat : ((rla f c B ε hk stream).totalQueries : ℝ) ≤
      ((stream.length * k * (2 + Nat.floor (2 * Real.log 19 / ε)) +
        (stream.length * k + 1) : ℕ) : ℝ) := by
    exact_mod_cast rla_totalQueries_le_nat f c B hε0 hε1 hk stream
  have hfl : (Nat.floor (2 * Real.log 19 / ε) : ℝ) ≤ 2 * Real.log 19 / ε :=
    Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) hε0.le)
  have hnk_nn : 0 ≤ (stream.length * k : ℝ) := by positivity
  push_cast at hnat; nlinarith

private structure RlaCandInv (f : KSet k V → ℝ) (c : V → ℝ) (B v : ℝ)
    (stream : List V) (ps : List (V × Fin k)) : Prop where
  pairs_sub : ∀ p ∈ ps, p.1 ∈ stream
  pairs_nodup : (ps.map Prod.fst).Nodup
  cost_le : 0 ≤ B → (∀ e, 0 ≤ c e) → kCost c (kOfPairs ps) ≤ B
  pairs_step : ∀ j (hj : j < ps.length),
    (∀ m : Fin k, marginalGain f ps[j].1 m (kOfPairs (ps.take j)) ≤
      marginalGain f ps[j].1 ps[j].2 (kOfPairs (ps.take j))) ∧
    rlaTau v B ≤ marginalGain f ps[j].1 ps[j].2 (kOfPairs (ps.take j)) / c ps[j].1

theorem rlaCandStep_cases (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (v : ℝ) (ps : List (V × Fin k)) (e : V) :
    ∃ iv : Fin k,
      (∀ m : Fin k, marginalGain f e m (kOfPairs ps) ≤
        marginalGain f e iv (kOfPairs ps)) ∧
      ((rlaCandStep f c B hk v ps e = ps ++ [(e, iv)] ∧ kCost c (kOfPairs ps) + c e ≤ B ∧
          rlaTau v B ≤ marginalGain f e iv (kOfPairs ps) / c e) ∨
        (rlaCandStep f c B hk v ps e = ps ∧ ¬ (kCost c (kOfPairs ps) + c e ≤ B ∧
          rlaTau v B ≤ marginalGain f e iv (kOfPairs ps) / c e))) := by
  classical
  let sv := kOfPairs ps; let iv := argmaxFin (by omega) fun j : Fin k ↦ marginalGain f e j sv
  refine ⟨iv, fun m ↦ le_argmaxFin (by omega) (fun j : Fin k ↦ marginalGain f e j sv) m, ?_⟩
  dsimp only [rlaCandStep]
  split_ifs with h <;> [exact Or.inl ⟨rfl, h.1, h.2⟩; exact Or.inr ⟨rfl, h⟩]

private theorem rlaCandPairs_inv (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (v : ℝ) {stream : List V} (hnodup : stream.Nodup) :
    RlaCandInv f c B v stream (rlaCandPairs f c B hk v stream) := by
  induction stream using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, by simp, fun hB _ ↦ ?_, by simp⟩
    rw [rlaCandPairs_nil, kOfPairs_nil, kCost_bot]; exact hB
  | append_singleton pref e ih =>
    rw [List.nodup_append] at hnodup; have hih := ih hnodup.1
    rw [rlaCandPairs_append_singleton]; set ps := rlaCandPairs f c B hk v pref
    rcases rlaCandStep_cases f c B hk v ps e with ⟨iv, hmax, ⟨heq, hcost, htau⟩ | ⟨heq, _⟩⟩
    · have he_not : e ∉ ps.map Prod.fst := fun hm ↦ by
        rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
        exact hnodup.2.2 p.1 (hih.pairs_sub p hp) p.1 (List.mem_singleton_self _) rfl
      refine ⟨fun p hp ↦ ?_, ?_, fun _ _ ↦ ?_, fun j hj ↦ ?_⟩
      · rw [heq] at hp; rcases List.mem_append.mp hp with hp' | hpe
        · exact List.mem_append_left _ (hih.pairs_sub p hp')
        · rw [List.mem_singleton] at hpe; subst hpe
          exact List.mem_append_right _ (List.mem_singleton_self e)
      · rw [heq, List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hih.pairs_nodup, List.nodup_singleton e, fun a ha b hb hab ↦ ?_⟩
        rw [List.mem_singleton] at hb; subst hb; exact he_not (hab ▸ ha)
      · rw [heq, kOfPairs_append_singleton_of_notMem he_not,
          kCost_sqcup_kSingleton_of_notMem_supp c (by simpa using he_not)]; exact hcost
      · rw [heq, List.length_append, List.length_singleton] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
        · simp only [heq, List.getElem_append_left hjlt, List.take_append_of_le_length hjlt.le]
          exact hih.pairs_step j hjlt
        · simp only [heq, List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_singleton, List.take_left]; exact ⟨hmax, htau⟩
    · refine ⟨fun p hp ↦ List.mem_append_left _ (hih.pairs_sub p (heq ▸ hp)),
        by simpa [heq] using hih.pairs_nodup,
        fun hB hc ↦ by simpa [heq] using hih.cost_le hB hc,
        by simpa [heq] using hih.pairs_step⟩

private theorem kOfPairs_take_succ_rla {ps : List (V × Fin k)} (hnodup : (ps.map Prod.fst).Nodup)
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

private theorem rlaCand_take_f_mono {f : KSet k V → ℝ} (hf : IsKSubmodular f) (c : V → ℝ)
    (B : ℝ) (hk : 2 ≤ k) (v : ℝ) {stream : List V} (hnodup : stream.Nodup) {m n : ℕ}
    (hmn : m ≤ n) (hn : n ≤ (rlaCandPairs f c B hk v stream).length) :
    f (kOfPairs ((rlaCandPairs f c B hk v stream).take m)) ≤
      f (kOfPairs ((rlaCandPairs f c B hk v stream).take n)) := by
  have hinv := rlaCandPairs_inv f c B hk v hnodup; induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hmn]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · have ih' := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_lt hn)
      rcases kOfPairs_take_succ_rla hinv.pairs_nodup hn with ⟨hnot, hjoin⟩
      have hnn := marginalGain_argmax_nonneg hf hk hnot _ (hinv.pairs_step n hn).1
      rw [marginalGain_eq_sqcup_kSingleton hnot, ← hjoin] at hnn; linarith

/-- Density-cost lower bound $c(\mathbf{s}_v) \tau_v \le f(\mathbf{s}_v)$ for any candidate built
by $\mathsf{RLA}$ over a duplicate-free stream when $f(\mathbf{0}) = 0$ and $c > 0$. -/
theorem rlaCand_cost_mul_tau_le {f : KSet k V → ℝ} (hf0 : f ⊥ = 0)
    {c : V → ℝ} (hc_pos : ∀ e, 0 < c e) (B : ℝ) (hk : 2 ≤ k) (v : ℝ)
    {stream : List V} (hnodup : stream.Nodup) :
    kCost c (rlaCand f c B hk v stream) * rlaTau v B ≤ f (rlaCand f c B hk v stream) := by
  have hinv := rlaCandPairs_inv f c B hk v hnodup; rw [rlaCand_def]
  set ps := rlaCandPairs f c B hk v stream
  suffices h : ∀ n ≤ ps.length,
      kCost c (kOfPairs (ps.take n)) * rlaTau v B ≤ f (kOfPairs (ps.take n)) by
    simpa [List.take_length] using h ps.length le_rfl
  intro n hn; induction n with
  | zero => simp [hf0]
  | succ n ih =>
    have ih' := ih (Nat.le_of_lt hn)
    rcases kOfPairs_take_succ_rla hinv.pairs_nodup hn with ⟨hnot, hjoin⟩
    have hgain : c ps[n].1 * rlaTau v B ≤
        marginalGain f ps[n].1 ps[n].2 (kOfPairs (ps.take n)) := by
      have h := (le_div_iff₀ (hc_pos ps[n].1)).mp (hinv.pairs_step n hn).2; linarith
    rw [marginalGain_eq_sqcup_kSingleton hnot, ← hjoin] at hgain
    rw [hjoin, kCost_sqcup_kSingleton_of_notMem_supp c hnot, ← hjoin, add_mul]; linarith

private theorem split_at_mem_of_nodup {xs : List V} (hnodup : xs.Nodup) {e : V} (he : e ∈ xs) :
    ∃ suff : List V, xs = xs.takeWhile (· ≠ e) ++ e :: suff ∧
      (xs.takeWhile (· ≠ e)).Nodup ∧ e ∉ xs.takeWhile (· ≠ e) := by
  induction xs with
  | nil => simp at he
  | cons a as ih =>
    rw [List.nodup_cons] at hnodup; by_cases hae : a = e
    · subst hae; have htw : (a :: as).takeWhile (· ≠ a) = [] := by simp
      rw [htw]; exact ⟨as, rfl, List.nodup_nil, by simp⟩
    · rcases ih hnodup.2 ((List.mem_cons.mp he).resolve_left fun h ↦ hae h.symm) with
        ⟨suff, hsplit, hnd_tw, he_not_tw⟩
      have htw : (a :: as).takeWhile (· ≠ e) = a :: as.takeWhile (· ≠ e) := by simp [hae]
      refine ⟨suff, by rw [htw, List.cons_append, ← hsplit], ?_, ?_⟩
      · rw [htw, List.nodup_cons]
        exact ⟨fun hm ↦ hnodup.1 (hsplit ▸ List.mem_append_left _ hm), hnd_tw⟩
      · rw [htw, List.mem_cons, not_or]; exact ⟨Ne.symm hae, he_not_tw⟩

private theorem rlaCandPairs_prefix_append (f : KSet k V → ℝ) (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (v : ℝ) (xs ys : List V) : ∃ extra : List (V × Fin k),
      rlaCandPairs f c B hk v (xs ++ ys) = rlaCandPairs f c B hk v xs ++ extra := by
  induction ys using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ys a ih =>
    rw [← List.append_assoc, rlaCandPairs_append_singleton]; rcases ih with ⟨extra, hex⟩; rw [hex]
    rcases rlaCandStep_cases f c B hk v (rlaCandPairs f c B hk v xs ++ extra) a with
      ⟨iv, _, ⟨h1, _⟩ | ⟨h2, _⟩⟩
    · exact ⟨extra ++ [(a, iv)], by rw [h1, List.append_assoc]⟩
    · exact ⟨extra, h2⟩

private theorem rlaCandBefore_props {f : KSet k V → ℝ} (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k)
    (v : ℝ) {stream : List V} (hnodup : stream.Nodup) {e : V} (he : e ∈ stream) :
    (stream.takeWhile (· ≠ e)).Nodup ∧ e ∉ (rlaCandBefore f c B hk v stream e).supp ∧
      rlaCandBefore f c B hk v stream e ≤ rlaCand f c B hk v stream ∧
      (IsKSubmodular f → f (rlaCandBefore f c B hk v stream e) ≤ f (rlaCand f c B hk v stream)) ∧
      (e ∉ (rlaCand f c B hk v stream).supp → ∃ iv : Fin k,
        (∀ m : Fin k, marginalGain f e m (rlaCandBefore f c B hk v stream e) ≤
          marginalGain f e iv (rlaCandBefore f c B hk v stream e)) ∧
        ¬ (kCost c (rlaCandBefore f c B hk v stream e) + c e ≤ B ∧
          rlaTau v B ≤ marginalGain f e iv (rlaCandBefore f c B hk v stream e) / c e)) := by
  rcases split_at_mem_of_nodup hnodup he with ⟨suff, hsplit, hnd_pref, he_not_pref⟩
  set pref := stream.takeWhile (· ≠ e)
  have hinv_pref := rlaCandPairs_inv f c B hk v hnd_pref
  have hinv_full := rlaCandPairs_inv f c B hk v hnodup
  have he_not_before : e ∉ (rlaCandBefore f c B hk v stream e).supp := by
    rw [rlaCandBefore_def, rlaCand_def, supp_kOfPairs, List.mem_toFinset, List.mem_map]
    rintro ⟨p, hp, rfl⟩; exact he_not_pref (hinv_pref.pairs_sub p hp)
  have hsplit_e : stream = (pref ++ [e]) ++ suff := by simpa [List.append_assoc] using hsplit
  rcases rlaCandPairs_prefix_append f c B hk v pref (e :: suff) with ⟨extra, hextra⟩
  have htake_eq : (rlaCandPairs f c B hk v stream).take (rlaCandPairs f c B hk v pref).length =
      rlaCandPairs f c B hk v pref := by
    conv_lhs => rw [hsplit, hextra]; exact List.take_left
  have hlen_le :
      (rlaCandPairs f c B hk v pref).length ≤ (rlaCandPairs f c B hk v stream).length := by
    rw [hsplit, hextra, List.length_append]; omega
  refine ⟨hnd_pref, he_not_before, ?_, fun hf ↦ ?_, fun he_not_sv ↦ ?_⟩
  · rw [rlaCandBefore_def, rlaCand_def, rlaCand_def, ← htake_eq]
    simpa [List.take_length] using kOfPairs_take_mono hinv_full.pairs_nodup hlen_le
  · rw [rlaCandBefore_def, rlaCand_def, rlaCand_def, ← htake_eq]
    simpa [List.take_length] using rlaCand_take_f_mono hf c B hk v hnodup hlen_le le_rfl
  · rcases rlaCandStep_cases f c B hk v (rlaCandPairs f c B hk v pref) e with
      ⟨iv, hmax, ⟨hacc, _⟩ | ⟨_, hrej⟩⟩
    · exfalso
      rcases rlaCandPairs_prefix_append f c B hk v (pref ++ [e]) suff with ⟨extra2, hextra2⟩
      have hmem_full : (e, iv) ∈ rlaCandPairs f c B hk v stream := by
        rw [hsplit_e, hextra2, rlaCandPairs_append_singleton, hacc]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
      apply he_not_sv; rw [rlaCand_def, supp_kOfPairs, List.mem_toFinset, List.mem_map]
      exact ⟨(e, iv), hmem_full, rfl⟩
    · exact ⟨iv, hmax, hrej⟩

private theorem rla_override_le_two_f {f : KSet k V → ℝ} (hf : IsKSubmodular f) (hf0 : f ⊥ = 0)
    (c : V → ℝ) (B : ℝ) (hk : 2 ≤ k) (v : ℝ) {stream : List V} (hnodup : stream.Nodup)
    (optSol : KSet k V) :
    f optSol - f ((optSol.sqcup (rlaCand f c B hk v stream)).sqcup (rlaCand f c B hk v stream)) ≤
      2 * f (rlaCand f c B hk v stream) := by
  have hinv := rlaCandPairs_inv f c B hk v hnodup; rw [rlaCand_def]
  set ps := rlaCandPairs f c B hk v stream
  suffices h : ∀ j ≤ ps.length,
      f optSol - f ((optSol.sqcup (kOfPairs (ps.take j))).sqcup (kOfPairs (ps.take j))) ≤
        2 * f (kOfPairs (ps.take j)) by
    simpa [List.take_length] using h ps.length le_rfl
  intro j hj; induction j with
  | zero => simp [hf0]
  | succ j ih =>
    have hih := ih (Nat.le_of_lt hj)
    rcases kOfPairs_take_succ_rla hinv.pairs_nodup hj with ⟨hnot, hjoin⟩
    have hov := override_step_le_two_gain hf hk optSol (kOfPairs (ps.take j)) hnot _
      (hinv.pairs_step j hj).1
    rw [← hjoin] at hov; linarith

private theorem sqcup_kRestrict_sdiff_opt_eq (o x : KSet k V) :
    x.sqcup (kRestrict o (o.supp \ x.supp)) = (o.sqcup x).sqcup x := by
  have hdisj : Disjoint x.supp (kRestrict o (o.supp \ x.supp)).supp := by
    rw [supp_kRestrict, Finset.disjoint_left]
    exact fun e hex heD ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp heD).2).2 hex
  ext i e
  rw [sqcup_parts_of_disjoint_supp hdisj, Finset.mem_union, kRestrict_parts,
    Finset.mem_inter, Finset.mem_sdiff, mem_sqcup_sqcup_self_parts]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨hoi, _, hnotx⟩ ↦ Or.inr ⟨hoi, hnotx⟩,
    fun h ↦ h.elim Or.inl fun ⟨hoi, hnotx⟩ ↦ Or.inr ⟨hoi, o.subset_supp i hoi, hnotx⟩⟩

private theorem sqcup_kRestrict_insert_rla (x y : KSet k V) {S : Finset V} {e : V} {i : Fin k}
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

/-- **Lemma 5** (repaired density condition $c(o)\tau_v$): For any threshold $v \ge 0$, if there
is no element $o \in \mathrm{supp}(\mathbf{o}) \setminus \mathrm{supp}(\mathbf{s}_v)$ with
$o \in \mathbf{o}_i$, $c(o)\tau_v \le \Delta_{(o, i)} f(\mathbf{s}_v^{< o})$, and
$B < c(\mathbf{s}_v^{< o}) + c(o)$, then
$f(\mathbf{o}) \le 3 f(\mathbf{s}_v) + c(\mathbf{o}) \tau_v$. -/
theorem rla_lemma5 {f : KSet k V → ℝ} (hf : IsKSubmodular f) (hf0 : f ⊥ = 0)
    {B : ℝ} (hB : 0 < B) {c : V → ℝ} (hc_pos : ∀ e, 0 < c e) (hk : 2 ≤ k)
    {stream : List V} (hnodup : stream.Nodup) {v : ℝ} (hv : 0 ≤ v) {optSol : KSet k V}
    (hmem : ∀ e ∈ optSol.supp, e ∈ stream)
    (hno : ¬ ∃ o ∈ optSol.supp \ (rlaCand f c B hk v stream).supp, ∃ i : Fin k,
      o ∈ optSol.parts i ∧
        c o * rlaTau v B ≤ marginalGain f o i (rlaCandBefore f c B hk v stream o) ∧
        B < kCost c (rlaCandBefore f c B hk v stream o) + c o) :
    f optSol ≤ 3 * f (rlaCand f c B hk v stream) + kCost c optSol * rlaTau v B := by
  set sv := rlaCand f c B hk v stream; set D := optSol.supp \ sv.supp
  have hov := rla_override_le_two_f hf hf0 c B hk v hnodup optSol
  have hstep_bound (u : V) (huD : u ∈ D) {i : Fin k} (hui : u ∈ optSol.parts i) :
      marginalGain f u i (rlaCandBefore f c B hk v stream u) ≤ c u * rlaTau v B := by
    have hu_opt : u ∈ optSol.supp := (Finset.mem_sdiff.mp huD).1
    rcases (rlaCandBefore_props (f := f) c B hk v hnodup (hmem u hu_opt)).2.2.2.2
      (Finset.mem_sdiff.mp huD).2 with ⟨iv, hmax, hrej⟩
    by_cases hbud : kCost c (rlaCandBefore f c B hk v stream u) + c u ≤ B
    · have hdens : ¬ rlaTau v B ≤
          marginalGain f u iv (rlaCandBefore f c B hk v stream u) / c u :=
        fun hd ↦ hrej ⟨hbud, hd⟩
      have hlt := (div_lt_iff₀ (hc_pos u)).mp (lt_of_not_ge hdens)
      exact (hmax i).trans (by linarith)
    · by_contra hlt; exact hno ⟨u, huD, i, hui, (not_le.mp hlt).le, lt_of_not_ge hbud⟩
  have hdisj_of_sub {S : Finset V} (hSD : S ⊆ D) :
      Disjoint sv.supp (kRestrict optSol S).supp := by
    rw [supp_kRestrict, Finset.disjoint_left]
    exact fun a ha1 ha2 ↦ (Finset.mem_sdiff.mp (hSD (Finset.mem_inter.mp ha2).2)).2 ha1
  have hsum_bound : ∀ S : Finset V, S ⊆ D →
      f (sv.sqcup (kRestrict optSol S)) - f sv ≤ (∑ u ∈ S, c u) * rlaTau v B := by
    intro S; induction S using Finset.induction with
    | empty => intro _; rw [kRestrict_empty]; simp
    | insert u S huS ih =>
      intro hSD; have hS_sub := (Finset.subset_insert u S).trans hSD
      have huD := hSD (Finset.mem_insert_self u S)
      have hu_opt := (Finset.mem_sdiff.mp huD).1; have hu_not_sv := (Finset.mem_sdiff.mp huD).2
      rcases KSubpartition.mem_supp_iff.mp hu_opt with ⟨i, hui⟩; have hdisjS := hdisj_of_sub hS_sub
      have hu_not_y : u ∉ (sv.sqcup (kRestrict optSol S)).supp := by
        rw [supp_sqcup_of_disjoint_supp hdisjS, supp_kRestrict]; simp [hu_not_sv, huS]
      have hbef_le := (rlaCandBefore_props (f := f) c B hk v hnodup (hmem u hu_opt)).2.2.1
      have hsv_le : sv ≤ sv.sqcup (kRestrict optSol S) := fun j a ha ↦ by
        rw [sqcup_parts_of_disjoint_supp hdisjS j, Finset.mem_union]; exact Or.inl ha
      have hos := hf.isOrthantSubmodular (hbef_le.trans hsv_le) i hu_not_y
      change marginalGain f u i _ ≤ marginalGain f u i _ at hos
      rw [marginalGain_eq_sqcup_kSingleton hu_not_y i,
        sqcup_kRestrict_insert_rla sv optSol hui huS hu_not_sv hdisjS (hdisj_of_sub hSD)] at hos
      have hgain := hos.trans (hstep_bound u huD hui)
      rw [Finset.sum_insert huS, add_mul]; linarith [ih hS_sub]
  have hD_tele := hsum_bound D Subset.rfl; rw [sqcup_kRestrict_sdiff_opt_eq optSol sv] at hD_tele
  have hcost_le : (∑ u ∈ D, c u) ≤ kCost c optSol := by
    rw [kCost_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset fun e _ _ ↦ (hc_pos e).le
  have hmul_le := mul_le_mul_of_nonneg_right hcost_le (rlaTau_nonneg hv hB)
  linarith

/-- **Theorem 2**: For any ground set $V$ enumerated without duplicates by `stream`, $k \ge 2$,
positive element costs $0 < c(e) \le B$, accuracy parameter $0 < \varepsilon < 1/5$, and
nonnegative normalized $k$-submodular objective $f$, repaired Algorithm 2 ($\mathsf{RLA}$) returns
a knapsack-feasible solution $\mathbf{s}_{\mathrm{final}}$ satisfying
$(1/5 - \varepsilon) f(\mathbf{o}) \le f(\mathbf{s}_{\mathrm{final}})$ using at most
$(3 + \frac{2 \ln 19}{\varepsilon}) nk + 1 = O(nk/\varepsilon)$ oracle queries. -/
theorem rla_theorem2 {f : KSet k V → ℝ} (hf : IsKSubmodular f) (hf0 : f ⊥ = 0)
    (hf_nn : ∀ x, 0 ≤ f x) {B : ℝ} (hB : 0 < B) {c : V → ℝ} (hc_pos : ∀ e, 0 < c e)
    (hc_le : ∀ e, c e ≤ B) (hk : 2 ≤ k) {stream : List V} (hnodup : stream.Nodup)
    (hcov : ∀ e, e ∈ stream) {ε : ℝ} (hε0 : 0 < ε) (hε5 : ε < 1 / 5)
    {o : KSet k V} (ho : IsKnapsackOptimal f c B o) :
    let res := rla f c B ε hk stream
    IsKnapsackFeasible c B res.output ∧ (1 / 5 - ε) * f o ≤ f res.output ∧
      (res.totalQueries : ℝ) ≤ (3 + 2 * Real.log 19 / ε) * (stream.length * k : ℝ) + 1 := by
  dsimp only; set res := rla f c B ε hk stream; have hc_nn := fun e ↦ (hc_pos e).le
  have hlaa := laa_theorem1 hf hf0 hf_nn hB hc_pos hc_le hk hnodup hcov ho
  set sb := (laa f c B hk stream).output; set Γ := f sb
  have hsMax_inv := rlaRun_sMax_inv f c B hk (rlaThresholds Γ ε) stream
  have hsMax_feas : IsKnapsackFeasible c B res.sMax := by
    rw [rla_sMax]; rcases hsMax_inv.1 with h0 | ⟨e, _, i, hsing⟩
    · rw [h0]; exact isKnapsackFeasible_bot c hB.le
    · rw [hsing, isKnapsackFeasible_iff, kCost_kSingleton]; exact hc_le e
  have hout_feas : IsKnapsackFeasible c B res.output := by
    have hm := bestKSet_mem f res.sMax res.candidates
    change IsKnapsackFeasible c B (bestKSet f res.sMax res.candidates)
    rcases hm with hsMax | hcand
    · rw [hsMax]; exact hsMax_feas
    · rw [rla_candidates] at hcand ⊢
      rw [List.mem_map] at hcand; rcases hcand with ⟨v, _, hv_eq⟩
      rw [← hv_eq, isKnapsackFeasible_iff, rlaCand_def]
      exact (rlaCandPairs_inv f c B hk v hnodup).cost_le hB.le hc_nn
  have hbest := le_f_bestKSet f res.sMax res.candidates; rw [← rla_output_def] at hbest
  have hf_sMax_le : f res.sMax ≤ f res.output := hbest.1
  have hf_cand_le {v : ℝ} (hv : v ∈ rlaThresholds Γ ε) :
      f (rlaCand f c B hk v stream) ≤ f res.output := by
    apply hbest.2; rw [rla_candidates, List.mem_map]; exact ⟨v, hv, rfl⟩
  have happrox : (1 / 5 - ε) * f o ≤ f res.output := by
    rcases eq_or_lt_of_le (hf_nn o) with hopt0 | hopt_pos
    · rw [← hopt0, mul_zero]; exact hf_nn res.output
    · have hΓ_pos : 0 < Γ := by linarith [hlaa.2.1]
      have hΓ_le_opt : Γ ≤ f o := ((isKnapsackOptimal_def f c B o).mp ho).2 sb hlaa.1
      rcases exists_mem_rlaThresholds hΓ_pos hε0 hΓ_le_opt hlaa.2.1 with
        ⟨v, hv_mem, hv_pos, hv_le, hopt_lt, _⟩
      set sv := rlaCand f c B hk v stream
      by_cases hcase1 : ∃ u ∈ o.supp \ sv.supp, ∃ i : Fin k, u ∈ o.parts i ∧
          c u * rlaTau v B ≤ marginalGain f u i (rlaCandBefore f c B hk v stream u) ∧
          B < kCost c (rlaCandBefore f c B hk v stream u) + c u
      · rcases hcase1 with ⟨u, _, i, _, hgain_u, hbud_u⟩
        set svBef := rlaCandBefore f c B hk v stream u
        have hprops := rlaCandBefore_props (f := f) c B hk v hnodup (hcov u)
        have hf_bef_le : f svBef ≤ f res.output := (hprops.2.2.2.1 hf).trans (hf_cand_le hv_mem)
        have hf_sing_le : f (kSingleton u i) ≤ f res.output :=
          ((by rw [rla_sMax]; exact hsMax_inv.2 u (hcov u) i) :
            f (kSingleton u i) ≤ f res.sMax).trans hf_sMax_le
        have hdisj_u : Disjoint svBef.supp (kSingleton u i).supp := by
          rw [supp_kSingleton, Finset.disjoint_singleton_right]; exact hprops.2.1
        have hsubadd := join_le_add_of_disjoint hf hf0 hdisj_u
        have hmg_eq : f (svBef.sqcup (kSingleton u i)) = marginalGain f u i svBef + f svBef := by
          linarith [marginalGain_eq_sqcup_kSingleton (f := f) hprops.2.1 i]
        have hdens_bef : kCost c svBef * rlaTau v B ≤ f svBef := by
          dsimp only [svBef]; rw [rlaCandBefore_def]
          exact rlaCand_cost_mul_tau_le hf0 hc_pos B hk v hprops.1
        have hB_tau := mul_le_mul_of_nonneg_right hbud_u.le (rlaTau_nonneg hv_pos.le hB)
        have hB_tau_eq : B * rlaTau v B = 2 * v / 5 := by rw [rlaTau_def]; field_simp [hB.ne']
        have hv5 : v / 5 ≤ f res.output := by
          have : (kCost c svBef + c u) * rlaTau v B =
              kCost c svBef * rlaTau v B + c u * rlaTau v B := add_mul _ _ _
          linarith
        have hmul_opt := mul_le_mul_of_nonneg_left hopt_lt.le (by linarith : 0 ≤ 1 / 5 - ε)
        nlinarith
      · have hlem5 := rla_lemma5 hf hf0 hB hc_pos hk hnodup hv_pos.le (fun e _ ↦ hcov e) hcase1
        have ho_cost : kCost c o ≤ B :=
          isKnapsackFeasible_iff.mp ((isKnapsackOptimal_def f c B o).mp ho).1
        have hcost_tau : kCost c o * rlaTau v B ≤ 2 * f o / 5 := by
          have h1 := mul_le_mul_of_nonneg_right ho_cost (rlaTau_nonneg hv_pos.le hB)
          have h2 : B * rlaTau v B = 2 * v / 5 := by rw [rlaTau_def]; field_simp [hB.ne']
          linarith
        have hsv_out : f sv ≤ f res.output := hf_cand_le hv_mem; nlinarith
  exact ⟨hout_feas, happrox, rla_totalQueries_le_real f c B hε0 (by linarith) hk stream⟩
end RlaAlgorithm
end Papers.arxiv_2309_12025
