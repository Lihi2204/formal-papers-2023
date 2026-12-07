module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Ernest K. Ryu, "Accelerating
   Value Iteration with Anchoring", arXiv:2305.16569 (v2), https://arxiv.org/abs/2305.16569v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
public import Papers.arxiv_2305_16569.Defs

import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases

/-!
# Complexity Lower Bound for Discounted and Undiscounted Value Iteration

Worst-case single-action finite MDP construction, Krylov/span-condition support lemma, and
Bellman residual complexity lower bounds for $0 < \gamma \le 1$ (including exact $\gamma = 1$
matching) and $V$- and $Q$-space value iterations in Lee and Ryu (arXiv:2305.16569v2).

## Main declarations

- `Papers.arxiv_2305_16569.worstCaseP`, `worstCaseR₀`, `worstCaseR`, `worstCaseOp₀`,
  `worstCaseOp`: worst-case `Fin n` state, `Fin 1` action MDP and coincidence with all
  finite-MDP $V$- and $Q$-space Bellman operators.
- `Papers.arxiv_2305_16569.worstCaseFixedPoint₀`, `worstCaseFixedPoint`: fixed point
  $U^\star = U^0 + (0, 1, \gamma, \dots, \gamma^{n-2})$ with $U^0 \le U^\star$ and
  $\|U^0 - U^\star\|_\infty = 1$ for $0 \le \gamma \le 1$ and $n \ge 2$.
- `Papers.arxiv_2305_16569.SatisfiesSpanCondition`, `iterate_satisfiesSpanCondition`,
  `ancVI_satisfiesSpanCondition`, `span_support_lemma`: span condition on iterates (satisfied
  by standard VI and `ancVI`) and coordinate-vanishing lemma for $0 \le i \le k$.
- `Papers.arxiv_2305_16569.complexity_lower_bound`, `complexity_lower_bound_undiscounted`,
  `complexity_lower_bound_q`, `complexity_lower_bound_rateCoeff₂_optimality`: lower bounds for
  $0 < \gamma \le 1$, $\gamma = 1$, $Q$-space, and factor-$4$ comparison with `rateCoeff₂`, each
  witnessing `‖U₀ - Ustar‖ = 1` (resp. `‖Q₀ - Qstar‖ = 1`).

## Source correspondence

- `AnchoredVI.tex` (`arXiv:2305.16569v2`), Section 4
  (`sec::complexity`, `L551–L596`) and Appendix D (`s::omitted-complexity-proofs`, `L1453–L1502`):
  - Span condition for standard VI and `Anc-VI` (`L595`): `iterate_satisfiesSpanCondition`,
    `ancVI_satisfiesSpanCondition`.
  - Lemma (`L1461–L1467`): `span_support_lemma`.
  - Theorem (`thm::complexity_contractive`, `L551–L577`, `L1455–L1502`):
    `complexity_lower_bound`, `complexity_lower_bound_q`.
  - Undiscounted $\gamma = 1$ (`L580`): `complexity_lower_bound_undiscounted`.
  - Factor-$4$ comparison (`L584–L589`): `complexity_lower_bound_rateCoeff₂_optimality`.
  - Typography note (`AnchoredVI.tex:1484`): the displayed reward omits $\gamma$ in
    $U^0 - P^\pi U^0$, whereas `L1487` requires $T U = T_0(U - U^0) + U^0$ which holds iff
    the shift is $U^0 - \gamma P^\pi U^0$ (`worstCaseR`); the theorem holds as stated.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2305_16569

open ProbabilityTheory

/-! ### Worst-Case MDP Construction and Bellman Operator Coincidence -/

private lemma sum_pure_toReal_mul {α : Type*} [Fintype α] (t : α) (f : α → ℝ) :
    ∑ s' : α, (PMF.pure t s').toReal * f s' = f t := by
  classical simp [PMF.pure_apply, apply_ite ENNReal.toReal]

private lemma pmf_fin_one_toReal_zero (p : PMF (Fin 1)) : (p 0).toReal = 1 := by
  have h := p.tsum_coe; rw [tsum_fintype, Fintype.sum_unique, Fin.default_eq_zero] at h; simp [h]

/-- Worst-case transition kernel on `Fin n` with single action `Fin 1`: state `0` self-loops
while positive states `s` transition deterministically to `s - 1`. -/
def worstCaseP (n : ℕ) [NeZero n] (s : Fin n) (_ : Fin 1) : PMF (Fin n) :=
  if s.val = 0 then PMF.pure 0 else PMF.pure ⟨s.val - 1, by omega⟩

/-- Definitional unfolding of `worstCaseP`. -/
lemma worstCaseP_def (n : ℕ) [NeZero n] (s : Fin n) (a : Fin 1) :
    worstCaseP n s a = if s.val = 0 then PMF.pure 0 else PMF.pure ⟨s.val - 1, by omega⟩ := (rfl)

/-- State `0` self-loops under `worstCaseP`. -/
@[simp, grind =]
lemma worstCaseP_zero (n : ℕ) [NeZero n] (a : Fin 1) : worstCaseP n 0 a = PMF.pure 0 := by
  simp [worstCaseP]

/-- Positive states transition to `s - 1` under `worstCaseP`. -/
lemma worstCaseP_of_ne_zero (n : ℕ) [NeZero n] {s : Fin n} (hs : s.val ≠ 0) (a : Fin 1) :
    worstCaseP n s a = PMF.pure ⟨s.val - 1, by omega⟩ := by simp [worstCaseP, hs]

private lemma sum_worstCaseP_toReal_mul (n : ℕ) [NeZero n] (s : Fin n) (a : Fin 1)
    (U : Fin n → ℝ) :
    ∑ s' : Fin n, (worstCaseP n s a s').toReal * U s' =
      if s.val = 0 then U 0 else U ⟨s.val - 1, by omega⟩ := by
  rw [worstCaseP_def]; split_ifs with hs <;> exact sum_pure_toReal_mul _ U

/-- Base reward function for the $U^0 = 0$ worst-case MDP, assigning $1$ at state `1`. -/
def worstCaseR₀ (n : ℕ) (s : Fin n) (_ : Fin 1) : ℝ := if s.val = 1 then 1 else 0

/-- Definitional unfolding of `worstCaseR₀`. -/
lemma worstCaseR₀_def (n : ℕ) (s : Fin n) (a : Fin 1) :
    worstCaseR₀ n s a = if s.val = 1 then 1 else 0 := (rfl)

/-- Evaluation of `worstCaseR₀` at a state-action pair. -/
@[simp, grind =]
lemma worstCaseR₀_apply (n : ℕ) (s : Fin n) (a : Fin 1) :
    worstCaseR₀ n s a = if s.val = 1 then 1 else 0 := (rfl)

/-- Reward function for the worst-case MDP shifted to initial vector `U₀`, satisfying
$T U = T_0(U - U^0) + U^0$ via the discounted shift $U^0 - \gamma P U^0$. -/
def worstCaseR (n : ℕ) [NeZero n] (U₀ : Fin n → ℝ) (γ : ℝ) (s : Fin n) (a : Fin 1) : ℝ :=
  worstCaseR₀ n s a + (U₀ s - γ * ∑ s' : Fin n, (worstCaseP n s a s').toReal * U₀ s')

/-- Definitional unfolding of `worstCaseR`. -/
lemma worstCaseR_def (n : ℕ) [NeZero n] (U₀ : Fin n → ℝ) (γ : ℝ) (s : Fin n) (a : Fin 1) :
    worstCaseR n U₀ γ s a = worstCaseR₀ n s a +
      (U₀ s - γ * ∑ s' : Fin n, (worstCaseP n s a s').toReal * U₀ s') := (rfl)

/-- At `U₀ = 0`, `worstCaseR` reduces to `worstCaseR₀`. -/
@[simp]
lemma worstCaseR_zero_init (n : ℕ) [NeZero n] (γ : ℝ) : worstCaseR n 0 γ = worstCaseR₀ n := by
  ext s a; simp [worstCaseR]

/-- Explicit coordinate formula for `worstCaseR`. -/
lemma worstCaseR_apply_eq (n : ℕ) [NeZero n] (U₀ : Fin n → ℝ) (γ : ℝ) (s : Fin n) (a : Fin 1) :
    worstCaseR n U₀ γ s a = worstCaseR₀ n s a +
      (U₀ s - γ * (if s.val = 0 then U₀ 0 else U₀ ⟨s.val - 1, by omega⟩)) := by
  rw [worstCaseR_def, sum_worstCaseP_toReal_mul]

/-- Base Bellman operator $T_0$ on `Fin n → ℝ` for the $U^0 = 0$ worst-case MDP. -/
def worstCaseOp₀ (n : ℕ) [NeZero n] (γ : ℝ) (U : Fin n → ℝ) : Fin n → ℝ :=
  fun s ↦ worstCaseR₀ n s 0 + γ * (if s.val = 0 then U 0 else U ⟨s.val - 1, by omega⟩)

/-- Definitional unfolding of `worstCaseOp₀`. -/
lemma worstCaseOp₀_def (n : ℕ) [NeZero n] (γ : ℝ) (U : Fin n → ℝ) : worstCaseOp₀ n γ U =
    fun s ↦ worstCaseR₀ n s 0 + γ * (if s.val = 0 then U 0 else U ⟨s.val - 1, by omega⟩) := (rfl)

/-- Evaluation formula for `worstCaseOp₀` at a state `s`. -/
lemma worstCaseOp₀_apply (n : ℕ) [NeZero n] (γ : ℝ) (U : Fin n → ℝ) (s : Fin n) :
    worstCaseOp₀ n γ U s =
      worstCaseR₀ n s 0 + γ * (if s.val = 0 then U 0 else U ⟨s.val - 1, by omega⟩) := (rfl)

/-- Shifted Bellman operator $T$ on `Fin n → ℝ` for the worst-case MDP with initial point `U₀`. -/
def worstCaseOp (n : ℕ) [NeZero n] (γ : ℝ) (U₀ U : Fin n → ℝ) : Fin n → ℝ :=
  fun s ↦ worstCaseR n U₀ γ s 0 + γ * (if s.val = 0 then U 0 else U ⟨s.val - 1, by omega⟩)

/-- Definitional unfolding of `worstCaseOp`. -/
lemma worstCaseOp_def (n : ℕ) [NeZero n] (γ : ℝ) (U₀ U : Fin n → ℝ) : worstCaseOp n γ U₀ U =
    fun s ↦ worstCaseR n U₀ γ s 0 + γ * (if s.val = 0 then U 0 else U ⟨s.val - 1, by omega⟩) :=
  (rfl)

/-- Evaluation formula for `worstCaseOp` at a state `s`. -/
lemma worstCaseOp_apply (n : ℕ) [NeZero n] (γ : ℝ) (U₀ U : Fin n → ℝ) (s : Fin n) :
    worstCaseOp n γ U₀ U s =
      worstCaseR n U₀ γ s 0 + γ * (if s.val = 0 then U 0 else U ⟨s.val - 1, by omega⟩) := (rfl)

/-- At `U₀ = 0`, `worstCaseOp` reduces to `worstCaseOp₀`. -/
@[simp]
lemma worstCaseOp_zero_init (n : ℕ) [NeZero n] (γ : ℝ) : worstCaseOp n γ 0 = worstCaseOp₀ n γ := by
  ext U s; simp [worstCaseOp, worstCaseOp₀]

/-- Affine conjugation identity $T U = T_0(U - U^0) + U^0$. -/
lemma worstCaseOp_eq_add_shift (n : ℕ) [NeZero n] (γ : ℝ) (U₀ U : Fin n → ℝ) :
    worstCaseOp n γ U₀ U = worstCaseOp₀ n γ (U - U₀) + U₀ := by
  ext s; rw [worstCaseOp_apply, worstCaseR_apply_eq, Pi.add_apply, worstCaseOp₀_apply]
  by_cases hs : s.val = 0 <;> simp [hs] <;> ring

/-- Residual shift invariance $T U - U = T_0(U - U^0) - (U - U^0)$. -/
lemma worstCaseOp_sub_self (n : ℕ) [NeZero n] (γ : ℝ) (U₀ U : Fin n → ℝ) :
    worstCaseOp n γ U₀ U - U = worstCaseOp₀ n γ (U - U₀) - (U - U₀) := by
  rw [worstCaseOp_eq_add_shift]; ext s; simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- The state-action Bellman evaluation for the worst-case MDP equals `worstCaseOp`. -/
lemma worstCase_bellmanActionVal_eq (n : ℕ) [NeZero n] (γ : ℝ) (U₀ U : Fin n → ℝ)
    (s : Fin n) (a : Fin 1) :
    bellmanActionVal (worstCaseP n) (worstCaseR n U₀ γ) γ U s a = worstCaseOp n γ U₀ U s := by
  have ha : a = 0 := Fin.eq_zero a; subst ha
  rw [bellmanActionVal_def, sum_worstCaseP_toReal_mul, worstCaseOp_apply]

/-- Every deterministic policy Bellman operator on the worst-case MDP equals `worstCaseOp`. -/
theorem worstCase_policyBellmanOp_eq (n : ℕ) [NeZero n] (γ : ℝ) (U₀ : Fin n → ℝ)
    (d : Fin n → Fin 1) :
    policyBellmanOp (worstCaseP n) (worstCaseR n U₀ γ) γ d = worstCaseOp n γ U₀ := by
  ext U s; rw [policyBellmanOp_apply, worstCase_bellmanActionVal_eq]

/-- Every randomized policy Bellman operator on the worst-case MDP equals `worstCaseOp`. -/
theorem worstCase_randPolicyBellmanOp_eq (n : ℕ) [NeZero n] (γ : ℝ) (U₀ : Fin n → ℝ)
    (π : Fin n → PMF (Fin 1)) :
    randPolicyBellmanOp (worstCaseP n) (worstCaseR n U₀ γ) γ π = worstCaseOp n γ U₀ := by
  ext U s
  rw [randPolicyBellmanOp_apply, Fintype.sum_unique, Fin.default_eq_zero,
    pmf_fin_one_toReal_zero, one_mul, worstCase_bellmanActionVal_eq]

/-- The optimal $V$-space Bellman operator on the worst-case MDP equals `worstCaseOp`. -/
theorem worstCase_optBellmanOp_eq (n : ℕ) [NeZero n] (γ : ℝ) (U₀ : Fin n → ℝ) :
    optBellmanOp (worstCaseP n) (worstCaseR n U₀ γ) γ = worstCaseOp n γ U₀ := by
  ext U s; rw [optBellmanOp_apply]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
  · rw [worstCase_bellmanActionVal_eq]
  · exact (worstCase_bellmanActionVal_eq n γ U₀ U s 0).symm.trans_le
      (Finset.le_sup' (fun a ↦ bellmanActionVal (worstCaseP n) (worstCaseR n U₀ γ) γ U s a)
        (Finset.mem_univ 0))

/-- Deterministic $Q$-space policy Bellman coincidence on state-indexed functions. -/
theorem worstCase_policyQBellmanOp_eq (n : ℕ) [NeZero n] (γ : ℝ) (U₀ : Fin n → ℝ)
    (d : Fin n → Fin 1) (U : Fin n → ℝ) (s : Fin n) (a : Fin 1) :
    policyQBellmanOp (worstCaseP n) (worstCaseR n U₀ γ) γ d (fun sa ↦ U sa.1) (s, a) =
      worstCaseOp n γ U₀ U s := by
  rw [policyQBellmanOp_apply]; exact worstCase_bellmanActionVal_eq n γ U₀ U s a

/-- Randomized $Q$-space policy Bellman coincidence on state-indexed functions. -/
theorem worstCase_randPolicyQBellmanOp_eq (n : ℕ) [NeZero n] (γ : ℝ) (U₀ : Fin n → ℝ)
    (π : Fin n → PMF (Fin 1)) (U : Fin n → ℝ) (s : Fin n) (a : Fin 1) :
    randPolicyQBellmanOp (worstCaseP n) (worstCaseR n U₀ γ) γ π (fun sa ↦ U sa.1) (s, a) =
      worstCaseOp n γ U₀ U s := by
  rw [randPolicyQBellmanOp_apply]
  have hsum : (fun s' : Fin n ↦ ∑ a' : Fin 1, (π s' a').toReal * U s') = U := funext fun s' ↦ by
    rw [Fintype.sum_unique, Fin.default_eq_zero, pmf_fin_one_toReal_zero, one_mul]
  rw [hsum]; exact worstCase_bellmanActionVal_eq n γ U₀ U s a

/-- Optimal $Q$-space Bellman coincidence on state-indexed functions. -/
theorem worstCase_optQBellmanOp_eq (n : ℕ) [NeZero n] (γ : ℝ) (U₀ : Fin n → ℝ)
    (U : Fin n → ℝ) (s : Fin n) (a : Fin 1) :
    optQBellmanOp (worstCaseP n) (worstCaseR n U₀ γ) γ (fun sa ↦ U sa.1) (s, a) =
      worstCaseOp n γ U₀ U s := by
  rw [optQBellmanOp_apply]
  have hsup : (fun s' : Fin n ↦ Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 1 ↦ U s')) =
      U := funext fun s' ↦ le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ le_rfl)
    (Finset.le_sup' (fun _ : Fin 1 ↦ U s') (Finset.mem_univ 0))
  rw [hsup]; exact worstCase_bellmanActionVal_eq n γ U₀ U s a

/-! ### Fixed Point, Monotone Initialization Ordering, and Initial Distance -/

/-- Explicit fixed point $\tilde{U}^\star = (0, 1, \gamma, \dots, \gamma^{n-2})$ of
`worstCaseOp₀`. -/
def worstCaseFixedPoint₀ (n : ℕ) (γ : ℝ) : Fin n → ℝ :=
  fun j ↦ if j.val = 0 then 0 else γ ^ (j.val - 1)

/-- Definitional unfolding of `worstCaseFixedPoint₀`. -/
lemma worstCaseFixedPoint₀_def (n : ℕ) (γ : ℝ) :
    worstCaseFixedPoint₀ n γ = fun j ↦ if j.val = 0 then 0 else γ ^ (j.val - 1) := (rfl)

/-- Coordinate formula for `worstCaseFixedPoint₀`. -/
@[simp, grind =]
lemma worstCaseFixedPoint₀_apply (n : ℕ) (γ : ℝ) (j : Fin n) :
    worstCaseFixedPoint₀ n γ j = if j.val = 0 then 0 else γ ^ (j.val - 1) := (rfl)

/-- `worstCaseFixedPoint₀ n γ` is a fixed point of `worstCaseOp₀ n γ` for every $\gamma$. -/
theorem worstCaseOp₀_fixedPoint₀ (n : ℕ) [NeZero n] (γ : ℝ) :
    worstCaseOp₀ n γ (worstCaseFixedPoint₀ n γ) = worstCaseFixedPoint₀ n γ := by
  ext s; rw [worstCaseOp₀_apply, worstCaseR₀_apply, worstCaseFixedPoint₀_apply]
  rcases Nat.eq_zero_or_pos s.val with hs0 | hspos
  · simp [hs0]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hspos) with hs1 | hs2
    · simp [hs1.symm]
    · have hne0 : s.val ≠ 0 := by omega
      have hne1 : s.val ≠ 1 := by omega
      have hpred0 : s.val - 1 ≠ 0 := by omega
      simp only [hne1, hne0, ↓reduceIte, zero_add, worstCaseFixedPoint₀_apply, hpred0]
      conv_rhs => rw [show s.val - 1 = (s.val - 1 - 1) + 1 by omega, pow_succ']

/-- For $\gamma \ge 0$, `worstCaseFixedPoint₀ n γ` is entrywise nonnegative. -/
lemma worstCaseFixedPoint₀_nonneg (n : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    0 ≤ worstCaseFixedPoint₀ n γ := fun j ↦ by
  rw [Pi.zero_apply, worstCaseFixedPoint₀_apply]
  split_ifs <;> [exact le_rfl; exact pow_nonneg hγ₀ _]

/-- For $n \ge 2$ and $0 \le \gamma \le 1$, `‖worstCaseFixedPoint₀ n γ‖ = 1`. -/
theorem norm_worstCaseFixedPoint₀ {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ‖worstCaseFixedPoint₀ n γ‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_) ?_
  · rw [Real.norm_eq_abs, worstCaseFixedPoint₀_apply]
    split_ifs <;> [norm_num; exact (abs_of_nonneg (pow_nonneg hγ₀ _)).symm ▸ pow_le_one₀ hγ₀ hγ₁]
  · let s₁ : Fin n := ⟨1, by omega⟩
    have hval : worstCaseFixedPoint₀ n γ s₁ = 1 := by simp [s₁]
    exact le_of_eq_of_le (by rw [hval, norm_one]) (norm_le_pi_norm _ s₁)

/-- Explicit fixed point $U^\star = U^0 + \tilde{U}^\star$ of `worstCaseOp n γ U₀`. -/
def worstCaseFixedPoint (n : ℕ) (γ : ℝ) (U₀ : Fin n → ℝ) : Fin n → ℝ :=
  worstCaseFixedPoint₀ n γ + U₀

/-- Definitional unfolding of `worstCaseFixedPoint`. -/
lemma worstCaseFixedPoint_def (n : ℕ) (γ : ℝ) (U₀ : Fin n → ℝ) :
    worstCaseFixedPoint n γ U₀ = worstCaseFixedPoint₀ n γ + U₀ := (rfl)

/-- Coordinate formula for `worstCaseFixedPoint`. -/
lemma worstCaseFixedPoint_apply (n : ℕ) (γ : ℝ) (U₀ : Fin n → ℝ) (j : Fin n) :
    worstCaseFixedPoint n γ U₀ j = worstCaseFixedPoint₀ n γ j + U₀ j := (rfl)

/-- `worstCaseFixedPoint n γ U₀` is a fixed point of `worstCaseOp n γ U₀` for every $\gamma$. -/
theorem worstCaseOp_fixedPoint (n : ℕ) [NeZero n] (γ : ℝ) (U₀ : Fin n → ℝ) :
    worstCaseOp n γ U₀ (worstCaseFixedPoint n γ U₀) = worstCaseFixedPoint n γ U₀ := by
  rw [worstCaseOp_eq_add_shift, worstCaseFixedPoint_def, add_sub_cancel_right,
    worstCaseOp₀_fixedPoint₀]

/-- For $\gamma \ge 0$, `worstCaseFixedPoint` dominates `U₀`. -/
theorem le_worstCaseFixedPoint (n : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (U₀ : Fin n → ℝ) :
    U₀ ≤ worstCaseFixedPoint n γ U₀ := fun j ↦ by
  have hnn := worstCaseFixedPoint₀_nonneg n hγ₀ j
  rw [Pi.zero_apply] at hnn; rw [worstCaseFixedPoint_apply]; linarith

/-- The initialization `U₀` satisfies $U^0 \le T U^0$ under `worstCaseOp` for every $\gamma$. -/
theorem le_worstCaseOp_init (n : ℕ) [NeZero n] (γ : ℝ) (U₀ : Fin n → ℝ) :
    U₀ ≤ worstCaseOp n γ U₀ U₀ := fun s ↦ by
  rw [worstCaseOp_eq_add_shift, sub_self, Pi.add_apply, worstCaseOp₀_apply, worstCaseR₀_apply]
  have hr : 0 ≤ (if s.val = 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  simp only [Pi.zero_apply, ite_self, mul_zero, add_zero]; linarith

/-- For $n \ge 2$ and $0 \le \gamma \le 1$, `‖U₀ - worstCaseFixedPoint n γ U₀‖ = 1`. -/
theorem norm_sub_worstCaseFixedPoint {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (U₀ : Fin n → ℝ) : ‖U₀ - worstCaseFixedPoint n γ U₀‖ = 1 := by
  have hsub : U₀ - worstCaseFixedPoint n γ U₀ = -worstCaseFixedPoint₀ n γ := by
    ext s; rw [Pi.sub_apply, Pi.neg_apply, worstCaseFixedPoint_apply]; ring
  rw [hsub, norm_neg]; exact norm_worstCaseFixedPoint₀ hn hγ₀ hγ₁

/-- For $0 \le \gamma < 1$, `worstCaseFixedPoint n γ U₀` equals `optValue` of the worst-case MDP. -/
theorem worstCaseFixedPoint_eq_optValue (n : ℕ) [NeZero n] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (U₀ : Fin n → ℝ) :
    worstCaseFixedPoint n γ U₀ = optValue (worstCaseP n) (worstCaseR n U₀ γ) hγ₀ hγ₁ :=
  optValue_unique (worstCaseP n) (worstCaseR n U₀ γ) hγ₀ hγ₁
    (by rw [worstCase_optBellmanOp_eq, worstCaseOp_fixedPoint])

/-! ### Span Condition and Support Lemma -/

/-- The Krylov-type span condition: for every $1 \le i \le k$, $U^i - U^0$ belongs to the
linear span of the Bellman residuals $\{T U^j - U^j \mid j < i\}$. -/
def SatisfiesSpanCondition {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (k : ℕ) (U : ℕ → E) : Prop :=
  ∀ i ∈ Finset.Icc 1 k, U i - U 0 ∈ Submodule.span ℝ {v : E | ∃ j < i, v = T (U j) - U j}

/-- Definitional unfolding of `SatisfiesSpanCondition`. -/
lemma satisfiesSpanCondition_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (k : ℕ) (U : ℕ → E) :
    SatisfiesSpanCondition T k U =
      (∀ i ∈ Finset.Icc 1 k,
        U i - U 0 ∈ Submodule.span ℝ {v : E | ∃ j < i, v = T (U j) - U j}) := (rfl)

/-- Unfolded characterization of `SatisfiesSpanCondition`. -/
@[simp, grind =]
lemma satisfiesSpanCondition_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : E → E} {k : ℕ} {U : ℕ → E} :
    SatisfiesSpanCondition T k U ↔
      ∀ i, 1 ≤ i → i ≤ k →
        U i - U 0 ∈ Submodule.span ℝ {v : E | ∃ j < i, v = T (U j) - U j} := by
  simp only [SatisfiesSpanCondition, Finset.mem_Icc, and_imp]

/-- Shift invariance of `SatisfiesSpanCondition` under residual conjugation
`T u - u = T₀ (u - U₀) - (u - U₀)`. -/
lemma satisfiesSpanCondition_shift {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T T₀ : E → E} {U₀ : E} (hres : ∀ u : E, T u - u = T₀ (u - U₀) - (u - U₀))
    {k : ℕ} {U : ℕ → E} (hU0 : U 0 = U₀) :
    SatisfiesSpanCondition T k U ↔ SatisfiesSpanCondition T₀ k (fun i ↦ U i - U₀) := by
  simp only [satisfiesSpanCondition_iff, hU0, sub_self, sub_zero]
  refine forall₃_congr fun i _ _ ↦ ?_
  have hset : {v : E | ∃ j < i, v = T (U j) - U j} =
      {v : E | ∃ j < i, v = T₀ (U j - U₀) - (U j - U₀)} := by
    ext v; simp only [Set.mem_ofPred_eq, hres]
  rw [hset]

/-- Standard Value Iteration (`fun i ↦ T^[i] U₀`) satisfies `SatisfiesSpanCondition` for every
operator `T`, horizon `k`, and initial vector `U₀` (`AnchoredVI.tex:595`). -/
theorem iterate_satisfiesSpanCondition {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (k : ℕ) (U₀ : E) :
    SatisfiesSpanCondition T k (fun i ↦ T^[i] U₀) := by
  have hmem : ∀ i : ℕ, T^[i] U₀ - T^[0] U₀ ∈
      Submodule.span ℝ {v : E | ∃ j < i, v = T (T^[j] U₀) - T^[j] U₀} := fun i ↦ by
    induction i with
    | zero => rw [sub_self]; exact Submodule.zero_mem _
    | succ i ih =>
      have hsub : T^[i + 1] U₀ - T^[0] U₀ =
          (T (T^[i] U₀) - T^[i] U₀) + (T^[i] U₀ - T^[0] U₀) := by
        rw [Function.iterate_succ_apply']; abel
      rw [hsub]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨i, Nat.lt_succ_self i, rfl⟩) ?_
      exact Submodule.span_mono
        (by rintro v ⟨j, hj, hv⟩; exact ⟨j, hj.trans (Nat.lt_succ_self i), hv⟩) ih
  rw [satisfiesSpanCondition_iff]
  exact fun i _ _ ↦ hmem i

/-- Anchored Value Iteration (`ancVI T γ U₀`) satisfies `SatisfiesSpanCondition` for every
operator `T`, scalar `γ`, horizon `k`, and initial vector `U₀` (`AnchoredVI.tex:595`). -/
theorem ancVI_satisfiesSpanCondition {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (γ : ℝ) (k : ℕ) (U₀ : E) :
    SatisfiesSpanCondition T k (ancVI T γ U₀) := by
  have hmem : ∀ i : ℕ, ancVI T γ U₀ i - ancVI T γ U₀ 0 ∈
      Submodule.span ℝ {v : E | ∃ j < i, v = T (ancVI T γ U₀ j) - ancVI T γ U₀ j} := fun i ↦ by
    induction i with
    | zero => rw [sub_self]; exact Submodule.zero_mem _
    | succ i ih =>
      have hsub : ancVI T γ U₀ (i + 1) - ancVI T γ U₀ 0 =
          (1 - ancBeta γ (i + 1)) •
            ((T (ancVI T γ U₀ i) - ancVI T γ U₀ i) + (ancVI T γ U₀ i - ancVI T γ U₀ 0)) := by
        rw [ancVI_succ, ancVI_zero]; module
      rw [hsub]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span ⟨i, Nat.lt_succ_self i, rfl⟩) ?_)
      exact Submodule.span_mono
        (by rintro v ⟨j, hj, hv⟩; exact ⟨j, hj.trans (Nat.lt_succ_self i), hv⟩) ih
  rw [satisfiesSpanCondition_iff]
  exact fun i _ _ ↦ hmem i

private def supportVanishingSubmodule (n : ℕ) [NeZero n] (i : ℕ) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {v : Fin n → ℝ | v 0 = 0 ∧ ∀ j : Fin n, i + 1 ≤ j.val → v j = 0}
  zero_mem' := ⟨rfl, fun _ _ ↦ rfl⟩
  add_mem' := fun hu hv ↦ ⟨by simp [hu.1, hv.1], fun j hj ↦ by simp [hu.2 j hj, hv.2 j hj]⟩
  smul_mem' := fun _ _ hv ↦ ⟨by simp [hv.1], fun j hj ↦ by simp [hv.2 j hj]⟩

/-- Coordinate-vanishing support lemma: under `worstCaseOp₀`, any iterate sequence starting at `0`
and satisfying the span condition vanishes at state `0` and at all states $j \ge i + 1$ for
every $i \le k$. -/
theorem span_support_lemma (n : ℕ) [NeZero n] (k : ℕ) (γ : ℝ) {V : ℕ → Fin n → ℝ}
    (hV0 : V 0 = 0) (hspan : SatisfiesSpanCondition (worstCaseOp₀ n γ) k V) :
    ∀ i ≤ k, V i 0 = 0 ∧ ∀ j : Fin n, i + 1 ≤ j.val → V i j = 0 := by
  intro i hik
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp [hV0]
    · have hmem : V i - V 0 ∈
          Submodule.span ℝ {v : Fin n → ℝ | ∃ l < i, v = worstCaseOp₀ n γ (V l) - V l} :=
        (satisfiesSpanCondition_iff.mp hspan) i hipos hik
      have hsub : {v : Fin n → ℝ | ∃ l < i, v = worstCaseOp₀ n γ (V l) - V l} ⊆
          (supportVanishingSubmodule n i : Set (Fin n → ℝ)) := by
        rintro v ⟨l, hli, rfl⟩
        have hVl := ih l hli (hli.le.trans hik)
        refine ⟨?_, fun j hj ↦ ?_⟩
        · rw [Pi.sub_apply, worstCaseOp₀_apply, worstCaseR₀_apply]; simp [hVl.1]
        · have hne0 : j.val ≠ 0 := by omega
          have hne1 : j.val ≠ 1 := by omega
          have hpred_ge : l + 1 ≤ (⟨j.val - 1, by omega⟩ : Fin n).val := by dsimp; omega
          rw [Pi.sub_apply, worstCaseOp₀_apply, worstCaseR₀_apply]
          simp only [hne1, hne0, ↓reduceIte, zero_add, hVl.2 _ hpred_ge, mul_zero,
            hVl.2 j (by omega), sub_self]
      exact (by simpa [hV0] using (Submodule.span_le.mpr hsub) hmem :
        V i ∈ supportVanishingSubmodule n i)

/-! ### Complexity Lower Bound Theorems -/

private lemma worstCaseOp₀_bellman_residual_weighted_sum (k n : ℕ) [NeZero n]
    (hn : k + 2 ≤ n) (γ : ℝ) {V : ℕ → Fin n → ℝ} (hV0 : V 0 = 0)
    (hspan : SatisfiesSpanCondition (worstCaseOp₀ n γ) k V) :
    ∑ i : Fin (k + 1),
        γ ^ (k - i.val) * (worstCaseOp₀ n γ (V k) - V k) ⟨i.val + 1, by omega⟩ = γ ^ k := by
  have hsup := span_support_lemma n k γ hV0 hspan k le_rfl
  let b : ℕ → ℝ := fun m ↦ if hm : m ≤ k + 1 then γ ^ (k + 1 - m) * V k ⟨m, by omega⟩ else 0
  have hb0 : b 0 = 0 := by simp [b, hsup.1]
  have hbk : b (k + 1) = 0 := by
    simp only [b, le_rfl, ↓reduceDIte]; rw [hsup.2 ⟨k + 1, by omega⟩ le_rfl, mul_zero]
  have hterm : ∀ i : Fin (k + 1),
      γ ^ (k - i.val) * (worstCaseOp₀ n γ (V k) - V k) ⟨i.val + 1, by omega⟩ =
        (if i.val = 0 then γ ^ k else 0) + (b i.val - b (i.val + 1)) := by
    intro i
    have hbi : b i.val = γ ^ (k + 1 - i.val) * V k ⟨i.val, by omega⟩ := by
      simp [b, show i.val ≤ k + 1 by omega]
    have hbi1 : b (i.val + 1) = γ ^ (k - i.val) * V k ⟨i.val + 1, by omega⟩ := by
      simp [b, show i.val + 1 ≤ k + 1 by omega, show k + 1 - (i.val + 1) = k - i.val by omega]
    have hne0 : (⟨i.val + 1, by omega⟩ : Fin n).val ≠ 0 := by dsimp; omega
    have hr1 : (⟨i.val + 1, by omega⟩ : Fin n).val = 1 ↔ i.val = 0 := by dsimp; omega
    have hpred : (⟨(⟨i.val + 1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin n) =
        ⟨i.val, by omega⟩ := by ext; simp
    have hexp : γ ^ (k - i.val) * (γ * V k ⟨i.val, by omega⟩) =
        γ ^ (k + 1 - i.val) * V k ⟨i.val, by omega⟩ := by
      rw [← mul_assoc, ← pow_succ, show k - i.val + 1 = k + 1 - i.val by omega]
    rw [Pi.sub_apply, worstCaseOp₀_apply, worstCaseR₀_apply]
    simp only [hne0, ↓reduceIte, hr1, hpred, hbi, hbi1]
    split_ifs with hi0
    · have hgk : γ ^ (k - i.val) = γ ^ k := by rw [hi0, Nat.sub_zero]
      rw [mul_sub, mul_add, mul_one, hexp, hgk]; ring
    · simp only [zero_add, mul_sub]; rw [hexp]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hzero : ∑ i : Fin (k + 1), (if i.val = 0 then γ ^ k else 0) = γ ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m = 0 then γ ^ k else 0), Finset.sum_ite_eq']
    simp
  have htel : ∑ i : Fin (k + 1), (b i.val - b (i.val + 1)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ b m - b (m + 1)), Finset.sum_range_sub' b (k + 1),
      hb0, hbk, sub_zero]
  rw [hzero, htel, add_zero]

private lemma sum_pow_rev_eq_sum_range (γ : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), γ ^ (k - i) = ∑ i ∈ Finset.range (k + 1), γ ^ i :=
  Finset.sum_bij (fun i _ ↦ k - i) (fun i hi ↦ by rw [Finset.mem_range] at hi ⊢; omega)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
    (fun j hj ↦ ⟨k - j, by rw [Finset.mem_range] at hj ⊢; omega,
      by rw [Finset.mem_range] at hj; omega⟩) (fun _ _ ↦ rfl)

/-- Lower bound on the Bellman residual under the $U^0 = 0$ worst-case operator `worstCaseOp₀`. -/
theorem worstCaseOp₀_lower_bound (k n : ℕ) [NeZero n] (hn : k + 2 ≤ n) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {V : ℕ → Fin n → ℝ} (hV0 : V 0 = 0)
    (hspan : SatisfiesSpanCondition (worstCaseOp₀ n γ) k V) :
    lowerBoundCoeff γ k ≤ ‖worstCaseOp₀ n γ (V k) - V k‖ := by
  have hsum := worstCaseOp₀_bellman_residual_weighted_sum k n hn γ hV0 hspan
  have hpos_den : 0 < ∑ i ∈ Finset.range (k + 1), γ ^ i := by
    have h1 : 1 ≤ ∑ i ∈ Finset.range (k + 1), γ ^ i := by
      simpa using Finset.single_le_sum (fun i _ ↦ pow_nonneg hγ₀ i)
        (Finset.mem_range.mpr (Nat.succ_pos k))
    linarith
  have hrev : (∑ i : Fin (k + 1), γ ^ (k - i.val)) = ∑ i ∈ Finset.range (k + 1), γ ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ γ ^ (k - i)), sum_pow_rev_eq_sum_range]
  have hle : γ ^ k ≤ (∑ i ∈ Finset.range (k + 1), γ ^ i) * ‖worstCaseOp₀ n γ (V k) - V k‖ :=
    calc γ ^ k = |γ ^ k| := (abs_of_nonneg (pow_nonneg hγ₀ k)).symm
      _ = |∑ i : Fin (k + 1),
            γ ^ (k - i.val) * (worstCaseOp₀ n γ (V k) - V k) ⟨i.val + 1, by omega⟩| := by
          rw [hsum]
      _ ≤ ∑ i : Fin (k + 1),
            |γ ^ (k - i.val) * (worstCaseOp₀ n γ (V k) - V k) ⟨i.val + 1, by omega⟩| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (k + 1), γ ^ (k - i.val) * ‖worstCaseOp₀ n γ (V k) - V k‖ :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ _), ← Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              (norm_le_pi_norm (worstCaseOp₀ n γ (V k) - V k) ⟨i.val + 1, by omega⟩)
              (pow_nonneg hγ₀ _)
      _ = (∑ i ∈ Finset.range (k + 1), γ ^ i) * ‖worstCaseOp₀ n γ (V k) - V k‖ := by
          rw [← Finset.sum_mul, hrev]
  rw [lowerBoundCoeff_def, div_le_iff₀ hpos_den]
  exact hle.trans_eq (mul_comm _ _)

/-- Lower bound on the Bellman residual under the shifted worst-case operator `worstCaseOp`. -/
theorem worstCaseOp_lower_bound (k n : ℕ) [NeZero n] (hn : k + 2 ≤ n) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) (U₀ : Fin n → ℝ) {U : ℕ → Fin n → ℝ} (hU0 : U 0 = U₀)
    (hspan : SatisfiesSpanCondition (worstCaseOp n γ U₀) k U) :
    lowerBoundCoeff γ k * ‖U₀ - worstCaseFixedPoint n γ U₀‖ ≤
      ‖worstCaseOp n γ U₀ (U k) - U k‖ := by
  let V : ℕ → Fin n → ℝ := fun i ↦ U i - U₀
  have hV0 : V 0 = 0 := by simp [V, hU0]
  have hspanV : SatisfiesSpanCondition (worstCaseOp₀ n γ) k V :=
    (satisfiesSpanCondition_shift (worstCaseOp_sub_self n γ U₀) hU0).mp hspan
  have hnorm : ‖U₀ - worstCaseFixedPoint n γ U₀‖ = 1 :=
    norm_sub_worstCaseFixedPoint (by omega) hγ₀ hγ₁ U₀
  have hres := worstCaseOp₀_lower_bound k n hn hγ₀ hV0 hspanV
  change lowerBoundCoeff γ k ≤ ‖worstCaseOp₀ n γ (U k - U₀) - (U k - U₀)‖ at hres
  rw [hnorm, mul_one, worstCaseOp_sub_self n γ U₀ (U k)]
  exact hres

/-- Complexity lower bound for Value Iteration and Anchored Value Iteration across
$0 < \gamma \le 1$ and arbitrary initial point $U^0 \in \mathbb{R}^n$: on the worst-case
single-action MDP of size $n \ge k + 2$, all policy and optimal $V$- and $Q$-space Bellman
operators coincide with `T`, `T` has fixed point `Ustar ≥ U₀` with `‖U₀ - Ustar‖ = 1`, and
every iterate sequence satisfying the span condition incurs residual at least
`lowerBoundCoeff γ k * ‖U₀ - Ustar‖`. -/
theorem complexity_lower_bound (k n : ℕ) (hn : k + 2 ≤ n) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ ≤ 1) (U₀ : Fin n → ℝ) :
    ∃ (P : Fin n → Fin 1 → PMF (Fin n)) (r : Fin n → Fin 1 → ℝ) (Ustar : Fin n → ℝ),
      let T := optBellmanOp P r γ
      policyBellmanOp P r γ (fun _ ↦ 0) = T ∧
      randPolicyBellmanOp P r γ (fun _ ↦ PMF.pure 0) = T ∧
      (∀ d, policyBellmanOp P r γ d = T) ∧
      (∀ π, randPolicyBellmanOp P r γ π = T) ∧
      (∀ d U s a, policyQBellmanOp P r γ d (fun sa ↦ U sa.1) (s, a) = T U s) ∧
      (∀ π U s a, randPolicyQBellmanOp P r γ π (fun sa ↦ U sa.1) (s, a) = T U s) ∧
      (∀ U s a, optQBellmanOp P r γ (fun sa ↦ U sa.1) (s, a) = T U s) ∧
      T Ustar = Ustar ∧ U₀ ≤ Ustar ∧ ‖U₀ - Ustar‖ = 1 ∧
      ∀ U : ℕ → Fin n → ℝ, U 0 = U₀ → SatisfiesSpanCondition T k U →
        lowerBoundCoeff γ k * ‖U₀ - Ustar‖ ≤ ‖T (U k) - U k‖ := by
  have : NeZero n := ⟨by omega⟩
  have hT : optBellmanOp (worstCaseP n) (worstCaseR n U₀ γ) γ = worstCaseOp n γ U₀ :=
    worstCase_optBellmanOp_eq n γ U₀
  refine ⟨worstCaseP n, worstCaseR n U₀ γ, worstCaseFixedPoint n γ U₀,
    by rw [hT]; exact worstCase_policyBellmanOp_eq n γ U₀ _,
    by rw [hT]; exact worstCase_randPolicyBellmanOp_eq n γ U₀ _,
    fun d ↦ by rw [hT]; exact worstCase_policyBellmanOp_eq n γ U₀ d,
    fun π ↦ by rw [hT]; exact worstCase_randPolicyBellmanOp_eq n γ U₀ π,
    fun d U s a ↦ by rw [hT]; exact worstCase_policyQBellmanOp_eq n γ U₀ d U s a,
    fun π U s a ↦ by rw [hT]; exact worstCase_randPolicyQBellmanOp_eq n γ U₀ π U s a,
    fun U s a ↦ by rw [hT]; exact worstCase_optQBellmanOp_eq n γ U₀ U s a,
    by rw [hT]; exact worstCaseOp_fixedPoint n γ U₀,
    le_worstCaseFixedPoint n hγ₀.le U₀,
    norm_sub_worstCaseFixedPoint (by omega) hγ₀.le hγ₁ U₀, fun U hU0 hspan ↦ ?_⟩
  rw [hT] at hspan ⊢
  exact worstCaseOp_lower_bound k n hn hγ₀.le hγ₁ U₀ hU0 hspan

/-- Exact evaluation of `lowerBoundCoeff` at undiscounted factor $\gamma = 1$. -/
@[simp]
lemma lowerBoundCoeff_one_discount (k : ℕ) : lowerBoundCoeff 1 k = 1 / ((k : ℝ) + 1) := by
  simp [lowerBoundCoeff_def]

/-- Exact undiscounted ($\gamma = 1$) complexity lower bound matching the $O(1 / (k + 1))$
nonexpansive upper bound, with `U₀ ≤ Ustar` and `‖U₀ - Ustar‖ = 1`. -/
theorem complexity_lower_bound_undiscounted (k n : ℕ) (hn : k + 2 ≤ n) (U₀ : Fin n → ℝ) :
    ∃ (P : Fin n → Fin 1 → PMF (Fin n)) (r : Fin n → Fin 1 → ℝ) (Ustar : Fin n → ℝ),
      let T := optBellmanOp P r 1
      (∀ d, policyBellmanOp P r 1 d = T) ∧
      (∀ π, randPolicyBellmanOp P r 1 π = T) ∧
      (∀ d U s a, policyQBellmanOp P r 1 d (fun sa ↦ U sa.1) (s, a) = T U s) ∧
      (∀ π U s a, randPolicyQBellmanOp P r 1 π (fun sa ↦ U sa.1) (s, a) = T U s) ∧
      (∀ U s a, optQBellmanOp P r 1 (fun sa ↦ U sa.1) (s, a) = T U s) ∧
      T Ustar = Ustar ∧ U₀ ≤ Ustar ∧ ‖U₀ - Ustar‖ = 1 ∧
      ∀ U : ℕ → Fin n → ℝ, U 0 = U₀ → SatisfiesSpanCondition T k U →
        1 / ((k : ℝ) + 1) * ‖U₀ - Ustar‖ ≤ ‖T (U k) - U k‖ := by
  obtain ⟨P, r, Ustar, _, _, hd, hπ, hqd, hqπ, hqopt, hfix, hle, hnorm, hlb⟩ :=
    complexity_lower_bound k n hn zero_lt_one le_rfl U₀
  exact ⟨P, r, Ustar, hd, hπ, hqd, hqπ, hqopt, hfix, hle, hnorm, fun U hU0 hspan ↦ by
    simpa [lowerBoundCoeff_one_discount] using hlb U hU0 hspan⟩

private lemma norm_lift_fst {n : ℕ} (U : Fin n → ℝ) :
    ‖(fun sa : Fin n × Fin 1 ↦ U sa.1)‖ = ‖U‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg U)).mpr fun sa ↦ norm_le_pi_norm U sa.1)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s ↦
      norm_le_pi_norm (fun sa : Fin n × Fin 1 ↦ U sa.1) (s, 0))

/-- $Q$-space complexity lower bound on `Fin n × Fin 1 → ℝ`: for $n \ge k + 2$,
$0 < \gamma \le 1$, and any initial $Q^0$, all $Q$-space Bellman operators coincide on the
worst-case MDP, `TQ Qstar = Qstar` with `Q₀ ≤ Qstar` and `‖Q₀ - Qstar‖ = 1`, and every
span-condition sequence incurs residual at least `lowerBoundCoeff γ k * ‖Q₀ - Qstar‖`. -/
theorem complexity_lower_bound_q (k n : ℕ) (hn : k + 2 ≤ n) {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ₁ : γ ≤ 1) (Q₀ : Fin n × Fin 1 → ℝ) :
    ∃ (P : Fin n → Fin 1 → PMF (Fin n)) (r : Fin n → Fin 1 → ℝ) (Qstar : Fin n × Fin 1 → ℝ),
      let TQ := optQBellmanOp P r γ
      (∀ d, policyQBellmanOp P r γ d = TQ) ∧
      (∀ π, randPolicyQBellmanOp P r γ π = TQ) ∧
      TQ Qstar = Qstar ∧ Q₀ ≤ Qstar ∧ ‖Q₀ - Qstar‖ = 1 ∧
      ∀ Q : ℕ → Fin n × Fin 1 → ℝ, Q 0 = Q₀ → SatisfiesSpanCondition TQ k Q →
        lowerBoundCoeff γ k * ‖Q₀ - Qstar‖ ≤ ‖TQ (Q k) - Q k‖ := by
  let U₀ : Fin n → ℝ := fun s ↦ Q₀ (s, 0)
  obtain ⟨P, r, Ustar, _, _, _, _, hqd, hqπ, hqopt, hfix, hle, hnorm, hlb⟩ :=
    complexity_lower_bound k n hn hγ₀ hγ₁ U₀
  let Qstar : Fin n × Fin 1 → ℝ := fun sa ↦ Ustar sa.1
  have hQ_eq : ∀ Q' : Fin n × Fin 1 → ℝ, Q' = fun sa ↦ Q' (sa.1, 0) :=
    fun Q' ↦ funext fun ⟨_, a⟩ ↦ by rw [Fin.eq_zero a]
  have hnorm_init : ‖Q₀ - Qstar‖ = ‖U₀ - Ustar‖ := by
    rw [show Q₀ - Qstar = fun sa ↦ (U₀ - Ustar) sa.1 from
      funext fun ⟨s, a⟩ ↦ by simp [U₀, Qstar, Fin.eq_zero a]]
    exact norm_lift_fst (U₀ - Ustar)
  refine ⟨P, r, Qstar, ?_, ?_, ?_, fun ⟨s, a⟩ ↦ by rw [Fin.eq_zero a]; exact hle s,
    hnorm_init.trans hnorm, ?_⟩
  · intro d; ext Q' ⟨s, a⟩
    rw [hQ_eq Q', hqd d (fun s' ↦ Q' (s', 0)) s a, ← hqopt (fun s' ↦ Q' (s', 0)) s a]
  · intro π; ext Q' ⟨s, a⟩
    rw [hQ_eq Q', hqπ π (fun s' ↦ Q' (s', 0)) s a, ← hqopt (fun s' ↦ Q' (s', 0)) s a]
  · ext ⟨s, a⟩; dsimp only [Qstar]; rw [hqopt Ustar s a]; exact congrFun hfix s
  · intro Q hQ0_eq hspanQ
    let U : ℕ → Fin n → ℝ := fun i s ↦ Q i (s, 0)
    let proj : (Fin n × Fin 1 → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun Q' s ↦ Q' (s, 0), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hproj_TQ : ∀ Q' : Fin n × Fin 1 → ℝ,
        proj (optQBellmanOp P r γ Q') = optBellmanOp P r γ (proj Q') := fun Q' ↦ funext fun s ↦ by
      change optQBellmanOp P r γ Q' (s, 0) = optBellmanOp P r γ (fun s' ↦ Q' (s', 0)) s
      rw [hQ_eq Q']; exact hqopt (fun s' ↦ Q' (s', 0)) s 0
    have hspanU : SatisfiesSpanCondition (optBellmanOp P r γ) k U := by
      rw [satisfiesSpanCondition_iff]; intro i hi1 hik
      have hmap := Submodule.mem_map_of_mem (f := proj)
        ((satisfiesSpanCondition_iff.mp hspanQ) i hi1 hik)
      rw [Submodule.map_span] at hmap
      have himg : proj '' {v | ∃ j < i, v = optQBellmanOp P r γ (Q j) - Q j} =
          {v | ∃ j < i, v = optBellmanOp P r γ (U j) - U j} := by
        ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨by rintro ⟨v, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, by rw [map_sub, hproj_TQ]; rfl⟩,
          by rintro ⟨j, hj, rfl⟩; exact ⟨optQBellmanOp P r γ (Q j) - Q j, ⟨j, hj, rfl⟩,
            by rw [map_sub, hproj_TQ]; rfl⟩⟩
      rwa [himg, map_sub] at hmap
    have hnorm_res : ‖optQBellmanOp P r γ (Q k) - Q k‖ = ‖optBellmanOp P r γ (U k) - U k‖ := by
      have hsub : optQBellmanOp P r γ (Q k) - Q k =
          fun sa ↦ (optBellmanOp P r γ (U k) - U k) sa.1 := by
        ext ⟨s, a⟩
        have h1 : optQBellmanOp P r γ (Q k) (s, a) =
            optQBellmanOp P r γ (fun sa' ↦ U k sa'.1) (s, a) := by congr 1; exact hQ_eq (Q k)
        simp only [Pi.sub_apply]; rw [h1, hqopt (U k) s a, Fin.eq_zero a]
      rw [hsub]; exact norm_lift_fst (optBellmanOp P r γ (U k) - U k)
    rw [hnorm_init, hnorm_res]; exact hlb U (funext fun s ↦ by simp [U, U₀, hQ0_eq]) hspanU

/-- Factor-$4$ optimality comparison combining `complexity_lower_bound` with
`rateCoeff₂_le_four_mul_lowerBound`: for $0 < \gamma < 1$, the worst-case MDP satisfies
$U^0 \le T U^0 \le U^\star$ with `‖U₀ - Ustar‖ = 1`, and every iterate sequence satisfying
the span condition has Bellman residual within factor $4$ of
`rateCoeff₂ γ k * ‖U₀ - Ustar‖`. -/
theorem complexity_lower_bound_rateCoeff₂_optimality (k n : ℕ) (hn : k + 2 ≤ n)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (U₀ : Fin n → ℝ) :
    ∃ (P : Fin n → Fin 1 → PMF (Fin n)) (r : Fin n → Fin 1 → ℝ) (Ustar : Fin n → ℝ),
      let T := optBellmanOp P r γ
      T Ustar = Ustar ∧ U₀ ≤ T U₀ ∧ U₀ ≤ Ustar ∧ ‖U₀ - Ustar‖ = 1 ∧
      ∀ U : ℕ → Fin n → ℝ, U 0 = U₀ → SatisfiesSpanCondition T k U →
        rateCoeff₂ γ k * ‖U₀ - Ustar‖ ≤ 4 * ‖T (U k) - U k‖ := by
  have : NeZero n := ⟨by omega⟩
  have hT : optBellmanOp (worstCaseP n) (worstCaseR n U₀ γ) γ = worstCaseOp n γ U₀ :=
    worstCase_optBellmanOp_eq n γ U₀
  refine ⟨worstCaseP n, worstCaseR n U₀ γ, worstCaseFixedPoint n γ U₀,
    by rw [hT]; exact worstCaseOp_fixedPoint n γ U₀,
    by rw [hT]; exact le_worstCaseOp_init n γ U₀,
    le_worstCaseFixedPoint n hγ₀.le U₀,
    norm_sub_worstCaseFixedPoint (by omega) hγ₀.le hγ₁.le U₀, fun U hU0 hspan ↦ ?_⟩
  rw [hT] at hspan ⊢
  have hlb := worstCaseOp_lower_bound k n hn hγ₀.le hγ₁.le U₀ hU0 hspan
  rw [norm_sub_worstCaseFixedPoint (by omega) hγ₀.le hγ₁.le U₀, mul_one] at hlb ⊢
  calc rateCoeff₂ γ k ≤ 4 * lowerBoundCoeff γ k := rateCoeff₂_le_four_mul_lowerBound hγ₀ hγ₁ k
    _ ≤ 4 * ‖worstCaseOp n γ U₀ (U k) - U k‖ := by gcongr

end Papers.arxiv_2305_16569

end
end
