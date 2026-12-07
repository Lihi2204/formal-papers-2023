module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onyekachi Emenike, Fred J. Hickernell,
   Peter Kritzer, "A unified treatment of tractability for approximation problems defined on
   Hilbert spaces", arXiv:2310.17777, https://arxiv.org/abs/2310.17777v2, DOI:
   https://doi.org/10.1016/j.jco.2024.101856. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17777.Examples
public import Papers.arxiv_2310_17777.RestrictedTractability
public import Papers.arxiv_2310_17777.SubHTractability

/-!
# Errata Counterexamples for Generalized Tractability

This module provides compiling Lean counterexamples on canonical carriers
(`Papers.arxiv_2310_17777.IsRawPaperTractabilityFun`,
`Papers.arxiv_2310_17777.IsTractabilityFun`, `Papers.arxiv_2310_17777.IsSubHTFun`, and compact
diagonal operators on `ℓ²(ℕ, ℝ)` via `Papers.arxiv_2310_17777.diagOp` with infinitely many
positive singular values) documenting every statement discrepancy in Emenike, Hickernell, and
Kritzer (*A Unified Treatment of Tractability for Approximation Problems Defined on Hilbert
Spaces*).

## Main declarations

* Inconsistency at `p = 0` (`\eqref{eq:Tlim}`, `\eqref{eq:ptauassume}`):
  `Papers.arxiv_2310_17777.not_isRawPaperTractabilityFun`,
  `Papers.arxiv_2310_17777.algPolyTractFun_not_tendsto_zero`,
  `Papers.arxiv_2310_17777.expPolyTractFun_not_tendsto_zero`,
  `Papers.arxiv_2310_17777.algQuasiPolyTractFun_not_tendsto_zero`,
  `Papers.arxiv_2310_17777.expQuasiPolyTractFun_not_tendsto_zero`.
* Discontinuous `T` counterexamples without right-continuity: `Papers.arxiv_2310_17777.stepSeq`,
  `Papers.arxiv_2310_17777.stepBlockCount`, `Papers.arxiv_2310_17777.stepIndex`,
  `Papers.arxiv_2310_17777.stepT`, `Papers.arxiv_2310_17777.blockOf`,
  `Papers.arxiv_2310_17777.stepDiagSol`,
  `Papers.arxiv_2310_17777.isCompactOperator_stepDiagSol`,
  `Papers.arxiv_2310_17777.infinite_pos_singularValue_stepDiagSol`,
  `Papers.arxiv_2310_17777.singVal_stepDiagSol`,
  `Papers.arxiv_2310_17777.singVal_stepDiagSol_of_mem`, `Papers.arxiv_2310_17777.stepT_pos`,
  `Papers.arxiv_2310_17777.stepT_mono`, `Papers.arxiv_2310_17777.stepT_tZero_pos`,
  `Papers.arxiv_2310_17777.stepT_tendsto_top`, `Papers.arxiv_2310_17777.stepT_pow_le`,
  `Papers.arxiv_2310_17777.stepT_not_rightContinuous`,
  `Papers.arxiv_2310_17777.not_isBaseTractabilityFun_stepT`,
  `Papers.arxiv_2310_17777.not_isTractabilityFun_stepT`,
  `Papers.arxiv_2310_17777.isStronglyTractable_stepDiagSol_stepT`,
  `Papers.arxiv_2310_17777.isTractable_stepDiagSol_stepT`,
  `Papers.arxiv_2310_17777.not_tailSummable_stepDiagSol_stepT`,
  `Papers.arxiv_2310_17777.not_strongTractSumCond_stepDiagSol_stepT`,
  `Papers.arxiv_2310_17777.not_tractSumCond_stepDiagSol_stepT`,
  `Papers.arxiv_2310_17777.isRestrictedStronglyTractable_stepDiagSol_stepT`,
  `Papers.arxiv_2310_17777.isRestrictedTractable_stepDiagSol_stepT`,
  `Papers.arxiv_2310_17777.not_restStrongTractSumCond_stepDiagSol_stepT`,
  `Papers.arxiv_2310_17777.not_restTractSumCond_stepDiagSol_stepT`.
* Discontinuous `T` counterexample for sub-`h`-`T` tractability:
  `Papers.arxiv_2310_17777.stepSubHT`, `Papers.arxiv_2310_17777.stepSubHBlockCount`,
  `Papers.arxiv_2310_17777.stepSubHSol`, `Papers.arxiv_2310_17777.stepSubHT_pos`,
  `Papers.arxiv_2310_17777.stepSubHT_mono`, `Papers.arxiv_2310_17777.stepSubHT_tZero_pos`,
  `Papers.arxiv_2310_17777.stepSubHT_tendsto_top`,
  `Papers.arxiv_2310_17777.stepSubHT_tendsto_jointAtTop`,
  `Papers.arxiv_2310_17777.stepSubHT_not_rightContinuous`,
  `Papers.arxiv_2310_17777.not_isBaseTractabilityFun_stepSubHT`,
  `Papers.arxiv_2310_17777.isCompactOperator_stepSubHSol`,
  `Papers.arxiv_2310_17777.infinite_pos_singularValue_stepSubHSol`,
  `Papers.arxiv_2310_17777.singVal_stepSubHSol`,
  `Papers.arxiv_2310_17777.singVal_stepSubHSol_of_mem`,
  `Papers.arxiv_2310_17777.isSubHTTractable_stepSubHSol_stepSubHT`,
  `Papers.arxiv_2310_17777.not_summable_stepSubHSol_stepSubHT`,
  `Papers.arxiv_2310_17777.not_subHTSumCond_stepSubHSol_stepSubHT`.
* Proof-step counterexample for the complexity-set rewrite:
  `Papers.arxiv_2310_17777.scaledGeoDiagSol`,
  `Papers.arxiv_2310_17777.isCompactOperator_scaledGeoDiagSol`,
  `Papers.arxiv_2310_17777.infinite_pos_singularValue_scaledGeoDiagSol`,
  `Papers.arxiv_2310_17777.singVal_scaledGeoDiagSol`,
  `Papers.arxiv_2310_17777.comp_equiv_eq_counterexample`.
* Example-level and restricted-domain discrepancies:
  `Papers.arxiv_2310_17777.example5_literal_sum_diverges_on_geoDiagSol`,
  `Papers.arxiv_2310_17777.example7_literal_sum_diverges_on_geoDiagSol`,
  `Papers.arxiv_2310_17777.eq_comprestr_zero_counterexample`,
  `Papers.arxiv_2310_17777.example4_lower_limit_discrepancy`.

## Source correspondence

* `Submission_231023_arxiv.tex` (`arXiv:2310.17777v2`):
  - `\eqref{eq:Tlim}`, `\eqref{eq:ptauassume}`, `\label{tab:commonT}`: Section 1 and Section 2.1.
  - `\label{thm_main_strong_tract2}`, `\label{thm_main_tract2}`: Subsections 2.2–2.3.
  - `\label{sec:examples}` (Examples 4 and 5): Section 3.
  - `\label{thm:subhT}` and weak tractability example: Section 4.
  - `\eqref{eq:comprestr}`, `\label{thm_main_rest_tract}`:
    Section 5.

## Formalization Notes

* `\eqref{eq:Tlim}` requires `T(x, d, p) \to \infty` for all `p \ge 0`, which is inconsistent with
  `\eqref{eq:ptauassume}` at `p = 0` (`Papers.arxiv_2310_17777.not_isRawPaperTractabilityFun`)
  and fails on the polynomial and quasi-polynomial entries of `\label{tab:commonT}`.
* Without right-continuity of `T(\cdot, d, p)`, the necessity directions of
  `\label{thm_main_strong_tract2}`, and `\label{thm_main_rest_tract}` fail, and the
  non-strictly-increasing `T` complexity-set rewrite used in sufficiency fails on large singular
  values.
* Example 5 writes `\max\{1, \lambda_{i,d}\}` in place of `\max\{1, \lambda_{i,d}^{-1}\}`, the
  weak tractability example writes `\min\{1, \lambda_{i,d}\}^s` in place of `\max\{1,
  \lambda_{i,d}^{-1}\}^s`, Example 4 omits `\exp` in its lower summation limit, and
  `\eqref{eq:comprestr}` omits `0` when `\varepsilon \ge \lambda_{1,d}`.
-/

public section

namespace Papers.arxiv_2310_17777

open Filter Topology

/-! ### 1. Inconsistency of `\eqref{eq:Tlim}` and `\eqref{eq:ptauassume}` at `p = 0` -/

section RawPaperInconsistency

private lemma not_tendsto_atTop_const (c : ℝ) : ¬ Tendsto (fun _ : ℝ ↦ c) atTop atTop := by
  intro hlim
  obtain ⟨x, hx⟩ := (Filter.tendsto_atTop.mp hlim (c + 1)).exists
  linarith

/-- No function `T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ` satisfies the literal source tractability axioms
`IsRawPaperTractabilityFun`, because `pow_le` at `p = 0`, `τ = 2` forces `x ↦ T x 1 0` to be
bounded on `(0, ∞)`, contradicting `tendsto_top` at `p = 0`. -/
theorem not_isRawPaperTractabilityFun {s : ℕ+} (T : ℝ → ℕ+ → (Fin s → ℝ) → ℝ) :
    ¬ IsRawPaperTractabilityFun T := by
  intro hT
  have h0_nn : ∀ j : Fin s, 0 ≤ (0 : Fin s → ℝ) j := fun _ ↦ le_rfl
  obtain ⟨K, _, hpow⟩ := hT.pow_le (0 : Fin s → ℝ) 2 h0_nn one_le_two
  have hbdd : ∀ x : ℝ, 0 < x → T x 1 0 ≤ K := fun x hx ↦
    le_of_mul_le_mul_right (by simpa [smul_zero, Real.rpow_two, sq] using hpow x 1 hx)
      (hT.pos hx h0_nn)
  obtain ⟨y, hy⟩ := Filter.eventually_atTop.mp
    (((hT.tendsto_top 1 0 h0_nn).eventually_ge_atTop (K + 1)).and
      (Filter.eventually_gt_atTop (0 : ℝ)))
  have hy' := hy (max y 1) (le_max_left y 1)
  linarith [hbdd (max y 1) hy'.2, hy'.1]

/-- `algPolyTractFun` fails to diverge as `x → ∞` at the zero parameter vector. -/
theorem algPolyTractFun_not_tendsto_zero :
    ¬ Tendsto (fun x ↦ algPolyTractFun x 1 (fun _ : Fin 2 ↦ 0)) atTop atTop := by
  rw [show (fun x ↦ algPolyTractFun x 1 (fun _ : Fin 2 ↦ 0)) = fun _ ↦ (1 : ℝ) by
    ext x; rw [algPolyTractFun_def]; simp]
  exact not_tendsto_atTop_const 1

/-- `expPolyTractFun` fails to diverge as `x → ∞` at the zero parameter vector. -/
theorem expPolyTractFun_not_tendsto_zero :
    ¬ Tendsto (fun x ↦ expPolyTractFun x 1 (fun _ : Fin 2 ↦ 0)) atTop atTop := by
  rw [show (fun x ↦ expPolyTractFun x 1 (fun _ : Fin 2 ↦ 0)) = fun _ ↦ (1 : ℝ) by
    ext x; rw [expPolyTractFun_def]; simp]
  exact not_tendsto_atTop_const 1

/-- `algQuasiPolyTractFun` fails to diverge as `x → ∞` at the zero parameter vector. -/
theorem algQuasiPolyTractFun_not_tendsto_zero :
    ¬ Tendsto (fun x ↦ algQuasiPolyTractFun x 1 (fun _ : Fin 1 ↦ 0)) atTop atTop := by
  rw [show (fun x ↦ algQuasiPolyTractFun x 1 (fun _ : Fin 1 ↦ 0)) = fun _ ↦ (1 : ℝ) by
    ext x; rw [algQuasiPolyTractFun_def]; simp]
  exact not_tendsto_atTop_const 1

/-- `expQuasiPolyTractFun` fails to diverge as `x → ∞` at the zero parameter vector. -/
theorem expQuasiPolyTractFun_not_tendsto_zero :
    ¬ Tendsto (fun x ↦ expQuasiPolyTractFun x 1 (fun _ : Fin 1 ↦ 0)) atTop atTop := by
  rw [show (fun x ↦ expQuasiPolyTractFun x 1 (fun _ : Fin 1 ↦ 0)) = fun _ ↦ (1 : ℝ) by
    ext x; rw [expQuasiPolyTractFun_def]; simp]
  exact not_tendsto_atTop_const 1

end RawPaperInconsistency

/-! ### 2. Discontinuous `T` Counterexamples Without Right-Continuity -/

section StepCounterexamples

/-- Superexponential sequence `stepSeq 0 = 2`, `stepSeq (k + 1) = stepSeq k ^ (k + 2)`. -/
def stepSeq : ℕ → ℝ
  | 0 => 2
  | k + 1 => stepSeq k ^ (k + 2)

/-- Base value `stepSeq 0 = 2`. -/
@[simp]
theorem stepSeq_zero : stepSeq 0 = 2 := by rw [stepSeq]

/-- Recurrence relation `stepSeq (k + 1) = stepSeq k ^ (k + 2)`. -/
@[simp]
theorem stepSeq_succ (k : ℕ) : stepSeq (k + 1) = stepSeq k ^ (k + 2) := by rw [stepSeq]

/-- Exact factorial-power formula `stepSeq k = 2 ^ (k + 1)!`. -/
theorem stepSeq_eq_two_pow_factorial (k : ℕ) :
    stepSeq k = ((2 ^ (k + 1).factorial : ℕ) : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [stepSeq_succ, ih, ← Nat.cast_pow, ← pow_mul]
    congr 2
    rw [Nat.factorial_succ (k + 1), mul_comm]

/-- Every term of `stepSeq` is at least `2`. -/
theorem stepSeq_ge_two (k : ℕ) : 2 ≤ stepSeq k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stepSeq_succ]
    calc (2 : ℝ) ≤ stepSeq k := ih
      _ = stepSeq k ^ 1 := (pow_one _).symm
      _ ≤ stepSeq k ^ (k + 2) := pow_le_pow_right₀ (by linarith) (by omega)

private lemma stepSeq_pos (k : ℕ) : 0 < stepSeq k := by linarith [stepSeq_ge_two k]

/-- `stepSeq` is strictly increasing. -/
theorem stepSeq_strictMono : StrictMono stepSeq := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [stepSeq_succ]
  calc stepSeq k = stepSeq k ^ 1 := (pow_one _).symm
    _ < stepSeq k ^ (k + 2) := pow_lt_pow_right₀ (by linarith [stepSeq_ge_two k]) (by omega)

/-- `stepSeq` tends to `∞`. -/
theorem stepSeq_tendsto_atTop : Tendsto stepSeq atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt B
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  have hpow : (k + 1 : ℝ) ≤ stepSeq k := by
    rw [stepSeq_eq_two_pow_factorial]
    exact_mod_cast (Nat.self_le_factorial (k + 1)).trans Nat.lt_two_pow_self.le
  have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-- Cumulative block sizes `stepBlockCount 0 = 0`, `stepBlockCount (k + 1) = 2 ^ (k + 2)!`. -/
def stepBlockCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ (k + 2).factorial

/-- Base value `stepBlockCount 0 = 0`. -/
@[simp]
theorem stepBlockCount_zero : stepBlockCount 0 = 0 := by rw [stepBlockCount]

/-- Recurrence value `stepBlockCount (k + 1) = 2 ^ (k + 2)!`. -/
@[simp]
theorem stepBlockCount_succ (k : ℕ) : stepBlockCount (k + 1) = 2 ^ (k + 2).factorial := by
  rw [stepBlockCount]

/-- For `k : ℕ`, `(stepBlockCount (k + 1) : ℝ) = stepSeq (k + 1)`. -/
theorem stepBlockCount_coe_succ (k : ℕ) : (stepBlockCount (k + 1) : ℝ) = stepSeq (k + 1) := by
  rw [stepBlockCount_succ, stepSeq_eq_two_pow_factorial]

/-- `stepBlockCount` is strictly increasing. -/
theorem stepBlockCount_strictMono : StrictMono stepBlockCount := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  cases k with
  | zero =>
    rw [stepBlockCount_zero, stepBlockCount_succ]
    exact pow_pos zero_lt_two _
  | succ k =>
    rw [stepBlockCount_succ, stepBlockCount_succ]
    refine Nat.pow_lt_pow_right one_lt_two ?_
    rw [Nat.factorial_succ (k + 2)]
    nlinarith [Nat.factorial_pos (k + 2)]

/-- Left-continuous step index `stepIndex x = sInf {k : ℕ | x ≤ (k : ℝ) + 3 / 2}`. -/
noncomputable def stepIndex (x : ℝ) : ℕ :=
  sInf {k : ℕ | x ≤ (k : ℝ) + 3 / 2}

/-- Definitional formula for `stepIndex`. -/
theorem stepIndex_def (x : ℝ) :
    stepIndex x = sInf {k : ℕ | x ≤ (k : ℝ) + 3 / 2} := by
  rw [stepIndex]

private lemma nonempty_stepIndexSet (x : ℝ) : {k : ℕ | x ≤ (k : ℝ) + 3 / 2}.Nonempty := by
  obtain ⟨k, hk⟩ := exists_nat_ge x
  exact ⟨k, le_add_of_le_of_nonneg hk (by norm_num)⟩

/-- Threshold characterization `stepIndex x ≤ k ↔ x ≤ (k : ℝ) + 3 / 2`. -/
theorem stepIndex_le_iff (x : ℝ) (k : ℕ) :
    stepIndex x ≤ k ↔ x ≤ (k : ℝ) + 3 / 2 := by
  rw [stepIndex_def]
  refine ⟨fun hle ↦ ?_, fun hx ↦ Nat.sInf_le hx⟩
  have hmem : x ≤ ((sInf {m : ℕ | x ≤ (m : ℝ) + 3 / 2} : ℕ) : ℝ) + 3 / 2 :=
    Nat.sInf_mem (nonempty_stepIndexSet x)
  have hcast : ((sInf {m : ℕ | x ≤ (m : ℝ) + 3 / 2} : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
  linarith

/-- For `x ≤ 3 / 2`, `stepIndex x = 0`. -/
theorem stepIndex_eq_zero_of_le {x : ℝ} (hx : x ≤ 3 / 2) : stepIndex x = 0 :=
  Nat.eq_zero_of_le_zero ((stepIndex_le_iff x 0).mpr (by simpa using hx))

/-- For `k : ℕ`, `stepIndex x = k + 1` if and only if `(k : ℝ) + 3 / 2 < x ≤ (k + 1 : ℝ) + 3 / 2`.
-/
theorem stepIndex_eq_succ_iff (x : ℝ) (k : ℕ) :
    stepIndex x = k + 1 ↔ (k : ℝ) + 3 / 2 < x ∧ x ≤ (k + 1 : ℝ) + 3 / 2 := by
  have h1 : k < stepIndex x ↔ (k : ℝ) + 3 / 2 < x := by
    rw [← not_le, stepIndex_le_iff, not_le]
  have h2 : stepIndex x ≤ k + 1 ↔ x ≤ (k + 1 : ℝ) + 3 / 2 := by
    simpa [Nat.cast_add, Nat.cast_one] using stepIndex_le_iff x (k + 1)
  exact ⟨fun h ↦ ⟨h1.mp (by omega), h2.mp (by omega)⟩,
    fun ⟨ha, hb⟩ ↦ by have := h1.mpr ha; have := h2.mpr hb; omega⟩

/-- Exact evaluation `stepIndex ((k : ℝ) + 3 / 2) = k` for every `k : ℕ`. -/
@[simp]
theorem stepIndex_add_three_halves (k : ℕ) : stepIndex ((k : ℝ) + 3 / 2) = k := by
  cases k with
  | zero => exact stepIndex_eq_zero_of_le (by norm_num)
  | succ k =>
    refine (stepIndex_eq_succ_iff _ k).mpr ⟨?_, by push_cast; rfl⟩
    push_cast
    linarith

private lemma stepIndex_mono : Monotone stepIndex := fun x₁ x₂ hx ↦
  (stepIndex_le_iff x₁ (stepIndex x₂)).mpr (hx.trans ((stepIndex_le_iff x₂ _).mp le_rfl))

private lemma stepIndex_tendsto_atTop : Tendsto stepIndex atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun K ↦ Filter.eventually_atTop.mpr ⟨(K : ℝ) + 3 / 2, ?_⟩
  intro x hx
  by_contra! hlt
  cases K with
  | zero => omega
  | succ K =>
    have hx' : x ≤ (K : ℝ) + 3 / 2 := (stepIndex_le_iff x K).mp (by omega)
    push_cast at hx
    linarith

/-- Left-continuous step tractability function `stepT x _d p = stepSeq (stepIndex x) ^ p 0`. -/
noncomputable def stepT (x : ℝ) (_d : ℕ+) (p : Fin 1 → ℝ) : ℝ :=
  stepSeq (stepIndex x) ^ p 0

/-- Definitional formula for `stepT`. -/
theorem stepT_def (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) :
    stepT x d p = stepSeq (stepIndex x) ^ p 0 := by
  rw [stepT]

/-- `stepT` is strictly positive for `x > 0` and nonnegative `p`. -/
theorem stepT_pos {x : ℝ} {d : ℕ+} {p : Fin 1 → ℝ} (_hx : 0 < x) (_hp : ∀ j, 0 ≤ p j) :
    0 < stepT x d p := by
  rw [stepT_def]
  exact Real.rpow_pos_of_pos (stepSeq_pos _) _

/-- `stepT` is monotone in `x > 0`, `d`, and nonnegative `p`. -/
theorem stepT_mono {x₁ x₂ : ℝ} {d₁ d₂ : ℕ+} {p₁ p₂ : Fin 1 → ℝ}
    (_hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) (_hd : d₁ ≤ d₂)
    (hp₁ : ∀ j, 0 ≤ p₁ j) (hp : ∀ j, p₁ j ≤ p₂ j) :
    stepT x₁ d₁ p₁ ≤ stepT x₂ d₂ p₂ := by
  rw [stepT_def, stepT_def]
  have h1 : 1 ≤ stepSeq (stepIndex x₁) := by linarith [stepSeq_ge_two (stepIndex x₁)]
  exact (Real.rpow_le_rpow_of_exponent_le h1 (hp 0)).trans
    (Real.rpow_le_rpow (zero_le_one.trans h1)
      (stepSeq_strictMono.monotone (stepIndex_mono hx)) ((hp₁ 0).trans (hp 0)))

/-- Small-error infimum limit `TZero stepT 1 0 > 0`. -/
theorem stepT_tZero_pos : 0 < TZero (s := 1) stepT 1 0 := by
  rw [TZero_def (s := 1) stepT]
  refine lt_of_lt_of_le zero_lt_one (le_csInf ⟨stepT 1 1 0, 1, zero_lt_one, rfl⟩ ?_)
  rintro _ ⟨x, _, rfl⟩
  change 1 ≤ stepT x 1 (0 : Fin 1 → ℝ)
  rw [stepT_def]
  simp

/-- `stepT` diverges to `∞` as `x → ∞` for every strictly positive parameter `p`. -/
theorem stepT_tendsto_top (d : ℕ+) (p : Fin 1 → ℝ) (hp : ∀ j, 0 < p j) :
    Tendsto (fun x ↦ stepT x d p) atTop atTop := by
  simp_rw [stepT_def]
  exact ((tendsto_rpow_atTop (hp 0)).comp stepSeq_tendsto_atTop).comp stepIndex_tendsto_atTop

/-- `stepT` satisfies the power-scaling inequality `pow_le` with `K = 1`. -/
theorem stepT_pow_le (p : Fin 1 → ℝ) (τ : ℝ) (_hp : ∀ j, 0 ≤ p j) (_hτ : 1 ≤ τ) :
    ∃ K > 0, ∀ (x : ℝ) (d : ℕ+), 0 < x → stepT x d p ^ τ ≤ K * stepT x d (τ • p) := by
  refine ⟨1, zero_lt_one, fun x d _ ↦ ?_⟩
  rw [one_mul, stepT_def, stepT_def, ← Real.rpow_mul (stepSeq_pos _).le]
  simp [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `stepT` fails right-continuity at `x = 3 / 2`. -/
theorem stepT_not_rightContinuous :
    ¬ ContinuousWithinAt (fun t ↦ stepT t 1 (fun _ ↦ 1)) (Set.Ici (3 / 2)) (3 / 2) := by
  intro hrc
  have hval : stepT (3 / 2) 1 (fun _ ↦ 1) = 2 := by
    rw [stepT_def, stepIndex_eq_zero_of_le le_rfl, stepSeq_zero, Real.rpow_one]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hrc.tendsto (Iio_mem_nhds (by linarith : stepT (3 / 2) 1 (fun _ ↦ 1) < 3)))
  set t₀ : ℝ := 3 / 2 + min (δ / 2) 1
  have ht₀_gt : (3 / 2 : ℝ) < t₀ := by dsimp [t₀]; linarith [lt_min (half_pos hδ) zero_lt_one]
  have ht₀_le : t₀ ≤ (5 / 2 : ℝ) := by dsimp [t₀]; linarith [min_le_right (δ / 2) 1]
  have ht₀_mem : t₀ ∈ Metric.ball (3 / 2 : ℝ) δ ∩ Set.Ici (3 / 2) := by
    refine ⟨?_, ht₀_gt.le⟩
    rw [Metric.mem_ball, Real.dist_eq, show t₀ - 3 / 2 = min (δ / 2) 1 by dsimp [t₀]; ring,
      abs_of_pos (lt_min (half_pos hδ) zero_lt_one)]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hlt3 : stepT t₀ 1 (fun _ ↦ 1) < 3 := hball ht₀_mem
  have hidx : stepIndex t₀ = 1 :=
    (stepIndex_eq_succ_iff t₀ 0).mpr ⟨by simpa using ht₀_gt, by norm_num; exact ht₀_le⟩
  have h4 : stepT t₀ 1 (fun _ ↦ 1) = 4 := by
    rw [stepT_def, hidx, stepSeq_succ, stepSeq_zero]
    norm_num
  linarith

/-- `stepT` is not a base tractability function (`IsBaseTractabilityFun`) solely because it fails
right-continuity. -/
theorem not_isBaseTractabilityFun_stepT : ¬ IsBaseTractabilityFun (s := 1) stepT := fun hT ↦
  stepT_not_rightContinuous
    (hT.rightContinuous 1 (fun _ ↦ 1) (3 / 2) (fun _ ↦ zero_le_one) (by norm_num))

/-- `stepT` does not satisfy `IsTractabilityFun` solely because it fails right-continuity. -/
theorem not_isTractabilityFun_stepT : ¬ IsTractabilityFun (s := 1) stepT := fun hT ↦
  not_isBaseTractabilityFun_stepT hT.toIsBaseTractabilityFun

/-- Block index `blockOf N n = sInf {m : ℕ | n < N (m + 1)}` for a strictly increasing cutoff
sequence `N : ℕ → ℕ`. -/
noncomputable def blockOf (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf {m : ℕ | n < N (m + 1)}

/-- Definitional formula for `blockOf`. -/
theorem blockOf_def (N : ℕ → ℕ) (n : ℕ) :
    blockOf N n = sInf {m : ℕ | n < N (m + 1)} := by
  rw [blockOf]

private lemma nonempty_blockSet {N : ℕ → ℕ} (hN_mono : StrictMono N) (n : ℕ) :
    {m : ℕ | n < N (m + 1)}.Nonempty :=
  ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hN_mono.id_le (n + 1))⟩

private lemma blockOf_le_iff {N : ℕ → ℕ} (hN_mono : StrictMono N) (n m : ℕ) :
    blockOf N n ≤ m ↔ n < N (m + 1) := by
  rw [blockOf_def]
  exact ⟨fun hle ↦ lt_of_lt_of_le (Nat.sInf_mem (nonempty_blockSet hN_mono n))
    (hN_mono.monotone (Nat.add_le_add_right hle 1)), fun hn ↦ Nat.sInf_le hn⟩

private lemma lt_blockOf_iff {N : ℕ → ℕ} (hN_mono : StrictMono N) (n m : ℕ) :
    m < blockOf N n ↔ N (m + 1) ≤ n := by
  rw [← not_le, blockOf_le_iff hN_mono, not_lt]

private lemma blockOf_eq_iff {N : ℕ → ℕ} (hN0 : N 0 = 0) (hN_mono : StrictMono N) (n m : ℕ) :
    blockOf N n = m ↔ N m ≤ n ∧ n < N (m + 1) := by
  cases m with
  | zero =>
    rw [hN0, ← Nat.le_zero, blockOf_le_iff hN_mono]
    exact ⟨fun h ↦ ⟨Nat.zero_le n, h⟩, fun h ↦ h.2⟩
  | succ k =>
    have h1 := lt_blockOf_iff hN_mono n k
    have h2 := blockOf_le_iff hN_mono n (k + 1)
    omega

private lemma blockWeight_pos (N : ℕ → ℕ) (n : ℕ) : 0 < ((blockOf N n : ℝ) + 3 / 2)⁻¹ := by
  positivity

private lemma blockWeight_bdd (N : ℕ → ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, |((blockOf N n : ℝ) + 3 / 2)⁻¹| ≤ C := by
  refine ⟨1, fun n ↦ ?_⟩
  rw [abs_of_pos (blockWeight_pos N n), inv_le_one_iff₀]
  right
  linarith [(Nat.cast_nonneg (blockOf N n) : (0 : ℝ) ≤ blockOf N n)]

private lemma blockWeight_anti {N : ℕ → ℕ} (hN_mono : StrictMono N) :
    Antitone (fun n : ℕ ↦ ((blockOf N n : ℝ) + 3 / 2)⁻¹) := by
  intro n₁ n₂ hn
  have hblock : blockOf N n₁ ≤ blockOf N n₂ :=
    (blockOf_le_iff hN_mono n₁ (blockOf N n₂)).mpr
      (lt_of_le_of_lt hn ((blockOf_le_iff hN_mono n₂ (blockOf N n₂)).mp le_rfl))
  refine inv_anti₀ (by positivity) ?_
  have hcast : (blockOf N n₁ : ℝ) ≤ (blockOf N n₂ : ℝ) := by exact_mod_cast hblock
  linarith

private lemma blockWeight_tendsto {N : ℕ → ℕ} (hN_mono : StrictMono N) :
    Tendsto (fun n : ℕ ↦ ((blockOf N n : ℝ) + 3 / 2)⁻¹) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ε⁻¹
  refine ⟨N (M + 1), fun n hn ↦ ?_⟩
  have hlt : M < blockOf N n := (lt_blockOf_iff hN_mono n M).mpr hn
  have hge : (M : ℝ) + 3 / 2 ≤ (blockOf N n : ℝ) + 3 / 2 := by
    have hcast : (M : ℝ) ≤ (blockOf N n : ℝ) := by exact_mod_cast hlt.le
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (blockWeight_pos N n)]
  exact (inv_anti₀ (by positivity) hge).trans_lt (by
    simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hε) (by linarith : ε⁻¹ < (M : ℝ) + 3 / 2))

private lemma singVal_blockDiag {N : ℕ → ℕ} (hN_mono : StrictMono N)
    (sol : ∀ _d : ℕ+, lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
    (hsol : ∀ d, sol d = diagOp (fun n ↦ ((blockOf N n : ℝ) + 3 / 2)⁻¹) (blockWeight_bdd N))
    (d i : ℕ+) :
    singVal sol d i = ((blockOf N ((i : ℕ) - 1) : ℝ) + 3 / 2)⁻¹ := by
  rw [singVal_def, hsol d, singularValue_diagOp _
    (fun n ↦ (blockWeight_pos N n).le) (blockWeight_anti hN_mono)]

private lemma singVal_blockDiag_of_mem {N : ℕ → ℕ} (hN0 : N 0 = 0) (hN_mono : StrictMono N)
    (sol : ∀ _d : ℕ+, lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
    (hsol : ∀ d, sol d = diagOp (fun n ↦ ((blockOf N n : ℝ) + 3 / 2)⁻¹) (blockWeight_bdd N))
    {d i : ℕ+} {m : ℕ} (hlo : N m < (i : ℕ)) (hhi : (i : ℕ) ≤ N (m + 1)) :
    singVal sol d i = ((m : ℝ) + 3 / 2)⁻¹ := by
  rw [singVal_blockDiag hN_mono sol hsol]
  have hipos : 0 < (i : ℕ) := i.pos
  have hb : blockOf N ((i : ℕ) - 1) = m :=
    (blockOf_eq_iff hN0 hN_mono _ _).mpr ⟨by omega, by omega⟩
  rw [hb]

private lemma infoComplexity_blockDiag {N : ℕ → ℕ} (hN0 : N 0 = 0) (hN_mono : StrictMono N)
    (sol : ∀ _d : ℕ+, lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
    (hsol : ∀ d, sol d = diagOp (fun n ↦ ((blockOf N n : ℝ) + 3 / 2)⁻¹) (blockWeight_bdd N))
    {ε : ℝ} (hε : 0 < ε) (d : ℕ+) :
    (sol d).infoComplexity ε = N (stepIndex ε⁻¹) := by
  have hcomp : IsCompactOperator (sol d) := by
    rw [hsol d]; exact isCompactOperator_diagOp _ (blockWeight_tendsto hN_mono)
  have hsing := singVal_blockDiag hN_mono sol hsol d
  cases hm : stepIndex ε⁻¹ with
  | zero =>
    have hle : ε⁻¹ ≤ 3 / 2 := by simpa using (stepIndex_le_iff ε⁻¹ 0).mp hm.le
    have hε_ge : (3 / 2 : ℝ)⁻¹ ≤ ε := by
      simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hε) hle
    have hb0 : blockOf N 0 = 0 :=
      (blockOf_eq_iff hN0 hN_mono 0 0).mpr ⟨hN0.le, by simpa [hN0] using hN_mono zero_lt_one⟩
    have hsing1 : singVal sol d 1 ≤ ε := by
      rw [hsing 1, PNat.val_ofNat, Nat.sub_self, hb0, Nat.cast_zero, zero_add]; exact hε_ge
    rw [hN0]
    exact Nat.eq_zero_of_le_zero ((infoComplexity_le_iff_singVal hcomp hε 0).mpr
      (by simpa [show Nat.succPNat 0 = 1 from rfl] using hsing1))
  | succ k =>
    have hgt : (k : ℝ) + 3 / 2 < ε⁻¹ := by rw [← not_le, ← stepIndex_le_iff]; omega
    have hle : ε⁻¹ ≤ (k : ℝ) + 1 + 3 / 2 := by
      simpa [Nat.cast_add, Nat.cast_one] using (stepIndex_le_iff ε⁻¹ (k + 1)).mp (by omega)
    have hε_lt : ε < ((k : ℝ) + 3 / 2)⁻¹ := by
      simpa [inv_inv] using inv_strictAnti₀ (by positivity : (0 : ℝ) < (k : ℝ) + 3 / 2) hgt
    have hε_ge : ((k + 1 : ℝ) + 3 / 2)⁻¹ ≤ ε := by
      simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hε) hle
    have hup : (sol d).infoComplexity ε ≤ N (k + 1) := by
      refine (infoComplexity_le_iff_singVal hcomp hε (N (k + 1))).mpr ?_
      have hb : blockOf N (N (k + 1)) = k + 1 :=
        (blockOf_eq_iff hN0 hN_mono _ _).mpr ⟨le_rfl, hN_mono (Nat.lt_succ_self (k + 1))⟩
      rw [hsing, Nat.succPNat_coe, Nat.succ_sub_one, hb]
      push_cast; exact hε_ge
    have hN_pos : 0 < N (k + 1) := hN0 ▸ hN_mono (Nat.succ_pos k)
    have hlo : N (k + 1) - 1 < (sol d).infoComplexity ε := by
      refine (lt_infoComplexity_iff_singVal hcomp hε (N (k + 1) - 1)).mpr ?_
      have hlt_Nk : N k < N (k + 1) := hN_mono (Nat.lt_succ_self k)
      have hb : blockOf N (N (k + 1) - 1) = k :=
        (blockOf_eq_iff hN0 hN_mono _ _).mpr ⟨by omega, Nat.sub_lt hN_pos zero_lt_one⟩
      rw [hsing, Nat.succPNat_coe, Nat.succ_sub_one, hb]
      exact hε_lt
    omega

private lemma blockFinset_props (N : ℕ → ℕ) (m : ℕ) :
    let B := (Finset.Iio (Nat.succPNat (N (m + 1)))).filter (fun i : ℕ+ ↦ N m < (i : ℕ))
    B.card = N (m + 1) - N m ∧
      ∀ i ∈ B, N m < (i : ℕ) ∧ (i : ℕ) ≤ N (m + 1) := by
  intro B
  have hB_map : B.map ⟨PNat.val, PNat.coe_injective⟩ = Finset.Ioc (N m) (N (m + 1)) := by
    ext k
    simp only [B, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_Iio,
      Finset.mem_Ioc, ← PNat.coe_lt_coe, Nat.succPNat_coe, Nat.lt_succ_iff]
    constructor
    · rintro ⟨i, ⟨hi_le, hi_gt⟩, rfl⟩
      exact ⟨hi_gt, hi_le⟩
    · rintro ⟨hk_gt, hk_le⟩
      exact ⟨⟨k, lt_of_le_of_lt (Nat.zero_le _) hk_gt⟩, ⟨hk_le, hk_gt⟩, rfl⟩
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [← Finset.card_map ⟨PNat.val, PNat.coe_injective⟩, hB_map, Nat.card_Ioc]
  · simpa [B, Finset.mem_filter, Finset.mem_Iio, ← PNat.coe_lt_coe, Nat.succPNat_coe,
      Nat.lt_succ_iff, and_comm] using hi

/-- Block-diagonal compact operator sequence `stepDiagSol` on `ℓ²(ℕ, ℝ)` with singular values
`((m : ℝ) + 3 / 2)⁻¹` for `stepBlockCount m < i ≤ stepBlockCount (m + 1)`. -/
noncomputable def stepDiagSol (_d : ℕ+) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  diagOp (fun n ↦ ((blockOf stepBlockCount n : ℝ) + 3 / 2)⁻¹) (blockWeight_bdd stepBlockCount)

/-- Definitional formula for `stepDiagSol`. -/
theorem stepDiagSol_def (d : ℕ+) :
    stepDiagSol d = diagOp (fun n ↦ ((blockOf stepBlockCount n : ℝ) + 3 / 2)⁻¹)
      ⟨1, fun n ↦ by
        rw [abs_of_pos (inv_pos.mpr (by positivity)), inv_le_one_iff₀]
        right; linarith [(Nat.cast_nonneg (blockOf stepBlockCount n) : (0 : ℝ) ≤ _)]⟩ := by
  rw [stepDiagSol]

/-- Every `stepDiagSol d` is a compact linear operator on `ℓ²(ℕ, ℝ)`. -/
theorem isCompactOperator_stepDiagSol (d : ℕ+) : IsCompactOperator (stepDiagSol d) := by
  rw [stepDiagSol_def]
  exact isCompactOperator_diagOp _ (blockWeight_tendsto stepBlockCount_strictMono)

/-- Every `stepDiagSol d` has infinitely many positive approximation numbers. -/
theorem infinite_pos_singularValue_stepDiagSol (d : ℕ+) :
    Set.Infinite {n : ℕ | 0 < (stepDiagSol d).singularValue n} := by
  rw [stepDiagSol_def]; exact infinite_pos_singularValue_diagOp _ (blockWeight_pos stepBlockCount)

/-- Explicit formula for the `1`-indexed singular values of `stepDiagSol`. -/
theorem singVal_stepDiagSol (d i : ℕ+) :
    singVal stepDiagSol d i = ((blockOf stepBlockCount ((i : ℕ) - 1) : ℝ) + 3 / 2)⁻¹ :=
  singVal_blockDiag stepBlockCount_strictMono stepDiagSol stepDiagSol_def d i

/-- Blockwise value of `singVal stepDiagSol d i` on
`stepBlockCount m < i ≤ stepBlockCount (m + 1)`. -/
theorem singVal_stepDiagSol_of_mem {d i : ℕ+} {m : ℕ}
    (hlo : stepBlockCount m < (i : ℕ)) (hhi : (i : ℕ) ≤ stepBlockCount (m + 1)) :
    singVal stepDiagSol d i = ((m : ℝ) + 3 / 2)⁻¹ :=
  singVal_blockDiag_of_mem stepBlockCount_zero stepBlockCount_strictMono
    stepDiagSol stepDiagSol_def hlo hhi

/-- `stepDiagSol` is strongly `stepT`-tractable at parameter `p = 1` (with `C = 1`). -/
theorem isStronglyTractable_stepDiagSol_stepT :
    IsStronglyTractable (s := 1) stepDiagSol stepT (fun _ ↦ 1) := by
  rw [isStronglyTractable_def (s := 1) stepDiagSol stepT]
  refine ⟨(paramNonneg_def (s := 1) _).mpr fun _ ↦ zero_le_one, 1, zero_lt_one, fun ε d hε ↦ ?_⟩
  rw [one_mul, infoComplexity_blockDiag stepBlockCount_zero stepBlockCount_strictMono
    stepDiagSol stepDiagSol_def hε d]
  change (stepBlockCount (stepIndex ε⁻¹) : ℝ) ≤ stepT ε⁻¹ 1 (fun _ : Fin 1 ↦ 1)
  rw [stepT_def, Real.rpow_one]
  cases hk : stepIndex ε⁻¹ with
  | zero => rw [stepBlockCount_zero, Nat.cast_zero, stepSeq_zero]; norm_num
  | succ k => rw [stepBlockCount_coe_succ]

/-- `stepDiagSol` is `stepT`-tractable at parameter `p = 1`. -/
theorem isTractable_stepDiagSol_stepT :
    IsTractable (s := 1) stepDiagSol stepT (fun _ ↦ 1) := by
  obtain ⟨hp, C, hC, hbound⟩ := (isStronglyTractable_def (s := 1) _ _ _).mp
    isStronglyTractable_stepDiagSol_stepT
  exact (isTractable_def (s := 1) _ _ _).mpr ⟨hp, C, hC, fun ε d hε ↦ hbound ε d hε⟩

/-- `stepDiagSol` is strongly `stepT`-tractable on every restricted domain `E`. -/
theorem isRestrictedStronglyTractable_stepDiagSol_stepT (E : ℕ+ → ℝ) :
    IsRestrictedStronglyTractable (s := 1) stepDiagSol stepT E (fun _ ↦ 1) := by
  obtain ⟨hp, C, hC, hbound⟩ := (isStronglyTractable_def (s := 1) _ _ _).mp
    isStronglyTractable_stepDiagSol_stepT
  exact (isRestrictedStronglyTractable_def (s := 1) _ _ _ _).mpr
    ⟨hp, C, hC, fun ε d _ hε ↦ hbound ε d hε⟩

/-- `stepDiagSol` is `stepT`-tractable on every restricted domain `E`. -/
theorem isRestrictedTractable_stepDiagSol_stepT (E : ℕ+ → ℝ) :
    IsRestrictedTractable (s := 1) stepDiagSol stepT E (fun _ ↦ 1) := by
  obtain ⟨hp, C, hC, hbound⟩ := (isTractable_def (s := 1) _ _ _).mp
    isTractable_stepDiagSol_stepT
  exact (isRestrictedTractable_def (s := 1) _ _ _ _).mpr
    ⟨hp, C, hC, fun ε d _ hε ↦ hbound ε d hε⟩

private lemma exists_large_stepBlock (L : ℕ+) (B r : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ (L : ℕ) ≤ stepBlockCount m + 1 ∧ r + 2 ≤ (m : ℝ) + 2 ∧ B ≤ stepSeq m := by
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    (stepSeq_tendsto_atTop.eventually_ge_atTop (max (L : ℝ) B))
  set m : ℕ := max m₀ (max 1 (Nat.ceil r + 1))
  refine ⟨m, le_trans (le_max_left _ _) (le_max_right _ _), ?_, ?_, ?_⟩
  · have h1 : ((L : ℕ) : ℝ) ≤ stepSeq m := (le_max_left _ _).trans (hm₀ m (le_max_left _ _))
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hk' : m = k + 1 := hk
    rw [hk', ← stepBlockCount_coe_succ] at h1
    have hcast : (L : ℕ) ≤ stepBlockCount (k + 1) := by exact_mod_cast h1
    rw [hk']; omega
  · have hcast : (Nat.ceil r + 1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    linarith [Nat.le_ceil r]
  · exact (le_max_right _ _).trans (hm₀ m (le_max_left _ _))

private lemma blockSum_stepDiagSol_ge (p : Fin 1 → ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hm_exp : p 0 + 2 ≤ (m : ℝ) + 2) {N : ℕ} (hN : N ≤ stepBlockCount m + 1) :
    stepSeq m ≤ ∑ i ∈ (Finset.Iio (Nat.succPNat (stepBlockCount (m + 1)))).filter
      (fun i : ℕ+ ↦ stepBlockCount m < (i : ℕ)),
      if N ≤ (i : ℕ) then (stepT (singVal stepDiagSol 1 i)⁻¹ 1 p)⁻¹ else 0 := by
  let B := (Finset.Iio (Nat.succPNat (stepBlockCount (m + 1)))).filter
    (fun i : ℕ+ ↦ stepBlockCount m < (i : ℕ))
  obtain ⟨hB_card, hB_mem⟩ := blockFinset_props stepBlockCount m
  have hterm : ∀ i ∈ B,
      (if N ≤ (i : ℕ) then (stepT (singVal stepDiagSol 1 i)⁻¹ 1 p)⁻¹ else 0) =
        (stepSeq m ^ p 0)⁻¹ := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := hB_mem i hi
    have hNi : N ≤ (i : ℕ) := hN.trans hlo
    simp only [hNi, ↓reduceIte, singVal_stepDiagSol_of_mem hlo hhi, inv_inv, stepT_def,
      stepIndex_add_three_halves]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hB_card]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hle_blocks : stepBlockCount (m' + 1) ≤ stepBlockCount (m' + 2) :=
    (stepBlockCount_strictMono (Nat.lt_succ_self (m' + 1))).le
  rw [Nat.cast_sub hle_blocks, stepBlockCount_coe_succ, stepBlockCount_coe_succ]
  have hs_ge2 : 2 ≤ stepSeq (m' + 1) := stepSeq_ge_two (m' + 1)
  have hpow_ge : stepSeq (m' + 1) ^ (p 0 + 2) ≤ stepSeq (m' + 2) := by
    conv_rhs => rw [stepSeq_succ, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast at hm_exp ⊢; exact hm_exp)
  have hdiff_ge : (1 / 2 : ℝ) * stepSeq (m' + 2) ≤ stepSeq (m' + 2) - stepSeq (m' + 1) := by
    have hmul : 2 * stepSeq (m' + 1) ≤ stepSeq (m' + 2) := by
      conv_rhs => rw [stepSeq_succ]
      calc 2 * stepSeq (m' + 1) ≤ stepSeq (m' + 1) * stepSeq (m' + 1) :=
            mul_le_mul_of_nonneg_right hs_ge2 (by linarith)
        _ = stepSeq (m' + 1) ^ 2 := (sq _).symm
        _ ≤ stepSeq (m' + 1) ^ (m' + 3) := pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  have h2 : stepSeq (m' + 1) ≤ (1 / 2 : ℝ) * stepSeq (m' + 1) ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq]; nlinarith
  have hprod : stepSeq (m' + 1) * stepSeq (m' + 1) ^ p 0 ≤
      stepSeq (m' + 2) - stepSeq (m' + 1) := by
    calc stepSeq (m' + 1) * stepSeq (m' + 1) ^ p 0
        ≤ ((1 / 2 : ℝ) * stepSeq (m' + 1) ^ (2 : ℝ)) * stepSeq (m' + 1) ^ p 0 :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by linarith) _)
      _ = (1 / 2 : ℝ) * (stepSeq (m' + 1) ^ p 0 * stepSeq (m' + 1) ^ (2 : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * stepSeq (m' + 1) ^ (p 0 + 2) := by
          rw [← Real.rpow_add (stepSeq_pos (m' + 1))]
      _ ≤ (1 / 2 : ℝ) * stepSeq (m' + 2) := by linarith
      _ ≤ stepSeq (m' + 2) - stepSeq (m' + 1) := hdiff_ge
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (stepSeq_pos (m' + 1)) _)]
  exact hprod

/-- For every nonnegative parameter `p : Fin 1 → ℝ` and every starting index `L : ℕ+`, the
singular-value tail series `(stepT (singVal stepDiagSol 1 i)⁻¹ 1 p)⁻¹` diverges. -/
theorem not_tailSummable_stepDiagSol_stepT (p : Fin 1 → ℝ) (hp : paramNonneg (s := 1) p)
    (L : ℕ+) :
    ¬ TailSummable (fun i ↦ (stepT (singVal stepDiagSol 1 i)⁻¹ 1 p)⁻¹) L := by
  intro hsum
  rw [tailSummable_def] at hsum
  set f : ℕ+ → ℝ := fun i ↦ if (L : ℕ) ≤ (i : ℕ) then (stepT (singVal stepDiagSol 1 i)⁻¹ 1 p)⁻¹
    else 0
  have hf_nn : ∀ i : ℕ+, 0 ≤ f i := fun i ↦ by
    dsimp [f]
    split_ifs
    · exact (inv_pos.mpr (stepT_pos (inv_pos.mpr ((singVal_pos_iff_infinite stepDiagSol 1).mpr
        (infinite_pos_singularValue_stepDiagSol 1) i))
        ((paramNonneg_def (s := 1) _).mp hp))).le
    · exact le_rfl
  obtain ⟨m, hm1, hmL, hm_exp, hm_sum⟩ := exists_large_stepBlock L ((∑' i : ℕ+, f i) + 1) (p 0)
  have hle_tsum := hsum.sum_le_tsum ((Finset.Iio (Nat.succPNat (stepBlockCount (m + 1)))).filter
    (fun i : ℕ+ ↦ stepBlockCount m < (i : ℕ))) fun i _ ↦ hf_nn i
  have hblock := blockSum_stepDiagSol_ge p hm1 hm_exp hmL
  linarith

/-- `stepDiagSol` fails `StrongTractSumCond` for `stepT` at every parameter vector `p`. -/
theorem not_strongTractSumCond_stepDiagSol_stepT (p : Fin 1 → ℝ) :
    ¬ StrongTractSumCond (s := 1) stepDiagSol stepT p := by
  intro hcond
  rcases (strongTractSumCond_def (s := 1) stepDiagSol stepT p).mp hcond with ⟨hp, L, hsum, _⟩
  exact not_tailSummable_stepDiagSol_stepT p hp L (hsum 1)

/-- `stepDiagSol` fails `TractSumCond` for `stepT` at every parameter vector `p`. -/
theorem not_tractSumCond_stepDiagSol_stepT (p : Fin 1 → ℝ) :
    ¬ TractSumCond (s := 1) stepDiagSol stepT p := by
  intro hcond
  rcases (tractSumCond_def (s := 1) stepDiagSol stepT p).mp hcond with ⟨hp, L, hL, hsum, _⟩
  have h1 : 1 ≤ Nat.ceil (L * TZero (s := 1) stepT 1 p) := by
    refine Nat.ceil_pos.mpr (mul_pos hL ?_)
    rw [TZero_def (s := 1) stepT 1 p]
    refine lt_of_lt_of_le zero_lt_one (le_csInf ⟨stepT 1 1 p, 1, zero_lt_one, rfl⟩ ?_)
    rintro _ ⟨x, _, rfl⟩
    change 1 ≤ stepT x 1 p
    rw [stepT_def]
    exact Real.one_le_rpow (by linarith [stepSeq_ge_two (stepIndex x)])
      ((paramNonneg_def (s := 1) p).mp hp 0)
  exact not_tailSummable_stepDiagSol_stepT p hp ⟨_, h1⟩ (hsum 1)

/-- `stepDiagSol` fails `RestStrongTractSumCond` for `stepT` on the strictly positive restricted
domain `E d = (d + 3 / 2)⁻¹` at every parameter vector `p`. -/
theorem not_restStrongTractSumCond_stepDiagSol_stepT (p : Fin 1 → ℝ) :
    ¬ RestStrongTractSumCond (s := 1) stepDiagSol stepT (fun d : ℕ+ ↦ ((d : ℝ) + 3 / 2)⁻¹) p := by
  intro hcond
  rcases (restStrongTractSumCond_def (s := 1) stepDiagSol stepT _ p).mp hcond with
    ⟨hp, L, _, S, hS⟩
  set E : ℕ+ → ℝ := fun d ↦ ((d : ℝ) + 3 / 2)⁻¹
  have hE_pos : ∀ d : ℕ+, 0 < E d := fun d ↦ by dsimp [E]; positivity
  have hU_eq : ∀ d : ℕ+, upperBoundU stepDiagSol E d = (stepBlockCount d : WithTop ℕ) := fun d ↦ by
    rw [upperBoundU_of_pos (hE_pos d), infoComplexity_blockDiag stepBlockCount_zero
      stepBlockCount_strictMono stepDiagSol stepDiagSol_def (hE_pos d) d]
    simp [E]
  obtain ⟨m, hm1, hmL, hm_exp, hm_S⟩ := exists_large_stepBlock L (S + 1) (p 0)
  let d : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
  have hS_d : restSum (fun i ↦ (stepT (singVal stepDiagSol d i)⁻¹ 1 p)⁻¹) L
      (upperBoundU stepDiagSol E d) ≤ S := hS ⟨d, rfl⟩
  rw [hU_eq d, restSum_nat_eq_finset_sum] at hS_d
  have hsub : (Finset.Iio (Nat.succPNat (stepBlockCount (m + 1)))).filter
      (fun i : ℕ+ ↦ stepBlockCount m < (i : ℕ)) ⊆
      (Finset.Iio (Nat.succPNat (stepBlockCount (d : ℕ)))).filter
        (fun i : ℕ+ ↦ (L : ℕ) ≤ (i : ℕ)) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_Iio, ← PNat.coe_lt_coe, Nat.succPNat_coe] at hi ⊢
    exact ⟨hi.1, hmL.trans hi.2⟩
  have hterm_nn : ∀ i : ℕ+, 0 ≤ (stepT (singVal stepDiagSol d i)⁻¹ 1 p)⁻¹ := fun i ↦
    (inv_pos.mpr (stepT_pos (inv_pos.mpr ((singVal_pos_iff_infinite stepDiagSol d).mpr
      (infinite_pos_singularValue_stepDiagSol d) i)) ((paramNonneg_def (s := 1) _).mp hp))).le
  have hsum_mono := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hterm_nn i
  have hblock := blockSum_stepDiagSol_ge p hm1 hm_exp hmL
  have hterm_eq : ∀ i ∈ (Finset.Iio (Nat.succPNat (stepBlockCount (m + 1)))).filter
      (fun i : ℕ+ ↦ stepBlockCount m < (i : ℕ)),
      (if (L : ℕ) ≤ (i : ℕ) then (stepT (singVal stepDiagSol 1 i)⁻¹ 1 p)⁻¹ else 0) =
        (stepT (singVal stepDiagSol d i)⁻¹ 1 p)⁻¹ := fun i hi ↦ by
    obtain ⟨hlo, hhi⟩ := (blockFinset_props stepBlockCount m).2 i hi
    simp only [hmL.trans hlo, ↓reduceIte, singVal_stepDiagSol_of_mem hlo hhi]
  rw [Finset.sum_congr rfl hterm_eq] at hblock
  linarith

/-- `stepDiagSol` fails `RestTractSumCond` for `stepT` on the strictly positive restricted domain
`E d = (d + 3 / 2)⁻¹` at every parameter vector `p`. -/
theorem not_restTractSumCond_stepDiagSol_stepT (p : Fin 1 → ℝ) :
    ¬ RestTractSumCond (s := 1) stepDiagSol stepT (fun d : ℕ+ ↦ ((d : ℝ) + 3 / 2)⁻¹) p := by
  intro hcond
  rcases (restTractSumCond_def (s := 1) stepDiagSol stepT _ p).mp hcond with
    ⟨hp, L, hL, hsum, S, hS⟩
  have hT0_eq : ∀ d : ℕ+, TZero (s := 1) stepT d p = 2 ^ p 0 := fun d ↦ by
    rw [TZero_def (s := 1) stepT d p]
    refine le_antisymm ?_ (le_csInf ⟨stepT 1 d p, 1, zero_lt_one, rfl⟩ ?_)
    · refine csInf_le ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (stepT_pos hx
        ((paramNonneg_def (s := 1) p).mp hp)).le⟩ ⟨1, zero_lt_one, ?_⟩
      change stepT 1 d p = 2 ^ p 0
      rw [stepT_def, stepIndex_eq_zero_of_le (by norm_num), stepSeq_zero]
    · rintro _ ⟨x, _, rfl⟩
      change 2 ^ p 0 ≤ stepT x d p
      rw [stepT_def]
      exact Real.rpow_le_rpow zero_le_two (stepSeq_ge_two _) ((paramNonneg_def (s := 1) p).mp hp 0)
  have hceil_pos : 0 < Nat.ceil (L * 2 ^ p 0) :=
    Nat.ceil_pos.mpr (mul_pos hL (Real.rpow_pos_of_pos zero_lt_two _))
  refine not_restStrongTractSumCond_stepDiagSol_stepT p
    ((restStrongTractSumCond_def (s := 1) stepDiagSol stepT _ p).mpr
      ⟨hp, ⟨Nat.ceil (L * 2 ^ p 0), hceil_pos⟩, fun d ↦ ?_, S, ?_⟩)
  · have hd := hsum d; rw [hT0_eq d] at hd; simpa [stepT_def] using hd
  · rintro _ ⟨d, rfl⟩
    have hd := hS ⟨d, rfl⟩
    dsimp only at hd ⊢
    rw [hT0_eq d] at hd
    simpa [stepT_def] using hd

/-! #### Sub-`h`-`T` Counterexample Without Right-Continuity -/

/-- Left-continuous sub-`h`-`T` tractability function `stepSubHT x d p = stepT x d p + d`. -/
noncomputable def stepSubHT (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) : ℝ :=
  stepT x d p + (d : ℝ)

/-- Definitional formula for `stepSubHT`. -/
theorem stepSubHT_def (x : ℝ) (d : ℕ+) (p : Fin 1 → ℝ) :
    stepSubHT x d p = stepT x d p + (d : ℝ) := by
  rw [stepSubHT]

/-- `stepSubHT` is strictly positive for `x > 0` and nonnegative `p`. -/
theorem stepSubHT_pos {x : ℝ} {d : ℕ+} {p : Fin 1 → ℝ} (hx : 0 < x) (hp : ∀ j, 0 ≤ p j) :
    0 < stepSubHT x d p := by
  rw [stepSubHT_def]; exact add_pos (stepT_pos hx hp) (Nat.cast_pos.mpr d.pos)

/-- `stepSubHT` is monotone in `x > 0`, `d`, and nonnegative `p`. -/
theorem stepSubHT_mono {x₁ x₂ : ℝ} {d₁ d₂ : ℕ+} {p₁ p₂ : Fin 1 → ℝ}
    (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) (hd : d₁ ≤ d₂)
    (hp₁ : ∀ j, 0 ≤ p₁ j) (hp : ∀ j, p₁ j ≤ p₂ j) :
    stepSubHT x₁ d₁ p₁ ≤ stepSubHT x₂ d₂ p₂ := by
  rw [stepSubHT_def, stepSubHT_def]
  exact add_le_add (stepT_mono hx₁ hx hd hp₁ hp) (by exact_mod_cast hd)

/-- Small-error infimum limit `TZero stepSubHT 1 0 > 0`. -/
theorem stepSubHT_tZero_pos : 0 < TZero (s := 1) stepSubHT 1 0 := by
  rw [TZero_def (s := 1) stepSubHT]
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    (le_csInf ⟨stepSubHT 1 1 0, 1, zero_lt_one, rfl⟩ ?_)
  rintro _ ⟨x, _, rfl⟩
  change 2 ≤ stepSubHT x 1 (0 : Fin 1 → ℝ)
  rw [stepSubHT_def, stepT_def]
  simp only [Pi.zero_apply, Real.rpow_zero, PNat.val_ofNat, Nat.cast_one]
  norm_num

/-- `stepSubHT` diverges to `∞` as `x → ∞` for every strictly positive parameter `p`. -/
theorem stepSubHT_tendsto_top (d : ℕ+) (p : Fin 1 → ℝ) (hp : ∀ j, 0 < p j) :
    Tendsto (fun x ↦ stepSubHT x d p) atTop atTop := by
  simp_rw [stepSubHT_def]; exact (stepT_tendsto_top d p hp).atTop_add tendsto_const_nhds

/-- `stepSubHT` diverges to `∞` along `jointAtTopFilter` for every strictly positive parameter `p`.
-/
theorem stepSubHT_tendsto_jointAtTop (p : Fin 1 → ℝ) (hp : ∀ j, 0 < p j) :
    Tendsto (fun q : {x : ℝ // 0 < x} × ℕ+ ↦ stepSubHT q.1.1 q.2 p) jointAtTopFilter atTop := by
  rw [tendsto_jointAtTopFilter_iff]
  intro s hs
  obtain ⟨B, hB⟩ := Filter.mem_atTop_sets.mp hs
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp ((stepT_tendsto_top 1 p hp).eventually_ge_atTop B)
  refine ⟨max X 0 + max B 0, fun x hx d hxd ↦ hB (stepSubHT x d p) ?_⟩
  rw [stepSubHT_def]
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ (hp j).le
  have ht_pos : 0 < stepT x d p := stepT_pos hx hp0
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d.pos
  rcases le_total (max X 0) x with hXx | hXx
  · have hTxd : stepT x 1 p ≤ stepT x d p := stepT_mono hx le_rfl d.pos hp0 fun _ ↦ le_rfl
    linarith [hX x ((le_max_left X 0).trans hXx)]
  · linarith [le_max_left B 0]

/-- `stepSubHT` fails right-continuity at `x = 3 / 2`. -/
theorem stepSubHT_not_rightContinuous :
    ¬ ContinuousWithinAt (fun t ↦ stepSubHT t 1 (fun _ ↦ 1)) (Set.Ici (3 / 2)) (3 / 2) := by
  intro hrc
  apply stepT_not_rightContinuous
  rw [show (fun t ↦ stepT t 1 (fun _ ↦ 1)) = fun t ↦ stepSubHT t 1 (fun _ ↦ 1) - 1 by
    ext t; rw [stepSubHT_def, PNat.val_ofNat, Nat.cast_one]; ring]
  exact hrc.sub continuousWithinAt_const

/-- `stepSubHT` fails `IsBaseTractabilityFun` solely because it fails right-continuity. -/
theorem not_isBaseTractabilityFun_stepSubHT : ¬ IsBaseTractabilityFun (s := 1) stepSubHT := fun hT ↦
  stepSubHT_not_rightContinuous
    (hT.rightContinuous 1 (fun _ ↦ 1) (3 / 2) (fun _ ↦ zero_le_one) (by norm_num))

/-- Block size function `stepSubHBlockCount 0 = 0`,
`stepSubHBlockCount (k + 1) = ⌊exp (stepSeq (k + 1) / (k + 2))⌋` for the sub-`h`-`T`
counterexample. -/
noncomputable def stepSubHBlockCount : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.floor (Real.exp (stepSeq (k + 1) / ((k : ℝ) + 2)))

/-- Base value `stepSubHBlockCount 0 = 0`. -/
@[simp]
theorem stepSubHBlockCount_zero : stepSubHBlockCount 0 = 0 := by rw [stepSubHBlockCount]

/-- Recurrence value `stepSubHBlockCount (k + 1) = ⌊exp (stepSeq (k + 1) / (k + 2))⌋`. -/
@[simp]
theorem stepSubHBlockCount_succ (k : ℕ) :
    stepSubHBlockCount (k + 1) = Nat.floor (Real.exp (stepSeq (k + 1) / ((k : ℝ) + 2))) := by
  rw [stepSubHBlockCount]

private lemma two_mul_add_two_le_stepSeq_succ (k : ℕ) :
    2 * ((k : ℝ) + 2) ≤ stepSeq (k + 1) := by
  induction k with
  | zero => rw [stepSeq_succ, stepSeq_zero]; norm_num
  | succ k _ =>
    have h4 : 4 ≤ stepSeq (k + 1) := by
      have : stepSeq 1 ≤ stepSeq (k + 1) :=
        stepSeq_strictMono.monotone (Nat.succ_le_succ (Nat.zero_le k))
      rw [stepSeq_succ, stepSeq_zero] at this; norm_num at this; exact this
    have hpow : 4 * stepSeq (k + 1) ≤ stepSeq (k + 1) ^ (k + 3) := by
      calc 4 * stepSeq (k + 1) ≤ stepSeq (k + 1) * stepSeq (k + 1) :=
            mul_le_mul_of_nonneg_right h4 (stepSeq_pos _).le
        _ = stepSeq (k + 1) ^ 2 := (sq _).symm
        _ ≤ stepSeq (k + 1) ^ (k + 3) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [stepSeq_succ]; push_cast
    linarith [two_mul_add_two_le_stepSeq_succ k]

private lemma stepSubH_exponent_step (k : ℕ) :
    stepSeq (k + 1) / ((k : ℝ) + 2) + 1 ≤ stepSeq (k + 2) / ((k + 1 : ℝ) + 2) := by
  set a : ℝ := stepSeq (k + 1) / ((k : ℝ) + 2)
  have ha_ge2 : 2 ≤ a := (le_div_iff₀ (by positivity)).mpr (two_mul_add_two_le_stepSeq_succ k)
  have h4 : 4 ≤ stepSeq (k + 1) := by
    have : stepSeq 1 ≤ stepSeq (k + 1) :=
      stepSeq_strictMono.monotone (Nat.succ_le_succ (Nat.zero_le k))
    rw [stepSeq_succ, stepSeq_zero] at this; norm_num at this; exact this
  have hnum : 4 * stepSeq (k + 1) ≤ stepSeq (k + 2) := by
    rw [stepSeq_succ]
    calc 4 * stepSeq (k + 1) ≤ stepSeq (k + 1) * stepSeq (k + 1) :=
          mul_le_mul_of_nonneg_right h4 (stepSeq_pos _).le
      _ = stepSeq (k + 1) ^ 2 := (sq _).symm
      _ ≤ stepSeq (k + 1) ^ (k + 3) := pow_le_pow_right₀ (by linarith) (by omega)
  have hb_ge : 2 * a ≤ stepSeq (k + 2) / ((k + 1 : ℝ) + 2) := by
    calc 2 * a = (4 * stepSeq (k + 1)) / (2 * ((k : ℝ) + 2)) := by
          dsimp [a]; field_simp; ring
      _ ≤ stepSeq (k + 2) / (2 * ((k : ℝ) + 2)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ stepSeq (k + 2) / ((k + 1 : ℝ) + 2) :=
          div_le_div_of_nonneg_left (stepSeq_pos _).le (by positivity) (by linarith)
  linarith

/-- `stepSubHBlockCount` is strictly increasing. -/
theorem stepSubHBlockCount_strictMono : StrictMono stepSubHBlockCount := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  cases k with
  | zero =>
    rw [stepSubHBlockCount_zero, stepSubHBlockCount_succ]
    exact Nat.floor_pos.mpr (Real.one_le_exp (div_nonneg (stepSeq_pos _).le (by positivity)))
  | succ k =>
    rw [stepSubHBlockCount_succ, stepSubHBlockCount_succ]
    set a : ℝ := stepSeq (k + 1) / ((k : ℝ) + 2)
    set b : ℝ := stepSeq (k + 2) / (((k + 1 : ℕ) : ℝ) + 2)
    have ha_nn : 0 ≤ a := div_nonneg (stepSeq_pos _).le (by positivity)
    have hexp_ge : Real.exp a + 1 ≤ Real.exp b := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hstep : a + 1 ≤ b := by
        simpa [a, b, Nat.cast_add, Nat.cast_one] using stepSubH_exponent_step k
      calc Real.exp a + 1 ≤ Real.exp a + Real.exp a := by linarith [Real.one_le_exp ha_nn]
        _ = Real.exp a * 2 := by ring
        _ ≤ Real.exp a * Real.exp 1 := mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
        _ = Real.exp (a + 1) := (Real.exp_add a 1).symm
        _ ≤ Real.exp b := Real.exp_le_exp.mpr hstep
    have hnat : Nat.floor (Real.exp a) + 1 ≤ Nat.floor (Real.exp b) :=
      Nat.le_floor (by push_cast; linarith [Nat.floor_le (Real.exp_pos a).le])
    exact Nat.lt_of_succ_le hnat

/-- Block-diagonal compact operator sequence `stepSubHSol` on `ℓ²(ℕ, ℝ)` for the sub-`h`-`T`
counterexample. -/
noncomputable def stepSubHSol (_d : ℕ+) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  diagOp (fun n ↦ ((blockOf stepSubHBlockCount n : ℝ) + 3 / 2)⁻¹)
    (blockWeight_bdd stepSubHBlockCount)

/-- Definitional formula for `stepSubHSol`. -/
theorem stepSubHSol_def (d : ℕ+) :
    stepSubHSol d = diagOp (fun n ↦ ((blockOf stepSubHBlockCount n : ℝ) + 3 / 2)⁻¹)
      ⟨1, fun n ↦ by
        rw [abs_of_pos (inv_pos.mpr (by positivity)), inv_le_one_iff₀]
        right; linarith [(Nat.cast_nonneg (blockOf stepSubHBlockCount n) : (0 : ℝ) ≤ _)]⟩ := by
  rw [stepSubHSol]

/-- Every `stepSubHSol d` is a compact linear operator on `ℓ²(ℕ, ℝ)`. -/
theorem isCompactOperator_stepSubHSol (d : ℕ+) : IsCompactOperator (stepSubHSol d) := by
  rw [stepSubHSol_def]
  exact isCompactOperator_diagOp _ (blockWeight_tendsto stepSubHBlockCount_strictMono)

/-- Every `stepSubHSol d` has infinitely many positive approximation numbers. -/
theorem infinite_pos_singularValue_stepSubHSol (d : ℕ+) :
    Set.Infinite {n : ℕ | 0 < (stepSubHSol d).singularValue n} := by
  rw [stepSubHSol_def]
  exact infinite_pos_singularValue_diagOp _ (blockWeight_pos stepSubHBlockCount)

/-- Explicit formula for the `1`-indexed singular values of `stepSubHSol`. -/
theorem singVal_stepSubHSol (d i : ℕ+) :
    singVal stepSubHSol d i = ((blockOf stepSubHBlockCount ((i : ℕ) - 1) : ℝ) + 3 / 2)⁻¹ :=
  singVal_blockDiag stepSubHBlockCount_strictMono stepSubHSol stepSubHSol_def d i

/-- Blockwise value of `singVal stepSubHSol d i` on
`stepSubHBlockCount m < i ≤ stepSubHBlockCount (m + 1)`. -/
theorem singVal_stepSubHSol_of_mem {d i : ℕ+} {m : ℕ}
    (hlo : stepSubHBlockCount m < (i : ℕ)) (hhi : (i : ℕ) ≤ stepSubHBlockCount (m + 1)) :
    singVal stepSubHSol d i = ((m : ℝ) + 3 / 2)⁻¹ :=
  singVal_blockDiag_of_mem stepSubHBlockCount_zero stepSubHBlockCount_strictMono
    stepSubHSol stepSubHSol_def hlo hhi

/-- `stepSubHSol` is sub-`exp`-`stepSubHT` tractable at `p = 1`. -/
theorem isSubHTTractable_stepSubHSol_stepSubHT :
    IsSubHTTractable (s := 1) stepSubHSol stepSubHT Real.exp (fun _ ↦ 1) := by
  rw [isSubHTTractable_def (s := 1) stepSubHSol stepSubHT]
  refine ⟨fun _ ↦ zero_lt_one, ?_⟩
  rw [tendsto_jointAtTopFilter_iff]
  intro s hs
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
  set K₀ : ℕ := Nat.ceil δ⁻¹
  set C₀ : ℝ := stepSeq (K₀ + 1) / 2
  have hC₀_pos : 0 < C₀ := div_pos (stepSeq_pos _) two_pos
  set X₀ : ℝ := (K₀ + 1 : ℝ) + 3 / 2
  refine ⟨X₀ + C₀ / δ + 1, fun x hx d hxd ↦ hball ?_⟩
  have hcomp_eq : (stepSubHSol d).infoComplexity x⁻¹ = stepSubHBlockCount (stepIndex x) := by
    simpa [inv_inv] using infoComplexity_blockDiag stepSubHBlockCount_zero
      stepSubHBlockCount_strictMono stepSubHSol stepSubHSol_def (inv_pos.mpr hx) d
  have hT_pos : 0 < stepSubHT x d (fun _ ↦ 1) := stepSubHT_pos hx fun _ ↦ zero_le_one
  change hInv Real.exp (max 1 ((stepSubHSol d).infoComplexity x⁻¹ : ℝ)) /
      stepSubHT x d (fun _ : Fin 1 ↦ 1) ∈ Metric.ball 0 δ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (isSubHTFun_exp.hInv_nonneg _) hT_pos.le),
    hInv_exp (le_max_left _ _), hcomp_eq]
  cases hk : stepIndex x with
  | zero =>
    rw [stepSubHBlockCount_zero, Nat.cast_zero, max_eq_left zero_le_one, Real.log_one, zero_div]
    exact hδ
  | succ k =>
    rw [stepSubHBlockCount_succ]
    have hlog_le :
        Real.log (max 1 (Nat.floor (Real.exp (stepSeq (k + 1) / ((k : ℝ) + 2))) : ℝ)) ≤
          stepSeq (k + 1) / ((k : ℝ) + 2) := by
      have hfloor_pos : 1 ≤ (Nat.floor (Real.exp (stepSeq (k + 1) / ((k : ℝ) + 2))) : ℝ) := by
        exact_mod_cast Nat.floor_pos.mpr (Real.one_le_exp (div_nonneg (stepSeq_pos _).le
          (by positivity)))
      rw [max_eq_right hfloor_pos]
      exact (Real.log_le_log (by positivity) (Nat.floor_le (Real.exp_pos _).le)).trans_eq
        (Real.log_exp _)
    have hT_eq : stepSubHT x d (fun _ ↦ 1) = stepSeq (k + 1) + (d : ℝ) := by
      rw [stepSubHT_def, stepT_def, hk, Real.rpow_one]
    rw [hT_eq]
    have hden_pos : 0 < stepSeq (k + 1) + (d : ℝ) :=
      add_pos (stepSeq_pos (k + 1)) (Nat.cast_pos.mpr d.pos)
    by_cases hk_big : K₀ ≤ k
    · have hk_gt : δ⁻¹ < (k : ℝ) + 2 := by
        have hcast : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_big
        linarith [Nat.le_ceil δ⁻¹]
      have hinv_lt : ((k : ℝ) + 2)⁻¹ < δ := by
        simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hδ) hk_gt
      have hnum_le : stepSeq (k + 1) / ((k : ℝ) + 2) / (stepSeq (k + 1) + (d : ℝ)) ≤
          ((k : ℝ) + 2)⁻¹ := by
        have h1 : stepSeq (k + 1) / (stepSeq (k + 1) + (d : ℝ)) ≤ 1 :=
          (div_le_one hden_pos).mpr (le_add_of_nonneg_right (Nat.cast_nonneg d))
        calc stepSeq (k + 1) / ((k : ℝ) + 2) / (stepSeq (k + 1) + (d : ℝ))
            = (stepSeq (k + 1) / (stepSeq (k + 1) + (d : ℝ))) * ((k : ℝ) + 2)⁻¹ := by ring
          _ ≤ 1 * ((k : ℝ) + 2)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ((k : ℝ) + 2)⁻¹ := one_mul _
      exact (div_le_div_of_nonneg_right hlog_le hden_pos.le).trans_lt (hnum_le.trans_lt hinv_lt)
    · have hk_lt : k < K₀ := not_le.mp hk_big
      have hx_le : x ≤ X₀ := by
        have hle := (stepIndex_le_iff x (k + 1)).mp hk.le
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (K₀ + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hk_lt.le
        dsimp [X₀]; linarith
      have hd_ge : C₀ / δ + 1 ≤ (d : ℝ) := by linarith
      have hnum_le : stepSeq (k + 1) / ((k : ℝ) + 2) ≤ C₀ := by
        dsimp [C₀]
        exact div_le_div₀ (stepSeq_pos _).le
          (stepSeq_strictMono.monotone (Nat.succ_le_succ hk_lt.le)) two_pos (by linarith)
      have hden_gt : C₀ / δ < stepSeq (k + 1) + (d : ℝ) := by linarith [stepSeq_pos (k + 1)]
      calc Real.log (max 1 (Nat.floor (Real.exp (stepSeq (k + 1) / ((k : ℝ) + 2))) : ℝ)) /
            (stepSeq (k + 1) + (d : ℝ))
          ≤ C₀ / (stepSeq (k + 1) + (d : ℝ)) :=
            div_le_div_of_nonneg_right (hlog_le.trans hnum_le) hden_pos.le
        _ < C₀ / (C₀ / δ) := div_lt_div_of_pos_left hC₀_pos (by positivity) hden_gt
        _ = δ := by field_simp [hC₀_pos.ne', hδ.ne']

/-- For `c = 1 > 0`, the singular-value series of `stepSubHSol` with `stepSubHT` diverges. -/
theorem not_summable_stepSubHSol_stepSubHT :
    ∃ c > (0 : ℝ),
      ¬ Summable (fun i : ℕ+ ↦ (Real.exp (c * stepSubHT (singVal stepSubHSol 1 i)⁻¹ 1
        (fun _ ↦ 1)))⁻¹) := by
  refine ⟨1, zero_lt_one, fun hsum ↦ ?_⟩
  set f : ℕ+ → ℝ :=
    fun i ↦ (Real.exp (1 * stepSubHT (singVal stepSubHSol 1 i)⁻¹ 1 (fun _ ↦ 1)))⁻¹
  have hf_nn : ∀ i : ℕ+, 0 ≤ f i := fun i ↦ (inv_pos.mpr (Real.exp_pos _)).le
  set S : ℝ := ∑' i : ℕ+, f i
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    (stepSeq_tendsto_atTop.eventually_ge_atTop (4 * max S 0 + 4))
  set m : ℕ := max m₀ 1
  have hm1 : 1 ≤ m := le_max_right m₀ 1
  have hm_ge : 4 * max S 0 + 4 ≤ stepSeq m := hm₀ m (le_max_left m₀ 1)
  let B := (Finset.Iio (Nat.succPNat (stepSubHBlockCount (m + 1)))).filter
    (fun i : ℕ+ ↦ stepSubHBlockCount m < (i : ℕ))
  obtain ⟨hB_card, hB_mem⟩ := blockFinset_props stepSubHBlockCount m
  have hterm : ∀ i ∈ B, f i = Real.exp (-(stepSeq m + 1)) := fun i hi ↦ by
    obtain ⟨hlo, hhi⟩ := hB_mem i hi
    dsimp [f]
    rw [one_mul, singVal_stepSubHSol_of_mem hlo hhi, inv_inv, stepSubHT_def, stepT_def,
      stepIndex_add_three_halves, Real.rpow_one, PNat.val_ofNat, Nat.cast_one, Real.exp_neg]
  have hsum_B : ∑ i ∈ B, f i =
      ((stepSubHBlockCount (m + 1) - stepSubHBlockCount m : ℕ) : ℝ) *
        Real.exp (-(stepSeq m + 1)) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hB_card]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  set a : ℝ := stepSeq (k + 1) / ((k : ℝ) + 2)
  set b : ℝ := stepSeq (m + 1) / ((m : ℝ) + 2)
  have hdiff_ge : (1 / 4 : ℝ) * Real.exp b ≤
      ((stepSubHBlockCount (m + 1) - stepSubHBlockCount m : ℕ) : ℝ) := by
    rw [Nat.cast_sub (stepSubHBlockCount_strictMono (Nat.lt_succ_self m)).le,
      show stepSubHBlockCount m = Nat.floor (Real.exp a) by rw [hk, stepSubHBlockCount_succ],
      stepSubHBlockCount_succ m]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_a : Real.exp a ≤ (1 / 2 : ℝ) * Real.exp b := by
      have hmul : 2 * Real.exp a ≤ Real.exp b := calc
        2 * Real.exp a = Real.exp a * 2 := by ring
        _ ≤ Real.exp a * Real.exp 1 := mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos a).le
        _ = Real.exp (a + 1) := (Real.exp_add a 1).symm
        _ ≤ Real.exp b := Real.exp_le_exp.mpr
            (by simpa [a, b, hk, Nat.cast_add, Nat.cast_one] using stepSubH_exponent_step k)
      linarith
    have hb_ge2 : 2 ≤ b := (le_div_iff₀ (by positivity)).mpr (two_mul_add_two_le_stepSeq_succ m)
    have hexp_b4 : 4 ≤ Real.exp b := calc
      (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul hexp1 hexp1 zero_le_two (Real.exp_pos 1).le
      _ = Real.exp 2 := (Real.exp_add 1 1).symm.trans (by norm_num)
      _ ≤ Real.exp b := Real.exp_le_exp.mpr hb_ge2
    linarith [Nat.floor_le (Real.exp_pos a).le, Nat.sub_one_lt_floor (Real.exp b)]
  have hb_sub : stepSeq m ≤ b - (stepSeq m + 1) := by
    have hm_le_seq : (m : ℝ) + 2 ≤ stepSeq m := by
      have hk' : m = k + 1 := hk
      have h2 := two_mul_add_two_le_stepSeq_succ k
      rw [← hk'] at h2
      have hk_eq : (m : ℝ) + 2 = ((k : ℝ) + 2) + 1 := by rw [hk']; push_cast; ring
      have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have h4 : 4 ≤ stepSeq m := by
      have : stepSeq 1 ≤ stepSeq m := stepSeq_strictMono.monotone hm1
      rw [stepSeq_succ, stepSeq_zero] at this; norm_num at this; exact this
    have hb_sq : stepSeq m ^ 2 ≤ b := by
      dsimp [b]; rw [le_div_iff₀ (by positivity), stepSeq_succ]
      calc stepSeq m ^ 2 * ((m : ℝ) + 2) ≤ stepSeq m ^ 2 * stepSeq m :=
            mul_le_mul_of_nonneg_left hm_le_seq (sq_nonneg _)
        _ = stepSeq m ^ 3 := by ring
        _ ≤ stepSeq m ^ (m + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  have hblock_ge : max S 0 + 1 ≤ ∑ i ∈ B, f i := by
    rw [hsum_B]
    have h1 : (1 / 4 : ℝ) * Real.exp (stepSeq m) ≤
        ((stepSubHBlockCount (m + 1) - stepSubHBlockCount m : ℕ) : ℝ) *
          Real.exp (-(stepSeq m + 1)) := by
      calc (1 / 4 : ℝ) * Real.exp (stepSeq m)
          ≤ (1 / 4 : ℝ) * Real.exp (b - (stepSeq m + 1)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb_sub) (by norm_num)
        _ = ((1 / 4 : ℝ) * Real.exp b) * Real.exp (-(stepSeq m + 1)) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ ((stepSubHBlockCount (m + 1) - stepSubHBlockCount m : ℕ) : ℝ) *
              Real.exp (-(stepSeq m + 1)) :=
            mul_le_mul_of_nonneg_right hdiff_ge (Real.exp_pos _).le
    have hexp := Real.add_one_lt_exp (stepSeq_pos m).ne'
    linarith
  have hle_S : ∑ i ∈ B, f i ≤ S := hsum.sum_le_tsum B fun i _ ↦ hf_nn i
  linarith [le_max_left S 0]

/-- `stepSubHSol` fails `SubHTSumCond` for `stepSubHT` and `Real.exp` at `p = 1`. -/
theorem not_subHTSumCond_stepSubHSol_stepSubHT :
    ¬ SubHTSumCond (s := 1) stepSubHSol stepSubHT Real.exp (fun _ ↦ 1) := by
  intro hcond
  rw [subHTSumCond_def (s := 1) stepSubHSol stepSubHT] at hcond
  obtain ⟨c, hc, hdiv⟩ := not_summable_stepSubHSol_stepSubHT
  exact hdiv ((hcond.2 c hc).1 1)

/-! #### Counterexample to the `comp = min {n | 1 / T(λ_{n+1}⁻¹) ≤ 1 / T(ε⁻¹)}` Proof Step -/

/-- Scaled diagonal compact operator on `ℓ²(ℕ, ℝ)` with singular values `λ_{i, d} = 4 * 2 ^ (-i)`.
-/
noncomputable def scaledGeoDiagSol (_d : ℕ+) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  diagOp (fun n : ℕ ↦ 4 * (2 : ℝ) ^ (-((n : ℝ) + 1))) ⟨4, fun n ↦ by
    rw [abs_of_pos (by positivity)]
    linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith : -((n : ℝ) + 1) ≤ 0)]⟩

/-- Definitional formula for `scaledGeoDiagSol`. -/
theorem scaledGeoDiagSol_def (d : ℕ+) :
    scaledGeoDiagSol d = diagOp (fun n : ℕ ↦ 4 * (2 : ℝ) ^ (-((n : ℝ) + 1))) ⟨4, fun n ↦ by
      rw [abs_of_pos (by positivity)]
      linarith [Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (by linarith : -((n : ℝ) + 1) ≤ 0)]⟩ := by
  rw [scaledGeoDiagSol]

private lemma scaledGeoWeight_pos (n : ℕ) : 0 < 4 * (2 : ℝ) ^ (-((n : ℝ) + 1)) := by positivity

private lemma scaledGeoWeight_anti :
    Antitone (fun n : ℕ ↦ 4 * (2 : ℝ) ^ (-((n : ℝ) + 1))) := fun _ _ hmn ↦
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
    (by linarith [(Nat.cast_le.mpr hmn : (_ : ℝ) ≤ _)])) (by norm_num)

private lemma scaledGeoWeight_tendsto :
    Tendsto (fun n : ℕ ↦ 4 * (2 : ℝ) ^ (-((n : ℝ) + 1))) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ 4 * (2 : ℝ) ^ (-((n : ℝ) + 1))) =
      fun n : ℕ ↦ 4 * (1 / 2 : ℝ) ^ (n + 1) := by
    ext n; congr 1
    rw [show -((n : ℝ) + 1) = -(((n + 1 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
  rw [heq]
  have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  simpa using h0.const_mul 4

/-- Every `scaledGeoDiagSol d` is a compact linear operator on `ℓ²(ℕ, ℝ)`. -/
theorem isCompactOperator_scaledGeoDiagSol (d : ℕ+) :
    IsCompactOperator (scaledGeoDiagSol d) := by
  rw [scaledGeoDiagSol_def]; exact isCompactOperator_diagOp _ scaledGeoWeight_tendsto

/-- Every `scaledGeoDiagSol d` has infinitely many positive approximation numbers. -/
theorem infinite_pos_singularValue_scaledGeoDiagSol (d : ℕ+) :
    Set.Infinite {n : ℕ | 0 < (scaledGeoDiagSol d).singularValue n} := by
  rw [scaledGeoDiagSol_def]; exact infinite_pos_singularValue_diagOp _ scaledGeoWeight_pos

/-- Exact formula `singVal scaledGeoDiagSol d i = 4 * 2 ^ (-i)`. -/
theorem singVal_scaledGeoDiagSol (d i : ℕ+) :
    singVal scaledGeoDiagSol d i = 4 * (2 : ℝ) ^ (-(i : ℝ)) := by
  rw [singVal_def, scaledGeoDiagSol_def,
    singularValue_diagOp _ (fun n ↦ (scaledGeoWeight_pos n).le) scaledGeoWeight_anti]
  congr 2
  rw [Nat.cast_sub i.pos, Nat.cast_one]
  linarith

/-- On `scaledGeoDiagSol` at `ε = 3 / 2`, `d = 1`, and `p = (1, 0)`,
`(algPolyTractFun (singVal scaledGeoDiagSol 1 1)⁻¹ 1 p)⁻¹ ≤ (algPolyTractFun (3 / 2)⁻¹ 1 p)⁻¹`
holds even though `singVal scaledGeoDiagSol 1 1 = 2 > 3 / 2`, so the complexity set
`{n | 1 / T(λ_{n+1}⁻¹) ≤ 1 / T(ε⁻¹)}` has minimum `0 ≠ 1 = comp(3 / 2, 1)`. -/
theorem comp_equiv_eq_counterexample :
    let p : Fin 2 → ℝ := Fin.cases 1 (fun _ ↦ 0)
    (algPolyTractFun (singVal scaledGeoDiagSol 1 1)⁻¹ 1 p)⁻¹ ≤
        (algPolyTractFun (3 / 2 : ℝ)⁻¹ 1 p)⁻¹ ∧
      ¬ singVal scaledGeoDiagSol 1 1 ≤ 3 / 2 ∧
      sInf {n : ℕ |
        (algPolyTractFun (singVal scaledGeoDiagSol 1 (Nat.succPNat n))⁻¹ 1 p)⁻¹ ≤
          (algPolyTractFun (3 / 2 : ℝ)⁻¹ 1 p)⁻¹} ≠
        (scaledGeoDiagSol 1).infoComplexity (3 / 2) := by
  intro p
  have hs1 : singVal scaledGeoDiagSol 1 1 = 2 := by
    rw [singVal_scaledGeoDiagSol, PNat.val_ofNat, Nat.cast_one]; norm_num
  have hs2 : singVal scaledGeoDiagSol 1 2 = 1 := by
    rw [singVal_scaledGeoDiagSol, PNat.val_ofNat, Nat.cast_ofNat]; norm_num
  have hp0 : p 0 = 1 := rfl
  have hp1 : p 1 = 0 := rfl
  have hT1 : algPolyTractFun (singVal scaledGeoDiagSol 1 1)⁻¹ 1 p = 1 := by
    rw [algPolyTractFun_def, hs1, hp0, hp1, PNat.val_ofNat, Nat.cast_one]
    norm_num
  have hTε : algPolyTractFun (3 / 2 : ℝ)⁻¹ 1 p = 1 := by
    rw [algPolyTractFun_def, hp0, hp1, PNat.val_ofNat, Nat.cast_one]
    norm_num
  have hle : (algPolyTractFun (singVal scaledGeoDiagSol 1 1)⁻¹ 1 p)⁻¹ ≤
      (algPolyTractFun (3 / 2 : ℝ)⁻¹ 1 p)⁻¹ := by rw [hT1, hTε]
  have hsInf0 : sInf {n : ℕ |
      (algPolyTractFun (singVal scaledGeoDiagSol 1 (Nat.succPNat n))⁻¹ 1 p)⁻¹ ≤
        (algPolyTractFun (3 / 2 : ℝ)⁻¹ 1 p)⁻¹} = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le (by simpa [show Nat.succPNat 0 = 1 from rfl] using hle))
  have hcomp1 : (scaledGeoDiagSol 1).infoComplexity (3 / 2) = 1 := by
    have hcomp := isCompactOperator_scaledGeoDiagSol 1
    have hup : (scaledGeoDiagSol 1).infoComplexity (3 / 2) ≤ 1 :=
      (infoComplexity_le_iff_singVal hcomp (by norm_num) 1).mpr
        (by simpa [show Nat.succPNat 1 = 2 from rfl, hs2] using (by norm_num : (1 : ℝ) ≤ 3 / 2))
    have hlo : 0 < (scaledGeoDiagSol 1).infoComplexity (3 / 2) :=
      (lt_infoComplexity_iff_singVal hcomp (by norm_num) 0).mpr
        (by rw [show Nat.succPNat 0 = 1 from rfl, hs1]; norm_num)
    omega
  refine ⟨hle, by rw [hs1]; norm_num, by rw [hsInf0, hcomp1]; omega⟩

end StepCounterexamples

/-! ### 3. Example 5 (`max {1, λ_{i,d}}` vs `max {1, λ_{i,d}⁻¹}`) -/

section Example5Erratum

/-- On `geoDiagSol` (which is compact with infinitely many positive singular values and
algebraically quasi-polynomially tractable), the uninverted algebraic quasi-polynomial tail series
with `max 1 (singVal geoDiagSol 1 i)` in the denominator diverges for all `p ≥ 0` and `L > 0`. -/
theorem example5_literal_sum_diverges_on_geoDiagSol :
    (∀ d, IsCompactOperator (geoDiagSol d)) ∧
      (∀ d, Set.Infinite {n : ℕ | 0 < (geoDiagSol d).singularValue n}) ∧
      IsTractable (s := 1) geoDiagSol algQuasiPolyTractFun (fun _ ↦ 1) ∧
      ∀ p ≥ (0 : ℝ), ∀ L > (0 : ℝ),
        ¬ TailSummable
          (fun i ↦ (max 1 (singVal geoDiagSol 1 i) ^ (p * (1 + Real.log ((1 : ℕ+) : ℝ))))⁻¹)
          (Nat.ceil (L * (1 : ℝ) ^ p)) := by
  refine ⟨isCompactOperator_geoDiagSol, infinite_pos_singularValue_geoDiagSol,
    isTractable_geoDiagSol_algQuasiPoly, fun p _ L _ hsum ↦ ?_⟩
  rw [tailSummable_def] at hsum
  set N : ℕ := Nat.ceil (L * (1 : ℝ) ^ p)
  let shift : ℕ → ℕ+ := fun k ↦ ⟨N + k + 1, Nat.succ_pos _⟩
  have hshift_inj : Function.Injective shift := fun k₁ k₂ h ↦ by
    have hv := congrArg PNat.val h
    change N + k₁ + 1 = N + k₂ + 1 at hv
    omega
  have htend := (hsum.comp_injective hshift_inj).tendsto_atTop_zero
  have hconst : (fun k : ℕ ↦
      if N ≤ (shift k : ℕ) then
        (max 1 (singVal geoDiagSol 1 (shift k)) ^ (p * (1 + Real.log ((1 : ℕ+) : ℝ))))⁻¹
      else 0) = fun _ ↦ (1 : ℝ) := by
    ext k
    have hle1 : singVal geoDiagSol 1 (shift k) ≤ 1 := by
      rw [singVal_geoDiagSol]
      exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    simp only [show N ≤ (shift k : ℕ) by change N ≤ N + k + 1; omega, ↓reduceIte,
      max_eq_left hle1, Real.one_rpow, inv_one]
  change Tendsto (fun k : ℕ ↦
      if N ≤ (shift k : ℕ) then
        (max 1 (singVal geoDiagSol 1 (shift k)) ^ (p * (1 + Real.log ((1 : ℕ+) : ℝ))))⁻¹
      else 0) atTop (𝓝 0) at htend
  rw [hconst] at htend
  exact absurd (tendsto_nhds_unique tendsto_const_nhds htend) one_ne_zero

end Example5Erratum

/-! ### 4. Example 7 (`min {1, λ_{i,d}}^s` vs `max {1, λ_{i,d}⁻¹}^s`) -/

section Example7Erratum

/-- `geoDiagSol` satisfies `(1, 1)`-weak tractability, yet the positive-exponent weak-tractability
series with `min 1 (singVal geoDiagSol 1 i) ^ s` diverges for all `c > 0`, `s > 0`, and `t > 0`. -/
theorem example7_literal_sum_diverges_on_geoDiagSol :
    Tendsto (fun q : {x : ℝ // 0 < x} × ℕ+ ↦
      Real.log (max 1 ((geoDiagSol q.2).infoComplexity q.1.1⁻¹ : ℝ)) /
        (q.1.1 ^ (1 : ℝ) + (q.2 : ℝ) ^ (1 : ℝ))) jointAtTopFilter (𝓝 0) ∧
      ∀ c > (0 : ℝ), ∀ s > (0 : ℝ), ∀ t > (0 : ℝ),
        ¬ Summable fun i : ℕ+ ↦
          Real.exp (-c * (min 1 (singVal geoDiagSol 1 i) ^ s + ((1 : ℕ+) : ℝ) ^ t)) := by
  constructor
  · have hupper : ∀ q : {x : ℝ // 0 < x} × ℕ+,
        0 ≤ Real.log (max 1 ((geoDiagSol q.2).infoComplexity q.1.1⁻¹ : ℝ)) /
          (q.1.1 ^ (1 : ℝ) + (q.2 : ℝ) ^ (1 : ℝ)) ∧
        Real.log (max 1 ((geoDiagSol q.2).infoComplexity q.1.1⁻¹ : ℝ)) /
          (q.1.1 ^ (1 : ℝ) + (q.2 : ℝ) ^ (1 : ℝ)) ≤
          Real.log (q.1.1 + (q.2 : ℝ)) / (q.1.1 + (q.2 : ℝ)) := by
      intro q
      set x : ℝ := q.1.1
      set d : ℕ+ := q.2
      have hx : 0 < x := q.1.2
      have hden_eq : x ^ (1 : ℝ) + (d : ℝ) ^ (1 : ℝ) = x + (d : ℝ) := by simp
      have hden_pos : 0 < x + (d : ℝ) := add_pos hx (Nat.cast_pos.mpr d.pos)
      refine ⟨hden_eq ▸ div_nonneg (Real.log_nonneg (le_max_left _ _)) hden_pos.le, ?_⟩
      rw [hden_eq]
      refine div_le_div_of_nonneg_right
        (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le ?_ ?_))
        hden_pos.le
      · have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
        linarith
      · set n : ℕ := (geoDiagSol d).infoComplexity x⁻¹
        cases hn : n with
        | zero => rw [Nat.cast_zero]; exact hden_pos.le
        | succ m =>
          have hsing := (lt_infoComplexity_iff_singVal (isCompactOperator_geoDiagSol d)
            (inv_pos.mpr hx) m).mp (by change m < n; omega)
          rw [singVal_geoDiagSol, Nat.succPNat_coe, Real.rpow_neg zero_le_two] at hsing
          have hx_gt : (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ) < x := by
            simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hx) hsing
          have hpow_nat : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m + 1 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
            exact_mod_cast (Nat.lt_pow_self one_lt_two (n := m + 1)).le
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          exact hpow_nat.trans (hx_gt.le.trans (le_add_of_nonneg_right hd_nn))
    have hlim : Tendsto (fun q : {x : ℝ // 0 < x} × ℕ+ ↦
        Real.log (q.1.1 + (q.2 : ℝ)) / (q.1.1 + (q.2 : ℝ))) jointAtTopFilter (𝓝 0) := by
      have hlog : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      rw [jointAtTopFilter_def]
      exact hlog.comp tendsto_comap
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : {x : ℝ // 0 < x} × ℕ+ ↦ (0 : ℝ)) _ (𝓝 0))
      hlim (fun q ↦ (hupper q).1) (fun q ↦ (hupper q).2)
  · intro c hc s hs t _ hsum
    let shift : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
    have hshift_inj : Function.Injective shift := fun k₁ k₂ h ↦ by
      have hv := congrArg PNat.val h
      change k₁ + 1 = k₂ + 1 at hv
      omega
    have htend := (hsum.comp_injective hshift_inj).tendsto_atTop_zero
    have hterm_ge : ∀ k : ℕ, Real.exp (-2 * c) ≤
        Real.exp (-c * (min 1 (singVal geoDiagSol 1 (shift k)) ^ s + ((1 : ℕ+) : ℝ) ^ t)) := by
      intro k
      rw [Real.exp_le_exp]
      have hs_pos : 0 < singVal geoDiagSol 1 (shift k) :=
        (singVal_pos_iff_infinite geoDiagSol 1).mpr (infinite_pos_singularValue_geoDiagSol 1) _
      have hs_le : singVal geoDiagSol 1 (shift k) ≤ 1 := by
        rw [singVal_geoDiagSol]
        exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
      have hpow_le : min 1 (singVal geoDiagSol 1 (shift k)) ^ s ≤ 1 := by
        rw [min_eq_right hs_le]
        exact Real.rpow_le_one hs_pos.le hs_le hs.le
      have h1_eq : ((1 : ℕ+) : ℝ) ^ t = 1 := by simp
      rw [h1_eq]
      nlinarith
    have hge0 := ge_of_tendsto htend (Filter.Eventually.of_forall hterm_ge)
    linarith [Real.exp_pos (-2 * c)]

end Example7Erratum

/-! ### 5. Section 5 `\eqref{eq:comprestr}` Counterexample -/

section Section5Erratum

/-- On `geoDiagSol` with `E := fun _ ↦ (1 / 4 : ℝ)`, `upperBoundU geoDiagSol E 1 > 0` and
`E 1 < 2`, yet `(geoDiagSol 1).infoComplexity 2 = 0 ∉ PNat.val '' restIdxSet geoDiagSol E 1`,
refuting `comp(ε, d) ∈ \mathcal{I}_d` when `0` is omitted. -/
theorem eq_comprestr_zero_counterexample :
    0 < upperBoundU geoDiagSol (fun _ : ℕ+ ↦ (1 / 4 : ℝ)) 1 ∧
      (fun _ : ℕ+ ↦ (1 / 4 : ℝ)) 1 < (2 : ℝ) ∧
      (geoDiagSol 1).infoComplexity 2 = 0 ∧
      (geoDiagSol 1).infoComplexity 2 ∉
        PNat.val '' restIdxSet geoDiagSol (fun _ : ℕ+ ↦ (1 / 4 : ℝ)) 1 := by
  set E : ℕ+ → ℝ := fun _ ↦ (1 / 4 : ℝ)
  have hcomp : IsCompactOperator (geoDiagSol 1) := isCompactOperator_geoDiagSol 1
  have h1 : singVal geoDiagSol 1 1 = 1 / 2 := by
    rw [singVal_geoDiagSol, PNat.val_ofNat, Nat.cast_one]; norm_num
  have hU_pos : 0 < upperBoundU geoDiagSol E 1 := by
    rw [upperBoundU_of_pos (by norm_num : (0 : ℝ) < E 1), Nat.cast_pos]
    exact (lt_infoComplexity_iff_singVal hcomp (by norm_num) 0).mpr
      (by rw [show Nat.succPNat 0 = 1 from rfl, h1]; dsimp [E]; norm_num)
  have hc0 : (geoDiagSol 1).infoComplexity 2 = 0 :=
    Nat.eq_zero_of_le_zero ((infoComplexity_le_iff_singVal hcomp (by norm_num) 0).mpr
      (by rw [show Nat.succPNat 0 = 1 from rfl, h1]; norm_num))
  have hnot_mem : (geoDiagSol 1).infoComplexity 2 ∉ PNat.val '' restIdxSet geoDiagSol E 1 := by
    rw [hc0]; rintro ⟨i, _, hi⟩; exact absurd hi i.pos.ne'
  exact ⟨hU_pos, by dsimp [E]; norm_num, hc0, hnot_mem⟩

end Section5Erratum

/-! ### 6. Example 4 Lower-Limit Expression Discrepancy -/

section Example4Erratum

/-- For `nonSepTractFun (fun x ↦ x + 1) (fun _ ↦ 1)` at `p = 1, d = 1`, the true lower-limit
factor `TZero` equals `exp 1`, whereas the unexponentiated expression `(φ̂(0)) ^ (p * ψ̂(1))`
equals `1 ≠ exp 1`; for `φ̂(x) = x`, `(φ̂(0)) ^ (p * ψ̂(1)) = 0`, whereas `TZero` equals `1`. -/
theorem example4_lower_limit_discrepancy :
    TZero (s := 1) (nonSepTractFun (fun x ↦ x + 1) (fun _ ↦ 1)) 1 (fun _ ↦ 1) = Real.exp 1 ∧
      (sInf ((fun x : ℝ ↦ x + 1) '' Set.Ioi 0)) ^ ((1 : ℝ) * 1) = 1 ∧
      (1 : ℝ) ≠ Real.exp 1 ∧
      TZero (s := 1) (nonSepTractFun (fun x ↦ x) (fun _ ↦ 1)) 1 (fun _ ↦ 1) = 1 ∧
      (sInf ((fun x : ℝ ↦ x) '' Set.Ioi 0)) ^ ((1 : ℝ) * 1) = 0 := by
  have hsInf_add : sInf ((fun x : ℝ ↦ x + 1) '' Set.Ioi 0) = 1 := by
    refine le_antisymm ?_ (le_csInf ⟨2, 1, zero_lt_one, by norm_num⟩ ?_)
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      exact csInf_le ⟨1, by rintro _ ⟨x, hx, rfl⟩; linarith [Set.mem_Ioi.mp hx]⟩
        ⟨δ, hδ, by ring⟩
    · rintro _ ⟨x, hx, rfl⟩
      linarith [Set.mem_Ioi.mp hx]
  have hsInf_id : sInf ((fun x : ℝ ↦ x) '' Set.Ioi 0) = 0 := by
    rw [Set.image_id', csInf_Ioi]
  have hT_add :
      TZero (s := 1) (nonSepTractFun (fun x ↦ x + 1) (fun _ ↦ 1)) 1 (fun _ : Fin 1 ↦ 1) =
        Real.exp 1 := by
    rw [TZero_nonSepTractFun (fun {x} hx ↦ by linarith) (fun _ ↦ zero_lt_one) 1 zero_le_one,
      hsInf_add]
    simp
  have hT_id :
      TZero (s := 1) (nonSepTractFun (fun x ↦ x) (fun _ ↦ 1)) 1 (fun _ : Fin 1 ↦ 1) = 1 := by
    rw [TZero_nonSepTractFun (fun {x} hx ↦ hx) (fun _ ↦ zero_lt_one) 1 zero_le_one, hsInf_id]
    simp
  refine ⟨by simpa using hT_add, by rw [hsInf_add]; norm_num,
    (Real.one_lt_exp_iff.mpr zero_lt_one).ne, by simpa using hT_id,
    by rw [hsInf_id]; norm_num⟩

end Example4Erratum

end Papers.arxiv_2310_17777
