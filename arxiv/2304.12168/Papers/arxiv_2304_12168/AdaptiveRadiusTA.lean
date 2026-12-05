module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun Lau and Bahman Kalantari,
"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms", arXiv:2304.12168 (v1), https://arxiv.org/abs/2304.12168.
Original paper copyright (c) 2023 Chun Lau and Bahman Kalantari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2304_12168.FixedEllipsoidTA

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Adaptive-Radius Triangle Algorithm and Global Termination

Formalization of Section 4.3 of Chun Lau and Bahman Kalantari, *"On the Performance of a Novel
Class of Linear System Solvers and Comparison with State-of-The-Art Algorithms"*
(`arXiv:2304.12168v1`), under standard Lean axioms:

1. **Adaptive-radius state machine**: `IsTASolveStopped`, `taSolveStep`, and `taSolveSeq`
   initialized at `(0, 0)`, establishing radius nonnegativity, primal ball containment, residual
   monotonicity `‖b - A x_k‖ ≤ ‖b‖`, and radius monotonicity.
2. **Radius freeze, global termination, and minimum-norm lower bound**: radius stabilization and
   finite termination once `‖b‖^2 / ε' ≤ ρ_{k₀}` (`taSolveSeq_fst_eq_and_exists_stopped_of_div_le`)
   or `‖A⁺ b‖ ≤ ρ_{k₀}` when solvable (`taSolveSeq_fst_eq_and_exists_stopped_of_norm_pinv_le`),
   unconditional global termination with `ρ_k ≤ 2 (‖b‖^2 / ε')`
   (`exists_isTASolveStopped_taSolveSeq`), minimum-norm lower bound when no smaller approximate
   solution exists (`norm_pinv_le_taSolveSeq_fst_of_stopped`), and a `Fin 2` early-termination
   witness entering the `while` loop (`exists_taSolveSeq_stopped_fst_lt_norm_pinv`).

## Main declarations

- `Papers.arxiv_2304_12168.IsTASolveStopped`, `Papers.arxiv_2304_12168.taSolveStep`,
  `Papers.arxiv_2304_12168.taSolveSeq`,
  `Papers.arxiv_2304_12168.taSolveSeq_fst_nonneg`,
  `Papers.arxiv_2304_12168.norm_taSolveSeq_snd_le_fst`,
  `Papers.arxiv_2304_12168.norm_sub_taSolveSeq_snd_le_norm`,
  `Papers.arxiv_2304_12168.taSolveSeq_fst_mono`,
  `Papers.arxiv_2304_12168.taSolveSeq_fst_eq_and_exists_stopped_of_div_le`,
  `Papers.arxiv_2304_12168.taSolveSeq_fst_eq_and_exists_stopped_of_norm_pinv_le`,
  `Papers.arxiv_2304_12168.exists_isTASolveStopped_taSolveSeq`,
  `Papers.arxiv_2304_12168.norm_pinv_le_taSolveSeq_fst_of_stopped`,
  `Papers.arxiv_2304_12168.exists_taSolveSeq_stopped_fst_lt_norm_pinv`.

## Source correspondence

- `main.tex` (`arXiv:2304.12168v1`), Section 4.3 (`\label{2.2}`,
  Algorithm 3, Theorem 8 `\label{finalthm}`, Remark 5).

## Formalization notes

- **Section 4.3 (`\label{finalthm}`(i))**: Algorithm 3 may enter its `while` loop (`k = 0, 1`
  active) and stop at `k = 2` with `ρ_2 < ‖A.pinv.toEuclideanLin b‖` when a smaller approximate
  solution exists (`exists_taSolveSeq_stopped_fst_lt_norm_pinv`), and otherwise satisfies
  `‖A.pinv.toEuclideanLin b‖ ≤ ρ` (`norm_pinv_le_taSolveSeq_fst_of_stopped`).
-/

public section

namespace Papers.arxiv_2304_12168

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### Adaptive-radius Triangle Algorithm and global termination -/

section AdaptiveRadiusTA
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Stopping condition of the adaptive-radius Triangle Algorithm. -/
def IsTASolveStopped (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε ε' : ℝ)
    (x : EuclideanSpace ℝ n) : Prop :=
  IsApproxLinearSol A b ε x ∨ IsApproxNormalSol A b ε' x

/-- Definitional expansion of `IsTASolveStopped`. -/
theorem isTASolveStopped_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε ε' : ℝ)
    (x : EuclideanSpace ℝ n) :
    IsTASolveStopped A b ε ε' x ↔ IsApproxLinearSol A b ε x ∨ IsApproxNormalSol A b ε' x :=
  Iff.rfl

/-- Characterization of an active adaptive-radius iterate `¬ IsTASolveStopped A b ε ε' x`. -/
theorem not_isTASolveStopped_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε ε' : ℝ}
    {x : EuclideanSpace ℝ n} :
    ¬ IsTASolveStopped A b ε ε' x ↔
      ε < ‖A.toEuclideanLin x - b‖ ∧ ε' < ‖taSupportDir A b (A.toEuclideanLin x)‖ := by
  rw [isTASolveStopped_def, isApproxLinearSol_iff,
    isApproxNormalSol_iff_norm_leastSquaresResidual_le, ← taSupportDir_toEuclideanLin]
  push Not; rfl

/-- Single state transition `(ρ, x) ↦ (ρ', x')` of the adaptive-radius Triangle Algorithm. -/
noncomputable def taSolveStep (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε ε' : ℝ)
    (st : ℝ × EuclideanSpace ℝ n) : ℝ × EuclideanSpace ℝ n := by
  classical
  exact if IsTASolveStopped A b ε ε' st.2 then st
    else
      let b' := A.toEuclideanLin st.2
      let c := taSupportDir A b b'
      if ⟪b - b', b⟫_ℝ ≤ st.1 * ‖c‖ then
        let α := taStepAlpha b b' (taExtremePoint A st.1 b b')
        (st.1, (1 - α) • st.2 + α • taExtremePreimage A st.1 b b')
      else (max (2 * st.1) (⟪b - b', b⟫_ℝ / ‖c‖), st.2)

/-- `taSolveStep` fixes any state whose primal iterate satisfies `IsTASolveStopped`. -/
theorem taSolveStep_of_stopped {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε ε' : ℝ}
    {st : ℝ × EuclideanSpace ℝ n} (h : IsTASolveStopped A b ε ε' st.2) :
    taSolveStep A b ε ε' st = st := by classical simp [taSolveStep, h]

/-- Active primal-step reduction of `taSolveStep` to `taFixedStep` when the strict-pivot condition
holds. -/
theorem taSolveStep_of_le {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε ε' : ℝ}
    {st : ℝ × EuclideanSpace ℝ n} (h1 : ¬ IsTASolveStopped A b ε ε' st.2)
    (h2 : ⟪b - A.toEuclideanLin st.2, b⟫_ℝ ≤ st.1 * ‖taSupportDir A b (A.toEuclideanLin st.2)‖) :
    taSolveStep A b ε ε' st = (st.1, taFixedStep A b st.1 ε ε' st.2) := by
  classical
  have hnotf : ¬ IsTAFixedStopped A b st.1 ε ε' st.2 :=
    not_isTAFixedStopped_iff.mpr ⟨(not_isTASolveStopped_iff.mp h1).1,
      (not_isTASolveStopped_iff.mp h1).2, h2⟩
  rw [taFixedStep_of_not_stopped hnotf]; simp only [taSolveStep, h1, h2, ↓reduceIte]

/-- Radius-expansion step of `taSolveStep` when the strict-pivot condition fails. -/
theorem taSolveStep_of_gt {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε ε' : ℝ}
    {st : ℝ × EuclideanSpace ℝ n} (h1 : ¬ IsTASolveStopped A b ε ε' st.2)
    (h2 : st.1 * ‖taSupportDir A b (A.toEuclideanLin st.2)‖ < ⟪b - A.toEuclideanLin st.2, b⟫_ℝ) :
    taSolveStep A b ε ε' st =
      (max (2 * st.1) (⟪b - A.toEuclideanLin st.2, b⟫_ℝ /
        ‖taSupportDir A b (A.toEuclideanLin st.2)‖), st.2) := by
  classical
  have hnotle := not_le.mpr h2
  simp only [taSolveStep, h1, hnotle, ↓reduceIte]

/-- Iterated state sequence `(ρ_k, x_k)` of the adaptive-radius Triangle Algorithm from `(0, 0)`. -/
noncomputable def taSolveSeq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε ε' : ℝ) :
    ℕ → ℝ × EuclideanSpace ℝ n
  | 0 => (0, 0)
  | k + 1 => taSolveStep A b ε ε' (taSolveSeq A b ε ε' k)
/-- Initial adaptive-radius state `taSolveSeq A b ε ε' 0 = (0, 0)`. -/
@[simp, grind =]
theorem taSolveSeq_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε ε' : ℝ) :
    taSolveSeq A b ε ε' 0 = (0, 0) := by simp [taSolveSeq]
/-- One-step recurrence for `taSolveSeq`. -/
@[simp, grind =]
theorem taSolveSeq_succ (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε ε' : ℝ) (k : ℕ) :
    taSolveSeq A b ε ε' (k + 1) = taSolveStep A b ε ε' (taSolveSeq A b ε ε' k) := by
  simp [taSolveSeq]

private lemma taSolveSeq_invariants (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε ε' : ℝ)
    (k : ℕ) :
    0 ≤ (taSolveSeq A b ε ε' k).1 ∧ ‖(taSolveSeq A b ε ε' k).2‖ ≤ (taSolveSeq A b ε ε' k).1 ∧
      ‖b - A.toEuclideanLin (taSolveSeq A b ε ε' k).2‖ ≤ ‖b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hρ, hx, hres⟩ := ih; rw [taSolveSeq_succ]
    set st := taSolveSeq A b ε ε' k
    by_cases hs : IsTASolveStopped A b ε ε' st.2
    · rw [taSolveStep_of_stopped hs]; exact ⟨hρ, hx, hres⟩
    · by_cases hp : ⟪b - A.toEuclideanLin st.2, b⟫_ℝ ≤
          st.1 * ‖taSupportDir A b (A.toEuclideanLin st.2)‖
      · rw [taSolveStep_of_le hs hp]
        exact ⟨hρ, norm_taFixedStep_le hρ hx, (norm_sub_taFixedStep_le hρ).trans hres⟩
      · rw [taSolveStep_of_gt hs (not_le.mp hp)]
        have hle2 : st.1 ≤ max (2 * st.1)
            (⟪b - A.toEuclideanLin st.2, b⟫_ℝ / ‖taSupportDir A b (A.toEuclideanLin st.2)‖) :=
          le_max_of_le_left (by linarith)
        exact ⟨hρ.trans hle2, hx.trans hle2, hres⟩

/-- Nonnegativity `0 ≤ (taSolveSeq A b ε ε' k).1` of the adaptive radius. -/
theorem taSolveSeq_fst_nonneg (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε ε' : ℝ) (k : ℕ) :
    0 ≤ (taSolveSeq A b ε ε' k).1 := (taSolveSeq_invariants A b ε ε' k).1

/-- Primal ball invariant `‖(taSolveSeq A b ε ε' k).2‖ ≤ (taSolveSeq A b ε ε' k).1`. -/
theorem norm_taSolveSeq_snd_le_fst (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε ε' : ℝ)
    (k : ℕ) : ‖(taSolveSeq A b ε ε' k).2‖ ≤ (taSolveSeq A b ε ε' k).1 :=
  (taSolveSeq_invariants A b ε ε' k).2.1

/-- Residual norm bound `‖b - A (taSolveSeq A b ε ε' k).2‖ ≤ ‖b‖`. -/
theorem norm_sub_taSolveSeq_snd_le_norm (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε ε' : ℝ)
    (k : ℕ) : ‖b - A.toEuclideanLin (taSolveSeq A b ε ε' k).2‖ ≤ ‖b‖ :=
  (taSolveSeq_invariants A b ε ε' k).2.2

/-- Monotonicity of the adaptive radius sequence `(taSolveSeq A b ε ε' k).1`. -/
theorem taSolveSeq_fst_mono (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε ε' : ℝ) :
    Monotone (fun k ↦ (taSolveSeq A b ε ε' k).1) :=
  monotone_nat_of_le_succ fun k ↦ by
    have hρ := taSolveSeq_fst_nonneg A b ε ε' k; rw [taSolveSeq_succ]
    set st := taSolveSeq A b ε ε' k
    by_cases hs : IsTASolveStopped A b ε ε' st.2
    · rw [taSolveStep_of_stopped hs]
    · by_cases hp : ⟪b - A.toEuclideanLin st.2, b⟫_ℝ ≤
          st.1 * ‖taSupportDir A b (A.toEuclideanLin st.2)‖
      · rw [taSolveStep_of_le hs hp]
      · rw [taSolveStep_of_gt hs (not_le.mp hp)]; exact le_max_of_le_left (by linarith)

private lemma taSolveSeq_fst_const_of_inner_le {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε ε' : ℝ} {k₀ : ℕ}
    (hinner : ∀ k ≥ k₀, (taSolveSeq A b ε ε' k).1 = (taSolveSeq A b ε ε' k₀).1 →
      ¬ IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' k).2 →
      ⟪b - A.toEuclideanLin (taSolveSeq A b ε ε' k).2, b⟫_ℝ ≤
        (taSolveSeq A b ε ε' k).1 *
          ‖taSupportDir A b (A.toEuclideanLin (taSolveSeq A b ε ε' k).2)‖) :
    ∀ k ≥ k₀, (taSolveSeq A b ε ε' k).1 = (taSolveSeq A b ε ε' k₀).1 := by
  intro k hk; induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [taSolveSeq_succ]
    by_cases hs : IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' k).2
    · rw [taSolveStep_of_stopped hs, ih]
    · rw [taSolveStep_of_le hs (hinner k hk ih hs), ih]

private lemma not_witness_of_taSolveSeq_fst_eq {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε ε' : ℝ} {k : ℕ} (hε' : 0 ≤ ε') (hs : ¬ IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' k).2)
    (heq : (taSolveSeq A b ε ε' (k + 1)).1 = (taSolveSeq A b ε ε' k).1) :
    ⟪b - A.toEuclideanLin (taSolveSeq A b ε ε' k).2, b⟫_ℝ ≤
      (taSolveSeq A b ε ε' k).1 *
        ‖taSupportDir A b (A.toEuclideanLin (taSolveSeq A b ε ε' k).2)‖ := by
  by_contra hgt; push Not at hgt
  rw [taSolveSeq_succ, taSolveStep_of_gt hs hgt] at heq
  have hc_pos : 0 < ‖taSupportDir A b (A.toEuclideanLin (taSolveSeq A b ε ε' k).2)‖ :=
    lt_of_le_of_lt hε' (not_isTASolveStopped_iff.mp hs).2
  linarith [(lt_div_iff₀ hc_pos).mpr hgt, le_max_right (2 * (taSolveSeq A b ε ε' k).1)
    (⟪b - A.toEuclideanLin (taSolveSeq A b ε ε' k).2, b⟫_ℝ /
      ‖taSupportDir A b (A.toEuclideanLin (taSolveSeq A b ε ε' k).2)‖)]

open scoped Matrix.Norms.L2Operator in
private lemma exists_stopped_of_taSolveSeq_fst_const {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 ≤ ε') {k₀ : ℕ}
    (hconst : ∀ k ≥ k₀, (taSolveSeq A b ε ε' k).1 = (taSolveSeq A b ε ε' k₀).1) :
    ∃ k ≥ k₀, IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' k).2 ∧
      ‖(taSolveSeq A b ε ε' k).2‖ ≤ (taSolveSeq A b ε ε' k₀).1 := by
  set ρ₀ := (taSolveSeq A b ε ε' k₀).1
  have hshift : ∀ j, taSolveSeq A b ε ε' (k₀ + j) =
      (ρ₀, (taFixedStep A b ρ₀ ε ε')^[j] (taSolveSeq A b ε ε' k₀).2) := by
    intro j; induction j with
    | zero => simp [ρ₀]
    | succ j ih =>
      have hfst : (taSolveSeq A b ε ε' (k₀ + j + 1)).1 = (taSolveSeq A b ε ε' (k₀ + j)).1 :=
        (hconst _ (by omega)).trans (hconst _ (by omega)).symm
      rw [← Nat.add_assoc, taSolveSeq_succ, Function.iterate_succ_apply']
      by_cases hs : IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' (k₀ + j)).2
      · rw [taSolveStep_of_stopped hs, ih]
        have hs' : IsTASolveStopped A b ε ε'
            ((taFixedStep A b ρ₀ ε ε')^[j] (taSolveSeq A b ε ε' k₀).2) := by rwa [ih] at hs
        have hfs : IsTAFixedStopped A b ρ₀ ε ε'
            ((taFixedStep A b ρ₀ ε ε')^[j] (taSolveSeq A b ε ε' k₀).2) :=
          isTAFixedStopped_iff.mpr
            (((isTASolveStopped_def _ _ _ _ _).mp hs').elim Or.inl (Or.inr ∘ Or.inl))
        rw [taFixedStep_of_stopped hfs]
      · have hp := not_witness_of_taSolveSeq_fst_eq hε' hs hfst
        rw [taSolveStep_of_le hs hp, ih]
  set N := ⌊4 * ρ₀ ^ 2 * ‖A‖ ^ 2 / ε ^ 2⌋₊ + 1
  have hfix : IsTAFixedStopped A b ρ₀ ε ε'
      ((taFixedStep A b ρ₀ ε ε')^[N] (taSolveSeq A b ε ε' k₀).2) :=
    exists_iterate_taFixedStep_stopped (taSolveSeq_fst_nonneg A b ε ε' k₀) hε
      (norm_taSolveSeq_snd_le_fst A b ε ε' k₀)
  refine ⟨k₀ + N, Nat.le_add_right k₀ N, ?_,
    hconst _ (Nat.le_add_right k₀ N) ▸ norm_taSolveSeq_snd_le_fst A b ε ε' (k₀ + N)⟩
  by_contra hns
  have hp := not_witness_of_taSolveSeq_fst_eq hε' hns
    ((hconst _ (by omega)).trans (hconst _ (by omega)).symm)
  rw [hshift N] at hns hp
  rcases isTAFixedStopped_iff.mp hfix with hlin | hnorm | hwit
  · exact hns ((isTASolveStopped_def _ _ _ _ _).mpr (Or.inl hlin))
  · exact hns ((isTASolveStopped_def _ _ _ _ _).mpr (Or.inr hnorm))
  · exact hwit.not_ge hp

/-- Radius freeze and finite termination once `‖b‖ ^ 2 / ε' ≤ (taSolveSeq A b ε ε' k₀).1`. -/
theorem taSolveSeq_fst_eq_and_exists_stopped_of_div_le {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') {k₀ : ℕ}
    (hρ₀ : ‖b‖ ^ 2 / ε' ≤ (taSolveSeq A b ε ε' k₀).1) :
    (∀ k ≥ k₀, (taSolveSeq A b ε ε' k).1 = (taSolveSeq A b ε ε' k₀).1) ∧
      ∃ k ≥ k₀, IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' k).2 ∧
        ‖(taSolveSeq A b ε ε' k).2‖ ≤ (taSolveSeq A b ε ε' k₀).1 := by
  have hconst := taSolveSeq_fst_const_of_inner_le (A := A) (b := b) (ε := ε) (ε' := ε') (k₀ := k₀)
    fun k _ ih hs ↦ by
      calc ⟪b - A.toEuclideanLin (taSolveSeq A b ε ε' k).2, b⟫_ℝ
          ≤ ‖b - A.toEuclideanLin (taSolveSeq A b ε ε' k).2‖ * ‖b‖ := real_inner_le_norm _ _
        _ ≤ ‖b‖ * ‖b‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_taSolveSeq_snd_le_norm A b ε ε' k) (norm_nonneg _)
        _ = (‖b‖ ^ 2 / ε') * ε' := by rw [sq, div_mul_cancel₀ _ hε'.ne']
        _ ≤ (taSolveSeq A b ε ε' k).1 *
              ‖taSupportDir A b (A.toEuclideanLin (taSolveSeq A b ε ε' k).2)‖ :=
            mul_le_mul (ih ▸ hρ₀) (not_isTASolveStopped_iff.mp hs).2.le hε'.le
              (taSolveSeq_fst_nonneg A b ε ε' k)
  exact ⟨hconst, exists_stopped_of_taSolveSeq_fst_const hε hε'.le hconst⟩

/-- Solvable radius freeze and finite termination once `‖A.pinv.toEuclideanLin b‖ ≤ ρ_{k₀}`. -/
theorem taSolveSeq_fst_eq_and_exists_stopped_of_norm_pinv_le {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 ≤ ε')
    (hsol : ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x = b) {k₀ : ℕ}
    (hρ₀ : ‖A.pinv.toEuclideanLin b‖ ≤ (taSolveSeq A b ε ε' k₀).1) :
    (∀ k ≥ k₀, (taSolveSeq A b ε ε' k).1 = (taSolveSeq A b ε ε' k₀).1) ∧
      ∃ k ≥ k₀, IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' k).2 ∧
        ‖(taSolveSeq A b ε ε' k).2‖ ≤ (taSolveSeq A b ε ε' k₀).1 := by
  have hconst := taSolveSeq_fst_const_of_inner_le (A := A) (b := b) (ε := ε) (ε' := ε') (k₀ := k₀)
    fun k _ ih _ ↦ inner_sub_le_of_mem_ellipsoid
      ⟨A.pinv.toEuclideanLin b, ih ▸ hρ₀, toEuclideanLin_pinv_of_exists_eq hsol⟩
  exact ⟨hconst, exists_stopped_of_taSolveSeq_fst_const hε hε' hconst⟩

/-- Unconditional global termination and `2 * (‖b‖ ^ 2 / ε')` radius upper bound for
`taSolveSeq`. -/
theorem exists_isTASolveStopped_taSolveSeq {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    ∃ k : ℕ, IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' k).2 ∧
      (taSolveSeq A b ε ε' k).1 ≤ 2 * (‖b‖ ^ 2 / ε') := by
  have hub : ∀ k, (taSolveSeq A b ε ε' k).1 ≤ 2 * (‖b‖ ^ 2 / ε') := fun k ↦ by
    induction k with
    | zero => rw [taSolveSeq_zero]; positivity
    | succ k ih =>
      rw [taSolveSeq_succ]; set st := taSolveSeq A b ε ε' k
      by_cases hs : IsTASolveStopped A b ε ε' st.2
      · rw [taSolveStep_of_stopped hs]; exact ih
      · by_cases hp : ⟪b - A.toEuclideanLin st.2, b⟫_ℝ ≤
            st.1 * ‖taSupportDir A b (A.toEuclideanLin st.2)‖
        · rw [taSolveStep_of_le hs hp]; exact ih
        · rw [taSolveStep_of_gt hs (not_le.mp hp)]
          have hc_gt := (not_isTASolveStopped_iff.mp hs).2
          have hnum : ⟪b - A.toEuclideanLin st.2, b⟫_ℝ ≤ ‖b‖ ^ 2 :=
            (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
              (norm_sub_taSolveSeq_snd_le_norm A b ε ε' k) (norm_nonneg _)).trans_eq (sq _).symm)
          have hdiv : ⟪b - A.toEuclideanLin st.2, b⟫_ℝ /
              ‖taSupportDir A b (A.toEuclideanLin st.2)‖ ≤ ‖b‖ ^ 2 / ε' :=
            (div_le_div_iff₀ (hε'.trans hc_gt) hε').mpr
              ((mul_le_mul_of_nonneg_right hnum hε'.le).trans
                (mul_le_mul_of_nonneg_left hc_gt.le (sq_nonneg _)))
          have hρ_lt : st.1 < ‖b‖ ^ 2 / ε' := by
            by_contra hge; push Not at hge
            exact hp ((div_le_iff₀ (hε'.trans hc_gt)).mp (hdiv.trans hge))
          exact max_le (by linarith) (by linarith [div_nonneg (sq_nonneg ‖b‖) hε'.le])
  by_contra hnone
  have h0 : ¬ IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' 0).2 := fun hs ↦ hnone ⟨0, hs, hub 0⟩
  have hb_ne : b ≠ 0 := fun h ↦ h0 (Or.inl (by
    rw [isApproxLinearSol_iff, taSolveSeq_zero, map_zero, h, sub_self, norm_zero]; exact hε.le))
  have hc0_gt : ε' < ‖Aᵀ.toEuclideanLin b‖ := by simpa using (not_isTASolveStopped_iff.mp h0).2
  have hρ1_pos : 0 < (taSolveSeq A b ε ε' 1).1 := by
    have hgt0 : (taSolveSeq A b ε ε' 0).1 *
        ‖taSupportDir A b (A.toEuclideanLin (taSolveSeq A b ε ε' 0).2)‖ <
        ⟪b - A.toEuclideanLin (taSolveSeq A b ε ε' 0).2, b⟫_ℝ := by
      simpa [real_inner_self_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.mpr hb_ne)
    rw [taSolveSeq_succ, taSolveStep_of_gt h0 hgt0]
    simp only [taSolveSeq_zero, map_zero, sub_zero, taSupportDir_zero_right,
      real_inner_self_eq_norm_sq]
    exact lt_of_lt_of_le (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hb_ne)) (hε'.trans hc0_gt))
      (le_max_right _ _)
  have hexp : ∀ k ≥ 1, ∃ k' > k, 2 * (taSolveSeq A b ε ε' k).1 ≤ (taSolveSeq A b ε ε' k').1 := by
    intro k hk; by_contra hno_exp; push Not at hno_exp
    have hconst : ∀ m ≥ k, (taSolveSeq A b ε ε' m).1 = (taSolveSeq A b ε ε' k).1 := by
      intro m hm; induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        have hle : (taSolveSeq A b ε ε' m).1 ≤ (taSolveSeq A b ε ε' (m + 1)).1 :=
          taSolveSeq_fst_mono A b ε ε' (Nat.le_succ m)
        by_contra hne
        have hlt : (taSolveSeq A b ε ε' m).1 < (taSolveSeq A b ε ε' (m + 1)).1 :=
          lt_of_le_of_ne hle (fun he ↦ hne (he.symm.trans ih))
        have h2 : 2 * (taSolveSeq A b ε ε' m).1 ≤ (taSolveSeq A b ε ε' (m + 1)).1 := by
          rw [taSolveSeq_succ] at hlt ⊢; set st := taSolveSeq A b ε ε' m
          by_cases hs : IsTASolveStopped A b ε ε' st.2
          · rw [taSolveStep_of_stopped hs] at hlt; exact absurd hlt (lt_irrefl _)
          · by_cases hp : ⟪b - A.toEuclideanLin st.2, b⟫_ℝ ≤
                st.1 * ‖taSupportDir A b (A.toEuclideanLin st.2)‖
            · rw [taSolveStep_of_le hs hp] at hlt; exact absurd hlt (lt_irrefl _)
            · rw [taSolveStep_of_gt hs (not_le.mp hp)]; exact le_max_left _ _
        linarith [hno_exp (m + 1) (Nat.lt_succ_of_le hm),
          hρ1_pos.trans_le (taSolveSeq_fst_mono A b ε ε' hk)]
    obtain ⟨m, _, hm, _⟩ := exists_stopped_of_taSolveSeq_fst_const hε hε'.le hconst
    exact hnone ⟨m, hm, hub m⟩
  have hpow : ∀ t : ℕ, ∃ k ≥ 1, 2 ^ t * (taSolveSeq A b ε ε' 1).1 ≤ (taSolveSeq A b ε ε' k).1 := by
    intro t; induction t with
    | zero => exact ⟨1, le_rfl, by simp⟩
    | succ t ih =>
      obtain ⟨k, hk, hle⟩ := ih; obtain ⟨k', hk', hexp'⟩ := hexp k hk
      exact ⟨k', hk.trans hk'.le, by
        calc 2 ^ (t + 1) * (taSolveSeq A b ε ε' 1).1 = 2 * (2 ^ t * (taSolveSeq A b ε ε' 1).1) := by
              ring
          _ ≤ 2 * (taSolveSeq A b ε ε' k).1 := mul_le_mul_of_nonneg_left hle zero_le_two
          _ ≤ (taSolveSeq A b ε ε' k').1 := hexp'⟩
  set T := ⌊2 * (‖b‖ ^ 2 / ε') / (taSolveSeq A b ε ε' 1).1⌋₊ + 1
  obtain ⟨k, _, hbig⟩ := hpow T
  have hltT : 2 * (‖b‖ ^ 2 / ε') / (taSolveSeq A b ε ε' 1).1 < (T : ℝ) := by
    rw [show (T : ℝ) = (⌊2 * (‖b‖ ^ 2 / ε') / (taSolveSeq A b ε ε' 1).1⌋₊ : ℝ) + 1 by
      simp [T]]
    exact Nat.lt_floor_add_one _
  have hlin_pow : (T : ℝ) ≤ (2 : ℝ) ^ T := by exact_mod_cast Nat.lt_two_pow_self.le
  have hgt_ub : 2 * (‖b‖ ^ 2 / ε') < (taSolveSeq A b ε ε' k).1 := by
    calc 2 * (‖b‖ ^ 2 / ε')
        = (2 * (‖b‖ ^ 2 / ε') / (taSolveSeq A b ε ε' 1).1) * (taSolveSeq A b ε ε' 1).1 :=
          (div_mul_cancel₀ _ hρ1_pos.ne').symm
      _ < (T : ℝ) * (taSolveSeq A b ε ε' 1).1 := mul_lt_mul_of_pos_right hltT hρ1_pos
      _ ≤ (2 : ℝ) ^ T * (taSolveSeq A b ε ε' 1).1 := mul_le_mul_of_nonneg_right hlin_pow hρ1_pos.le
      _ ≤ (taSolveSeq A b ε ε' k).1 := hbig
  exact hgt_ub.not_ge (hub k)

/-- Minimum-norm radius lower bound at termination of `taSolveSeq`. -/
theorem norm_pinv_le_taSolveSeq_fst_of_stopped {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ε ε' : ℝ} {k : ℕ} (hstop : IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' k).2)
    (hmin : ∀ x : EuclideanSpace ℝ n,
      ‖x‖ < ‖A.pinv.toEuclideanLin b‖ → ¬ IsTASolveStopped A b ε ε' x) :
    ‖A.pinv.toEuclideanLin b‖ ≤ (taSolveSeq A b ε ε' k).1 :=
  (not_lt.mp fun hlt ↦ hmin _ hlt hstop).trans (norm_taSolveSeq_snd_le_fst A b ε ε' k)

private lemma norm_sq_toLp_fin_two (u v : ℝ) :
    ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_toLp_fin_two (u₁ v₁ u₂ v₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![u₁, v₁] : EuclideanSpace ℝ (Fin 2)),
      (WithLp.toLp 2 ![u₂, v₂] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = u₁ * u₂ + v₁ * v₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma smul_toLp_fin_two (c u v : ℝ) :
    c • (WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![c * u, c * v] :=
  WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp)

private lemma diagonal_toEuclideanLin_fin_two (d₀ d₁ u v : ℝ) :
    (diagonal ![d₀, d₁]).toEuclideanLin (WithLp.toLp 2 ![u, v]) =
      WithLp.toLp 2 ![d₀ * u, d₁ * v] :=
  WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [toLpLin_apply, mulVec_diagonal])

/-- Early termination witness on `Fin 2` with genuine `while`-loop entry: `taSolveSeq` is active
at `k = 0` (`ρ₀ = 0`, `x₀ = 0`) and `k = 1` (`ρ₁ = (1 / 2) / ‖Aᵀ b‖ = 10 / √101`, `x₁ = 0`), then
takes a primal step and stops at `k = 2` with
`(taSolveSeq A b ε ε' 2).1 < ‖A.pinv.toEuclideanLin b‖`. -/
theorem exists_taSolveSeq_stopped_fst_lt_norm_pinv :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)) (ε ε' : ℝ),
      A.PosDef ∧ b ≠ 0 ∧ ε ∈ Set.Ioo 0 1 ∧ ε' ∈ Set.Ioo 0 1 ∧
        ¬ IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' 0).2 ∧
        ¬ IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' 1).2 ∧
        ∃ k ≥ 1, IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' k).2 ∧
          (taSolveSeq A b ε ε' k).1 < ‖A.pinv.toEuclideanLin b‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1 / 10]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let ε : ℝ := 3 / 5
  let ε' : ℝ := 2 / 5
  have hPD : A.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hb_sq : ‖b‖ ^ 2 = 1 / 2 := by rw [norm_sq_toLp_fin_two]; norm_num
  have hb_ne : b ≠ 0 := fun h ↦ by rw [h, norm_zero] at hb_sq; norm_num at hb_sq
  have hATb : Aᵀ.toEuclideanLin b = WithLp.toLp 2 ![1 / 2, 1 / 20] := by
    rw [diagonal_transpose]
    simpa only [one_mul, show (1 / 10 : ℝ) * (1 / 2) = 1 / 20 by norm_num] using
      diagonal_toEuclideanLin_fin_two 1 (1 / 10) (1 / 2) (1 / 2)
  set c₀ := taSupportDir A b 0
  have hc₀_eq : c₀ = WithLp.toLp 2 ![1 / 2, 1 / 20] := by
    rw [show c₀ = Aᵀ.toEuclideanLin b from taSupportDir_zero_right A b, hATb]
  have hc₀_sq : ‖c₀‖ ^ 2 = 101 / 400 := by rw [hc₀_eq, norm_sq_toLp_fin_two]; norm_num
  have hc₀_half : 1 / 2 < ‖c₀‖ := by nlinarith [norm_nonneg c₀]
  have hc₀_pos : 0 < ‖c₀‖ := by linarith
  have hε_lt : ε < ‖A.toEuclideanLin 0 - b‖ := by
    rw [map_zero, zero_sub, norm_neg]; dsimp [ε]; nlinarith [norm_nonneg b]
  have hε'_lt : ε' < ‖taSupportDir A b (A.toEuclideanLin 0)‖ := by
    rw [map_zero]; dsimp [ε']; linarith
  have hnot0 : ¬ IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' 0).2 := by
    rw [taSolveSeq_zero]
    exact not_isTASolveStopped_iff.mpr ⟨hε_lt, hε'_lt⟩
  have hgt0 : (taSolveSeq A b ε ε' 0).1 *
      ‖taSupportDir A b (A.toEuclideanLin (taSolveSeq A b ε ε' 0).2)‖ <
      ⟪b - A.toEuclideanLin (taSolveSeq A b ε ε' 0).2, b⟫_ℝ := by
    rw [taSolveSeq_zero, map_zero, zero_mul, sub_zero, real_inner_self_eq_norm_sq, hb_sq]
    norm_num
  set ρ₁ : ℝ := (1 / 2) / ‖c₀‖
  have hseq1 : taSolveSeq A b ε ε' 1 = (ρ₁, 0) := by
    rw [taSolveSeq_succ, taSolveStep_of_gt hnot0 hgt0, taSolveSeq_zero]
    simp only [mul_zero, map_zero, sub_zero, real_inner_self_eq_norm_sq, hb_sq]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) / ‖c₀‖ := by positivity
    rw [max_eq_right hnonneg]
  have hnot1 : ¬ IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' 1).2 := by
    rw [hseq1]
    exact not_isTASolveStopped_iff.mpr ⟨hε_lt, hε'_lt⟩
  have hpiv_zero : ⟪b - A.toEuclideanLin 0, b⟫_ℝ ≤
      ρ₁ * ‖taSupportDir A b (A.toEuclideanLin 0)‖ := by
    rw [map_zero, sub_zero, real_inner_self_eq_norm_sq, hb_sq]
    change (1 / 2 : ℝ) ≤ ((1 / 2) / ‖c₀‖) * ‖c₀‖
    rw [div_mul_cancel₀ _ hc₀_pos.ne']
  have hpiv1 : ⟪b - A.toEuclideanLin (taSolveSeq A b ε ε' 1).2, b⟫_ℝ ≤
      (taSolveSeq A b ε ε' 1).1 *
        ‖taSupportDir A b (A.toEuclideanLin (taSolveSeq A b ε ε' 1).2)‖ := by
    rw [hseq1]; exact hpiv_zero
  have hseq2 : taSolveSeq A b ε ε' 2 = (ρ₁, taFixedStep A b ρ₁ ε ε' 0) := by
    rw [taSolveSeq_succ, taSolveStep_of_le hnot1 hpiv1, hseq1]
  have hnotf1 : ¬ IsTAFixedStopped A b ρ₁ ε ε' 0 :=
    not_isTAFixedStopped_iff.mpr ⟨hε_lt, hε'_lt, hpiv_zero⟩
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![100 / 101, 1 / 101]
  have hv₁_eq : taExtremePoint A ρ₁ b (A.toEuclideanLin 0) = v₁ := by
    rw [map_zero, taExtremePoint_def]
    change (ρ₁ / ‖c₀‖) • A.toEuclideanLin c₀ = v₁
    have hscale : ρ₁ / ‖c₀‖ = 200 / 101 := by
      dsimp [ρ₁]; rw [div_div, ← sq, hc₀_sq]; norm_num
    have hAc₀ : A.toEuclideanLin c₀ = WithLp.toLp 2 ![1 / 2, 1 / 200] := by
      rw [hc₀_eq]
      simpa only [one_mul, show (1 / 10 : ℝ) * (1 / 20) = 1 / 200 by norm_num] using
        diagonal_toEuclideanLin_fin_two 1 (1 / 10) (1 / 2) (1 / 20)
    rw [hscale, hAc₀, smul_toLp_fin_two]
    norm_num [v₁]
  have hv₁_sq : ‖v₁‖ ^ 2 = 10001 / 10201 := by rw [norm_sq_toLp_fin_two]; norm_num
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv₁_sq; norm_num at hv₁_sq
  have hbv₁ : ⟪b, v₁⟫_ℝ = 1 / 2 := by rw [inner_toLp_fin_two]; norm_num
  have hres2_sq : ‖A.toEuclideanLin (taFixedStep A b ρ₁ ε ε' 0) - b‖ ^ 2 = 9801 / 40004 := by
    rw [norm_sub_rev, toEuclideanLin_taFixedStep_of_not_stopped hnotf1, hv₁_eq, map_zero,
      norm_sub_taNextIterate_sq_of_ne hv₁_ne]
    simp only [sub_zero, hb_sq, hbv₁, hv₁_sq]
    norm_num
  have hstop2 : IsTASolveStopped A b ε ε' (taSolveSeq A b ε ε' 2).2 := by
    rw [hseq2, isTASolveStopped_def]
    refine Or.inl (isApproxLinearSol_iff.mpr ?_)
    dsimp [ε]
    nlinarith [norm_nonneg (A.toEuclideanLin (taFixedStep A b ρ₁ ε ε' 0) - b)]
  have hprod : A * diagonal ![1, 10] = 1 ∧ diagonal ![1, 10] * A = 1 :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [A]⟩
  have hpinvA : A.pinv = diagonal ![1, 10] := pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨by rw [hprod.1, one_mul], by rw [hprod.2, one_mul],
     by rw [hprod.1]; exact isHermitian_one, by rw [hprod.2]; exact isHermitian_one⟩
  have hpinvb_sq : ‖A.pinv.toEuclideanLin b‖ ^ 2 = 101 / 4 := by
    rw [hpinvA]
    have hpb : (diagonal ![1, 10]).toEuclideanLin b = WithLp.toLp 2 ![1 / 2, 5] := by
      simpa only [one_mul, show (10 : ℝ) * (1 / 2) = 5 by norm_num] using
        diagonal_toEuclideanLin_fin_two 1 10 (1 / 2) (1 / 2)
    rw [hpb, norm_sq_toLp_fin_two]; norm_num
  have hρ₁_lt_one : ρ₁ < 1 := (div_lt_one hc₀_pos).mpr hc₀_half
  have hone_lt_pinv : 1 < ‖A.pinv.toEuclideanLin b‖ := by
    nlinarith [norm_nonneg (A.pinv.toEuclideanLin b)]
  refine ⟨A, b, ε, ε', hPD, hb_ne, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    hnot0, hnot1, 2, by norm_num, hstop2, ?_⟩
  rw [hseq2]
  exact hρ₁_lt_one.trans hone_lt_pinv
end AdaptiveRadiusTA

end Papers.arxiv_2304_12168
