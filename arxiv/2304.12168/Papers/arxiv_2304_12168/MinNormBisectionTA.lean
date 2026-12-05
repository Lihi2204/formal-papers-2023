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
public import Papers.arxiv_2304_12168.MinNormBounds

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Minimum-Norm Bisection Triangle Algorithm

Formalization of Section 4.4 of Chun Lau and Bahman Kalantari, *"On the Performance of a Novel
Class of Linear System Solvers and Comparison with State-of-The-Art Algorithms"*
(`arXiv:2304.12168v1`), under standard Lean axioms:

1. **Outer bisection over fixed-ellipsoid inner runs**: `taInnerLoop`, `IsTAMinNormStopped`,
   `taMinNormStep`, and `taMinNormSeq` initialized from an `ε`-approximate linear solution `x_ε`.
2. **Bisection contraction and output certification**: gap halving
   `ρ̄_k - ρ̲_k ≤ ‖x_ε‖ / 2^k` (`taMinNormSeq_gap_le_div_two_pow`), `O(ln(‖x_ε‖ / ε))` outer
   termination (`isTAMinNormStopped_taMinNormSeq_of_div_two_pow_le`), output certification yielding
   either an exact normal-equation least-squares solution or, when `ε < ‖b‖`, an
   `IsApproxMinNormSol` (`taMinNormSeq_normal_eq_or_isApproxMinNormSol`), and `Fin 2` witnesses for
   fixed-midpoint stagnation (`exists_fixed_midpoint_gap_gt_eps`) and the `0 < ‖b‖ ≤ ε` boundary
   (`exists_taMinNormSeq_zero_not_isApproxMinNormSol`).

## Main declarations

- `Papers.arxiv_2304_12168.IsTAMinNormStopped`, `Papers.arxiv_2304_12168.taInnerLoop`,
  `Papers.arxiv_2304_12168.taMinNormStep`, `Papers.arxiv_2304_12168.taMinNormSeq`,
  `Papers.arxiv_2304_12168.taMinNormSeq_gap_le_div_two_pow`,
  `Papers.arxiv_2304_12168.isTAMinNormStopped_taMinNormSeq_of_div_two_pow_le`,
  `Papers.arxiv_2304_12168.taMinNormSeq_normal_eq_or_isApproxMinNormSol`,
  `Papers.arxiv_2304_12168.exists_fixed_midpoint_gap_gt_eps`,
  `Papers.arxiv_2304_12168.exists_taMinNormSeq_zero_not_isApproxMinNormSol`.

## Source correspondence

- `main.tex` (`arXiv:2304.12168v1`), Section 4.4 (`\label{sec2.3}`,
  Algorithm 4 `\label{2.5}`, Theorem 9 at lines 812–814, Figure 4 `\label{minnormx}`).

## Formalization notes

- **Section 4.4 (`\label{2.5}`, line 795)**: `ρ = (ρ̄ + ρ̲) / 2` must be updated inside the outer
  `while` loop (`taMinNormStep`); fixing `ρ = ‖x_ε‖ / 2` before the loop leaves `ρ̄ - ρ̲ > ε`
  invariant (`exists_fixed_midpoint_gap_gt_eps`).
- **Section 4.4 (Theorem 9, lines 812–814)**: Certifying `IsApproxMinNormSol A b ε` when no `c = 0`
  normal-equation solution is encountered requires `ε < ‖b‖`: for `0 < ‖b‖ ≤ ε < 1`, `x_ε = 0`
  satisfies `IsApproxLinearSol A b ε x_ε` and `taMinNormSeq` stops at `k = 0` with iterate `0` and
  `cZeroSol = none`, yet `0` neither solves `(Aᵀ * A) x = Aᵀ b` nor satisfies
  `IsApproxMinNormSol A b ε 0` (`exists_taMinNormSeq_zero_not_isApproxMinNormSol`).
-/

public section

namespace Papers.arxiv_2304_12168

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### Minimum-norm bisection Triangle Algorithm -/

section MinNormStopped
variable {n : Type*}

/-- Outer bisection termination condition `(ρ̄ - ρ̲ ≤ ε) ∨ cZeroSol.isSome`. -/
def IsTAMinNormStopped (ε : ℝ)
    (st : ℝ × ℝ × EuclideanSpace ℝ n × EuclideanSpace ℝ n × Option (EuclideanSpace ℝ n)) : Prop :=
  st.2.1 - st.1 ≤ ε ∨ st.2.2.2.2.isSome

/-- Definitional expansion of `IsTAMinNormStopped`. -/
theorem isTAMinNormStopped_def (ε : ℝ)
    (st : ℝ × ℝ × EuclideanSpace ℝ n × EuclideanSpace ℝ n × Option (EuclideanSpace ℝ n)) :
    IsTAMinNormStopped ε st ↔ st.2.1 - st.1 ≤ ε ∨ st.2.2.2.2.isSome := Iff.rfl
end MinNormStopped

section MinNormBisectionTA
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- Bounded inner fixed-ellipsoid Triangle Algorithm run (`ε' = 0`) from `x₀`. -/
noncomputable def taInnerLoop (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε : ℝ)
    (x₀ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  (taFixedStep A b ρ ε 0)^[⌊4 * ρ ^ 2 * ‖A‖ ^ 2 / ε ^ 2⌋₊ + 1] x₀

open scoped Matrix.Norms.L2Operator in
/-- Definitional expansion of `taInnerLoop`. -/
theorem taInnerLoop_apply (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε : ℝ)
    (x₀ : EuclideanSpace ℝ n) :
    taInnerLoop A b ρ ε x₀ =
      (taFixedStep A b ρ ε 0)^[⌊4 * ρ ^ 2 * ‖A‖ ^ 2 / ε ^ 2⌋₊ + 1] x₀ := by
  rw [taInnerLoop]

/-- Single outer bisection iteration updating `(ρ̲, ρ̄, x_best, x_wit, cZeroSol)`. -/
noncomputable def taMinNormStep (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε : ℝ)
    (st : ℝ × ℝ × EuclideanSpace ℝ n × EuclideanSpace ℝ n × Option (EuclideanSpace ℝ n)) :
    ℝ × ℝ × EuclideanSpace ℝ n × EuclideanSpace ℝ n × Option (EuclideanSpace ℝ n) := by
  classical
  exact if IsTAMinNormStopped ε st then st
    else
      let ρ := (st.1 + st.2.1) / 2
      let x' := taInnerLoop A b ρ ε st.2.2.2.1
      let b' := A.toEuclideanLin x'
      let c := taSupportDir A b b'
      if c = 0 then (st.1, st.2.1, st.2.2.1, st.2.2.2.1, some x')
      else if ‖b - b'‖ ≤ ε then (st.1, ‖x'‖, x', st.2.2.2.1, none)
      else (⟪b - b', b⟫_ℝ / ‖c‖, st.2.1, st.2.2.1, x', none)

/-- `taMinNormStep` fixes any outer state satisfying `IsTAMinNormStopped`. -/
theorem taMinNormStep_of_stopped {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {st : ℝ × ℝ × EuclideanSpace ℝ n × EuclideanSpace ℝ n × Option (EuclideanSpace ℝ n)}
    (h : IsTAMinNormStopped ε st) : taMinNormStep A b ε st = st := by
  classical simp [taMinNormStep, h]

/-- Active outer bisection step formula when `¬ IsTAMinNormStopped ε st`. -/
theorem taMinNormStep_of_not_stopped {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {st : ℝ × ℝ × EuclideanSpace ℝ n × EuclideanSpace ℝ n × Option (EuclideanSpace ℝ n)}
    (h : ¬ IsTAMinNormStopped ε st) :
    taMinNormStep A b ε st =
      let ρ := (st.1 + st.2.1) / 2
      let x' := taInnerLoop A b ρ ε st.2.2.2.1
      let b' := A.toEuclideanLin x'
      let c := taSupportDir A b b'
      if c = 0 then (st.1, st.2.1, st.2.2.1, st.2.2.2.1, some x')
      else if ‖b - b'‖ ≤ ε then (st.1, ‖x'‖, x', st.2.2.2.1, none)
      else (⟪b - b', b⟫_ℝ / ‖c‖, st.2.1, st.2.2.1, x', none) := by
  classical simp [taMinNormStep, h]

/-- Iterated outer bisection sequence initialized at `(0, ‖x_ε‖, x_ε, 0, none)`. -/
noncomputable def taMinNormSeq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε : ℝ)
    (x_ε : EuclideanSpace ℝ n) :
    ℕ → ℝ × ℝ × EuclideanSpace ℝ n × EuclideanSpace ℝ n × Option (EuclideanSpace ℝ n)
  | 0 => (0, ‖x_ε‖, x_ε, 0, none)
  | k + 1 => taMinNormStep A b ε (taMinNormSeq A b ε x_ε k)
/-- Initial outer bisection state `taMinNormSeq A b ε x_ε 0 = (0, ‖x_ε‖, x_ε, 0, none)`. -/
@[simp, grind =]
theorem taMinNormSeq_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε : ℝ)
    (x_ε : EuclideanSpace ℝ n) :
    taMinNormSeq A b ε x_ε 0 = (0, ‖x_ε‖, x_ε, 0, none) := by simp [taMinNormSeq]
/-- One-step recurrence for `taMinNormSeq`. -/
@[simp, grind =]
theorem taMinNormSeq_succ (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ε : ℝ)
    (x_ε : EuclideanSpace ℝ n) (k : ℕ) :
    taMinNormSeq A b ε x_ε (k + 1) = taMinNormStep A b ε (taMinNormSeq A b ε x_ε k) := by
  simp [taMinNormSeq]

private lemma taMinNormSeq_invariants {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x_ε : EuclideanSpace ℝ n} (hε : 0 < ε) (hxε : IsApproxLinearSol A b ε x_ε) (k : ℕ) :
    let st := taMinNormSeq A b ε x_ε k
    0 ≤ st.1 ∧ ‖st.2.2.2.1‖ ≤ st.1 ∧ IsApproxLinearSol A b ε st.2.2.1 ∧
      ‖st.2.2.1‖ ≤ st.2.1 ∧ (st.1 = 0 ∨ (0 < st.1 ∧ b ∉ openEllipsoid A st.1)) ∧
      (∀ x_n, st.2.2.2.2 = some x_n →
        (Aᵀ * A).toEuclideanLin x_n = Aᵀ.toEuclideanLin b ∧ A.IsLeastSquaresSol b x_n) ∧
      ((∀ j < k, ¬ IsTAMinNormStopped ε (taMinNormSeq A b ε x_ε j)) →
        st.2.2.2.2 = none → st.2.1 - st.1 ≤ ‖x_ε‖ / 2 ^ k) := by
  induction k with
  | zero =>
    rw [taMinNormSeq_zero]; dsimp only
    refine ⟨le_rfl, by simp, hxε, le_rfl, Or.inl rfl, (fun _ h ↦ nomatch h), fun _ _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨hρl, hxw, hbest, hxb, hwit_or, hcz, hgap⟩ := ih
    rw [taMinNormSeq_succ]; set st := taMinNormSeq A b ε x_ε k
    by_cases hstop : IsTAMinNormStopped ε st
    · rw [taMinNormStep_of_stopped hstop]
      exact ⟨hρl, hxw, hbest, hxb, hwit_or, hcz,
        fun hact _ ↦ absurd hstop (hact k (Nat.lt_succ_self k))⟩
    · rw [taMinNormStep_of_not_stopped hstop]; dsimp only
      have hnot_gap : ε < st.2.1 - st.1 := by
        dsimp [IsTAMinNormStopped] at hstop; push Not at hstop; exact hstop.1
      have hst_none : st.2.2.2.2 = none := by
        dsimp [IsTAMinNormStopped] at hstop; push Not at hstop
        exact Option.not_isSome_iff_eq_none.mp hstop.2
      set ρ := (st.1 + st.2.1) / 2
      have hρ_gt : st.1 < ρ := by dsimp [ρ]; linarith
      have hρ_pos : 0 < ρ := hρl.trans_lt hρ_gt
      set x' := taInnerLoop A b ρ ε st.2.2.2.1
      have hx'_le : ‖x'‖ ≤ ρ := norm_iterate_taFixedStep_le hρ_pos.le (hxw.trans hρ_gt.le) _
      have hx'_stop : IsTAFixedStopped A b ρ ε 0 x' :=
        exists_iterate_taFixedStep_stopped hρ_pos.le hε (hxw.trans hρ_gt.le)
      by_cases hc0 : taSupportDir A b (A.toEuclideanLin x') = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc0)]; dsimp only
        refine ⟨hρl, hxw, hbest, hxb, hwit_or, fun x_n hsome ↦ ?_, fun _ hnone ↦ nomatch hnone⟩
        cases hsome; exact isLeastSquaresSol_of_taSupportDir_eq_zero rfl hc0
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc0)]
        by_cases hres : ‖b - A.toEuclideanLin x'‖ ≤ ε
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hres)]; dsimp only
          have hlin' : IsApproxLinearSol A b ε x' := by rwa [isApproxLinearSol_iff, norm_sub_rev]
          refine ⟨hρl, hxw, hlin', le_rfl, hwit_or, (fun _ h ↦ nomatch h), fun hact _ ↦ ?_⟩
          have hg := hgap (fun j hj ↦ hact j (Nat.lt_succ_of_lt hj)) hst_none
          calc ‖x'‖ - st.1 ≤ ρ - st.1 := sub_le_sub_right hx'_le _
            _ = (st.2.1 - st.1) / 2 := by dsimp [ρ]; ring
            _ ≤ (‖x_ε‖ / 2 ^ k) / 2 := div_le_div_of_nonneg_right hg zero_le_two
            _ = ‖x_ε‖ / 2 ^ (k + 1) := by rw [pow_succ', div_div]; ring_nf
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hres)]; dsimp only
          have hwit_lt : ρ * ‖taSupportDir A b (A.toEuclideanLin x')‖ <
              ⟪b - A.toEuclideanLin x', b⟫_ℝ := by
            rcases isTAFixedStopped_iff.mp hx'_stop with h | h | h
            · exact absurd (by rwa [isApproxLinearSol_iff, norm_sub_rev] at h) hres
            · rw [isApproxNormalSol_iff_norm_leastSquaresResidual_le,
                ← taSupportDir_toEuclideanLin, norm_le_zero_iff] at h
              exact absurd h hc0
            · exact h
          have hρ_new_gt : ρ < ⟪b - A.toEuclideanLin x', b⟫_ℝ /
              ‖taSupportDir A b (A.toEuclideanLin x')‖ :=
            (lt_div_iff₀ (norm_pos_iff.mpr hc0)).mpr hwit_lt
          have hρ_new_pos := hρ_pos.trans hρ_new_gt
          refine ⟨hρ_new_pos.le, hx'_le.trans hρ_new_gt.le, hbest, hxb,
            Or.inr ⟨hρ_new_pos, not_mem_openEllipsoid_div_norm_taSupportDir hc0⟩,
            (fun _ h ↦ nomatch h), fun hact _ ↦ ?_⟩
          have hg := hgap (fun j hj ↦ hact j (Nat.lt_succ_of_lt hj)) hst_none
          calc st.2.1 - ⟪b - A.toEuclideanLin x', b⟫_ℝ / ‖taSupportDir A b (A.toEuclideanLin x')‖
              ≤ st.2.1 - ρ := sub_le_sub_left hρ_new_gt.le _
            _ = (st.2.1 - st.1) / 2 := by dsimp [ρ]; ring
            _ ≤ (‖x_ε‖ / 2 ^ k) / 2 := div_le_div_of_nonneg_right hg zero_le_two
            _ = ‖x_ε‖ / 2 ^ (k + 1) := by rw [pow_succ', div_div]; ring_nf

/-- Bisection gap bound `(ρ̄_k - ρ̲_k) ≤ ‖x_ε‖ / 2 ^ k` while no prior step stopped and no
normal-equation solution was returned at step `k`. -/
theorem taMinNormSeq_gap_le_div_two_pow {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ε : ℝ}
    {x_ε : EuclideanSpace ℝ n} (hε : 0 < ε) (hxε : IsApproxLinearSol A b ε x_ε) {k : ℕ}
    (hact : ∀ j < k, ¬ IsTAMinNormStopped ε (taMinNormSeq A b ε x_ε j))
    (hnone : (taMinNormSeq A b ε x_ε k).2.2.2.2 = none) :
    (taMinNormSeq A b ε x_ε k).2.1 - (taMinNormSeq A b ε x_ε k).1 ≤ ‖x_ε‖ / 2 ^ k :=
  (taMinNormSeq_invariants hε hxε k).2.2.2.2.2.2 hact hnone

/-- Outer termination of `taMinNormSeq` within `k` steps whenever `‖x_ε‖ / 2 ^ k ≤ ε`. -/
theorem isTAMinNormStopped_taMinNormSeq_of_div_two_pow_le {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ε : ℝ} {x_ε : EuclideanSpace ℝ n} (hε : 0 < ε)
    (hxε : IsApproxLinearSol A b ε x_ε) {k : ℕ} (hk : ‖x_ε‖ / 2 ^ k ≤ ε) :
    IsTAMinNormStopped ε (taMinNormSeq A b ε x_ε k) := by
  by_cases hprev : ∃ j < k, IsTAMinNormStopped ε (taMinNormSeq A b ε x_ε j)
  · obtain ⟨j, hj, hstop⟩ := hprev
    have habs : ∀ m ≥ j, taMinNormSeq A b ε x_ε m = taMinNormSeq A b ε x_ε j := by
      intro m hm; induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m _ ih => rw [taMinNormSeq_succ, ih, taMinNormStep_of_stopped hstop]
    rwa [habs k hj.le]
  · push Not at hprev
    cases hopt : (taMinNormSeq A b ε x_ε k).2.2.2.2 with
    | some _ => exact Or.inr (by simp [hopt])
    | none => exact Or.inl ((taMinNormSeq_gap_le_div_two_pow hε hxε hprev hopt).trans hk)

open scoped Matrix.Norms.L2Operator in
/-- Output guarantee: at any stopped outer state `st`, either `st` returns an exact normal-equation
minimizer (`c = 0`), or (when `ε < ‖b‖`) `st.2.2.1` is an `IsApproxMinNormSol A b ε`. -/
theorem taMinNormSeq_normal_eq_or_isApproxMinNormSol {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ε : ℝ} {x_ε : EuclideanSpace ℝ n} (hε : 0 < ε)
    (hxε : IsApproxLinearSol A b ε x_ε) {k : ℕ}
    (hstop : IsTAMinNormStopped ε (taMinNormSeq A b ε x_ε k)) :
    (∃ x_n : EuclideanSpace ℝ n, (taMinNormSeq A b ε x_ε k).2.2.2.2 = some x_n ∧
      (Aᵀ * A).toEuclideanLin x_n = Aᵀ.toEuclideanLin b ∧ A.IsLeastSquaresSol b x_n) ∨
    (ε < ‖b‖ → IsApproxMinNormSol A b ε (taMinNormSeq A b ε x_ε k).2.2.1) := by
  obtain ⟨_, _, hbest, hxb, hwit_or, hcz, _⟩ := taMinNormSeq_invariants hε hxε k
  set st := taMinNormSeq A b ε x_ε k
  match hsome : st.2.2.2.2 with
  | some x_n => exact Or.inl ⟨x_n, rfl, hcz x_n hsome⟩
  | none =>
    right; intro hε_lt_b
    have hgap : st.2.1 - st.1 ≤ ε := hstop.resolve_right (by simp [hsome])
    have hAx_ne : A.toEuclideanLin st.2.2.1 ≠ 0 := fun h0 ↦ by
      have hres := hbest; rw [isApproxLinearSol_iff, h0, zero_sub, norm_neg] at hres; linarith
    have hx_pos : 0 < ‖st.2.2.1‖ := norm_pos_iff.mpr fun h0 ↦ hAx_ne (by simp [h0])
    have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr fun h0 ↦ hAx_ne (by simp [h0])
    rcases hwit_or with h0 | ⟨hρl_pos, hb_not⟩
    · let r := min ‖st.2.2.1‖ (‖b‖ / ‖A‖)
      have hr_pos : 0 < r := lt_min hx_pos (div_pos (hε.trans hε_lt_b) hA_pos)
      refine ⟨hbest, r, hr_pos, min_le_left _ _,
        not_mem_openEllipsoid_iff.mpr fun z hz ↦ ?_, by linarith⟩
      by_contra hlt; push Not at hlt
      have hAz : ‖A.toEuclideanLin z‖ < ‖b‖ :=
        (norm_le_l2_opNorm_mul_of_mem_ellipsoid ⟨z, le_rfl, rfl⟩).trans_lt
          ((mul_lt_mul_of_pos_left (hlt.trans_le (min_le_right _ _)) hA_pos).trans_eq
            (mul_div_cancel₀ _ hA_pos.ne'))
      rw [hz] at hAz; exact lt_irrefl _ hAz
    · let r := min ‖st.2.2.1‖ st.1
      refine ⟨hbest, r, lt_min hx_pos hρl_pos, min_le_left _ _,
        fun hm ↦ hb_not (openEllipsoid_mono (min_le_right _ _) hm), ?_⟩
      cases le_total ‖st.2.2.1‖ st.1 with
      | inl h => rw [show r = ‖st.2.2.1‖ from min_eq_left h, sub_self]; exact hε.le
      | inr h => rw [show r = st.1 from min_eq_right h]; linarith

private lemma norm_toLp_fin_two_eq {u v r : ℝ} (hr : 0 ≤ r) (h : u ^ 2 + v ^ 2 = r ^ 2) :
    ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  have hsq : ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, h]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))]

private lemma diagonal_toEuclideanLin_fin_two (d₀ d₁ u v : ℝ) :
    (diagonal ![d₀, d₁]).toEuclideanLin (WithLp.toLp 2 ![u, v]) =
      WithLp.toLp 2 ![d₀ * u, d₁ * v] :=
  WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [toLpLin_apply, mulVec_diagonal])

open scoped Matrix.Norms.L2Operator in
/-- Fixed-midpoint witness on `Fin 2`: keeping `ρ = ‖x_ε‖ / 2` fixed before the outer loop leaves
`ρ̄ - ρ̲ = ‖x_ε‖ / 2 > ε` unchanged when `b ∈ ellipsoid A (‖x_ε‖ / 2)`. -/
theorem exists_fixed_midpoint_gap_gt_eps :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x_ε : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      0 < ε ∧ IsApproxLinearSol A b ε x_ε ∧ 2 * ε < ‖x_ε‖ ∧
        let ρ := ‖x_ε‖ / 2
        let x' := taInnerLoop A b ρ ε 0
        IsApproxLinearSol A b ε x' ∧ ‖x'‖ ≤ ρ ∧ ε < ρ - 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let x_ε : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
  have hx_norm : ‖x_ε‖ = Real.sqrt (5 / 4) := by
    have hsq : ‖x_ε‖ ^ 2 = (Real.sqrt (5 / 4)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
      simp [x_ε]; norm_num
    nlinarith [norm_nonneg x_ε, Real.sqrt_nonneg (5 / 4)]
  have hρ_ge : (1 / 2 : ℝ) ≤ ‖x_ε‖ / 2 := by
    rw [hx_norm]; have : (1 : ℝ) ≤ Real.sqrt (5 / 4) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hAxε : A.toEuclideanLin x_ε = b := by
    simpa only [one_mul, zero_mul] using diagonal_toEuclideanLin_fin_two 1 0 (1 / 2) 1
  have hAb : A.toEuclideanLin b = b := by
    simpa only [one_mul, zero_mul] using diagonal_toEuclideanLin_fin_two 1 0 (1 / 2) 0
  have hb_mem : b ∈ ellipsoid A (‖x_ε‖ / 2) :=
    ⟨b, (norm_toLp_fin_two_eq (r := 1 / 2) (by norm_num) (by norm_num)).le.trans hρ_ge, hAb⟩
  have hstop := exists_iterate_taFixedStep_stopped (A := A) (b := b) (ρ := ‖x_ε‖ / 2)
    (ε := 1 / 4) (ε' := 0) (x₀ := 0) (by linarith) (by norm_num) (by simp; linarith)
  have hnorm' := norm_iterate_taFixedStep_le (A := A) (b := b) (ρ := ‖x_ε‖ / 2)
    (ε := 1 / 4) (ε' := 0) (x₀ := 0) (by linarith) (by simp; linarith)
    (⌊4 * (‖x_ε‖ / 2) ^ 2 * ‖A‖ ^ 2 / (1 / 4 : ℝ) ^ 2⌋₊ + 1)
  refine ⟨A, b, x_ε, 1 / 4, by norm_num,
    isApproxLinearSol_of_toEuclideanLin_eq hAxε (by norm_num), by linarith, ?_, hnorm',
    by linarith⟩
  rcases isTAFixedStopped_iff.mp hstop with hlin | hnorm | hwit
  · exact hlin
  · rw [isApproxNormalSol_iff_norm_leastSquaresResidual_le, ← taSupportDir_toEuclideanLin,
      norm_le_zero_iff] at hnorm
    have hres0 := (isLeastSquaresSol_of_taSupportDir_eq_zero rfl hnorm).1
    have hATA : Aᵀ * A = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hAT : Aᵀ = A := diagonal_transpose _
    rw [hATA, hAT, hAb] at hres0
    exact isApproxLinearSol_of_toEuclideanLin_eq hres0 (by norm_num)
  · exact absurd hwit (inner_sub_le_of_mem_ellipsoid hb_mem).not_gt

/-- Boundary counterexample on `Fin 2`: when `0 < ‖b‖ ≤ ε < 1`, initializing `taMinNormSeq` at
`x_ε = 0` satisfies `IsApproxLinearSol A b ε x_ε` and terminates immediately at `(0, 0, 0, 0, none)`
for every `k`, yet `0` neither solves `(Aᵀ * A) x = Aᵀ b` nor satisfies
`IsApproxMinNormSol A b ε 0`. -/
theorem exists_taMinNormSeq_zero_not_isApproxMinNormSol :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x_ε : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      A.PosDef ∧ b ≠ 0 ∧ 0 < ε ∧ ε < 1 ∧ ‖b‖ ≤ ε ∧
        IsApproxLinearSol A b ε x_ε ∧
        (∀ k, IsTAMinNormStopped ε (taMinNormSeq A b ε x_ε k)) ∧
        (∀ k, taMinNormSeq A b ε x_ε k = (0, 0, 0, 0, none)) ∧
        (Aᵀ * A).toEuclideanLin 0 ≠ Aᵀ.toEuclideanLin b ∧
        ¬ IsApproxMinNormSol A b ε 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  have hb_norm : ‖b‖ = 1 / 4 := norm_toLp_fin_two_eq (r := 1 / 4) (by norm_num) (by norm_num)
  have hb_ne : b ≠ 0 := fun h ↦ by rw [h, norm_zero] at hb_norm; norm_num at hb_norm
  have hxε : IsApproxLinearSol A b (1 / 2) 0 := by
    rw [isApproxLinearSol_iff, map_zero, zero_sub, norm_neg, hb_norm]; norm_num
  have hstop0 : IsTAMinNormStopped (1 / 2)
      ((0, 0, 0, 0, none) :
        ℝ × ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
          Option (EuclideanSpace ℝ (Fin 2))) :=
    Or.inl (by norm_num)
  have hseq : ∀ k, taMinNormSeq A b (1 / 2) 0 k = (0, 0, 0, 0, none) := fun k ↦ by
    induction k with
    | zero => rw [taMinNormSeq_zero, norm_zero]
    | succ k ih => rw [taMinNormSeq_succ, ih, taMinNormStep_of_stopped hstop0]
  have hnormal_ne : (Aᵀ * A).toEuclideanLin 0 ≠ Aᵀ.toEuclideanLin b := by
    rw [map_zero]
    intro h
    exact hb_ne (by simpa [A, toEuclideanLin] using h.symm)
  exact ⟨A, b, 0, 1 / 2, Matrix.PosDef.one, hb_ne, by norm_num, by norm_num,
    by rw [hb_norm]; norm_num, hxε, fun k ↦ (hseq k).symm ▸ hstop0, hseq, hnormal_ne,
    fun h ↦ h.ne_zero rfl⟩
end MinNormBisectionTA

end Papers.arxiv_2304_12168
