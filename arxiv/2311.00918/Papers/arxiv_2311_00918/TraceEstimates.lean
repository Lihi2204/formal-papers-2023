module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00918.Estimates
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Switch-Commutator Trace Estimates and Shift Invariance

This module establishes the switch-commutator kernel bounds (`\label{lemma: all}`), the
repaired triple-commutator trace-class estimate (`\label{prop:3}`) together with its verbatim
$d = 1$ specialization and an explicit counterexample showing the necessity of the fiber-dimension
factor $d$ when $d \ge 2$, and the switch-shift invariance of the Hall conductance trace for
exponentially localized projections (`\label{prop:1}`) under standard Lean axioms.

## Main declarations

- `norm_opBlock_opComm_switchOp₁_le`, `norm_opBlock_opComm_switchOp₂_le`,
  `norm_opBlock_opComm_switchOp₁_ball_le`, `norm_opBlock_opComm_switchOp₂_ball_le`:
  switch-commutator block decay and local ball interpolation bounds (`\label{lemma: all}`).
- `traceClass_and_norm_operatorTrace_triple_le`,
  `traceClass_and_norm_operatorTrace_triple_swap_le`, `norm_operatorTrace_triple_le_dim_one`:
  repaired Proposition 3 with the fiber-dimension factor $d$ and the $d = 1$ case
  (`\label{prop:3}`).
- `exists_prop3_counterexample_without_dim`: explicit $3$-site counterexample at
  $d = 4 \cdot 10^8$ disproving Proposition 3 without the factor $d$.
- `operatorTrace_proj_comm_switch_eq_of_exp_decay`: switch-translation invariance of
  $\mathrm{Tr}(P [[P, \Lambda_1(\cdot - n_1)], [P, \Lambda_2(\cdot - n_2)]])$ for any
  exponentially localized orthogonal projection $P$ (`\label{prop:1}`).

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`):
- Section 3.3 (`\label{lemma: all}`, `\label{eq-1x}`, `\label{eq-1y}`, `\label{prop:3}`).
- Section 3.4 (`\label{prop:1}`).

## Formalization notes

- Proposition 3 (`\label{prop:3}`): omits the fiber-dimension factor $d$ on the right-hand side;
  holds verbatim for $d = 1$ (`norm_operatorTrace_triple_le_dim_one`), and fails for $d \ge 2$
  (`exists_prop3_counterexample_without_dim`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 1. Block Multiplication, Conjugation, and Switch-Commutator Bounds -/

private lemma norm_opBlock_mul_le {d : ℕ} (A B : LatticeL2 d →L[ℂ] LatticeL2 d)
    {x z : ℤ × ℤ} (hsum : Summable fun y : ℤ × ℤ ↦ ‖opBlock A x y‖ * ‖opBlock B y z‖) :
    ‖opBlock (A * B) x z‖ ≤ ∑' y : ℤ × ℤ, ‖opBlock A x y‖ * ‖opBlock B y z‖ := by
  refine opNorm_le_bound _ (tsum_nonneg fun _ ↦ by positivity) fun v ↦ ?_
  have hpt (y : ℤ × ℤ) : ‖opBlock A x y (opBlock B y z v)‖ ≤
      (‖opBlock A x y‖ * ‖opBlock B y z‖) * ‖v‖ := by
    calc ‖opBlock A x y (opBlock B y z v)‖
        ≤ ‖opBlock A x y‖ * ‖opBlock B y z v‖ := (opBlock A x y).le_opNorm _
      _ ≤ ‖opBlock A x y‖ * (‖opBlock B y z‖ * ‖v‖) := by
          gcongr; exact (opBlock B y z).le_opNorm v
      _ = (‖opBlock A x y‖ * ‖opBlock B y z‖) * ‖v‖ := by ring
  have hs_v : Summable fun y : ℤ × ℤ ↦ opBlock A x y (opBlock B y z v) :=
    .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hsum.mul_right ‖v‖))
  rw [← (hasSum_opBlock_comp_apply A B x z v).tsum_eq]
  calc ‖∑' y, opBlock A x y (opBlock B y z v)‖
      ≤ ∑' y, ‖opBlock A x y (opBlock B y z v)‖ := norm_tsum_le_tsum_norm hs_v.norm
    _ ≤ ∑' y, (‖opBlock A x y‖ * ‖opBlock B y z‖) * ‖v‖ :=
        hs_v.norm.tsum_le_tsum hpt (hsum.mul_right ‖v‖)
    _ = (∑' y, ‖opBlock A x y‖ * ‖opBlock B y z‖) * ‖v‖ := tsum_mul_right

private lemma conj_mul {d : ℕ} {U Uinv : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hinv : Uinv * U = 1) (X Y : LatticeL2 d →L[ℂ] LatticeL2 d) :
    (U * X * Uinv) * (U * Y * Uinv) = U * (X * Y) * Uinv := by
  calc (U * X * Uinv) * (U * Y * Uinv)
      = U * X * (Uinv * U) * Y * Uinv := by simp only [mul_assoc]
    _ = U * (X * Y) * Uinv := by rw [hinv, mul_one]; simp only [mul_assoc]

private lemma conj_opComm {d : ℕ} {U Uinv : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hinv : Uinv * U = 1) (X Y : LatticeL2 d →L[ℂ] LatticeL2 d) :
    U * opComm X Y * Uinv = opComm (U * X * Uinv) (U * Y * Uinv) := by
  simp only [opComm_def, mul_sub, sub_mul, conj_mul hinv]

private lemma conj_cancel {d : ℕ} {U Uinv : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hUU : U * Uinv = 1) (X : LatticeL2 d →L[ℂ] LatticeL2 d) :
    U * (Uinv * X * U) * Uinv = X := by
  calc U * (Uinv * X * U) * Uinv = (U * Uinv) * X * (U * Uinv) := by simp only [mul_assoc]
    _ = X := by rw [hUU, one_mul, mul_one]

private lemma conj_traceClass_mem {d : ℕ} {U Uinv T : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeL2 d) (LatticeL2 d)).finiteSubmodule) :
    U * T * Uinv ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
  exact (TauCeti.OperatorIdealFamily.traceClass ℂ).comp_right_mem_finiteSubmodule
    ((TauCeti.OperatorIdealFamily.traceClass ℂ).comp_left_mem_finiteSubmodule U hT) Uinv

private lemma conj_operatorTrace_eq {d : ℕ} {U Uinv T : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hinv : Uinv * U = 1)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeL2 d) (LatticeL2 d)).finiteSubmodule) :
    (U * T * Uinv).operatorTrace = T.operatorTrace := by
  have hTU := (TauCeti.OperatorIdealFamily.traceClass ℂ).comp_right_mem_finiteSubmodule hT Uinv
  rw [mul_assoc, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def T Uinv]
  refine (ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hTU U).trans ?_
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, mul_assoc, hinv, mul_one]

private lemma memℓp_swap {d : ℕ} (u : LatticeL2 d) :
    Memℓp (fun x : ℤ × ℤ ↦ u (x.2, x.1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact (Equiv.prodComm ℤ ℤ).summable_iff.2 (u.2.summable (by norm_num))

private def swapEquiv (d : ℕ) : LatticeL2 d ≃ₗᵢ[ℂ] LatticeL2 d where
  toFun u := ⟨fun x ↦ u (x.2, x.1), memℓp_swap u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨fun x ↦ u (x.2, x.1), memℓp_swap u⟩
  left_inv _ := lp.ext (funext fun _ ↦ rfl)
  right_inv _ := lp.ext (funext fun _ ↦ rfl)
  norm_map' u := by
    change ‖(⟨fun x ↦ u (x.2, x.1), memℓp_swap u⟩ : LatticeL2 d)‖ = ‖u‖
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (⟨fun x ↦ u (x.2, x.1), memℓp_swap u⟩ : LatticeL2 d)
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
    have h3 := (Equiv.prodComm ℤ ℤ).tsum_eq fun x ↦ ‖u x‖ ^ (2 : ℝ)
    simpa [Real.rpow_two] using h1.trans (h3.trans h2.symm)

private def swapOp (d : ℕ) : LatticeL2 d →L[ℂ] LatticeL2 d :=
  (swapEquiv d).toLinearIsometry.toContinuousLinearMap

@[simp]
private lemma swapOp_apply (d : ℕ) (u : LatticeL2 d) (x : ℤ × ℤ) :
    swapOp d u x = u (x.2, x.1) := rfl

private lemma swapOp_mul_swapOp (d : ℕ) : swapOp d * swapOp d = 1 := by
  refine ContinuousLinearMap.ext fun u ↦ lp.ext (funext fun x ↦ ?_)
  simp [mul_apply_eq_comp]

private lemma adjoint_swapOp (d : ℕ) : adjoint (swapOp d) = swapOp d := by
  refine ((eq_adjoint_iff _ _).2 fun u v ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact ((Equiv.prodComm ℤ ℤ).tsum_eq fun y ↦ ⟪u (y.2, y.1), v y⟫_ℂ).symm

private lemma opBlock_swap_conj {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d) (x y : ℤ × ℤ) :
    opBlock (swapOp d * A * swapOp d) x y = opBlock A (x.2, x.1) (y.2, y.1) := by
  ext v
  rw [opBlock_apply, opBlock_apply, mul_assoc, mul_apply_eq_comp, swapOp_apply]
  have hs : swapOp d (lp.single 2 y v) = lp.single 2 (y.2, y.1) v := by
    refine lp.ext (funext fun z ↦ ?_)
    rw [swapOp_apply]
    by_cases hz : (z.2, z.1) = y
    · have hzy : z = (y.2, y.1) := by
        ext <;> [exact congrArg Prod.snd hz; exact congrArg Prod.fst hz]
      subst hzy; simp
    · have hne : z ≠ (y.2, y.1) := fun h ↦ hz (by subst h; rfl)
      rw [lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v hz,
        lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 (y.2, y.1) v hne]
  rw [mul_apply_eq_comp, hs]

private lemma swap_conj_switchOp₁ (d : ℕ) (n : ℤ) :
    swapOp d * switchOp₁ d n * swapOp d = switchOp₂ d n := by
  refine ContinuousLinearMap.ext fun u ↦ lp.ext (funext fun x ↦ ?_)
  simp only [mul_apply_eq_comp, swapOp_apply, switchOp₁_def, switchOp₂_def, indOp_apply]
  by_cases h : n ≤ x.2 <;> simp [h]

private lemma swap_conj_switchOp₂ (d : ℕ) (n : ℤ) :
    swapOp d * switchOp₂ d n * swapOp d = switchOp₁ d n := by
  refine ContinuousLinearMap.ext fun u ↦ lp.ext (funext fun x ↦ ?_)
  simp only [mul_apply_eq_comp, swapOp_apply, switchOp₁_def, switchOp₂_def, indOp_apply]
  by_cases h : n ≤ x.1 <;> simp [h]

private lemma norm_opBlock_opComm_indOp_le {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d)
    (S : Set (ℤ × ℤ)) (x y : ℤ × ℤ) :
    ‖opBlock (opComm A (indOp d S)) x y‖ ≤ ‖opBlock A x y‖ := by
  rw [opBlock_opComm_indOp, norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]

private lemma abs_sub_eq_abs_sub_add_abs_sub {a b n : ℤ}
    (h : (n ≤ a ∧ ¬ n ≤ b) ∨ (¬ n ≤ a ∧ n ≤ b)) :
    |(a : ℝ) - b| = |(a : ℝ) - n| + |(b : ℝ) - n| := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' : (n : ℝ) ≤ a := Int.cast_le.2 ha
    have hb' : (b : ℝ) < n := Int.cast_lt.2 (lt_of_not_ge hb)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_neg (by linarith)]; ring
  · have ha' : (a : ℝ) < n := Int.cast_lt.2 (lt_of_not_ge ha)
    have hb' : (n : ℝ) ≤ b := Int.cast_le.2 hb
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_nonneg (by linarith)]; ring

private lemma norm_opBlock_opComm_switchOp₁_shift_le {d : ℕ}
    {A : LatticeL2 d →L[ℂ] LatticeL2 d} {C β : ℝ} {n₁ : ℤ} {x y : ℤ × ℤ}
    (hA : ‖opBlock A x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) :
    ‖opBlock (opComm A (switchOp₁ d n₁)) x y‖ ≤
      C * Real.exp (-2 * β * |(x.1 : ℝ) - n₁| - 2 * β * |(y.1 : ℝ) - n₁| -
        2 * β * |(x.2 : ℝ) - y.2|) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hA) (Real.exp_pos _)
  rw [switchOp₁_def, opBlock_opComm_indOp, norm_smul]
  by_cases hx : n₁ ≤ x.1 <;> by_cases hy : n₁ ≤ y.1
  · have h0 : ({z : ℤ × ℤ | n₁ ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) y -
        {z : ℤ × ℤ | n₁ ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) x) = 0 := by simp [hx, hy]
    rw [h0, norm_zero, zero_mul]; positivity
  · have hind : ‖({z : ℤ × ℤ | n₁ ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) y -
        {z : ℤ × ℤ | n₁ ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) x)‖ = 1 := by simp [hx, hy]
    have hdist : l1Dist x y = |(x.1 : ℝ) - n₁| + |(y.1 : ℝ) - n₁| + |(x.2 : ℝ) - y.2| := by
      rw [l1Dist_eq_abs_add_abs, abs_sub_eq_abs_sub_add_abs_sub (Or.inl ⟨hx, hy⟩)]
    rw [hind, one_mul]; exact hA.trans_eq (by rw [hdist]; congr 1; ring)
  · have hind : ‖({z : ℤ × ℤ | n₁ ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) y -
        {z : ℤ × ℤ | n₁ ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) x)‖ = 1 := by simp [hx, hy]
    have hdist : l1Dist x y = |(x.1 : ℝ) - n₁| + |(y.1 : ℝ) - n₁| + |(x.2 : ℝ) - y.2| := by
      rw [l1Dist_eq_abs_add_abs, abs_sub_eq_abs_sub_add_abs_sub (Or.inr ⟨hx, hy⟩)]
    rw [hind, one_mul]; exact hA.trans_eq (by rw [hdist]; congr 1; ring)
  · have h0 : ({z : ℤ × ℤ | n₁ ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) y -
        {z : ℤ × ℤ | n₁ ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) x) = 0 := by simp [hx, hy]
    rw [h0, norm_zero, zero_mul]; positivity

private lemma norm_opBlock_opComm_switchOp₂_shift_le {d : ℕ}
    {A : LatticeL2 d →L[ℂ] LatticeL2 d} {C β : ℝ} {n₂ : ℤ} {x y : ℤ × ℤ}
    (hA : ‖opBlock A x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) :
    ‖opBlock (opComm A (switchOp₂ d n₂)) x y‖ ≤
      C * Real.exp (-2 * β * |(x.2 : ℝ) - n₂| - 2 * β * |(y.2 : ℝ) - n₂| -
        2 * β * |(x.1 : ℝ) - y.1|) := by
  have heq : opBlock (opComm A (switchOp₂ d n₂)) x y =
      opBlock (opComm (swapOp d * A * swapOp d) (switchOp₁ d n₂)) (x.2, x.1) (y.2, y.1) := by
    rw [← opBlock_swap_conj, conj_opComm (swapOp_mul_swapOp d),
      conj_cancel (swapOp_mul_swapOp d), swap_conj_switchOp₁]
  have hd : l1Dist (x.2, x.1) (y.2, y.1) = l1Dist x y := by simp only [l1Dist_eq_abs_add_abs]; ring
  have hA' : ‖opBlock (swapOp d * A * swapOp d) (x.2, x.1) (y.2, y.1)‖ ≤
      C * Real.exp (-2 * β * l1Dist (x.2, x.1) (y.2, y.1)) := by
    rw [opBlock_swap_conj, hd]; exact hA
  rw [heq]; exact norm_opBlock_opComm_switchOp₁_shift_le hA'

/-- Switch-commutator decay bound (`\label{eq-1x}` of `\label{lemma: all}`) for horizontal
switch $\Lambda_1$: if $\|A(\mathbf{x}, \mathbf{y})\| \le C e^{-2\beta|\mathbf{x}-\mathbf{y}|}$,
then $\|[A, \Lambda_1](\mathbf{x}, \mathbf{y})\| \le C e^{-2\beta|x_1| - 2\beta|y_1| -
2\beta|x_2 - y_2|}$. -/
theorem norm_opBlock_opComm_switchOp₁_le {d : ℕ} {A : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} {x y : ℤ × ℤ}
    (hA : ‖opBlock A x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) :
    ‖opBlock (opComm A (switchOp₁ d 0)) x y‖ ≤
      C * Real.exp (-2 * β * |(x.1 : ℝ)| - 2 * β * |(y.1 : ℝ)| - 2 * β * |(x.2 : ℝ) - y.2|) := by
  simpa using norm_opBlock_opComm_switchOp₁_shift_le (n₁ := 0) hA

/-- Symmetric switch-commutator decay bound for vertical switch $\Lambda_2$: if
$\|A(\mathbf{x}, \mathbf{y})\| \le C e^{-2\beta|\mathbf{x}-\mathbf{y}|}$, then
$\|[A, \Lambda_2](\mathbf{x}, \mathbf{y})\| \le C e^{-2\beta|x_2| - 2\beta|y_2| -
2\beta|x_1 - y_1|}$. -/
theorem norm_opBlock_opComm_switchOp₂_le {d : ℕ} {A : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} {x y : ℤ × ℤ}
    (hA : ‖opBlock A x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) :
    ‖opBlock (opComm A (switchOp₂ d 0)) x y‖ ≤
      C * Real.exp (-2 * β * |(x.2 : ℝ)| - 2 * β * |(y.2 : ℝ)| - 2 * β * |(x.1 : ℝ) - y.1|) := by
  simpa using norm_opBlock_opComm_switchOp₂_shift_le (n₂ := 0) hA

private lemma norm_le_sqrt_mul_exp_of_bounds {a C ε t : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (h1 : a ≤ C * ε) (h2 : a ≤ C * Real.exp (-2 * t)) :
    a ≤ C * Real.sqrt ε * Real.exp (-t) := by
  have hsq : a ^ 2 ≤ (C * Real.sqrt ε * Real.exp (-t)) ^ 2 := by
    calc a ^ 2 = a * a := sq a
      _ ≤ (C * ε) * (C * Real.exp (-2 * t)) := mul_le_mul h1 h2 ha (by positivity)
      _ = C ^ 2 * ε * (Real.exp (-t)) ^ 2 := by rw [sq (Real.exp (-t)), ← Real.exp_add]; ring_nf
      _ = (C * Real.sqrt ε * Real.exp (-t)) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hε]
  exact (pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero).1 hsq

/-- Local ball interpolation bound (`\label{eq-1y}` of `\label{lemma: all}`) for horizontal
switch $\Lambda_1$: if $\|A(\mathbf{x}, \mathbf{y})\| \le C e^{-2\beta|\mathbf{x}-\mathbf{y}|}$
globally and $\|A(\mathbf{x}, \mathbf{y})\| \le C \varepsilon$ on $B_{2r}(0)$, then
$\|[A, \Lambda_1](\mathbf{x}, \mathbf{y})\| \le C \varepsilon^{1/2}
e^{-\beta|x_1| - \beta|y_1| - \beta|x_2 - y_2|}$ for all $\mathbf{x}, \mathbf{y} \in B_{2r}(0)$.
-/
theorem norm_opBlock_opComm_switchOp₁_ball_le {d : ℕ} {A : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β ε r : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hA : ∀ x y : ℤ × ℤ, ‖opBlock A x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (hA_ball : ∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A x y‖ ≤ C * ε)
    {x y : ℤ × ℤ} (hx : x ∈ l1Ball 0 (2 * r)) (hy : y ∈ l1Ball 0 (2 * r)) :
    ‖opBlock (opComm A (switchOp₁ d 0)) x y‖ ≤
      C * Real.sqrt ε * Real.exp (-β * |(x.1 : ℝ)| - β * |(y.1 : ℝ)| - β * |(x.2 : ℝ) - y.2|) := by
  have h1 : ‖opBlock (opComm A (switchOp₁ d 0)) x y‖ ≤ C * ε := by
    rw [switchOp₁_def]; exact (norm_opBlock_opComm_indOp_le A _ x y).trans (hA_ball x hx y hy)
  have h2 : ‖opBlock (opComm A (switchOp₁ d 0)) x y‖ ≤
      C * Real.exp (-2 * (β * |(x.1 : ℝ)| + β * |(y.1 : ℝ)| + β * |(x.2 : ℝ) - y.2|)) :=
    (norm_opBlock_opComm_switchOp₁_le (hA x y)).trans_eq (by congr 2; ring)
  exact (norm_le_sqrt_mul_exp_of_bounds (norm_nonneg _) hC hε h1 h2).trans_eq (by congr 2; ring)

/-- Local ball interpolation bound for vertical switch $\Lambda_2$: if
$\|A(\mathbf{x}, \mathbf{y})\| \le C e^{-2\beta|\mathbf{x}-\mathbf{y}|}$ globally and
$\|A(\mathbf{x}, \mathbf{y})\| \le C \varepsilon$ on $B_{2r}(0)$, then
$\|[A, \Lambda_2](\mathbf{x}, \mathbf{y})\| \le C \varepsilon^{1/2}
e^{-\beta|x_2| - \beta|y_2| - \beta|x_1 - y_1|}$ for all $\mathbf{x}, \mathbf{y} \in B_{2r}(0)$.
-/
theorem norm_opBlock_opComm_switchOp₂_ball_le {d : ℕ} {A : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β ε r : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hA : ∀ x y : ℤ × ℤ, ‖opBlock A x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (hA_ball : ∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A x y‖ ≤ C * ε)
    {x y : ℤ × ℤ} (hx : x ∈ l1Ball 0 (2 * r)) (hy : y ∈ l1Ball 0 (2 * r)) :
    ‖opBlock (opComm A (switchOp₂ d 0)) x y‖ ≤
      C * Real.sqrt ε * Real.exp (-β * |(x.2 : ℝ)| - β * |(y.2 : ℝ)| - β * |(x.1 : ℝ) - y.1|) := by
  have h1 : ‖opBlock (opComm A (switchOp₂ d 0)) x y‖ ≤ C * ε := by
    rw [switchOp₂_def]; exact (norm_opBlock_opComm_indOp_le A _ x y).trans (hA_ball x hx y hy)
  have h2 : ‖opBlock (opComm A (switchOp₂ d 0)) x y‖ ≤
      C * Real.exp (-2 * (β * |(x.2 : ℝ)| + β * |(y.2 : ℝ)| + β * |(x.1 : ℝ) - y.1|)) :=
    (norm_opBlock_opComm_switchOp₂_le (hA x y)).trans_eq (by congr 2; ring)
  exact (norm_le_sqrt_mul_exp_of_bounds (norm_nonneg _) hC hε h1 h2).trans_eq (by congr 2; ring)

/-! ### 2. Triple-Commutator Trace Estimate (`\label{prop:3}`) and Swapped Form -/

private lemma summable_exp_neg_mul_int {β : ℝ} (hβ : 0 < β) :
    Summable fun s : ℤ ↦ Real.exp (-β * |(s : ℝ)|) :=
  (summable_exp_neg_two_mul_int (by positivity : 0 < β / 2)).congr fun s ↦ by congr 1; ring

private lemma tsum_exp_neg_mul_int_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (∑' s : ℤ, Real.exp (-β * |(s : ℝ)|)) ≤ 3 / β := by
  set r : ℝ := Real.exp (-β)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeom : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr0 hr1
  have hpos_fun : (fun n : ℕ ↦ Real.exp (-β * |((n : ℤ) : ℝ)|)) = fun n ↦ r ^ n := by
    ext n; simp only [Int.cast_natCast, Nat.abs_cast, r, ← Real.exp_nat_mul]; ring_nf
  have hneg_fun :
      (fun n : ℕ ↦ Real.exp (-β * |((-(n + 1 : ℤ) : ℤ) : ℝ)|)) = fun n ↦ r * r ^ n := by
    ext n
    have hcast : (((-(n + 1 : ℤ) : ℤ) : ℝ)) = -((n : ℝ) + 1) := by push_cast; ring
    rw [hcast, abs_neg, abs_of_nonneg (by positivity)]
    simp only [r, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have h1 : Summable fun n : ℕ ↦ Real.exp (-β * |((n : ℤ) : ℝ)|) := by rw [hpos_fun]; exact hgeom
  have h2 : Summable fun n : ℕ ↦ Real.exp (-β * |((-(n + 1 : ℤ) : ℤ) : ℝ)|) := by
    rw [hneg_fun]; exact hgeom.mul_left r
  rw [tsum_of_nat_of_neg_add_one h1 h2, hpos_fun, hneg_fun, tsum_mul_left,
    tsum_geometric_of_lt_one hr0 hr1]
  have hne : 1 - r ≠ 0 := sub_ne_zero.2 hr1.ne'
  have hmul : Real.exp β * r = 1 := by simp only [r, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden : Real.exp β - 1 ≠ 0 := sub_ne_zero.2 (Real.one_lt_exp_iff.2 hβ0).ne'
  have heq : (1 - r)⁻¹ + r * (1 - r)⁻¹ = (Real.exp β + 1) / (Real.exp β - 1) := by
    field_simp; nlinarith [hmul]
  rw [heq, div_le_div_iff₀ (sub_pos.2 (Real.one_lt_exp_iff.2 hβ0)) hβ0]
  have htaylor : 1 + β + β ^ 2 / 2 ≤ Real.exp β := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hβ0.le 3
  nlinarith [mul_le_mul_of_nonneg_left htaylor (by linarith : 0 ≤ 3 - β), sq_nonneg β]

private lemma summable_exp_neg_mul_l1Norm {β : ℝ} (hβ : 0 < β) :
    Summable fun x : ℤ × ℤ ↦ Real.exp (-β * (l1Norm x : ℝ)) :=
  (summable_exp_neg_two_mul_l1Norm (by positivity : 0 < β / 2)).congr fun x ↦ by congr 1; ring

private lemma tsum_exp_neg_mul_l1Norm_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (∑' x : ℤ × ℤ, Real.exp (-β * (l1Norm x : ℝ))) ≤ 9 / β ^ 2 := by
  have hs := summable_exp_neg_mul_int hβ0
  have heq : (fun x : ℤ × ℤ ↦ Real.exp (-β * (l1Norm x : ℝ))) =
      fun x ↦ Real.exp (-β * |(x.1 : ℝ)|) * Real.exp (-β * |(x.2 : ℝ)|) := by
    ext x; rw [l1Norm_cast_real, mul_add, Real.exp_add]
  rw [heq, (tsum_mul_tsum_of_summable_norm hs.norm hs.norm).symm]
  have hle := tsum_exp_neg_mul_int_le hβ0 hβ1
  have hnonneg : 0 ≤ ∑' s : ℤ, Real.exp (-β * |(s : ℝ)|) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  exact (mul_le_mul hle hle hnonneg (by positivity)).trans_eq (by ring)

private def tripleChainKernel (a : ℝ) (x w y z : ℤ × ℤ) : ℝ :=
  Real.exp (-a * l1Dist x y - a * |(y.2 : ℝ) - z.2| - a * |(y.1 : ℝ)| -
    a * |(z.1 : ℝ)| - a * |(z.1 : ℝ) - w.1| - a * |(z.2 : ℝ)| - a * |(w.2 : ℝ)|)

private lemma summable_and_tsum_mul_le_prod {α β : Type*} {a m : α → ℝ} {k : α → β → ℝ}
    (ha : ∀ y, 0 ≤ a y) (hk : ∀ y z, 0 ≤ k y z) (hm0 : ∀ y, 0 ≤ m y)
    (hm : ∀ y, m y ≤ ∑' z, k y z) (hz : ∀ y, Summable fun z ↦ k y z)
    (hprod : Summable fun p : α × β ↦ a p.1 * k p.1 p.2) :
    Summable (fun y ↦ a y * m y) ∧
      (∑' y, a y * m y) ≤ ∑' p : α × β, a p.1 * k p.1 p.2 := by
  have hsum_yz : Summable fun y ↦ ∑' z, a y * k y z :=
    ((summable_prod_of_nonneg (fun p : α × β ↦ mul_nonneg (ha p.1) (hk p.1 p.2))).1 hprod).2
  have hrow (y : α) : a y * m y ≤ ∑' z, a y * k y z := by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hm y) (ha y)
  have hsum_am : Summable fun y ↦ a y * m y :=
    .of_nonneg_of_le (fun y ↦ mul_nonneg (ha y) (hm0 y)) hrow hsum_yz
  refine ⟨hsum_am, (hsum_am.tsum_le_tsum hrow hsum_yz).trans_eq ?_⟩
  exact (hprod.tsum_prod' fun y ↦ (hz y).mul_left (a y)).symm

private lemma norm_opBlock_mul_three_le {d : ℕ} (A₀ B₁ B₂ : LatticeL2 d →L[ℂ] LatticeL2 d)
    {x w : ℤ × ℤ}
    (hsum_z : ∀ y : ℤ × ℤ, Summable fun z : ℤ × ℤ ↦ ‖opBlock B₁ y z‖ * ‖opBlock B₂ z w‖)
    (hsum_prod : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖opBlock A₀ x p.1‖ * (‖opBlock B₁ p.1 p.2‖ * ‖opBlock B₂ p.2 w‖)) :
    ‖opBlock (A₀ * B₁ * B₂) x w‖ ≤ ∑' p : (ℤ × ℤ) × (ℤ × ℤ),
      ‖opBlock A₀ x p.1‖ * (‖opBlock B₁ p.1 p.2‖ * ‖opBlock B₂ p.2 w‖) := by
  obtain ⟨hsum_y, htsum⟩ := summable_and_tsum_mul_le_prod
    (fun _ ↦ norm_nonneg _) (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun _ ↦ norm_nonneg _) (fun y ↦ norm_opBlock_mul_le B₁ B₂ (hsum_z y)) hsum_z hsum_prod
  rw [mul_assoc]
  exact (norm_opBlock_mul_le A₀ (B₁ * B₂) hsum_y).trans htsum

private lemma triple_summable_helpers {d : ℕ}
    {A₀ A₁ A₂ : LatticeL2 d →L[ℂ] LatticeL2 d} {β : ℝ} (hβ0 : 0 < β)
    (h0 : ∀ x y, ‖opBlock A₀ x y‖ ≤ Real.exp (-2 * β * l1Dist x y))
    (h1 : ∀ x y, ‖opBlock A₁ x y‖ ≤ Real.exp (-2 * β * l1Dist x y))
    (h2 : ∀ x y, ‖opBlock A₂ x y‖ ≤ Real.exp (-2 * β * l1Dist x y)) (x w : ℤ × ℤ) :
    (∀ y, Summable fun z ↦ ‖opBlock (opComm A₁ (switchOp₁ d 0)) y z‖ *
        ‖opBlock (opComm A₂ (switchOp₂ d 0)) z w‖) ∧
      Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ ‖opBlock A₀ x p.1‖ *
        (‖opBlock (opComm A₁ (switchOp₁ d 0)) p.1 p.2‖ *
          ‖opBlock (opComm A₂ (switchOp₂ d 0)) p.2 w‖) := by
  refine ⟨fun y ↦ ?_, ?_⟩
  · have hz := summable_exp_neg_two_mul_int hβ0
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_)
      (summable_mul_of_summable_norm hz.norm hz.norm)
    have hB₁ := (norm_opBlock_opComm_switchOp₁_le (C := 1)
      ((h1 y z).trans_eq (one_mul _).symm)).trans_eq (one_mul _)
    have hB₂ := (norm_opBlock_opComm_switchOp₂_le (C := 1)
      ((h2 z w).trans_eq (one_mul _).symm)).trans_eq (one_mul _)
    refine (mul_le_mul hB₁ hB₂ (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by
      nlinarith [abs_nonneg (y.1 : ℝ), abs_nonneg ((y.2 : ℝ) - z.2),
        abs_nonneg (w.2 : ℝ), abs_nonneg ((z.1 : ℝ) - w.1)])
  · refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun ⟨y, z⟩ ↦ ?_)
      (summable_pair_exp_chain hβ0 x w)
    have hB₁ := (norm_opBlock_opComm_switchOp₁_le (C := 1)
      ((h1 y z).trans_eq (one_mul _).symm)).trans_eq (one_mul _)
    have hB₂ := (norm_opBlock_opComm_switchOp₂_le (C := 1)
      ((h2 z w).trans_eq (one_mul _).symm)).trans_eq (one_mul _)
    have hmul := mul_le_mul (h0 x y) (mul_le_mul hB₁ hB₂ (norm_nonneg _) (Real.exp_pos _).le)
      (by positivity) (Real.exp_pos _).le
    refine hmul.trans_eq ?_; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma diag_triple_local_bound {d : ℕ}
    {A₀ A₁ A₂ : LatticeL2 d →L[ℂ] LatticeL2 d} {ε r β : ℝ}
    (hε : 0 ≤ ε) (hr : 0 < r) (hβ0 : 0 < β)
    (h0 : ∀ x y, ‖opBlock A₀ x y‖ ≤ Real.exp (-2 * β * l1Dist x y))
    (h1 : ∀ x y, ‖opBlock A₁ x y‖ ≤ Real.exp (-2 * β * l1Dist x y))
    (h2 : ∀ x y, ‖opBlock A₂ x y‖ ≤ Real.exp (-2 * β * l1Dist x y))
    (hloc : (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₀ x y‖ ≤ ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₁ x y‖ ≤ ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₂ x y‖ ≤ ε))
    {x : ℤ × ℤ} (hx : (l1Norm x : ℝ) < r) (y z : ℤ × ℤ) :
    ‖opBlock A₀ x y‖ *
      (‖opBlock (opComm A₁ (switchOp₁ d 0)) y z‖ *
        ‖opBlock (opComm A₂ (switchOp₂ d 0)) z x‖) ≤
      (Real.exp (-β * r) + Real.sqrt ε) * tripleChainKernel β x x y z := by
  let B₁ := opComm A₁ (switchOp₁ d 0)
  let B₂ := opComm A₂ (switchOp₂ d 0)
  have hx_ball : x ∈ l1Ball 0 (2 * r) := by rw [mem_l1Ball_iff, l1Dist_def, sub_zero]; linarith
  have hB₁_1 (u v : ℤ × ℤ) : ‖opBlock B₁ u v‖ ≤
      1 * Real.exp (-β * |(u.1 : ℝ)| - β * |(v.1 : ℝ)| - β * |(u.2 : ℝ) - v.2|) := by
    rw [one_mul]
    exact (norm_opBlock_opComm_switchOp₁_le (C := 1) ((h1 u v).trans_eq (one_mul _).symm)).trans
      ((one_mul _).le.trans (Real.exp_le_exp.2 (by
        nlinarith [abs_nonneg (u.1 : ℝ), abs_nonneg (v.1 : ℝ), abs_nonneg ((u.2 : ℝ) - v.2)])))
  have hB₂_1 (u v : ℤ × ℤ) : ‖opBlock B₂ u v‖ ≤
      1 * Real.exp (-β * |(u.2 : ℝ)| - β * |(v.2 : ℝ)| - β * |(u.1 : ℝ) - v.1|) := by
    rw [one_mul]
    exact (norm_opBlock_opComm_switchOp₂_le (C := 1) ((h2 u v).trans_eq (one_mul _).symm)).trans
      ((one_mul _).le.trans (Real.exp_le_exp.2 (by
        nlinarith [abs_nonneg (u.2 : ℝ), abs_nonneg (v.2 : ℝ), abs_nonneg ((u.1 : ℝ) - v.1)])))
  have hA₀_1 (u v : ℤ × ℤ) : ‖opBlock A₀ u v‖ ≤ 1 * Real.exp (-β * l1Dist u v) := by
    rw [one_mul]; exact (h0 u v).trans (Real.exp_le_exp.2 (by nlinarith [l1Dist_nonneg u v]))
  have hfar_xy (hy : y ∉ l1Ball 0 (2 * r)) :
      ‖opBlock A₀ x y‖ ≤ Real.exp (-β * r) * Real.exp (-β * l1Dist x y) := by
    rw [mem_l1Ball_iff, l1Dist_def, sub_zero, not_le] at hy
    have htri := l1Dist_triangle 0 x y
    have h0x : l1Dist 0 x = (l1Norm x : ℝ) := by rw [l1Dist_def, zero_sub, l1Norm_neg]
    have h0y : l1Dist 0 y = (l1Norm y : ℝ) := by rw [l1Dist_def, zero_sub, l1Norm_neg]
    have hr_le : r ≤ l1Dist x y := by linarith
    refine (h0 x y).trans ?_; rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have hfar_zx (hz : z ∉ l1Ball 0 (2 * r)) :
      ‖opBlock B₂ z x‖ ≤ Real.exp (-β * r) *
        Real.exp (-β * |(z.2 : ℝ)| - β * |(x.2 : ℝ)| - β * |(z.1 : ℝ) - x.1|) := by
    rw [mem_l1Ball_iff, l1Dist_def, sub_zero, not_le] at hz
    have htri := l1Dist_triangle 0 x z
    have h0x : l1Dist 0 x = (l1Norm x : ℝ) := by rw [l1Dist_def, zero_sub, l1Norm_neg]
    have h0z : l1Dist 0 z = (l1Norm z : ℝ) := by rw [l1Dist_def, zero_sub, l1Norm_neg]
    have hdist : r ≤ l1Dist z x := by rw [l1Dist_comm]; linarith
    have habs : l1Dist z x ≤ |(z.2 : ℝ)| + |(x.2 : ℝ)| + |(z.1 : ℝ) - x.1| := by
      rw [l1Dist_eq_abs_add_abs]; linarith [abs_sub (z.2 : ℝ) (x.2 : ℝ)]
    have hr_le : r ≤ |(z.2 : ℝ)| + |(x.2 : ℝ)| + |(z.1 : ℝ) - x.1| := hdist.trans habs
    have hb := (norm_opBlock_opComm_switchOp₂_le (C := 1)
      ((h2 z x).trans_eq (one_mul _).symm)).trans_eq (one_mul _)
    exact hb.trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith))
  have hcombine {a b c : ℝ} (ha : ‖opBlock A₀ x y‖ ≤ a * Real.exp (-β * l1Dist x y))
      (hb : ‖opBlock B₁ y z‖ ≤
        b * Real.exp (-β * |(y.1 : ℝ)| - β * |(z.1 : ℝ)| - β * |(y.2 : ℝ) - z.2|))
      (hc : ‖opBlock B₂ z x‖ ≤
        c * Real.exp (-β * |(z.2 : ℝ)| - β * |(x.2 : ℝ)| - β * |(z.1 : ℝ) - x.1|))
      (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) :
      ‖opBlock A₀ x y‖ * (‖opBlock B₁ y z‖ * ‖opBlock B₂ z x‖) ≤
        (a * b * c) * tripleChainKernel β x x y z := by
    have hmul := mul_le_mul ha (mul_le_mul hb hc (norm_nonneg _) (by positivity))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    refine hmul.trans_eq ?_
    have hassoc : a * Real.exp (-β * l1Dist x y) *
        (b * Real.exp (-β * |(y.1 : ℝ)| - β * |(z.1 : ℝ)| - β * |(y.2 : ℝ) - z.2|) *
          (c * Real.exp (-β * |(z.2 : ℝ)| - β * |(x.2 : ℝ)| - β * |(z.1 : ℝ) - x.1|))) =
        (a * b * c) * (Real.exp (-β * l1Dist x y) *
          (Real.exp (-β * |(y.1 : ℝ)| - β * |(z.1 : ℝ)| - β * |(y.2 : ℝ) - z.2|) *
            Real.exp (-β * |(z.2 : ℝ)| - β * |(x.2 : ℝ)| - β * |(z.1 : ℝ) - x.1|))) := by ring
    rw [hassoc, tripleChainKernel, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hexp_le : Real.exp (-β * r) * tripleChainKernel β x x y z ≤
      (Real.exp (-β * r) + Real.sqrt ε) * tripleChainKernel β x x y z :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  have hsqrt_le : Real.sqrt ε * tripleChainKernel β x x y z ≤
      (Real.exp (-β * r) + Real.sqrt ε) * tripleChainKernel β x x y z :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos _).le
  rcases hloc with hloc0 | hloc1 | hloc2
  · by_cases hy : y ∈ l1Ball 0 (2 * r)
    · have h0' : ‖opBlock A₀ x y‖ ≤ 1 * Real.exp (-2 * (β * l1Dist x y)) :=
        (h0 x y).trans_eq (by rw [one_mul]; congr 1; ring)
      have hA₀_sq : ‖opBlock A₀ x y‖ ≤ Real.sqrt ε * Real.exp (-β * l1Dist x y) := by
        simpa only [one_mul, neg_mul] using norm_le_sqrt_mul_exp_of_bounds (t := β * l1Dist x y)
          (norm_nonneg _) zero_le_one hε ((hloc0 x hx_ball y hy).trans_eq (one_mul _).symm) h0'
      exact (hcombine hA₀_sq (hB₁_1 y z) (hB₂_1 z x) (Real.sqrt_nonneg _) zero_le_one
        zero_le_one).trans (by simpa only [mul_one] using hsqrt_le)
    · exact (hcombine (hfar_xy hy) (hB₁_1 y z) (hB₂_1 z x) (Real.exp_pos _).le zero_le_one
        zero_le_one).trans (by simpa only [mul_one] using hexp_le)
  · by_cases hy : y ∈ l1Ball 0 (2 * r)
    · by_cases hz : z ∈ l1Ball 0 (2 * r)
      · have hB₁_sq := (norm_opBlock_opComm_switchOp₁_ball_le (C := 1) zero_le_one hε
          (fun u v ↦ (h1 u v).trans_eq (one_mul _).symm)
          (fun u hu v hv ↦ (hloc1 u hu v hv).trans_eq (one_mul _).symm) hy hz).trans_eq
            (by rw [one_mul])
        exact (hcombine (hA₀_1 x y) hB₁_sq (hB₂_1 z x) zero_le_one (Real.sqrt_nonneg _)
          zero_le_one).trans (by simpa only [one_mul, mul_one] using hsqrt_le)
      · exact (hcombine (hA₀_1 x y) (hB₁_1 y z) (hfar_zx hz) zero_le_one zero_le_one
          (Real.exp_pos _).le).trans (by simpa only [one_mul] using hexp_le)
    · exact (hcombine (hfar_xy hy) (hB₁_1 y z) (hB₂_1 z x) (Real.exp_pos _).le zero_le_one
        zero_le_one).trans (by simpa only [mul_one] using hexp_le)
  · by_cases hz : z ∈ l1Ball 0 (2 * r)
    · have hB₂_sq := (norm_opBlock_opComm_switchOp₂_ball_le (C := 1) zero_le_one hε
        (fun u v ↦ (h2 u v).trans_eq (one_mul _).symm)
        (fun u hu v hv ↦ (hloc2 u hu v hv).trans_eq (one_mul _).symm) hz hx_ball).trans_eq
          (by rw [one_mul])
      exact (hcombine (hA₀_1 x y) (hB₁_1 y z) hB₂_sq zero_le_one zero_le_one
        (Real.sqrt_nonneg _)).trans (by simpa only [one_mul] using hsqrt_le)
    · exact (hcombine (hA₀_1 x y) (hB₁_1 y z) (hfar_zx hz) zero_le_one zero_le_one
        (Real.exp_pos _).le).trans (by simpa only [one_mul] using hexp_le)

private lemma traceClass_and_norm_operatorTrace_triple_unit_le {d : ℕ} {ε r β : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    {A₀ A₁ A₂ : LatticeL2 d →L[ℂ] LatticeL2 d}
    (h0 : ∀ x y, ‖opBlock A₀ x y‖ ≤ Real.exp (-2 * β * l1Dist x y))
    (h1 : ∀ x y, ‖opBlock A₁ x y‖ ≤ Real.exp (-2 * β * l1Dist x y))
    (h2 : ∀ x y, ‖opBlock A₂ x y‖ ≤ Real.exp (-2 * β * l1Dist x y))
    (hloc : (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₀ x y‖ ≤ ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₁ x y‖ ≤ ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₂ x y‖ ≤ ε)) :
    let B := A₀ * opComm A₁ (switchOp₁ d 0) * opComm A₂ (switchOp₂ d 0)
    B ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeL2 d) (LatticeL2 d)).finiteSubmodule ∧
      ‖B.operatorTrace‖ ≤ (d : ℝ) * (2 ^ 16 / β ^ 6) * (Real.exp (-β * r) + Real.sqrt ε) := by
  intro B
  have hβ0 : 0 < β := hβ.1
  have hβ1 : β ≤ 1 := hβ.2
  have hpt_chain (x w : ℤ × ℤ) (p : (ℤ × ℤ) × (ℤ × ℤ)) :
      ‖opBlock A₀ x p.1‖ *
          (‖opBlock (opComm A₁ (switchOp₁ d 0)) p.1 p.2‖ *
            ‖opBlock (opComm A₂ (switchOp₂ d 0)) p.2 w‖) ≤
        tripleChainKernel (2 * β) x w p.1 p.2 := by
    have hB₁ := (norm_opBlock_opComm_switchOp₁_le (C := 1)
      ((h1 p.1 p.2).trans_eq (one_mul _).symm)).trans_eq (one_mul _)
    have hB₂ := (norm_opBlock_opComm_switchOp₂_le (C := 1)
      ((h2 p.2 w).trans_eq (one_mul _).symm)).trans_eq (one_mul _)
    have hmul := mul_le_mul (h0 x p.1) (mul_le_mul hB₁ hB₂ (norm_nonneg _) (Real.exp_pos _).le)
      (by positivity) (Real.exp_pos _).le
    refine hmul.trans_eq ?_; rw [tripleChainKernel, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hB_block (x w : ℤ × ℤ) :
      ‖opBlock B x w‖ ≤ (4 / β) ^ 4 * Real.exp (-β * (l1Norm x : ℝ) - β * (l1Norm w : ℝ)) := by
    obtain ⟨hz, hprod⟩ := triple_summable_helpers hβ0 h0 h1 h2 x w
    have hkern : (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ tripleChainKernel (2 * β) x w p.1 p.2) =
        fun p ↦ Real.exp (-2 * β * l1Dist x p.1 - 2 * β * |(p.1.2 : ℝ) - p.2.2| -
          2 * β * |(p.1.1 : ℝ)| - 2 * β * |(p.2.1 : ℝ)| - 2 * β * |(p.2.1 : ℝ) - w.1| -
          2 * β * |(p.2.2 : ℝ)| - 2 * β * |(w.2 : ℝ)|) := by
      ext p; simp only [tripleChainKernel]; congr 1; ring
    have hs_kern := (summable_pair_exp_chain hβ0 x w).congr fun p ↦ (congrFun hkern p).symm
    refine (norm_opBlock_mul_three_le A₀ _ _ hz hprod).trans
      ((hprod.tsum_le_tsum (hpt_chain x w) hs_kern).trans ?_)
    rw [hkern]; exact tsum_pair_exp_chain_le hβ0 hβ1 x w
  have hB_tc := mem_traceClass_of_opBlock_le_exp B hβ0 hB_block
  refine ⟨hB_tc, ?_⟩
  have hdiag_le (x : ℤ × ℤ) : ‖opBlock B x x‖ ≤ (4 / β) ^ 4 * Real.exp (-2 * β * (l1Norm x : ℝ)) :=
    (hB_block x x).trans_eq (by congr 2; ring)
  have hsum_diag : Summable fun x : ℤ × ℤ ↦ ‖opBlock B x x‖ := .of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hdiag_le ((summable_exp_neg_two_mul_l1Norm hβ0).mul_left _)
  have htr_le := norm_operatorTrace_le_mul_tsum_opBlock_diag B hB_tc hsum_diag
  let S : Set (ℤ × ℤ) := {x : ℤ × ℤ | r ≤ (l1Norm x : ℝ)}
  have htail_le : (∑' x : S, ‖opBlock B x.1 x.1‖) ≤ (2 ^ 11 / β ^ 6) * Real.exp (-β * r) := by
    have hts : (∑' x : S, ‖opBlock B x.1 x.1‖) ≤
        (4 / β) ^ 4 * ∑' x : S, Real.exp (-2 * β * (l1Norm x.1 : ℝ)) := by
      rw [← tsum_mul_left]
      exact (hsum_diag.subtype (· ∈ S)).tsum_le_tsum (fun x ↦ hdiag_le x.1)
        (((summable_exp_neg_two_mul_l1Norm hβ0).subtype (· ∈ S)).mul_left _)
    calc (∑' x : S, ‖opBlock B x.1 x.1‖)
        ≤ (4 / β) ^ 4 * ((8 / β ^ 2) * Real.exp (-β * r)) := hts.trans
          (mul_le_mul_of_nonneg_left (tsum_exp_neg_two_mul_l1Norm_tail_le hβ0 hβ1 hr.le)
            (by positivity))
      _ = (2 ^ 11 / β ^ 6) * Real.exp (-β * r) := by ring
  have hball_le : (∑' x : (Sᶜ : Set (ℤ × ℤ)), ‖opBlock B x.1 x.1‖) ≤
      (36864 / β ^ 6) * (Real.exp (-β * r) + Real.sqrt ε) := by
    have hpt_sc (x : (Sᶜ : Set (ℤ × ℤ))) : ‖opBlock B x.1 x.1‖ ≤
        (Real.exp (-β * r) + Real.sqrt ε) * ((8 / β) ^ 4 * Real.exp (-β * (l1Norm x.1 : ℝ))) := by
      have hx_lt : (l1Norm x.1 : ℝ) < r := not_le.1 x.2
      have hsum_kern : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ tripleChainKernel β x.1 x.1 p.1 p.2 :=
        (summable_pair_exp_chain (by positivity : 0 < β / 2) x.1 x.1).congr fun p ↦ by
          simp only [tripleChainKernel]; congr 1; ring
      obtain ⟨hz, hprod⟩ := triple_summable_helpers hβ0 h0 h1 h2 x.1 x.1
      have hloc_tsum := hprod.tsum_le_tsum
        (fun ⟨y, z⟩ ↦ diag_triple_local_bound hε.le hr hβ0 h0 h1 h2 hloc hx_lt y z)
        (hsum_kern.mul_left _)
      rw [tsum_mul_left] at hloc_tsum
      have hkern_le : (∑' p : (ℤ × ℤ) × (ℤ × ℤ), tripleChainKernel β x.1 x.1 p.1 p.2) ≤
          (8 / β) ^ 4 * Real.exp (-β * (l1Norm x.1 : ℝ)) := by
        have heq : (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ tripleChainKernel β x.1 x.1 p.1 p.2) =
            fun p ↦ Real.exp (-2 * (β / 2) * l1Dist x.1 p.1 - 2 * (β / 2) * |(p.1.2 : ℝ) - p.2.2| -
              2 * (β / 2) * |(p.1.1 : ℝ)| - 2 * (β / 2) * |(p.2.1 : ℝ)| -
              2 * (β / 2) * |(p.2.1 : ℝ) - x.1.1| - 2 * (β / 2) * |(p.2.2 : ℝ)| -
              2 * (β / 2) * |(x.1.2 : ℝ)|) := by
          ext p; simp only [tripleChainKernel]; congr 1; ring
        rw [heq]
        have h3 := tsum_pair_exp_chain_le (by positivity : 0 < β / 2) (by linarith) x.1 x.1
        exact h3.trans_eq (by
          have ha : (4 / (β / 2)) ^ 4 = (8 / β) ^ 4 := by ring
          have hb : -(β / 2) * (l1Norm x.1 : ℝ) - (β / 2) * (l1Norm x.1 : ℝ) =
              -β * (l1Norm x.1 : ℝ) := by ring
          rw [ha, hb])
      exact (norm_opBlock_mul_three_le A₀ _ _ hz hprod).trans
        (hloc_tsum.trans (mul_le_mul_of_nonneg_left hkern_le (by positivity)))
    have hs_exp := summable_exp_neg_mul_l1Norm hβ0
    calc (∑' x : (Sᶜ : Set (ℤ × ℤ)), ‖opBlock B x.1 x.1‖)
        ≤ ∑' x : (Sᶜ : Set (ℤ × ℤ)), (Real.exp (-β * r) + Real.sqrt ε) *
            ((8 / β) ^ 4 * Real.exp (-β * (l1Norm x.1 : ℝ))) :=
          (hsum_diag.subtype (· ∈ (Sᶜ : Set (ℤ × ℤ)))).tsum_le_tsum hpt_sc
            (((hs_exp.subtype (· ∈ (Sᶜ : Set (ℤ × ℤ)))).mul_left _).mul_left _)
      _ = (Real.exp (-β * r) + Real.sqrt ε) * (8 / β) ^ 4 *
            ∑' x : (Sᶜ : Set (ℤ × ℤ)), Real.exp (-β * (l1Norm x.1 : ℝ)) := by
          simp_rw [tsum_mul_left, mul_assoc]
      _ ≤ (Real.exp (-β * r) + Real.sqrt ε) * (8 / β) ^ 4 *
            ∑' x : ℤ × ℤ, Real.exp (-β * (l1Norm x : ℝ)) := by
          gcongr
          exact Summable.tsum_subtype_le (fun x : ℤ × ℤ ↦ Real.exp (-β * (l1Norm x : ℝ))) Sᶜ
            (fun _ ↦ (Real.exp_pos _).le) hs_exp
      _ ≤ (Real.exp (-β * r) + Real.sqrt ε) * (8 / β) ^ 4 * (9 / β ^ 2) := by
          gcongr; exact tsum_exp_neg_mul_l1Norm_le hβ0 hβ1
      _ = (36864 / β ^ 6) * (Real.exp (-β * r) + Real.sqrt ε) := by ring
  have hsum_bound : (∑' x : ℤ × ℤ, ‖opBlock B x x‖) ≤
      (2 ^ 16 / β ^ 6) * (Real.exp (-β * r) + Real.sqrt ε) := by
    rw [← hsum_diag.tsum_subtype_add_tsum_subtype_compl S]
    have hadd := add_le_add htail_le hball_le
    have h1eq : (2 ^ 11 / β ^ 6) * Real.exp (-β * r) +
        (36864 / β ^ 6) * (Real.exp (-β * r) + Real.sqrt ε) =
        (38912 * Real.exp (-β * r) + 36864 * Real.sqrt ε) / β ^ 6 := by ring
    have h2eq : (2 ^ 16 / β ^ 6) * (Real.exp (-β * r) + Real.sqrt ε) =
        (65536 * Real.exp (-β * r) + 65536 * Real.sqrt ε) / β ^ 6 := by ring
    rw [h1eq] at hadd; rw [h2eq]
    exact hadd.trans (div_le_div_of_nonneg_right
      (add_le_add (by nlinarith [Real.exp_pos (-β * r)]) (by nlinarith [Real.sqrt_nonneg ε]))
      (pow_nonneg hβ0.le 6))
  exact htr_le.trans ((mul_le_mul_of_nonneg_left hsum_bound (Nat.cast_nonneg d)).trans_eq (by ring))

/-- Repaired Proposition 3 (`\label{prop:3}`) including the fiber-dimension factor $d$: if
$\|A_j(\mathbf{x}, \mathbf{y})\| \le C e^{-2\beta|\mathbf{x}-\mathbf{y}|}$ for $j \in \{0, 1, 2\}$
and $\|A_k(\mathbf{x}, \mathbf{y})\| \le C \varepsilon$ on $B_{2r}(0)$ for at least one
$k \in \{0, 1, 2\}$, then $B := A_0 [A_1, \Lambda_1] [A_2, \Lambda_2]$ is trace-class and
$|\mathrm{Tr}(B)| \le d C^3 \frac{2^{16}}{\beta^6} (e^{-\beta r} + \varepsilon^{1/2})$. -/
theorem traceClass_and_norm_operatorTrace_triple_le {d : ℕ} {ε C r β : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hr : 0 < r) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (A₀ A₁ A₂ : LatticeL2 d →L[ℂ] LatticeL2 d)
    (h0 : ∀ x y : ℤ × ℤ, ‖opBlock A₀ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (h1 : ∀ x y : ℤ × ℤ, ‖opBlock A₁ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (h2 : ∀ x y : ℤ × ℤ, ‖opBlock A₂ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (hloc : (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₀ x y‖ ≤ C * ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₁ x y‖ ≤ C * ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₂ x y‖ ≤ C * ε)) :
    let B := A₀ * opComm A₁ (switchOp₁ d 0) * opComm A₂ (switchOp₂ d 0)
    B ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeL2 d) (LatticeL2 d)).finiteSubmodule ∧
      ‖B.operatorTrace‖ ≤
        (d : ℝ) * C ^ 3 * (2 ^ 16 / β ^ 6) * (Real.exp (-β * r) + Real.sqrt ε) := by
  intro B
  let A₀' := (C⁻¹ : ℂ) • A₀
  let A₁' := (C⁻¹ : ℂ) • A₁
  let A₂' := (C⁻¹ : ℂ) • A₂
  have hscale {A : LatticeL2 d →L[ℂ] LatticeL2 d} {x y : ℤ × ℤ} {t : ℝ}
      (h : ‖opBlock A x y‖ ≤ C * t) : ‖opBlock ((C⁻¹ : ℂ) • A) x y‖ ≤ t := by
    rw [opBlock_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC.le]
    simpa [← mul_assoc, inv_mul_cancel₀ hC.ne'] using
      mul_le_mul_of_nonneg_left h (inv_nonneg.2 hC.le)
  have hloc' : (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₀' x y‖ ≤ ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₁' x y‖ ≤ ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₂' x y‖ ≤ ε) := by
    rcases hloc with h | h | h
    · exact Or.inl fun x hx y hy ↦ hscale (h x hx y hy)
    · exact Or.inr (Or.inl fun x hx y hy ↦ hscale (h x hx y hy))
    · exact Or.inr (Or.inr fun x hx y hy ↦ hscale (h x hx y hy))
  obtain ⟨hB'_tc, hB'_tr⟩ := traceClass_and_norm_operatorTrace_triple_unit_le hε hr hβ
    (fun x y ↦ hscale (h0 x y)) (fun x y ↦ hscale (h1 x y)) (fun x y ↦ hscale (h2 x y)) hloc'
  set B' := A₀' * opComm A₁' (switchOp₁ d 0) * opComm A₂' (switchOp₂ d 0)
  have hcomm_smul (A S : LatticeL2 d →L[ℂ] LatticeL2 d) :
      opComm ((C⁻¹ : ℂ) • A) S = (C⁻¹ : ℂ) • opComm A S := by
    simp only [opComm_def, smul_mul_assoc, mul_smul_comm, smul_sub]
  have hB'_eq : B' = ((C⁻¹ : ℂ) ^ 3) • B := by
    simp only [B', B, A₀', A₁', A₂', hcomm_smul, smul_mul_assoc, mul_smul_comm, smul_smul]; ring_nf
  have hB_eq : B = ((C : ℂ) ^ 3) • B' := by
    rw [hB'_eq, smul_smul, ← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hC.ne'),
      one_pow, one_smul]
  refine ⟨by rw [hB_eq]; exact Submodule.smul_mem _ _ hB'_tc, ?_⟩
  rw [hB_eq, operatorTrace_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hC.le]
  exact (mul_le_mul_of_nonneg_left hB'_tr (by positivity)).trans_eq (by ring)

/-- Verbatim $d = 1$ specialization of Proposition 3 (`\label{prop:3}`): for $d = 1$ the fiber
dimension factor is $1$, so the unscaled trace bound holds verbatim. -/
theorem norm_operatorTrace_triple_le_dim_one {ε C r β : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hr : 0 < r) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (A₀ A₁ A₂ : LatticeL2 1 →L[ℂ] LatticeL2 1)
    (h0 : ∀ x y : ℤ × ℤ, ‖opBlock A₀ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (h1 : ∀ x y : ℤ × ℤ, ‖opBlock A₁ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (h2 : ∀ x y : ℤ × ℤ, ‖opBlock A₂ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (hloc : (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₀ x y‖ ≤ C * ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₁ x y‖ ≤ C * ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₂ x y‖ ≤ C * ε)) :
    ‖(A₀ * opComm A₁ (switchOp₁ 1 0) * opComm A₂ (switchOp₂ 1 0)).operatorTrace‖ ≤
      C ^ 3 * (2 ^ 16 / β ^ 6) * (Real.exp (-β * r) + Real.sqrt ε) := by
  simpa using (traceClass_and_norm_operatorTrace_triple_le hε hC hr hβ A₀ A₁ A₂ h0 h1 h2 hloc).2

/-- Swapped triple-commutator trace-class estimate: symmetric counterpart of
`traceClass_and_norm_operatorTrace_triple_le` for
$A_0 [A_2, \Lambda_2] [A_1, \Lambda_1]$. -/
theorem traceClass_and_norm_operatorTrace_triple_swap_le {d : ℕ} {ε C r β : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hr : 0 < r) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (A₀ A₁ A₂ : LatticeL2 d →L[ℂ] LatticeL2 d)
    (h0 : ∀ x y : ℤ × ℤ, ‖opBlock A₀ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (h1 : ∀ x y : ℤ × ℤ, ‖opBlock A₁ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (h2 : ∀ x y : ℤ × ℤ, ‖opBlock A₂ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (hloc : (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₀ x y‖ ≤ C * ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₁ x y‖ ≤ C * ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₂ x y‖ ≤ C * ε)) :
    let B := A₀ * opComm A₂ (switchOp₂ d 0) * opComm A₁ (switchOp₁ d 0)
    B ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeL2 d) (LatticeL2 d)).finiteSubmodule ∧
      ‖B.operatorTrace‖ ≤
        (d : ℝ) * C ^ 3 * (2 ^ 16 / β ^ 6) * (Real.exp (-β * r) + Real.sqrt ε) := by
  intro B
  let A₀' := swapOp d * A₀ * swapOp d
  let A₁' := swapOp d * A₁ * swapOp d
  let A₂' := swapOp d * A₂ * swapOp d
  have hl1_swap (x y : ℤ × ℤ) : l1Dist (x.2, x.1) (y.2, y.1) = l1Dist x y := by
    simp only [l1Dist_eq_abs_add_abs]; ring
  have hmem_swap {x : ℤ × ℤ} (hx : x ∈ l1Ball 0 (2 * r)) : (x.2, x.1) ∈ l1Ball 0 (2 * r) := by
    rw [mem_l1Ball_iff] at hx ⊢; simpa only [l1Dist_def, l1Norm_def, sub_zero, add_comm] using hx
  have hloc' : (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₀' x y‖ ≤ C * ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₂' x y‖ ≤ C * ε) ∨
      (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₁' x y‖ ≤ C * ε) := by
    rcases hloc with h | h | h
    · exact Or.inl fun x hx y hy ↦ by
        rw [opBlock_swap_conj]; exact h _ (hmem_swap hx) _ (hmem_swap hy)
    · exact Or.inr (Or.inr fun x hx y hy ↦ by
        rw [opBlock_swap_conj]; exact h _ (hmem_swap hx) _ (hmem_swap hy))
    · exact Or.inr (Or.inl fun x hx y hy ↦ by
        rw [opBlock_swap_conj]; exact h _ (hmem_swap hx) _ (hmem_swap hy))
  obtain ⟨hB'_tc, hB'_tr⟩ := traceClass_and_norm_operatorTrace_triple_le hε hC hr hβ A₀' A₂' A₁'
    (fun x y ↦ by rw [opBlock_swap_conj, ← hl1_swap x y]; exact h0 _ _)
    (fun x y ↦ by rw [opBlock_swap_conj, ← hl1_swap x y]; exact h2 _ _)
    (fun x y ↦ by rw [opBlock_swap_conj, ← hl1_swap x y]; exact h1 _ _) hloc'
  set B' := A₀' * opComm A₂' (switchOp₁ d 0) * opComm A₁' (switchOp₂ d 0)
  have hB'_eq : swapOp d * B * swapOp d = B' := by
    dsimp only [B, B', A₀', A₁', A₂']
    rw [← conj_mul (swapOp_mul_swapOp d), ← conj_mul (swapOp_mul_swapOp d),
      conj_opComm (swapOp_mul_swapOp d), conj_opComm (swapOp_mul_swapOp d),
      swap_conj_switchOp₂, swap_conj_switchOp₁]
  have hB_eq : B = swapOp d * B' * swapOp d := by
    rw [← hB'_eq, conj_cancel (swapOp_mul_swapOp d)]
  refine ⟨by rw [hB_eq]; exact conj_traceClass_mem hB'_tc, ?_⟩
  rw [hB_eq, conj_operatorTrace_eq (swapOp_mul_swapOp d) hB'_tc]
  exact hB'_tr

/-! ### 3. Counterexample to Proposition 3 Without Dimension Factor -/

private def singleBlockKernel (d : ℕ) (p q : ℤ × ℤ) (c : ℂ) :
    ℤ × ℤ → ℤ × ℤ → FiberSpace d →L[ℂ] FiberSpace d :=
  fun x y ↦ if x = p ∧ y = q then c • ContinuousLinearMap.id ℂ (FiberSpace d) else 0

private lemma singleBlockKernel_sum_le {d : ℕ} (p q : ℤ × ℤ) (c : ℂ) (x y : ℤ × ℤ) :
    (Summable (fun z ↦ ‖singleBlockKernel d p q c x z‖) ∧
        (∑' z, ‖singleBlockKernel d p q c x z‖) ≤ ‖c‖) ∧
      (Summable (fun z ↦ ‖singleBlockKernel d p q c z y‖) ∧
        (∑' z, ‖singleBlockKernel d p q c z y‖) ≤ ‖c‖) := by
  refine ⟨?_, ?_⟩
  · have hpt (z : ℤ × ℤ) : ‖singleBlockKernel d p q c x z‖ ≤ if z = q then ‖c‖ else 0 := by
      dsimp only [singleBlockKernel]; split_ifs with h hq
      · rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) norm_id_le
      · exact absurd h.2 hq
      · simp
      · simp
    have hd : Summable fun z : ℤ × ℤ ↦ if z = q then ‖c‖ else 0 := (hasSum_ite_eq q ‖c‖).summable
    have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hd
    exact ⟨hs, (hs.tsum_le_tsum hpt hd).trans_eq (hasSum_ite_eq q ‖c‖).tsum_eq⟩
  · have hpt (z : ℤ × ℤ) : ‖singleBlockKernel d p q c z y‖ ≤ if z = p then ‖c‖ else 0 := by
      dsimp only [singleBlockKernel]; split_ifs with h hp
      · rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) norm_id_le
      · exact absurd h.1 hp
      · simp
      · simp
    have hd : Summable fun z : ℤ × ℤ ↦ if z = p then ‖c‖ else 0 := (hasSum_ite_eq p ‖c‖).summable
    have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hd
    exact ⟨hs, (hs.tsum_le_tsum hpt hd).trans_eq (hasSum_ite_eq p ‖c‖).tsum_eq⟩

private def singleBlockOp (d : ℕ) (p q : ℤ × ℤ) (c : ℂ) : LatticeL2 d →L[ℂ] LatticeL2 d :=
  mkOfBlockKernel (singleBlockKernel d p q c) (norm_nonneg c) (norm_nonneg c)
    (fun x ↦ (singleBlockKernel_sum_le p q c x 0).1)
    (fun y ↦ (singleBlockKernel_sum_le p q c 0 y).2)

private lemma opBlock_singleBlockOp {d : ℕ} (p q : ℤ × ℤ) (c : ℂ) (x y : ℤ × ℤ) :
    opBlock (singleBlockOp d p q c) x y =
      if x = p ∧ y = q then c • ContinuousLinearMap.id ℂ (FiberSpace d) else 0 :=
  opBlock_mkOfBlockKernel _ _ _ _ _ x y

private lemma norm_opBlock_singleBlockOp_le {d : ℕ} (p q : ℤ × ℤ) (c : ℂ) (x y : ℤ × ℤ) :
    ‖opBlock (singleBlockOp d p q c) x y‖ ≤ if x = p ∧ y = q then ‖c‖ else 0 := by
  rw [opBlock_singleBlockOp]; split_ifs
  · rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) norm_id_le
  · simp

private lemma norm_opBlock_singleBlockOp_exp_le {d : ℕ} (p q : ℤ × ℤ) {k : ℝ}
    (hk : l1Dist p q = k) (x y : ℤ × ℤ) :
    ‖opBlock (singleBlockOp d p q (Real.exp (-2 * k))) x y‖ ≤
      1 * Real.exp (-2 * 1 * l1Dist x y) := by
  refine (norm_opBlock_singleBlockOp_le p q _ x y).trans ?_; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hk, one_mul]
    exact Real.exp_le_exp.2 (by linarith)
  · positivity

private lemma singleBlockOp_mul_singleBlockOp {d : ℕ} (p q r s : ℤ × ℤ) (a b : ℂ) :
    singleBlockOp d p q a * singleBlockOp d r s b =
      if q = r then singleBlockOp d p s (a * b) else 0 := by
  refine ext_opBlock fun x y ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [← (hasSum_opBlock_comp_apply (singleBlockOp d p q a) (singleBlockOp d r s b) x y v).tsum_eq]
  by_cases hqr : q = r
  · subst hqr
    rw [ite_eq_left_iff.2 fun h ↦ absurd rfl h, opBlock_singleBlockOp, tsum_eq_single q]
    · rw [opBlock_singleBlockOp, opBlock_singleBlockOp]
      by_cases hx : x = p <;> by_cases hy : y = s <;> simp [hx, hy, smul_smul, mul_comm]
    · intro z hz; rw [opBlock_singleBlockOp]; simp [hz]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hqr, opBlock_zero, zero_apply]
    convert tsum_zero with z; rw [opBlock_singleBlockOp, opBlock_singleBlockOp]
    by_cases hzq : z = q
    · subst hzq; simp [hqr]
    · simp [hzq]

private lemma opComm_singleBlockOp_indOp {d : ℕ} (p q : ℤ × ℤ) (c : ℂ) (S : Set (ℤ × ℤ)) :
    opComm (singleBlockOp d p q c) (indOp d S) =
      singleBlockOp d p q
        ((S.indicator (1 : ℤ × ℤ → ℂ) q - S.indicator (1 : ℤ × ℤ → ℂ) p) * c) := by
  refine ext_opBlock fun x y ↦ ?_
  rw [opBlock_opComm_indOp, opBlock_singleBlockOp, opBlock_singleBlockOp]
  split_ifs with h
  · rw [h.1, h.2, smul_smul, mul_comm]
  · simp only [smul_zero]

private lemma singleBlockOp_diag_trace {d : ℕ} (s : ℤ × ℤ) (c : ℂ) :
    (singleBlockOp d s s c).operatorTrace = (d : ℂ) * c := by
  let T := singleBlockOp d s s c
  have hTc : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
    refine mem_traceClass_of_opBlock_le_exp T zero_lt_one (K := ‖c‖ * Real.exp (2 * (l1Norm s : ℝ)))
      fun x w ↦ (norm_opBlock_singleBlockOp_le s s c x w).trans ?_
    split_ifs with h
    · rw [h.1, h.2, mul_assoc, ← Real.exp_add,
        show 2 * (l1Norm s : ℝ) + (-1 * (l1Norm s : ℝ) - 1 * (l1Norm s : ℝ)) = 0 by ring,
        Real.exp_zero, mul_one]
    · positivity
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    hTc (latticeBasis d)]
  have hterm (p : (ℤ × ℤ) × Fin d) :
      ⟪latticeBasis d p, T (latticeBasis d p)⟫_ℂ = (if p.1 = s then (1 : ℂ) else 0) * c := by
    rcases p with ⟨x, j⟩
    rw [latticeBasis_apply, lp.inner_eq_tsum, tsum_eq_single x]
    · simp only [lp.single_apply_self, ← opBlock_apply, T, opBlock_singleBlockOp]
      by_cases hx : x = s
      · subst hx
        have hnorm : ‖EuclideanSpace.basisFun (Fin d) ℂ j‖ = 1 :=
          (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.1 j
        rw [ite_eq_left_iff.2 fun h ↦ absurd ⟨rfl, rfl⟩ h, smul_apply,
          ContinuousLinearMap.id_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
        simp
      · simp [hx]
    · intro y hy
      have h0 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x
          (EuclideanSpace.basisFun (Fin d) ℂ j)) y = 0 :=
        lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 x _ hy
      rw [h0, inner_zero_left]
  simp_rw [hterm]
  have hs1 : Summable fun x : ℤ × ℤ ↦ if x = s then (1 : ℂ) else 0 :=
    (hasSum_ite_eq s (1 : ℂ)).summable
  rw [← tsum_mul_tsum_of_summable_norm hs1.norm (Summable.of_finite (f := fun _ : Fin d ↦ c)).norm,
    (hasSum_ite_eq s (1 : ℂ)).tsum_eq, one_mul]
  simp [tsum_fintype, Finset.sum_const]

/-- Explicit $3$-site counterexample at $d = 4 \cdot 10^8$ disproving Proposition 3
(`\label{prop:3}`) without the fiber-dimension factor $d$ when $d \ge 2$. -/
theorem exists_prop3_counterexample_without_dim :
    ∃ (d : ℕ) (ε C r β : ℝ) (A₀ A₁ A₂ : LatticeL2 d →L[ℂ] LatticeL2 d),
      0 < d ∧ 0 < ε ∧ 0 < C ∧ 0 < r ∧ β ∈ Set.Ioc (0 : ℝ) 1 ∧
        (∀ x y : ℤ × ℤ, ‖opBlock A₀ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) ∧
        (∀ x y : ℤ × ℤ, ‖opBlock A₁ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) ∧
        (∀ x y : ℤ × ℤ, ‖opBlock A₂ x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y)) ∧
        (∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r), ‖opBlock A₀ x y‖ ≤ C * ε) ∧
        C ^ 3 * (2 ^ 16 / β ^ 6) * (Real.exp (-β * r) + Real.sqrt ε) <
          ‖(A₀ * opComm A₁ (switchOp₁ d 0) * opComm A₂ (switchOp₂ d 0)).operatorTrace‖ := by
  let d : ℕ := 4 * 10 ^ 8
  let s₀ : ℤ × ℤ := (0, 0)
  let s₁ : ℤ × ℤ := (-1, 0)
  let s₂ : ℤ × ℤ := (-1, -1)
  let A₀ := singleBlockOp d s₂ s₀ (Real.exp (-2 * 2) : ℝ)
  let A₁ := singleBlockOp d s₀ s₁ (Real.exp (-2 * 1) : ℝ)
  let A₂ := singleBlockOp d s₁ s₂ (Real.exp (-2 * 1) : ℝ)
  have hd20 : l1Dist s₂ s₀ = 2 := by rw [l1Dist_eq_abs_add_abs]; simp [s₂, s₀]; norm_num
  have hd01 : l1Dist s₀ s₁ = 1 := by rw [l1Dist_eq_abs_add_abs]; simp [s₀, s₁]
  have hd12 : l1Dist s₁ s₂ = 1 := by rw [l1Dist_eq_abs_add_abs]; simp [s₁, s₂]
  refine ⟨d, 1 / 16, 1, 1, 1, A₀, A₁, A₂, by positivity, by norm_num, zero_lt_one, zero_lt_one,
    ⟨zero_lt_one, le_rfl⟩,
    norm_opBlock_singleBlockOp_exp_le s₂ s₀ hd20,
    norm_opBlock_singleBlockOp_exp_le s₀ s₁ hd01,
    norm_opBlock_singleBlockOp_exp_le s₁ s₂ hd12, ?_, ?_⟩
  · intro x _ y _
    refine (norm_opBlock_singleBlockOp_le s₂ s₀ _ x y).trans ?_; split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
        show (-2 * 2 : ℝ) = -(4 : ℝ) by ring, Real.exp_neg,
        show (1 / 16 : ℝ) = (16 : ℝ)⁻¹ by norm_num]
      have he2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have he4 : (16 : ℝ) ≤ Real.exp 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by positivity) he2.le 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      exact inv_anti₀ (by norm_num) he4
    · norm_num
  · have hB₁ : opComm A₁ (switchOp₁ d 0) =
        singleBlockOp d s₀ s₁ (-Real.exp (-2 * 1 : ℝ) : ℂ) := by
      rw [switchOp₁_def, opComm_singleBlockOp_indOp]
      have hsub : ({z : ℤ × ℤ | (0 : ℤ) ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) s₁ -
          {z : ℤ × ℤ | (0 : ℤ) ≤ z.1}.indicator (1 : ℤ × ℤ → ℂ) s₀) = -1 := by simp [s₀, s₁]
      rw [hsub, neg_one_mul]
    have hB₂ : opComm A₂ (switchOp₂ d 0) =
        singleBlockOp d s₁ s₂ (-Real.exp (-2 * 1 : ℝ) : ℂ) := by
      rw [switchOp₂_def, opComm_singleBlockOp_indOp]
      have hsub : ({z : ℤ × ℤ | (0 : ℤ) ≤ z.2}.indicator (1 : ℤ × ℤ → ℂ) s₂ -
          {z : ℤ × ℤ | (0 : ℤ) ≤ z.2}.indicator (1 : ℤ × ℤ → ℂ) s₁) = -1 := by simp [s₁, s₂]
      rw [hsub, neg_one_mul]
    have hprod : A₀ * opComm A₁ (switchOp₁ d 0) * opComm A₂ (switchOp₂ d 0) =
        singleBlockOp d s₂ s₂ ((Real.exp (-8) : ℝ) : ℂ) := by
      rw [hB₁, hB₂, singleBlockOp_mul_singleBlockOp, ite_eq_left_iff.2 fun h ↦ absurd rfl h,
        singleBlockOp_mul_singleBlockOp, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
      congr 1; simp only [mul_neg, neg_mul, neg_neg, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; norm_num
    rw [hprod, singleBlockOp_diag_trace, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have he_neg1 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num)
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    have hsqrt : Real.sqrt ((1 : ℝ) / 16) = 1 / 4 := by
      rw [show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrhs_lt : (1 : ℝ) ^ 3 * (2 ^ 16 / 1 ^ 6) * (Real.exp (-1 * 1) + Real.sqrt (1 / 16)) <
        2 ^ 17 := by
      rw [hsqrt]; simp only [neg_mul, one_mul, one_pow, div_one]; linarith
    have he8 : Real.exp 8 < (2.7182818286 : ℝ) ^ 8 := by
      have hpow := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num : 8 ≠ 0)
      simpa [← Real.exp_nat_mul] using hpow
    have hcounter : (2 : ℝ) ^ 17 < (d : ℝ) * Real.exp (-8) := by
      rw [show (-8 : ℝ) = -(8 : ℝ) from rfl, Real.exp_neg, ← div_eq_mul_inv,
        lt_div_iff₀ (Real.exp_pos 8), show (d : ℝ) = 4 * 10 ^ 8 by norm_num [d]]
      calc (2 : ℝ) ^ 17 * Real.exp 8
          < (2 : ℝ) ^ 17 * (2.7182818286 : ℝ) ^ 8 := by gcongr
        _ < 4 * 10 ^ 8 := by norm_num
    exact hrhs_lt.trans hcounter

/-! ### 4. Switch-Translation Invariance (`\label{prop:1}`) -/

private lemma translateOp_mul_neg (d : ℕ) (n : ℤ × ℤ) :
    translateOp d n * translateOp d (-n) = 1 := by
  refine ContinuousLinearMap.ext fun u ↦ lp.ext (funext fun x ↦ ?_)
  simp [mul_apply_eq_comp]

private lemma translateOp_neg_mul (d : ℕ) (n : ℤ × ℤ) :
    translateOp d (-n) * translateOp d n = 1 := by
  refine ContinuousLinearMap.ext fun u ↦ lp.ext (funext fun x ↦ ?_)
  simp [mul_apply_eq_comp]

private lemma opBlock_translate_conj {d : ℕ} (A : LatticeL2 d →L[ℂ] LatticeL2 d)
    (n x y : ℤ × ℤ) :
    opBlock (translateOp d (-n) * A * translateOp d n) x y = opBlock A (x + n) (y + n) := by
  ext v
  rw [opBlock_apply, opBlock_apply, mul_assoc, mul_apply_eq_comp, translateOp_apply, sub_neg_eq_add]
  have ht : translateOp d n (lp.single 2 y v) = lp.single 2 (y + n) v := by
    refine lp.ext (funext fun z ↦ ?_)
    rw [translateOp_apply]
    by_cases hz : z - n = y
    · have hzn : z = y + n := eq_add_of_sub_eq hz; subst hzn; simp
    · have hne : z ≠ y + n := fun h ↦ hz (sub_eq_of_eq_add h)
      rw [lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v hz,
        lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 (y + n) v hne]
  rw [mul_apply_eq_comp, ht]

private lemma translate_conj_switchOp₁ (d : ℕ) (n : ℤ × ℤ) :
    translateOp d (-n) * switchOp₁ d n.1 * translateOp d n = switchOp₁ d 0 := by
  refine ContinuousLinearMap.ext fun u ↦ lp.ext (funext fun x ↦ ?_)
  simp only [mul_apply_eq_comp, translateOp_apply, sub_neg_eq_add, add_sub_cancel_right,
    switchOp₁_def, indOp_apply]
  by_cases h : 0 ≤ x.1
  · simp [h, show n.1 ≤ x.1 + n.1 by omega]
  · simp [h, show ¬ n.1 ≤ x.1 + n.1 by omega]

private lemma translate_conj_switchOp₂ (d : ℕ) (n : ℤ × ℤ) :
    translateOp d (-n) * switchOp₂ d n.2 * translateOp d n = switchOp₂ d 0 := by
  refine ContinuousLinearMap.ext fun u ↦ lp.ext (funext fun x ↦ ?_)
  simp only [mul_apply_eq_comp, translateOp_apply, sub_neg_eq_add, add_sub_cancel_right,
    switchOp₂_def, indOp_apply]
  by_cases h : 0 ≤ x.2
  · simp [h, show n.2 ≤ x.2 + n.2 by omega]
  · simp [h, show ¬ n.2 ≤ x.2 + n.2 by omega]

private lemma isStarProjection_conj {d : ℕ} {P U Uinv : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hP : IsStarProjection P) (hUU : U * Uinv = 1) (hUadj : adjoint U = Uinv) :
    IsStarProjection (Uinv * P * U) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    calc (Uinv * P * U) * (Uinv * P * U)
        = Uinv * P * (U * Uinv) * P * U := by simp only [mul_assoc]
      _ = Uinv * (P * P) * U := by rw [hUU, mul_one]; simp only [mul_assoc]
      _ = Uinv * P * U := by rw [hP.isIdempotentElem.eq]
  · rw [isSelfAdjoint_iff', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      adjoint_comp, adjoint_comp, hUadj, isSelfAdjoint_iff'.1 hP.isSelfAdjoint]
    have hUinv_adj : adjoint Uinv = U := by rw [← hUadj, adjoint_adjoint]
    rw [hUinv_adj]
    simp only [← ContinuousLinearMap.mul_def, mul_assoc]

private lemma mem_traceClass_proj_comm_switch {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (n : ℤ × ℤ) :
    P * opComm (opComm P (switchOp₁ d n.1)) (opComm P (switchOp₂ d n.2)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
  let U := translateOp d n
  let Uinv := translateOp d (-n)
  let Q := Uinv * P * U
  have hQ (x y : ℤ × ℤ) : ‖opBlock Q x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y) := by
    rw [opBlock_translate_conj]
    have hd : l1Dist (x + n) (y + n) = l1Dist x y := by simp [l1Dist_def]
    simpa only [hd] using hP (x + n) (y + n)
  have hQ_ball : ∀ x ∈ l1Ball 0 (2 * 1), ∀ y ∈ l1Ball 0 (2 * 1), ‖opBlock Q x y‖ ≤ C * 1 := by
    intro x _ y _
    have hle : -2 * β * l1Dist x y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hβ.1]) (l1Dist_nonneg x y)
    exact (hQ x y).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.2 hle)) |>.trans_eq
      (mul_one C).symm
  have hQ_0 := (traceClass_and_norm_operatorTrace_triple_le zero_lt_one hC zero_lt_one hβ
    Q Q Q hQ hQ hQ (Or.inl hQ_ball)).1
  have hQ_swap := (traceClass_and_norm_operatorTrace_triple_swap_le zero_lt_one hC zero_lt_one hβ
    Q Q Q hQ hQ hQ (Or.inl hQ_ball)).1
  have hQ_comm : Q * opComm (opComm Q (switchOp₁ d 0)) (opComm Q (switchOp₂ d 0)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
    rw [opComm_def (opComm Q (switchOp₁ d 0)), mul_sub, ← mul_assoc, ← mul_assoc]
    exact Submodule.sub_mem _ hQ_0 hQ_swap
  have hP_eq : P * opComm (opComm P (switchOp₁ d n.1)) (opComm P (switchOp₂ d n.2)) =
      U * (Q * opComm (opComm Q (switchOp₁ d 0)) (opComm Q (switchOp₂ d 0))) * Uinv := by
    have hUinv : Uinv * U = 1 := translateOp_neg_mul d n
    have hUU : U * Uinv = 1 := translateOp_mul_neg d n
    have hs1 : U * switchOp₁ d 0 * Uinv = switchOp₁ d n.1 := by
      rw [← translate_conj_switchOp₁ d n]; exact conj_cancel hUU _
    have hs2 : U * switchOp₂ d 0 * Uinv = switchOp₂ d n.2 := by
      rw [← translate_conj_switchOp₂ d n]; exact conj_cancel hUU _
    have hPQ : U * Q * Uinv = P := conj_cancel hUU P
    rw [← conj_mul hUinv, conj_opComm hUinv, conj_opComm hUinv, conj_opComm hUinv, hs1, hs2, hPQ]
  rw [hP_eq]; exact conj_traceClass_mem hQ_comm

private lemma proj_mul_opComm_opComm_eq {d : ℕ} {P D Y : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hPP : P * P = P) :
    P * opComm (opComm P D) (opComm P Y) =
      P * D * opComm P Y * P + P * opComm P Y * D * P := by
  have hP2 (X : LatticeL2 d →L[ℂ] LatticeL2 d) : P * (P * X) = P * X := by rw [← mul_assoc, hPP]
  have hPBP : P * opComm P Y * P = 0 := by
    simp only [opComm_def, mul_sub, sub_mul, mul_assoc, hPP, hP2, sub_self]
  have hBsplit : opComm P Y = P * opComm P Y + opComm P Y * P := by
    simp only [opComm_def, mul_sub, sub_mul, mul_assoc, hPP, hP2]; noncomm_ring
  have hLHS : P * opComm (opComm P D) (opComm P Y) =
      P * D * opComm P Y - P * D * P * opComm P Y - P * opComm P Y * P * D +
        P * opComm P Y * D * P := by
    simp only [opComm_def, mul_sub, sub_mul, mul_assoc, hPP, hP2]; noncomm_ring
  have hPB_cancel : P * D * opComm P Y - P * D * P * opComm P Y = P * D * opComm P Y * P := by
    have hsplit : P * D * opComm P Y = P * D * P * opComm P Y + P * D * opComm P Y * P := by
      conv_lhs => rw [hBsplit]
      noncomm_ring
    exact sub_eq_iff_eq_add'.2 hsplit
  rw [hLHS, hPB_cancel, hPBP, zero_mul, sub_zero]

private lemma proj_mul_opComm_opComm_of_comm {d : ℕ} {P D Y : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hPP : P * P = P) (hDY : D * Y = Y * D) :
    P * opComm (opComm P D) (opComm P Y) =
      (P * D * P) * (P * Y * P) - (P * Y * P) * (P * D * P) := by
  have hP2 (X : LatticeL2 d →L[ℂ] LatticeL2 d) : P * (P * X) = P * X := by rw [← mul_assoc, hPP]
  have hDY' : D * (Y * P) = Y * (D * P) := by rw [← mul_assoc, hDY, mul_assoc]
  rw [proj_mul_opComm_opComm_eq hPP]
  simp only [opComm_def, mul_sub, sub_mul, mul_assoc, hPP, hP2, hDY']; noncomm_ring

private lemma indOp_sub_indOp {d : ℕ} {S T : Set (ℤ × ℤ)} (hTS : T ⊆ S) :
    indOp d S - indOp d T = indOp d (S \ T) := by
  refine ContinuousLinearMap.ext fun u ↦ lp.ext (funext fun x ↦ ?_)
  simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, indOp_apply]
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
  · simp [hxS, hxT]
  · simp [hxS, hxT]
  · exact absurd (hTS hxT) hxS
  · simp [hxS, hxT]

private lemma switchOp₁_sub_succ (d : ℕ) (m : ℤ) :
    switchOp₁ d m - switchOp₁ d (m + 1) = indOp d {x : ℤ × ℤ | x.1 = m} := by
  have hsub : {x : ℤ × ℤ | m + 1 ≤ x.1} ⊆ {x : ℤ × ℤ | m ≤ x.1} := fun x hx ↦ by
    change m + 1 ≤ x.1 at hx; change m ≤ x.1; omega
  have hdiff : {x : ℤ × ℤ | m ≤ x.1} \ {x : ℤ × ℤ | m + 1 ≤ x.1} = {x : ℤ × ℤ | x.1 = m} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; omega
  rw [switchOp₁_def, switchOp₁_def, indOp_sub_indOp hsub, hdiff]

private lemma indOp_eq_m_sub_trunc (d : ℕ) (m : ℤ) (R : ℕ) :
    indOp d {x : ℤ × ℤ | x.1 = m} - indOp d {x : ℤ × ℤ | x.1 = m ∧ x.2.natAbs ≤ R} =
      indOp d {x : ℤ × ℤ | x.1 = m ∧ R < x.2.natAbs} := by
  have hsub : {x : ℤ × ℤ | x.1 = m ∧ x.2.natAbs ≤ R} ⊆ {x : ℤ × ℤ | x.1 = m} := fun _ h ↦ h.1
  have hdiff : {x : ℤ × ℤ | x.1 = m} \ {x : ℤ × ℤ | x.1 = m ∧ x.2.natAbs ≤ R} =
      {x : ℤ × ℤ | x.1 = m ∧ R < x.2.natAbs} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, Nat.lt_of_not_le fun hr ↦ h2 ⟨h1, hr⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun ⟨_, hr⟩ ↦ Nat.not_lt_of_ge hr h2⟩
  rw [indOp_sub_indOp hsub, hdiff]

private lemma mem_traceClass_indOp_trunc (d : ℕ) (m : ℤ) (R : ℕ) :
    indOp d {x : ℤ × ℤ | x.1 = m ∧ x.2.natAbs ≤ R} ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
  let ΔR := indOp d {x : ℤ × ℤ | x.1 = m ∧ x.2.natAbs ≤ R}
  let M : ℝ := (m.natAbs + R : ℝ)
  refine mem_traceClass_of_opBlock_le_exp ΔR zero_lt_one (K := Real.exp (2 * M)) fun x w ↦ ?_
  dsimp only [ΔR]; rw [indOp_def]
  by_cases hxw : x = w
  · subst hxw; rw [opBlock_mulOp_self]
    by_cases hx : x ∈ {z : ℤ × ℤ | z.1 = m ∧ z.2.natAbs ≤ R}
    · have hnorm : ‖{z : ℤ × ℤ | z.1 = m ∧ z.2.natAbs ≤ R}.indicator (1 : ℤ × ℤ → ℂ) x •
          ContinuousLinearMap.id ℂ (FiberSpace d)‖ ≤ 1 := by
        rw [norm_smul, Set.indicator_of_mem hx, Pi.one_apply, norm_one, one_mul]; exact norm_id_le
      have hM : (l1Norm x : ℝ) ≤ M := by
        dsimp only [M]; norm_cast; rw [l1Norm_def, hx.1]; exact Nat.add_le_add_left hx.2 _
      refine hnorm.trans ?_; rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    · rw [Set.indicator_of_notMem hx, zero_smul, norm_zero]; positivity
  · rw [opBlock_mulOp_of_ne _ _ _ hxw, norm_zero]; positivity

private def shift2_prod_equiv (n₂ : ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1 - p.2, p.2 - n₂)
  invFun q := (q.1 + q.2 + n₂, q.2 + n₂)
  left_inv p := by ext <;> ring
  right_inv q := by ext <;> ring

private lemma summable_and_tsum_ite_fst (m : ℤ) {f : ℤ → ℝ} (hf : Summable f) :
    Summable (fun y : ℤ × ℤ ↦ if y.1 = m then f y.2 else 0) ∧
      (∑' y : ℤ × ℤ, if y.1 = m then f y.2 else 0) = ∑' y₂ : ℤ, f y₂ := by
  have heq : (fun y : ℤ × ℤ ↦ if y.1 = m then f y.2 else 0) =
      fun y ↦ (if y.1 = m then (1 : ℝ) else 0) * f y.2 := by
    ext y; by_cases h : y.1 = m <;> simp [h]
  have hs1 : Summable fun y₁ : ℤ ↦ if y₁ = m then (1 : ℝ) else 0 :=
    (hasSum_ite_eq m (1 : ℝ)).summable
  rw [heq]
  refine ⟨summable_mul_of_summable_norm hs1.norm hf.norm, ?_⟩
  rw [← tsum_mul_tsum_of_summable_norm hs1.norm hf.norm, (hasSum_ite_eq m (1 : ℝ)).tsum_eq, one_mul]

private lemma tsum_exp_neg_two_mul_abs_sub_le {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (a : ℤ) :
    (∑' z : ℤ, Real.exp (-2 * β * |(z : ℝ) - a|)) ≤ 2 / β := by
  have heq : ∀ z : ℤ, Real.exp (-2 * β * |(z : ℝ) - a|) =
      Real.exp (-2 * β * |((Equiv.subRight a z : ℤ) : ℝ)|) := fun z ↦ by simp [Int.cast_sub]
  rw [tsum_congr heq, (Equiv.subRight a).tsum_eq fun s : ℤ ↦ Real.exp (-2 * β * |(s : ℝ)|)]
  exact tsum_exp_neg_two_mul_int_le hβ.1 hβ.2

private lemma norm_opBlock_comm_mul_proj_le {d : ℕ} {P : LatticeL2 d →L[ℂ] LatticeL2 d}
    {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (n₂ : ℤ) (y x : ℤ × ℤ) :
    ‖opBlock (opComm P (switchOp₂ d n₂) * P) y x‖ ≤
      C ^ 2 * (2 / β) ^ 2 * Real.exp (-2 * β * |(y.2 : ℝ) - n₂|) := by
  let B := opComm P (switchOp₂ d n₂)
  have hB (u v : ℤ × ℤ) : ‖opBlock B u v‖ ≤ C * Real.exp (-2 * β * |(u.2 : ℝ) - n₂| -
      2 * β * |(v.2 : ℝ) - n₂| - 2 * β * |(u.1 : ℝ) - v.1|) :=
    norm_opBlock_opComm_switchOp₂_shift_le (hP u v)
  have hP_le (z : ℤ × ℤ) : ‖opBlock P z x‖ ≤ C :=
    (hP z x).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [hβ.1]) (l1Dist_nonneg z x))))
  have hdom (z : ℤ × ℤ) : ‖opBlock B y z‖ * ‖opBlock P z x‖ ≤
      C ^ 2 * Real.exp (-2 * β * |(y.2 : ℝ) - n₂|) *
        (Real.exp (-2 * β * |(z.1 : ℝ) - y.1|) * Real.exp (-2 * β * |(z.2 : ℝ) - n₂|)) := by
    have hmul := mul_le_mul (hB y z) (hP_le z) (norm_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    have hexp : Real.exp (-2 * β * |(y.2 : ℝ) - n₂|) *
        (Real.exp (-2 * β * |(z.1 : ℝ) - y.1|) * Real.exp (-2 * β * |(z.2 : ℝ) - n₂|)) =
        Real.exp (-2 * β * |(y.2 : ℝ) - n₂| - 2 * β * |(z.2 : ℝ) - n₂| -
          2 * β * |(y.1 : ℝ) - z.1|) := by
      rw [← Real.exp_add, ← Real.exp_add, abs_sub_comm (z.1 : ℝ) y.1]; congr 1; ring
    rw [mul_assoc (C ^ 2), hexp]; ring
  have hsum_1 : Summable fun z₁ : ℤ ↦ Real.exp (-2 * β * |(z₁ : ℝ) - y.1|) :=
    ((Equiv.subRight y.1).summable_iff.2 (summable_exp_neg_two_mul_int hβ.1)).congr fun _ ↦ by
      simp [Int.cast_sub]
  have hsum_2 : Summable fun z₂ : ℤ ↦ Real.exp (-2 * β * |(z₂ : ℝ) - n₂|) :=
    ((Equiv.subRight n₂).summable_iff.2 (summable_exp_neg_two_mul_int hβ.1)).congr fun _ ↦ by
      simp [Int.cast_sub]
  have hprod := (summable_mul_of_summable_norm hsum_1.norm hsum_2.norm).mul_left
    (C ^ 2 * Real.exp (-2 * β * |(y.2 : ℝ) - n₂|))
  have hs : Summable fun z : ℤ × ℤ ↦ ‖opBlock B y z‖ * ‖opBlock P z x‖ :=
    .of_nonneg_of_le (fun _ ↦ by positivity) hdom hprod
  refine (norm_opBlock_mul_le B P hs).trans ((hs.tsum_le_tsum hdom hprod).trans ?_)
  rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hsum_1.norm hsum_2.norm]
  have hmul_tsum := mul_le_mul (tsum_exp_neg_two_mul_abs_sub_le hβ y.1)
    (tsum_exp_neg_two_mul_abs_sub_le hβ n₂) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
    (div_nonneg zero_le_two hβ.1.le)
  exact (mul_le_mul_of_nonneg_left hmul_tsum
    (mul_nonneg (sq_nonneg C) (Real.exp_pos _).le)).trans_eq (by ring)

private lemma operatorTrace_proj_comm_switchOp₁_step {d : ℕ}
    {P : LatticeL2 d →L[ℂ] LatticeL2 d} (hP_proj : IsStarProjection P)
    {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (m n₂ : ℤ) :
    (P * opComm (opComm P (switchOp₁ d m)) (opComm P (switchOp₂ d n₂))).operatorTrace =
      (P * opComm (opComm P (switchOp₁ d (m + 1))) (opComm P (switchOp₂ d n₂))).operatorTrace := by
  let B := opComm P (switchOp₂ d n₂)
  let Δ₁ := indOp d {x : ℤ × ℤ | x.1 = m}
  let b := (exists_hilbertBasis ℂ (LatticeL2 d)).choose_spec.choose
  have hT_m := mem_traceClass_proj_comm_switch hC hβ hP (m, n₂)
  have hT_m1 := mem_traceClass_proj_comm_switch hC hβ hP (m + 1, n₂)
  have hdiff_eq : P * opComm (opComm P (switchOp₁ d m)) B -
      P * opComm (opComm P (switchOp₁ d (m + 1))) B = P * opComm (opComm P Δ₁) B := by
    simp only [opComm_def, sub_mul, mul_sub, Δ₁, ← switchOp₁_sub_succ d m]; noncomm_ring
  have hT_diff : P * opComm (opComm P Δ₁) B ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
    rw [← hdiff_eq]; exact Submodule.sub_mem _ hT_m hT_m1
  suffices hzero : (P * opComm (opComm P Δ₁) B).operatorTrace = 0 by
    have hs1 := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hT_m b
    have hs2 := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hT_m1 b
    have hsub := ContinuousLinearMap.operatorTrace_sub hs1 hs2
    rw [hdiff_eq, hzero] at hsub; exact sub_eq_zero.1 hsub.symm
  let K : ℝ := C ^ 3 * (2 / β) ^ 2 * Real.exp (β * |(n₂ : ℝ)|)
  let g : ℤ × ℤ → ℝ := fun x ↦
    Real.exp (-2 * β * |(x.1 : ℝ) - m|) *
      ∑' y₂ : ℤ, Real.exp (-2 * β * |(x.2 : ℝ) - y₂|) * Real.exp (-β * |(y₂ : ℝ) - n₂|)
  have hg1 : Summable fun u : ℤ ↦ Real.exp (-2 * β * |(u : ℝ)|) :=
    summable_exp_neg_two_mul_int hβ.1
  have hg2 : Summable fun w : ℤ ↦ Real.exp (-β * |(w : ℝ)|) := summable_exp_neg_mul_int hβ.1
  have hprod_x2y2 : Summable fun p : ℤ × ℤ ↦
      Real.exp (-2 * β * |(p.1 : ℝ) - p.2|) * Real.exp (-β * |(p.2 : ℝ) - n₂|) :=
    ((shift2_prod_equiv n₂).summable_iff.2 (summable_mul_of_summable_norm hg1.norm hg2.norm)).congr
      fun p ↦ by simp [shift2_prod_equiv, Int.cast_sub]
  have hiter := (summable_prod_of_nonneg (f := fun p : ℤ × ℤ ↦
    Real.exp (-2 * β * |(p.1 : ℝ) - p.2|) * Real.exp (-β * |(p.2 : ℝ) - n₂|))
    (fun _ ↦ by positivity)).1 hprod_x2y2
  have hg_x1_sum : Summable fun x₁ : ℤ ↦ Real.exp (-2 * β * |(x₁ : ℝ) - m|) :=
    ((Equiv.subRight m).summable_iff.2 hg1).congr fun _ ↦ by simp [Int.cast_sub]
  have hg_sum : Summable g := summable_mul_of_summable_norm hg_x1_sum.norm hiter.2.norm
  have htr_tail (R : ℕ) :
      ‖(P * opComm (opComm P Δ₁) B).operatorTrace‖ ≤
        ((d : ℝ) * (2 * K * ∑' x : ℤ × ℤ, g x)) * Real.exp (-β * (R : ℝ)) := by
    let ΔR := indOp d {x : ℤ × ℤ | x.1 = m ∧ x.2.natAbs ≤ R}
    let ER := indOp d {x : ℤ × ℤ | x.1 = m ∧ R < x.2.natAbs}
    have hcomm_trunc : ΔR * switchOp₂ d n₂ = switchOp₂ d n₂ * ΔR := by
      simp only [ΔR, switchOp₂_def, indOp_mul_indOp, Set.inter_comm]
    have hΔR_alg := proj_mul_opComm_opComm_of_comm (D := ΔR) (Y := switchOp₂ d n₂)
      hP_proj.isIdempotentElem.eq hcomm_trunc
    have hPΔRP_mem : P * ΔR * P ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
      exact (TauCeti.OperatorIdealFamily.traceClass ℂ).comp_right_mem_finiteSubmodule
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).comp_left_mem_finiteSubmodule P
          (mem_traceClass_indOp_trunc d m R)) P
    have hTΔR_mem : P * opComm (opComm P ΔR) B ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
      rw [hΔR_alg, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
      exact Submodule.sub_mem _
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).comp_right_mem_finiteSubmodule hPΔRP_mem _)
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).comp_left_mem_finiteSubmodule _ hPΔRP_mem)
    have hTΔR_tr : (P * opComm (opComm P ΔR) B).operatorTrace = 0 := by
      rw [hΔR_alg, ContinuousLinearMap.mul_def (P * ΔR * P),
        ContinuousLinearMap.mul_def (P * switchOp₂ d n₂ * P)]
      have h1 := (TauCeti.OperatorIdealFamily.traceClass ℂ).comp_right_mem_finiteSubmodule
        hPΔRP_mem (P * switchOp₂ d n₂ * P)
      have h2 := (TauCeti.OperatorIdealFamily.traceClass ℂ).comp_left_mem_finiteSubmodule
        (P * switchOp₂ d n₂ * P) hPΔRP_mem
      rw [ContinuousLinearMap.operatorTrace_sub
        (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass h1 b)
        (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass h2 b),
        ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hPΔRP_mem
          (P * switchOp₂ d n₂ * P), sub_self]
    have hsplit_op : P * opComm (opComm P Δ₁) B - P * opComm (opComm P ΔR) B =
        P * opComm (opComm P ER) B := by
      have hER : Δ₁ - ΔR = ER := indOp_eq_m_sub_trunc d m R
      simp only [opComm_def, sub_mul, mul_sub, ← hER]; noncomm_ring
    have hTER_mem : P * opComm (opComm P ER) B ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (LatticeL2 d) (LatticeL2 d)).finiteSubmodule := by
      rw [← hsplit_op]; exact Submodule.sub_mem _ hT_diff hTΔR_mem
    have hTER_tr : (P * opComm (opComm P Δ₁) B).operatorTrace =
        (P * opComm (opComm P ER) B).operatorTrace := by
      have hsub := ContinuousLinearMap.operatorTrace_sub
        (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hT_diff b)
        (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hTΔR_mem b)
      rw [hsplit_op, hTΔR_tr, sub_zero] at hsub; exact hsub.symm
    have hTER_alg : P * opComm (opComm P ER) B = (P * ER) * (B * P) + (P * B) * (ER * P) := by
      simpa only [mul_assoc] using proj_mul_opComm_opComm_eq (D := ER) (Y := switchOp₂ d n₂)
        hP_proj.isIdempotentElem.eq
    have hT₁ (x : ℤ × ℤ) :
        ‖opBlock ((P * ER) * (B * P)) x x‖ ≤ K * Real.exp (-β * (R : ℝ)) * g x := by
      have hterm (y : ℤ × ℤ) : ‖opBlock (P * ER) x y‖ * ‖opBlock (B * P) y x‖ ≤
          if y.1 = m then K * Real.exp (-β * (R : ℝ)) * (Real.exp (-2 * β * |(x.1 : ℝ) - m|) *
            (Real.exp (-2 * β * |(x.2 : ℝ) - y.2|) * Real.exp (-β * |(y.2 : ℝ) - n₂|))) else 0 := by
        dsimp only [ER]; rw [opBlock_mul_indOp, norm_smul]
        by_cases hy : y ∈ {z : ℤ × ℤ | z.1 = m ∧ R < z.2.natAbs}
        · rw [Set.indicator_of_mem hy, Pi.one_apply, norm_one, one_mul,
            ite_eq_left_iff.2 fun h ↦ absurd hy.1 h]
          have hP_xy : ‖opBlock P x y‖ ≤
              C * (Real.exp (-2 * β * |(x.1 : ℝ) - m|) * Real.exp (-2 * β * |(x.2 : ℝ) - y.2|)) :=
            (hP x y).trans_eq
              (by rw [l1Dist_eq_abs_add_abs, hy.1, mul_add, Real.exp_add, mul_assoc])
          have hBP_yx := norm_opBlock_comm_mul_proj_le hC hβ hP n₂ y x
          have htail : Real.exp (-2 * β * |(y.2 : ℝ) - n₂|) ≤ Real.exp (β * |(n₂ : ℝ)|) *
              Real.exp (-β * (R : ℝ)) * Real.exp (-β * |(y.2 : ℝ) - n₂|) := by
            have hy2 : R < y.2.natAbs := hy.2
            have hR : (R : ℝ) ≤ |(y.2 : ℝ)| := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              exact Nat.cast_le.2 hy2.le
            have htri : |(y.2 : ℝ)| ≤ |(y.2 : ℝ) - n₂| + |(n₂ : ℝ)| := by
              simpa [sub_add_cancel] using abs_add_le ((y.2 : ℝ) - n₂) (n₂ : ℝ)
            have hβR : β * (R : ℝ) ≤ β * |(y.2 : ℝ) - n₂| + β * |(n₂ : ℝ)| := by
              have := mul_le_mul_of_nonneg_left (hR.trans htri) hβ.1.le; linarith
            rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
          calc ‖opBlock P x y‖ * ‖opBlock (B * P) y x‖
              ≤ C * (Real.exp (-2 * β * |(x.1 : ℝ) - m|) *
                  Real.exp (-2 * β * |(x.2 : ℝ) - y.2|)) *
                  (C ^ 2 * (2 / β) ^ 2 * (Real.exp (β * |(n₂ : ℝ)|) *
                    Real.exp (-β * (R : ℝ)) * Real.exp (-β * |(y.2 : ℝ) - n₂|))) :=
                mul_le_mul hP_xy (hBP_yx.trans (mul_le_mul_of_nonneg_left htail (by positivity)))
                  (norm_nonneg _) (by positivity)
            _ = K * Real.exp (-β * (R : ℝ)) * (Real.exp (-2 * β * |(x.1 : ℝ) - m|) *
                  (Real.exp (-2 * β * |(x.2 : ℝ) - y.2|) * Real.exp (-β * |(y.2 : ℝ) - n₂|))) := by
                simp only [K]; ring
        · rw [Set.indicator_of_notMem hy, norm_zero, zero_mul, zero_mul]
          split_ifs <;> positivity
      obtain ⟨hs_dom, htsum_eq⟩ :=
        summable_and_tsum_ite_fst m (((hiter.1 x.2).mul_left _).mul_left _)
      have hs : Summable fun y : ℤ × ℤ ↦ ‖opBlock (P * ER) x y‖ * ‖opBlock (B * P) y x‖ :=
        .of_nonneg_of_le (fun _ ↦ by positivity) hterm hs_dom
      refine (norm_opBlock_mul_le (P * ER) (B * P) hs).trans
        ((hs.tsum_le_tsum hterm hs_dom).trans_eq (htsum_eq.trans ?_))
      simp only [tsum_mul_left, g, mul_assoc]
    have hT₂ (x : ℤ × ℤ) :
        ‖opBlock ((P * B) * (ER * P)) x x‖ ≤ K * Real.exp (-β * (R : ℝ)) * g x := by
      have hPadj : adjoint P = P := isSelfAdjoint_iff'.1 hP_proj.isSelfAdjoint
      have hERadj : adjoint ER = ER :=
        isSelfAdjoint_iff'.1 (isStarProjection_indOp d _).isSelfAdjoint
      have hSadj : adjoint (switchOp₂ d n₂) = switchOp₂ d n₂ := by
        rw [switchOp₂_def]; exact isSelfAdjoint_iff'.1 (isStarProjection_indOp d _).isSelfAdjoint
      have hBadj : adjoint B = -B := by
        simp only [B, opComm_def, map_sub, ContinuousLinearMap.mul_def, adjoint_comp,
          hPadj, hSadj, neg_sub]
      have hadj : adjoint ((P * ER) * (B * P)) = -((P * B) * (ER * P)) := by
        simp only [ContinuousLinearMap.mul_def, adjoint_comp, hPadj, hERadj, hBadj,
          comp_neg, neg_comp, comp_assoc]
      calc ‖opBlock ((P * B) * (ER * P)) x x‖
          = ‖opBlock (-((P * B) * (ER * P))) x x‖ := by rw [opBlock_neg, norm_neg]
        _ = ‖opBlock (adjoint ((P * ER) * (B * P))) x x‖ := by rw [hadj]
        _ = ‖adjoint (opBlock ((P * ER) * (B * P)) x x)‖ := by rw [opBlock_adjoint]
        _ = ‖opBlock ((P * ER) * (B * P)) x x‖ := LinearIsometryEquiv.norm_map _ _
        _ ≤ K * Real.exp (-β * (R : ℝ)) * g x := hT₁ x
    have hdiag_TER (x : ℤ × ℤ) :
        ‖opBlock (P * opComm (opComm P ER) B) x x‖ ≤ 2 * K * Real.exp (-β * (R : ℝ)) * g x := by
      rw [hTER_alg, opBlock_add]
      exact (norm_add_le _ _).trans ((add_le_add (hT₁ x) (hT₂ x)).trans_eq (by ring))
    have hs_diag : Summable fun x : ℤ × ℤ ↦ ‖opBlock (P * opComm (opComm P ER) B) x x‖ :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiag_TER (hg_sum.mul_left _)
    rw [hTER_tr]
    calc ‖(P * opComm (opComm P ER) B).operatorTrace‖
        ≤ (d : ℝ) * ∑' x : ℤ × ℤ, ‖opBlock (P * opComm (opComm P ER) B) x x‖ :=
          norm_operatorTrace_le_mul_tsum_opBlock_diag _ hTER_mem hs_diag
      _ ≤ (d : ℝ) * ∑' x : ℤ × ℤ, 2 * K * Real.exp (-β * (R : ℝ)) * g x :=
          mul_le_mul_of_nonneg_left (hs_diag.tsum_le_tsum hdiag_TER (hg_sum.mul_left _))
            (Nat.cast_nonneg d)
      _ = ((d : ℝ) * (2 * K * ∑' x : ℤ × ℤ, g x)) * Real.exp (-β * (R : ℝ)) := by
          rw [tsum_mul_left]; ring
  set M₀ : ℝ := (d : ℝ) * (2 * K * ∑' x : ℤ × ℤ, g x)
  have htend : Tendsto (fun R : ℕ ↦ M₀ * Real.exp (-β * (R : ℝ))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun R : ℕ ↦ Real.exp (-(β * (R : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
        (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hβ.1
    simpa [neg_mul] using hexp.const_mul M₀
  exact norm_eq_zero.1 (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall htr_tail))
    (norm_nonneg _))

private lemma operatorTrace_proj_comm_switchOp₂_step {d : ℕ}
    {P : LatticeL2 d →L[ℂ] LatticeL2 d} (hP_proj : IsStarProjection P)
    {C β : ℝ} (hC : 0 < C) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hP : ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (n₁ m : ℤ) :
    (P * opComm (opComm P (switchOp₁ d n₁)) (opComm P (switchOp₂ d m))).operatorTrace =
      (P * opComm (opComm P (switchOp₁ d n₁)) (opComm P (switchOp₂ d (m + 1)))).operatorTrace := by
  let P' := swapOp d * P * swapOp d
  have hP'_proj : IsStarProjection P' :=
    isStarProjection_conj hP_proj (swapOp_mul_swapOp d) (adjoint_swapOp d)
  have hP' (x y : ℤ × ℤ) : ‖opBlock P' x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y) := by
    rw [opBlock_swap_conj]
    have hd : l1Dist (x.2, x.1) (y.2, y.1) = l1Dist x y := by
      simp only [l1Dist_eq_abs_add_abs]; ring
    exact (hP (x.2, x.1) (y.2, y.1)).trans_eq (by rw [hd])
  have htr_swap (k : ℤ) :
      (P * opComm (opComm P (switchOp₁ d n₁)) (opComm P (switchOp₂ d k))).operatorTrace =
        -(P' * opComm (opComm P' (switchOp₁ d k)) (opComm P' (switchOp₂ d n₁))).operatorTrace := by
    have hneg : -(P * opComm (opComm P (switchOp₁ d n₁)) (opComm P (switchOp₂ d k))) =
        P * opComm (opComm P (switchOp₂ d k)) (opComm P (switchOp₁ d n₁)) := by
      rw [opComm_swap, mul_neg, neg_neg]
    have hconj : swapOp d * (-(P * opComm (opComm P (switchOp₁ d n₁))
          (opComm P (switchOp₂ d k)))) * swapOp d =
        P' * opComm (opComm P' (switchOp₁ d k)) (opComm P' (switchOp₂ d n₁)) := by
      rw [hneg, ← conj_mul (swapOp_mul_swapOp d), conj_opComm (swapOp_mul_swapOp d),
        conj_opComm (swapOp_mul_swapOp d), conj_opComm (swapOp_mul_swapOp d),
        swap_conj_switchOp₂, swap_conj_switchOp₁]
    have hT_mem := Submodule.neg_mem _ (mem_traceClass_proj_comm_switch hC hβ hP (n₁, k))
    rw [← hconj, conj_operatorTrace_eq (swapOp_mul_swapOp d) hT_mem, operatorTrace_neg, neg_neg]
  rw [htr_swap m, htr_swap (m + 1), operatorTrace_proj_comm_switchOp₁_step hP'_proj hC hβ hP' m n₁]

/-- Switch-translation invariance (`\label{prop:1}` / `\cite{EGS05}` Lemma 7(ii)): for any
orthogonal projection $P$ on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$ with exponential off-diagonal
kernel decay $\|P(\mathbf{x}, \mathbf{y})\| \le C e^{-2\beta|\mathbf{x}-\mathbf{y}|}$ and every
shift $\mathbf{n} = (n_1, n_2) \in \mathbb{Z}^2$,
$P [[P, \Lambda_1(\cdot - n_1)], [P, \Lambda_2(\cdot - n_2)]]$ is trace-class and has the same
operator trace as at $\mathbf{n} = 0$. -/
theorem operatorTrace_proj_comm_switch_eq_of_exp_decay {d : ℕ}
    {P : LatticeL2 d →L[ℂ] LatticeL2 d} (hP_proj : IsStarProjection P)
    (hP_decay : ∃ C > 0, ∃ β ∈ Set.Ioc (0 : ℝ) 1,
      ∀ x y : ℤ × ℤ, ‖opBlock P x y‖ ≤ C * Real.exp (-2 * β * l1Dist x y))
    (n : ℤ × ℤ) :
    P * opComm (opComm P (switchOp₁ d n.1)) (opComm P (switchOp₂ d n.2)) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (LatticeL2 d) (LatticeL2 d)).finiteSubmodule ∧
      (P * opComm (opComm P (switchOp₁ d n.1)) (opComm P (switchOp₂ d n.2))).operatorTrace =
        (P * opComm (opComm P (switchOp₁ d 0)) (opComm P (switchOp₂ d 0))).operatorTrace := by
  obtain ⟨C, hC, β, hβ, hP⟩ := hP_decay
  refine ⟨mem_traceClass_proj_comm_switch hC hβ hP n, ?_⟩
  let f : ℤ → ℤ → ℂ := fun a b ↦
    (P * opComm (opComm P (switchOp₁ d a)) (opComm P (switchOp₂ d b))).operatorTrace
  have hf1 (b a : ℤ) : f a b = f 0 b := by
    induction a using Int.induction_on with
    | zero => rfl
    | succ k ih => exact (operatorTrace_proj_comm_switchOp₁_step hP_proj hC hβ hP k b).symm.trans ih
    | pred k ih =>
      have hstep := operatorTrace_proj_comm_switchOp₁_step hP_proj hC hβ hP (-(k : ℤ) - 1) b
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hstep; exact hstep.trans ih
  have hf2 (b : ℤ) : f 0 b = f 0 0 := by
    induction b using Int.induction_on with
    | zero => rfl
    | succ k ih => exact (operatorTrace_proj_comm_switchOp₂_step hP_proj hC hβ hP 0 k).symm.trans ih
    | pred k ih =>
      have hstep := operatorTrace_proj_comm_switchOp₂_step hP_proj hC hβ hP 0 (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hstep; exact hstep.trans ih
  exact (hf1 n.2 n.1).trans (hf2 n.2)

end Papers.arxiv_2311_00918
