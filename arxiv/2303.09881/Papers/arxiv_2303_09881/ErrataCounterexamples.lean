module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Kreimeier, Sebastian Pokutta, Andrea
   Walther, Zev Woodstock, "On a Frank-Wolfe Approach for Abs-smooth Functions",
   arXiv:2303.09881, https://arxiv.org/abs/2303.09881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09881.Defs
public import PaperLib.Optimization.Nonconvex.AbsSmooth.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Counterexample and Sharpness Witnesses (`arXiv:2303.09881v2`)

Provides concrete, machine-checked witnesses on genuine `AbsSmoothForm` carriers:

1. **Sharpness of the factor `2` in Theorem 2.5**: in `arXiv:2303.09881v2`, the proof of Theorem 2.5
   uses the sharp integral-test bound $\sum_{k=0}^{t-1} 1/\sqrt{1+k} \le 2\sqrt{t}$. We prove
   $\sqrt{t} < \sum_{k=0}^{t-1} 1/\sqrt{1+k}$ for every $t \ge 2$ and instantiate a genuine
   `AbsSmoothForm 2 1 0` ASFW trajectory satisfying all hypotheses of Theorem 2.5, confirming that
   the factor $2$ cannot be omitted.
2. **Remark 2.6(3) short-step sign slip**: the short-step formula is printed without a minus
   sign as $\alpha_t = \min\{1, \Delta f(x_t; v_t - x_t) / (2\gamma\|v_t - x_t\|^2)\}$. On a
   genuine convex abs-smooth instance (`f(x) = x_0` on `[-1, 1]`), for every `γ > 0`, this
   un-negated formula yields `α_0 = -1/(4γ) < 0`, sends `x_1` outside `[-1, 1]`, and strictly
   increases the objective `f(x_1) > f(x_0)`.

## Main declarations

- `Papers.arxiv_2303_09881.not_sum_one_div_sqrt_add_one_le_sqrt_two`,
  `Papers.arxiv_2303_09881.not_sum_one_div_sqrt_add_one_le_sqrt_of_two_le`,
  `Papers.arxiv_2303_09881.theorem25_step_sum_counterexample`:
  sharpness witness showing that the unscaled bound $\sum_{k=0}^{t-1} 1/\sqrt{1+k} \le \sqrt{t}$
  fails for all $t \ge 2$, so the factor `2` in Theorem 2.5 (`arXiv:2303.09881v2`) is necessary.
- `Papers.arxiv_2303_09881.errata2_unnegated_shortStep_counterexample`:
  disproof of the un-negated short-step size formula in Remark 2.6(3).
-/

public section

open Filter Finset Metric Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2303_09881

open PaperLib.Optimization PaperLib.Optimization.AbsSmoothForm

/-! ### Internal coordinate helpers on `EuclideanSpace ℝ (Fin 1)` -/

section CoordHelpers

/-- Continuous linear functional extracting the `0`-th coordinate of `EuclideanSpace ℝ (Fin 1)`. -/
private noncomputable def coord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap

private lemma coord0CLM_apply (x : EuclideanSpace ℝ (Fin 1)) : coord0CLM x = x 0 := rfl

private lemma continuous_coord0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  coord0CLM.continuous

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simpa using Real.sqrt_sq_eq_abs (x 0)

private lemma contDiff_coord0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  coord0CLM.contDiff

private lemma contDiff_coord0_sq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2) := by
  simpa [sq] using ContDiff.mul contDiff_coord0 contDiff_coord0

end CoordHelpers

/-! ### Witness 1: Necessity of the factor `2` in Theorem 2.5 -/

section Errata1

/-- At `t = 2`, $\sum_{k=0}^{1} 1/\sqrt{1+k} = 1 + 1/\sqrt{2} > \sqrt{2}$. -/
theorem not_sum_one_div_sqrt_add_one_le_sqrt_two :
    Real.sqrt 2 < ∑ k ∈ Finset.range 2, (1 : ℝ) / Real.sqrt (1 + (k : ℝ)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1_lt_sqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith
  have hmul : Real.sqrt 2 * Real.sqrt 2 < (1 + (Real.sqrt 2)⁻¹) * Real.sqrt 2 := by
    calc
      Real.sqrt 2 * Real.sqrt 2 = 2 := by nlinarith
      _ < Real.sqrt 2 + 1 := by linarith
      _ = (1 + (Real.sqrt 2)⁻¹) * Real.sqrt 2 := by
          field_simp [hsqrt2_pos.ne']
  exact lt_of_mul_lt_mul_right hmul hsqrt2_pos.le

/-- For every `t ≥ 2`, the unscaled bound $\sum_{k=0}^{t-1} 1/\sqrt{1+k} \le \sqrt{t}$ fails
strictly, confirming that the factor `2` in Theorem 2.5 (`arXiv:2303.09881v2`) is necessary. -/
theorem not_sum_one_div_sqrt_add_one_le_sqrt_of_two_le {t : ℕ} (ht : 2 ≤ t) :
    Real.sqrt (t : ℝ) < ∑ k ∈ Finset.range t, (1 : ℝ) / Real.sqrt (1 + (k : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  induction m with
  | zero =>
      simpa using not_sum_one_div_sqrt_add_one_le_sqrt_two
  | succ m ih =>
      have hih := ih (by omega)
      rw [Finset.sum_range_succ]
      set s : ℝ := ((m + 2 : ℕ) : ℝ)
      have hs0 : 0 ≤ s := Nat.cast_nonneg _
      have ha_nonneg : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
      have hb_pos : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr (by positivity)
      have hs_le : s ≤ Real.sqrt s * Real.sqrt (1 + s) := by
        calc
          s = Real.sqrt s * Real.sqrt s := (Real.mul_self_sqrt hs0).symm
          _ ≤ Real.sqrt s * Real.sqrt (1 + s) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) ha_nonneg
      have hstep : Real.sqrt (1 + s) ≤ Real.sqrt s + 1 / Real.sqrt (1 + s) := by
        have hmul : Real.sqrt (1 + s) * Real.sqrt (1 + s) ≤
            (Real.sqrt s + 1 / Real.sqrt (1 + s)) * Real.sqrt (1 + s) := by
          calc
            Real.sqrt (1 + s) * Real.sqrt (1 + s) = 1 + s := Real.mul_self_sqrt (by positivity)
            _ ≤ Real.sqrt s * Real.sqrt (1 + s) + 1 := by linarith
            _ = (Real.sqrt s + 1 / Real.sqrt (1 + s)) * Real.sqrt (1 + s) := by
                field_simp [hb_pos.ne']
        exact le_of_mul_le_mul_right hmul hb_pos
      have hcast : Real.sqrt ((m + 2 + 1 : ℕ) : ℝ) = Real.sqrt (1 + s) := by
        congr 1
        dsimp [s]
        push_cast
        ring
      rw [hcast]
      dsimp [s] at hstep
      linarith

/-- Smooth quadratic `AbsSmoothForm 2 1 0` representing $f(x) = x_0^2$ on $\mathbb{R}^1$. -/
noncomputable def errata1Form : AbsSmoothForm 2 1 0 :=
  ofContDiff contDiff_coord0_sq

/-- Compact convex feasible interval $[0, 1] \subset \mathbb{R}^1$. -/
def errata1Set : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

/-- `errata1Set` is nonempty. -/
theorem errata1Set_nonempty : errata1Set.Nonempty :=
  ⟨WithLp.toLp 2 ![0], by simp [errata1Set]⟩

/-- `errata1Set` is compact. -/
theorem errata1Set_isCompact : IsCompact errata1Set := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_Icc.preimage continuous_coord0, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [norm_fin1_eq_abs]
  obtain ⟨h0, h1⟩ := hx
  rw [abs_le]
  exact ⟨by linarith, h1⟩

/-- `errata1Set` is convex. -/
theorem errata1Set_convex : Convex ℝ errata1Set := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have hlin : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  refine ⟨?_, ?_⟩ <;> rw [hlin] <;> nlinarith

/-- Iterates of ASFW on `errata1Form` over `[0, 1]` starting at `x_0 = 1` with `v_t = 0`. -/
noncomputable def errata1X : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 ![1]
  | t + 1 =>
      let αt := 1 / Real.sqrt (1 + (t : ℝ))
      (1 - αt) • errata1X t + αt • 0

/-- Subproblem minimizers `v_t = 0` for `errata1Form` on `[0, 1]`. -/
noncomputable def errata1V : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0

private lemma errata1X_coord_nonneg : ∀ t : ℕ, 0 ≤ errata1X t 0
  | 0 => by simp [errata1X]
  | t + 1 => by
      have ih := errata1X_coord_nonneg t
      have hα_le1 : 1 / Real.sqrt (1 + (t : ℝ)) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        exact Real.le_sqrt_of_sq_le (by linarith [Nat.cast_nonneg (α := ℝ) t])
      simp only [errata1X, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        mul_zero, add_zero]
      exact mul_nonneg (sub_nonneg.mpr hα_le1) ih

/-- `(errata1X, errata1V)` is a valid ASFW iterate sequence with `α_t = 1 / √(1 + t)`. -/
theorem errata1_isASFWSequence :
    IsASFWSequence errata1Form errata1Set (fun k ↦ 1 / Real.sqrt (1 + (k : ℝ)))
      errata1X errata1V := by
  rw [isASFWSequence_def]
  refine ⟨by simp [errata1Set, errata1X], ?_, ?_, fun _ ↦ rfl⟩
  · intro t
    refine ⟨div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity)), ?_⟩
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    exact Real.le_sqrt_of_sq_le (by linarith [Nat.cast_nonneg (α := ℝ) t])
  · intro t
    have hαt : 0 < 1 / Real.sqrt (1 + (t : ℝ)) :=
      div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))
    dsimp [errata1Form]
    rw [isASFWSubproblemSol_ofContDiff_iff (by decide) contDiff_coord0_sq errata1Set
      (errata1X t) hαt (errata1V t)]
    refine ⟨by simp [errata1Set, errata1V], fun w hw ↦ ?_⟩
    have hfderiv : ∀ z : EuclideanSpace ℝ (Fin 1),
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2) (errata1X t) z =
          2 * errata1X t 0 * z 0 := by
      intro z
      have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 * y 0)
          (errata1X t 0 • coord0CLM + errata1X t 0 • coord0CLM) (errata1X t) :=
        coord0CLM.hasFDerivAt.mul coord0CLM.hasFDerivAt
      have hhas : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2)
          (errata1X t 0 • coord0CLM + errata1X t 0 • coord0CLM) (errata1X t) := by
        simpa only [sq] using hmul
      rw [hhas.fderiv]
      simp only [add_apply, smul_apply, coord0CLM_apply, smul_eq_mul]
      ring
    rw [hfderiv (errata1V t), hfderiv w]
    simp only [errata1V, PiLp.zero_apply, mul_zero]
    have hx0 := errata1X_coord_nonneg t
    have hw0 : 0 ≤ w 0 := hw.1
    positivity

/-- Full Theorem 2.5 instantiation showing that the unscaled inequality
$\sum_{k=0}^{t-1} \alpha_k \le \sqrt{t}$ fails for every `t ≥ 2` on a genuine
`AbsSmoothForm 2 1 0`, confirming the necessity of the factor `2` in Theorem 2.5. -/
theorem theorem25_step_sum_counterexample :
    ∃ (R : AbsSmoothForm 2 1 0) (C : Set (EuclideanSpace ℝ (Fin 1)))
      (x v : ℕ → EuclideanSpace ℝ (Fin 1)),
      C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
        IsASFWSequence R C (fun k ↦ 1 / Real.sqrt (1 + (k : ℝ))) x v ∧
        ∀ t : ℕ, 2 ≤ t →
          ¬ (∑ k ∈ Finset.range t, (1 : ℝ) / Real.sqrt (1 + (k : ℝ)) ≤ Real.sqrt (t : ℝ)) :=
  ⟨errata1Form, errata1Set, errata1X, errata1V,
    errata1Set_nonempty, errata1Set_isCompact, errata1Set_convex, errata1_isASFWSequence,
    fun _ ht ↦ not_le.mpr (not_sum_one_div_sqrt_add_one_le_sqrt_of_two_le ht)⟩

end Errata1

/-! ### Counterexample 2: Missing minus sign in Remark 2.6(3) -/

section Errata2

/-- Linear `AbsSmoothForm 2 1 0` representing $f(x) = x_0$ on $\mathbb{R}^1$. -/
noncomputable def errata2Form : AbsSmoothForm 2 1 0 :=
  ofContDiff contDiff_coord0

/-- Compact convex feasible interval $[-1, 1] \subset \mathbb{R}^1$. -/
def errata2Set : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Initial non-optimal feasible point $x_0 = 1 \in [-1, 1]$. -/
noncomputable def errata2X0 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

/-- Exact subproblem minimizer $v_0 = -1 \in [-1, 1]$. -/
noncomputable def errata2V0 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![-1]

/-- `errata2Set` is nonempty. -/
theorem errata2Set_nonempty : errata2Set.Nonempty :=
  ⟨errata2X0, by simp [errata2Set, errata2X0]⟩

/-- `errata2Set` is compact. -/
theorem errata2Set_isCompact : IsCompact errata2Set := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_Icc.preimage continuous_coord0, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [norm_fin1_eq_abs]
  obtain ⟨h0, h1⟩ := hx
  rw [abs_le]
  exact ⟨h0, h1⟩

/-- `errata2Set` is convex. -/
theorem errata2Set_convex : Convex ℝ errata2Set := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have hlin : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  refine ⟨?_, ?_⟩ <;> rw [hlin] <;> nlinarith

/-- The abs-linearization of `errata2Form` at `errata2X0` is convex on `Set.univ`. -/
theorem errata2Form_absLinearize_convex :
    ConvexOn ℝ Set.univ (errata2Form.absLinearize errata2X0) := by
  have heq : errata2Form.absLinearize errata2X0 = fun dx : EuclideanSpace ℝ (Fin 1) ↦ dx 0 := by
    ext dx
    dsimp [errata2Form]
    rw [absLinearize_ofContDiff (by decide) contDiff_coord0]
    have hhas : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) coord0CLM errata2X0 :=
      coord0CLM.hasFDerivAt
    rw [hhas.fderiv]
    rfl
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact le_rfl

/-- `errata2V0` solves the unscaled subproblem `argmin_{v ∈ [-1, 1]} Δf(x_0; v - x_0)`. -/
theorem errata2V0_subproblemSol :
    IsASFWSubproblemSol errata2Form errata2Set errata2X0 1 errata2V0 := by
  dsimp [errata2Form]
  rw [isASFWSubproblemSol_ofContDiff_iff (by decide) contDiff_coord0 errata2Set errata2X0
    zero_lt_one errata2V0]
  have hfderiv : ∀ z : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) errata2X0 z = z 0 := by
    intro z
    have hhas : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) coord0CLM errata2X0 :=
      coord0CLM.hasFDerivAt
    rw [hhas.fderiv]
    rfl
  refine ⟨by simp [errata2Set, errata2V0], fun w hw ↦ ?_⟩
  rw [hfderiv errata2V0, hfderiv w]
  have hv0 : errata2V0 0 = -1 := by simp [errata2V0]
  rw [hv0]
  exact hw.1

/-- Disproof of the un-negated short-step size formula in Remark 2.6(3):
for every `γ > 0`, `α_raw := min 1 (Δf(x_0; v_0 - x_0) / (2 γ ‖v_0 - x_0‖^2))` is strictly negative,
drives `x_1 = (1 - α_raw) x_0 + α_raw v_0` strictly outside `C = [-1, 1]`, and strictly increases
the objective `f(x_1) > f(x_0)`. -/
theorem errata2_unnegated_shortStep_counterexample {γ : ℝ} (hγ : 0 < γ) :
    let α_raw :=
      min 1 (errata2Form.absLinearize errata2X0 (errata2V0 - errata2X0) /
        (2 * γ * ‖errata2V0 - errata2X0‖ ^ 2))
    let x₁ := (1 - α_raw) • errata2X0 + α_raw • errata2V0
    α_raw < 0 ∧ x₁ ∉ errata2Set ∧ errata2Form.eval errata2X0 < errata2Form.eval x₁ := by
  intro α_raw x₁
  have hlin : errata2Form.absLinearize errata2X0 (errata2V0 - errata2X0) = -2 := by
    dsimp [errata2Form]
    rw [absLinearize_ofContDiff (by decide) contDiff_coord0]
    have hhas : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) coord0CLM errata2X0 :=
      coord0CLM.hasFDerivAt
    rw [hhas.fderiv]
    simp [coord0CLM_apply, errata2V0, errata2X0]
    norm_num
  have hnorm : ‖errata2V0 - errata2X0‖ = 2 := by
    rw [norm_fin1_eq_abs]
    simp [errata2V0, errata2X0]
    norm_num
  have hratio : errata2Form.absLinearize errata2X0 (errata2V0 - errata2X0) /
      (2 * γ * ‖errata2V0 - errata2X0‖ ^ 2) = -1 / (4 * γ) := by
    rw [hlin, hnorm]
    field_simp [hγ.ne']
    ring
  have hratio_neg : -1 / (4 * γ) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hα_eq : α_raw = -1 / (4 * γ) := by
    dsimp [α_raw]
    rw [hratio]
    exact min_eq_right (by linarith)
  have hx1_coord : x₁ 0 = 1 + 1 / (2 * γ) := by
    dsimp [x₁]
    rw [hα_eq]
    simp only [errata2X0, errata2V0, Matrix.cons_val_zero]
    field_simp [hγ.ne']
    ring
  have hstep_pos : 0 < 1 / (2 * γ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · intro hx1_mem
    have hle1 : x₁ 0 ≤ 1 := hx1_mem.2
    linarith
  · dsimp [errata2Form]
    rw [eval_ofContDiff_apply, eval_ofContDiff_apply, hx1_coord]
    simp only [errata2X0, Matrix.cons_val_zero]
    linarith

end Errata2

end Papers.arxiv_2303_09881
