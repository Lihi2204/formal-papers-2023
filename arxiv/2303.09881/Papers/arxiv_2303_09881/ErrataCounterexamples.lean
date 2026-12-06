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
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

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
3. **Failure of Theorem 1.4 at `d = 1`**: Definition 1.1 (line 397) remarks that any `d ≥ 1`
   suffices, but every $C^1$ function belongs to $\mathcal{C}^1_{\abs}$. On
   `f(x) = x_0 * √|x_0|`, no `γ > 0` satisfies the quadratic remainder bound of Theorem 1.4
   on `(-1, 1) ⊂ [-1, 1]`, showing that `2 ≤ d` is mathematically necessary.
4. **Failure of the Section 2.3 `α_t = 2/(t+2)` rate without convex abs-linearizations**:
   Section 2.3 (lines 952–956) claims $\mathcal{O}(1/t)$ objective convergence under the
   star-convexity inequality `Δf(x_t; x_* - x_t) ≤ f(x_*) - f(x_t)` alone. We construct a
   1D $C^2$ abs-smooth polynomial `f(x) = φ(x_0) - |ψ(x_0)|` on `[0, 1]` with unique global
   minimizer `x_* = 0` and a valid ASFW sequence satisfying `hstar` at every step that stays
   stuck at `x_t = 1` with `f(x_t) - f(x_*) = 1/16 > 0` for all `t ≥ 1`.

## Main declarations

- `Papers.arxiv_2303_09881.not_sum_one_div_sqrt_add_one_le_sqrt_two`,
  `Papers.arxiv_2303_09881.not_sum_one_div_sqrt_add_one_le_sqrt_of_two_le`,
  `Papers.arxiv_2303_09881.theorem25_step_sum_counterexample`:
  sharpness witness showing that the unscaled bound $\sum_{k=0}^{t-1} 1/\sqrt{1+k} \le \sqrt{t}$
  fails for all $t \ge 2$, so the factor `2` in Theorem 2.5 (`arXiv:2303.09881v2`) is necessary.
- `Papers.arxiv_2303_09881.errata2_unnegated_shortStep_counterexample`:
  disproof of the un-negated short-step size formula in Remark 2.6(3).
- `Papers.arxiv_2303_09881.theorem14_d_eq_1_counterexample`:
  disproof of Theorem 1.4 (`exists_piecewiseLinear_quadratic_approx`) at `d = 1`.
- `Papers.arxiv_2303_09881.starConvex_rate_without_convex_absLinearize_counterexample`:
  disproof of the Section 2.3 `O(1/t)` rate for `α_t = 2/(t+2)` without convexity of
  `Δf(x_t; ·)`.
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
@[nolint defsWithUnderscore]
noncomputable def errata1Form : AbsSmoothForm 2 1 0 :=
  ofContDiff contDiff_coord0_sq

/-- Compact convex feasible interval $[0, 1] \subset \mathbb{R}^1$. -/
@[nolint defsWithUnderscore]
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
@[nolint defsWithUnderscore]
noncomputable def errata1X : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 ![1]
  | t + 1 =>
      let αt := 1 / Real.sqrt (1 + (t : ℝ))
      (1 - αt) • errata1X t + αt • 0

/-- Subproblem minimizers `v_t = 0` for `errata1Form` on `[0, 1]`. -/
@[nolint defsWithUnderscore]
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
@[nolint defsWithUnderscore]
noncomputable def errata2Form : AbsSmoothForm 2 1 0 :=
  ofContDiff contDiff_coord0

/-- Compact convex feasible interval $[-1, 1] \subset \mathbb{R}^1$. -/
@[nolint defsWithUnderscore]
def errata2Set : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Initial non-optimal feasible point $x_0 = 1 \in [-1, 1]$. -/
@[nolint defsWithUnderscore]
noncomputable def errata2X0 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

/-- Exact subproblem minimizer $v_0 = -1 \in [-1, 1]$. -/
@[nolint defsWithUnderscore]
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

/-! ### Witness 3: Failure of Theorem 1.4 at `d = 1` -/

section Theorem14Counterexample

private noncomputable def c1ScalarFun (r : ℝ) : ℝ := r * Real.sqrt |r|

private lemma hasDerivAt_c1ScalarFun (t : ℝ) :
    HasDerivAt c1ScalarFun ((3 / 2 : ℝ) * Real.sqrt |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hsqrt : HasDerivAt (fun r : ℝ ↦ Real.sqrt (-r))
        (-1 / (2 * Real.sqrt (-t))) t :=
      ((hasDerivAt_id t).neg).sqrt (by change -t ≠ 0; linarith)
    have hmul : HasDerivAt (fun r : ℝ ↦ r * Real.sqrt (-r))
        (1 * Real.sqrt (-t) + t * (-1 / (2 * Real.sqrt (-t)))) t :=
      (hasDerivAt_id t).mul hsqrt
    have hval : 1 * Real.sqrt (-t) + t * (-1 / (2 * Real.sqrt (-t))) =
        (3 / 2 : ℝ) * Real.sqrt |t| := by
      have hpos : 0 < -t := by linarith
      have hs : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr hpos
      have hsq : Real.sqrt (-t) * Real.sqrt (-t) = -t := Real.mul_self_sqrt hpos.le
      rw [abs_of_neg ht]
      field_simp [hs.ne']
      linarith
    rw [hval] at hmul
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ht] with r hr
    simp [c1ScalarFun, abs_of_neg hr]
  · simp only [abs_zero, Real.sqrt_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hcont : ContinuousAt (fun r : ℝ ↦ Real.sqrt |r|) 0 :=
      (Real.continuous_sqrt.comp continuous_abs).continuousAt
    have h0 : Real.sqrt |(0 : ℝ)| = 0 := by simp
    have hnorm : Filter.Tendsto (fun r : ℝ ↦ Real.sqrt |r|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have htend : Filter.Tendsto (fun r : ℝ ↦ Real.sqrt |r|) (nhdsWithin 0 {0}ᶜ)
          (nhds (Real.sqrt |(0 : ℝ)|)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at htend
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine hnorm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := hr
    simp only [slope_def_field, c1ScalarFun, sub_zero, zero_mul]
    rw [mul_div_cancel_left₀ _ hr0, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  · have hsqrt : HasDerivAt (fun r : ℝ ↦ Real.sqrt r) (1 / (2 * Real.sqrt t)) t :=
      (hasDerivAt_id t).sqrt ht.ne'
    have hmul : HasDerivAt (fun r : ℝ ↦ r * Real.sqrt r)
        (1 * Real.sqrt t + t * (1 / (2 * Real.sqrt t))) t :=
      (hasDerivAt_id t).mul hsqrt
    have hval : 1 * Real.sqrt t + t * (1 / (2 * Real.sqrt t)) =
        (3 / 2 : ℝ) * Real.sqrt |t| := by
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
      rw [abs_of_pos ht]
      field_simp [hs.ne']
      linarith
    rw [hval] at hmul
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht] with r hr
    simp [c1ScalarFun, abs_of_pos hr]

private lemma contDiff_c1ScalarFun : ContDiff ℝ 1 c1ScalarFun := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun t ↦ (hasDerivAt_c1ScalarFun t).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ c1ScalarFun =
      fun t : ℝ ↦ ((3 / 2 : ℝ) * Real.sqrt |t|) • ContinuousLinearMap.id ℝ ℝ := by
    funext t
    apply ContinuousLinearMap.ext
    intro x
    rw [(hasDerivAt_c1ScalarFun t).hasFDerivAt.fderiv]
    simp [smul_eq_mul, mul_comm]
  rw [hfderiv]
  exact (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)).smul continuous_const

private lemma contDiff_c1CounterexampleFun :
    ContDiff ℝ (1 : ℕ) (fun x : EuclideanSpace ℝ (Fin 1) ↦ c1ScalarFun (x 0)) := by
  simpa only [Function.comp_def, coord0CLM_apply, Nat.cast_one] using
    contDiff_c1ScalarFun.comp (coord0CLM.contDiff (n := 1))

/-- Smooth $C^1$ abs-smooth form `AbsSmoothForm 1 1 0` representing $f(x) = x_0 \sqrt{|x_0|}$. -/
@[nolint defsWithUnderscore]
noncomputable def c1CounterexampleForm : AbsSmoothForm 1 1 0 :=
  ofContDiff contDiff_c1CounterexampleFun

/-- Open interval `D = (-1, 1) ⊂ ℝ¹`. -/
@[nolint defsWithUnderscore]
def c1CounterexampleOpen : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | |x 0| < 1}

/-- Compact convex interval `K = [-1, 1] ⊂ ℝ¹`. -/
@[nolint defsWithUnderscore]
def c1CounterexampleCompact : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | |x 0| ≤ 1}

/-- Disproof of Theorem 1.4 (`exists_piecewiseLinear_quadratic_approx`) at `d = 1`:
the $C^1$ function $f(x) = x_0 \sqrt{|x_0|}$ lies in $\mathcal{C}^1_{\abs}(\mathbb{R})$, yet no
$\gamma > 0$ satisfies
$|f(x) - f(\bar{x}) - \Delta f(\bar{x}; x - \bar{x})| \le \gamma \|x - \bar{x}\|^2$
on `D = (-1, 1) ⊂ K = [-1, 1]`. -/
theorem theorem14_d_eq_1_counterexample :
    ∃ (R : AbsSmoothForm 1 1 0) (D K : Set (EuclideanSpace ℝ (Fin 1))),
      D ⊆ K ∧ IsOpen D ∧ IsCompact K ∧ Convex ℝ K ∧
      ¬ ∃ γ > 0, ∀ x ∈ D, ∀ xBar ∈ D,
        |R.eval x - R.eval xBar - R.absLinearize xBar (x - xBar)| ≤ γ * ‖x - xBar‖ ^ 2 := by
  refine ⟨c1CounterexampleForm, c1CounterexampleOpen, c1CounterexampleCompact, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact le_of_lt (by simpa [c1CounterexampleOpen] using hx)
  · exact isOpen_lt (continuous_abs.comp continuous_coord0) continuous_const
  · rw [Metric.isCompact_iff_isClosed_bounded]
    refine ⟨isClosed_le (continuous_abs.comp continuous_coord0) continuous_const, ?_⟩
    rw [isBounded_iff_forall_norm_le]
    exact ⟨1, fun x hx ↦ by rw [norm_fin1_eq_abs]; exact hx⟩
  · intro x hx y hy a b ha hb hab
    change |a * x 0 + b * y 0| ≤ 1
    calc
      |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by
            gcongr
            · exact hx
            · exact hy
      _ = 1 := by linarith
  · rintro ⟨γ, hγ, hbound⟩
    set c : ℝ := 2 * (γ + 1)
    have hc_pos : 0 < c := by linarith
    have hc_gt1 : 1 < c := by linarith
    set r : ℝ := 1 / c ^ 2
    have hr_pos : 0 < r := by positivity
    have hr_lt1 : r < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    set x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![r]
    have hx_mem : x ∈ c1CounterexampleOpen := by
      change |x 0| < 1
      simpa [x, abs_of_pos hr_pos] using hr_lt1
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ c1CounterexampleOpen := by
      change |(0 : EuclideanSpace ℝ (Fin 1)) 0| < 1
      simp
    have hspec := hbound x hx_mem 0 h0_mem
    have heval0 : c1CounterexampleForm.eval 0 = 0 := by
      dsimp [c1CounterexampleForm]
      rw [eval_ofContDiff_apply]
      simp [c1ScalarFun]
    have hfderiv0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ c1ScalarFun (y 0)) 0 = 0 := by
      have hhas0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ c1ScalarFun (y 0))
          ((ContinuousLinearMap.toSpanSingleton ℝ ((3 / 2 : ℝ) * Real.sqrt |(0 : ℝ)|)).comp
            coord0CLM) 0 := by
        simpa only [Function.comp_def, coord0CLM_apply] using
          (hasDerivAt_c1ScalarFun (0 : ℝ)).hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 1))
            coord0CLM.hasFDerivAt
      rw [hhas0.fderiv]
      simp
    have hlin0 : c1CounterexampleForm.absLinearize 0 (x - 0) = 0 := by
      dsimp [c1CounterexampleForm]
      rw [absLinearize_ofContDiff le_rfl contDiff_c1CounterexampleFun, hfderiv0]
      simp
    have hevalx : c1CounterexampleForm.eval x = r * Real.sqrt r := by
      dsimp [c1CounterexampleForm]
      rw [eval_ofContDiff_apply]
      simp [c1ScalarFun, x, abs_of_pos hr_pos]
    have hnormx : ‖x - 0‖ = r := by
      rw [sub_zero, norm_fin1_eq_abs]
      simp [x, abs_of_pos hr_pos]
    have hsqrt_r : Real.sqrt r = 1 / c := by
      dsimp [r]
      rw [one_div, Real.sqrt_inv, Real.sqrt_sq hc_pos.le, one_div]
    rw [heval0, hlin0, hevalx, hnormx, sub_zero, sub_zero,
      abs_of_nonneg (mul_nonneg hr_pos.le (Real.sqrt_nonneg r)), hsqrt_r] at hspec
    have hLHS : r * (1 / c) = c * r ^ 2 := by
      dsimp [r]
      field_simp [hc_pos.ne']
    rw [hLHS] at hspec
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hγc : γ < c := by dsimp [c]; linarith
    have hlt : γ * r ^ 2 < c * r ^ 2 := mul_lt_mul_of_pos_right hγc hr2_pos
    linarith

end Theorem14Counterexample

/-! ### Witness 4: Failure of Section 2.3 `O(1/t)` rate without convex abs-linearization -/

section StarConvexCounterexample

private noncomputable def starPsi (t : ℝ) : ℝ := -t ^ 2 + 3 * t - 5 / 4

private noncomputable def starPsiDeriv (t : ℝ) : ℝ := -2 * t + 3

private noncomputable def starPhi (t : ℝ) : ℝ :=
  (33 / 16 - 11 / 4 * t - 1 / 4 * t ^ 2 + t ^ 3) + starPsi t +
    7 / 4 * (t - 1 / 2) ^ 2 * (t - 1) ^ 2

private noncomputable def starPhiDeriv (t : ℝ) : ℝ :=
  (-11 / 4 - 1 / 2 * t + 3 * t ^ 2) + starPsiDeriv t +
    7 / 4 * (2 * (t - 1 / 2) * (t - 1) ^ 2 + (t - 1 / 2) ^ 2 * (2 * (t - 1)))

private lemma hasDerivAt_starPsi (t : ℝ) : HasDerivAt starPsi (starPsiDeriv t) t := by
  have h1 : HasDerivAt (fun r : ℝ ↦ -r ^ 2 + 3 * r - 5 / 4)
      (-(2 * t ^ (2 - 1)) + 3 * 1) t :=
    ((((hasDerivAt_pow 2 t).neg).add ((hasDerivAt_id t).const_mul 3)).sub_const (5 / 4))
  have hval : -(2 * t ^ (2 - 1)) + 3 * 1 = starPsiDeriv t := by
    dsimp [starPsiDeriv]
    ring
  rw [hval] at h1
  exact h1

private lemma hasDerivAt_starPhi (t : ℝ) : HasDerivAt starPhi (starPhiDeriv t) t := by
  have hA : HasDerivAt (fun r : ℝ ↦ 33 / 16 - 11 / 4 * r - 1 / 4 * r ^ 2 + r ^ 3)
      (0 - 11 / 4 * 1 - 1 / 4 * (2 * t ^ (2 - 1)) + 3 * t ^ (3 - 1)) t :=
    (((hasDerivAt_const t (33 / 16)).sub ((hasDerivAt_id t).const_mul (11 / 4))).sub
      ((hasDerivAt_pow 2 t).const_mul (1 / 4))).add (hasDerivAt_pow 3 t)
  have hB : HasDerivAt (fun r : ℝ ↦ (r - 1 / 2) ^ 2) (2 * (t - 1 / 2) ^ (2 - 1) * 1) t :=
    ((hasDerivAt_id t).sub_const (1 / 2)).pow 2
  have hC : HasDerivAt (fun r : ℝ ↦ (r - 1) ^ 2) (2 * (t - 1) ^ (2 - 1) * 1) t :=
    ((hasDerivAt_id t).sub_const 1).pow 2
  have hBC : HasDerivAt (fun r : ℝ ↦ 7 / 4 * ((r - 1 / 2) ^ 2 * (r - 1) ^ 2))
      (7 / 4 * (2 * (t - 1 / 2) ^ (2 - 1) * 1 * (t - 1) ^ 2 +
        (t - 1 / 2) ^ 2 * (2 * (t - 1) ^ (2 - 1) * 1))) t :=
    (hB.mul hC).const_mul (7 / 4)
  have hsum := (hA.add (hasDerivAt_starPsi t)).add hBC
  convert hsum using 1
  · ext r
    dsimp [starPhi]
    ring
  · dsimp [starPhiDeriv]
    ring

/-- Smooth $C^d$ abs-smooth form on `ℝ¹` with `s = 2` switching variables representing
`f(x) = starPhi (x 0) - |starPsi (x 0)|`. -/
@[nolint defsWithUnderscore]
noncomputable def starCounterexampleForm (d : ℕ) : AbsSmoothForm d 1 2 where
  switchFun p := WithLp.toLp 2 ![starPsi (p.1 0), p.2.2 0]
  outFun p := starPhi (p.1 0) - p.2 1
  contDiff_switchFun := by
    let c0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ starPsi (p.1 0)
    let c1 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ p.2.2 0
    have hx0 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦ p.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst
    have hc0 : ContDiff ℝ d c0 := by
      dsimp [c0, starPsi]
      exact (((hx0.pow 2).neg).add (contDiff_const.mul hx0)).sub contDiff_const
    have hc1 : ContDiff ℝ d c1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_snd.comp contDiff_snd)
    let L0 : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun r ↦ WithLp.toLp 2 ![r, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
    let L1 : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun r ↦ WithLp.toLp 2 ![0, r]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
    have hsum :
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![starPsi (p.1 0), p.2.2 0]) =
        fun p ↦ L0.toContinuousLinearMap (c0 p) + L1.toContinuousLinearMap (c1 p) := by
      ext p i
      fin_cases i <;> simp [L0, L1, c0, c1]
    rw [hsum]
    exact (L0.toContinuousLinearMap.contDiff.comp hc0).add
      (L1.toContinuousLinearMap.contDiff.comp hc1)
  contDiff_outFun := by
    have hx0 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ p.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_fst
    have hz1 : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    have hphi : ContDiff ℝ d
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ starPhi (p.1 0)) := by
      dsimp [starPhi, starPsi]
      have h1 : ContDiff ℝ d
          (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
            33 / 16 - 11 / 4 * p.1 0 - 1 / 4 * p.1 0 ^ 2 + p.1 0 ^ 3) :=
        (((contDiff_const.sub (contDiff_const.mul hx0)).sub
          (contDiff_const.mul (hx0.pow 2))).add (hx0.pow 3))
      have h2 : ContDiff ℝ d
          (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
            -p.1 0 ^ 2 + 3 * p.1 0 - 5 / 4) :=
        (((hx0.pow 2).neg).add (contDiff_const.mul hx0)).sub contDiff_const
      have h3 : ContDiff ℝ d
          (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
            7 / 4 * (p.1 0 - 1 / 2) ^ 2 * (p.1 0 - 1) ^ 2) :=
        (contDiff_const.mul ((hx0.sub contDiff_const).pow 2)).mul
          ((hx0.sub contDiff_const).pow 2)
      exact (h1.add h2).add h3
    exact hphi.sub hz1
  strictLowerTriangular i x z z' w w' h := by
    fin_cases i
    · rfl
    · have h0 := (h 0 (by decide)).2
      simp [h0]

private lemma starCounterexampleForm_switchVec (d : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    (starCounterexampleForm d).switchVec x 0 = starPsi (x 0) ∧
      (starCounterexampleForm d).switchVec x 1 = |starPsi (x 0)| := by
  have h0 : (starCounterexampleForm d).switchVec x 0 = starPsi (x 0) := by
    rw [(starCounterexampleForm d).switchVec_apply_lt x 0]
    rfl
  have h1 : (starCounterexampleForm d).switchVec x 1 = |starPsi (x 0)| := by
    rw [(starCounterexampleForm d).switchVec_apply_lt x 1]
    change |(if (0 : Fin 2) < 1 then (starCounterexampleForm d).switchVec x 0 else 0)| =
      |starPsi (x 0)|
    simp [h0]
  exact ⟨h0, h1⟩

private lemma starCounterexampleForm_eval (d : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    (starCounterexampleForm d).eval x = starPhi (x 0) - |starPsi (x 0)| := by
  obtain ⟨_, h1⟩ := starCounterexampleForm_switchVec d x
  rw [eval_apply]
  change starPhi (x 0) - (starCounterexampleForm d).switchVec x 1 = starPhi (x 0) - |starPsi (x 0)|
  rw [h1]

private lemma starCounterexampleForm_absLinearize (d : ℕ) (xBar dx : EuclideanSpace ℝ (Fin 1)) :
    (starCounterexampleForm d).absLinearize xBar dx =
      starPhiDeriv (xBar 0) * dx 0 -
        (|starPsi (xBar 0) + starPsiDeriv (xBar 0) * dx 0| - |starPsi (xBar 0)|) := by
  let zBar := (starCounterexampleForm d).switchVec xBar
  let p₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (xBar, zBar, euclidAbs zBar)
  let cx0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      ℝ :=
    coord0CLM.comp (ContinuousLinearMap.fst ℝ _ _)
  let cw0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let L0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let L1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let Df0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (starPsiDeriv (xBar 0))).comp cx0
  let Df : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
    Df0.smulRight L0 + cw0.smulRight L1
  have hF : HasFDerivAt (starCounterexampleForm d).switchFun Df p₀ := by
    have hsw : (starCounterexampleForm d).switchFun =
        fun p ↦ starPsi (cx0 p) • L0 + cw0 p • L1 := by
      ext p i
      fin_cases i <;> simp [starCounterexampleForm, cx0, cw0, coord0CLM, L0, L1]
    rw [hsw]
    have hpsi : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦ starPsi (cx0 p)) Df0 p₀ := by
      simpa only [Function.comp_def] using
        (hasDerivAt_starPsi (xBar 0)).hasFDerivAt.comp p₀ cx0.hasFDerivAt
    exact (hpsi.smul_const L0).add (cw0.hasFDerivAt.smul_const L1)
  let zLin := ((starCounterexampleForm d).absLinearizeForm xBar).switchVec dx
  have hsub := (starCounterexampleForm d).absLinearizeForm_switchVec_sub_eq_fderiv xBar dx
  rw [hF.fderiv, ← (starCounterexampleForm d).switchVec_eq xBar] at hsub
  obtain ⟨hz0, hz1⟩ := starCounterexampleForm_switchVec d xBar
  have hzLin0 : zLin 0 = starPsi (xBar 0) + starPsiDeriv (xBar 0) * dx 0 := by
    have h0 := congrFun (congrArg WithLp.ofLp hsub) 0
    change zLin 0 = ((starCounterexampleForm d).switchVec xBar) 0 +
      Df (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar) 0 at h0
    simp only [Df, Df0, L0, L1, cx0, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply,
      coord0CLM_apply, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h0
    change zLin 0 = zBar 0 + (dx 0 * starPsiDeriv (xBar 0) * 1 +
      cw0 (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar) * 0) at h0
    rw [hz0] at h0
    linarith
  have hzLin1 : zLin 1 = |starPsi (xBar 0) + starPsiDeriv (xBar 0) * dx 0| := by
    have h1 := congrFun (congrArg WithLp.ofLp hsub) 1
    change zLin 1 = ((starCounterexampleForm d).switchVec xBar) 1 +
      Df (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar) 1 at h1
    simp only [Df, L0, L1, cw0, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
      PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul] at h1
    change zLin 1 = ((starCounterexampleForm d).switchVec xBar) 1 +
      (Df0 (dx, zLin - zBar, euclidAbs zLin - euclidAbs zBar) * 0 +
        (euclidAbs zLin - euclidAbs zBar) 0 * 1) at h1
    simp only [PiLp.sub_apply, euclidAbs_apply] at h1
    rw [hz0, hz1, hzLin0] at h1
    linarith
  let gx0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    coord0CLM.comp (ContinuousLinearMap.fst ℝ _ _)
  let gz1 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)
  let Dg : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (starPhiDeriv (xBar 0))).comp gx0 - gz1
  have hG : HasFDerivAt (starCounterexampleForm d).outFun Dg (xBar, zBar) := by
    have hphi : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ starPhi (gx0 q))
        ((ContinuousLinearMap.toSpanSingleton ℝ (starPhiDeriv (xBar 0))).comp gx0)
        (xBar, zBar) := by
      simpa only [Function.comp_def] using
        (hasDerivAt_starPhi (xBar 0)).hasFDerivAt.comp (xBar, zBar) gx0.hasFDerivAt
    have hout : (starCounterexampleForm d).outFun = fun q ↦ starPhi (gx0 q) - gz1 q := by
      ext q
      simp [starCounterexampleForm, gx0, gz1, coord0CLM]
    rw [hout]
    exact hphi.sub gz1.hasFDerivAt
  rw [(starCounterexampleForm d).absLinearize_eq_fderiv_outFun xBar dx, hG.fderiv]
  change Dg (dx, zLin - zBar) = _
  simp only [Dg, gx0, gz1, sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.toSpanSingleton_apply, coord0CLM_apply, smul_eq_mul]
  change dx 0 * starPhiDeriv (xBar 0) - (zLin 1 - zBar 1) = _
  rw [hz1, hzLin1]
  ring

/-- Compact convex feasible set `[0, 1] ⊂ ℝ¹` for the star-convexity counterexample. -/
@[nolint defsWithUnderscore]
def starCounterexampleSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Initial point `x_0 = 1/2` for the star-convexity counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def starX0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]

/-- Subproblem target `x_1 = 1` for the star-convexity counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def starX1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

/-- ASFW iterate sequence staying stuck at `1` for `t ≥ 1`. -/
@[nolint defsWithUnderscore]
noncomputable def starXSeq : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => starX0
  | _ + 1 => starX1

/-- Constant subproblem minimizer sequence `v_t = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def starVSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ starX1

/-- Disproof of the Section 2.3 `O(1/t)` rate for `α_t = 2/(t+2)` without convexity of
`Δf(x_t; ·)`: on `starCounterexampleForm d` (`2 ≤ d`) over `C = [0, 1]` with unique global
minimizer `x_* = 0`, all hypotheses of `openLoop_asfw_starConvex_rate` except `hconv` hold
(including `IsMinOn R.eval C xStar` and `Δf(x_t; x_* - x_t) ≤ f(x_*) - f(x_t)`), yet
`f(x_t) - f(x_*) = 1/16 > 0` for all `t ≥ 1`. -/
theorem starConvex_rate_without_convex_absLinearize_counterexample (d : ℕ) :
    let R : AbsSmoothForm d 1 2 := starCounterexampleForm d
    let C : Set (EuclideanSpace ℝ (Fin 1)) := starCounterexampleSet
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let α : ℕ → ℝ := fun k ↦ 2 / ((k : ℝ) + 2)
    C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧ xStar ∈ C ∧ IsMinOn R.eval C xStar ∧
      IsASFWSequence R C α starXSeq starVSeq ∧
      (∀ t : ℕ, R.absLinearize (starXSeq t) (xStar - starXSeq t) ≤
        R.eval xStar - R.eval (starXSeq t)) ∧
      (∀ t : ℕ, 1 ≤ t → R.eval (starXSeq t) - R.eval xStar = 1 / 16) ∧
      ¬ ∃ C₀ > 0, ∀ t : ℕ, 1 ≤ t → R.eval (starXSeq t) - R.eval xStar ≤ C₀ / ((t : ℝ) + 2) := by
  intro R C xStar α
  have hC_ne : C.Nonempty := ⟨0, by simp [C, starCounterexampleSet]⟩
  have hC_comp : IsCompact C := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    refine ⟨isClosed_Icc.preimage continuous_coord0, ?_⟩
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [norm_fin1_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    have hlin : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
    refine ⟨?_, ?_⟩ <;> rw [hlin] <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hxStar_mem : xStar ∈ C := by simp [C, starCounterexampleSet, xStar]
  have heval_zero : R.eval 0 = 0 := by
    rw [starCounterexampleForm_eval]
    simp [starPhi, starPsi]
    norm_num
  have heval_half : R.eval starX0 = 3 / 4 := by
    rw [starCounterexampleForm_eval]
    simp [starX0, starPhi, starPsi]
    norm_num
  have heval_one : R.eval starX1 = 1 / 16 := by
    rw [starCounterexampleForm_eval]
    simp [starX1, starPhi, starPsi]
    norm_num
  have hmin : IsMinOn R.eval C xStar := by
    intro x hx
    change R.eval 0 ≤ R.eval x
    rw [heval_zero, starCounterexampleForm_eval]
    set t : ℝ := x 0
    have ht0 : 0 ≤ t := hx.1
    have ht1 : t ≤ 1 := hx.2
    rcases le_total t (1 / 2) with ht_le | ht_ge
    · have hpsi : starPsi t ≤ 0 := by
        dsimp [starPsi]
        nlinarith
      rw [abs_of_nonpos hpsi, sub_neg_eq_add]
      have hpoly : starPhi t + starPsi t =
          (t / 16) * (10 + 55 * t - 68 * t ^ 2 + 28 * t ^ 3) := by
        dsimp [starPhi, starPsi]
        ring
      rw [hpoly]
      have ht2 : t ^ 2 ≤ (1 / 2) * t := by nlinarith
      have hfac : 0 ≤ 10 + 55 * t - 68 * t ^ 2 + 28 * t ^ 3 := by nlinarith [pow_nonneg ht0 3]
      exact mul_nonneg (by linarith) hfac
    · have hpsi : 0 ≤ starPsi t := by
        dsimp [starPsi]
        nlinarith
      rw [abs_of_nonneg hpsi]
      have hpoly : starPhi t - starPsi t =
          1 / 16 + 1 / 4 * (1 - t) + (1 - t) ^ 2 * (7 / 4 + t) +
            7 / 4 * (t - 1 / 2) ^ 2 * (t - 1) ^ 2 := by
        dsimp [starPhi, starPsi]
        ring
      rw [hpoly]
      positivity
  have hseq : IsASFWSequence R C α starXSeq starVSeq := by
    rw [isASFWSequence_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change starX0 0 ∈ Set.Icc (0 : ℝ) 1
      simp [starX0]
      norm_num
    · intro t
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      refine ⟨div_pos zero_lt_two (by linarith), ?_⟩
      rw [div_le_one (by linarith)]
      linarith
    · intro t
      rw [isASFWSubproblemSol_def]
      refine ⟨by change starX1 0 ∈ Set.Icc (0 : ℝ) 1; simp [starX1], fun w hw ↦ ?_⟩
      have hw0 : 0 ≤ w 0 := hw.1
      have hw1 : w 0 ≤ 1 := hw.2
      cases t with
      | zero =>
          change R.absLinearize starX0 (α 0 • (starX1 - starX0)) ≤
            R.absLinearize starX0 (α 0 • (w - starX0))
          have hα0 : α 0 = 1 := by simp [α]
          rw [hα0, one_smul, one_smul, starCounterexampleForm_absLinearize,
            starCounterexampleForm_absLinearize]
          have hpsi_half : starPsi (starX0 0) = 0 := by
            simp [starX0, starPsi]; norm_num
          have hpsid_half : starPsiDeriv (starX0 0) = 2 := by
            simp [starX0, starPsiDeriv]; norm_num
          have hphid_half : starPhiDeriv (starX0 0) = -(1 / 4 : ℝ) := by
            simp [starX0, starPhiDeriv, starPsiDeriv]; norm_num
          have hx10 : starX1 0 - starX0 0 = 1 / 2 := by
            simp [starX1, starX0]; norm_num
          simp only [PiLp.sub_apply, hpsi_half, hpsid_half, hphid_half, hx10, abs_zero, sub_zero,
            zero_add]
          rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2))]
          rcases le_total (w 0) (1 / 2) with hw_le | hw_ge
          · have hsub_le : 2 * (w 0 - starX0 0) ≤ 0 := by simp [starX0]; linarith
            rw [abs_of_nonpos hsub_le]
            simp only [starX0, Matrix.cons_val_zero]
            linarith
          · have hsub_ge : 0 ≤ 2 * (w 0 - starX0 0) := by simp [starX0]; linarith
            rw [abs_of_nonneg hsub_ge]
            simp only [starX0, Matrix.cons_val_zero]
            linarith
      | succ k =>
          change R.absLinearize starX1 (α (k + 1) • (starX1 - starX1)) ≤
            R.absLinearize starX1 (α (k + 1) • (w - starX1))
          rw [sub_self, smul_zero, R.absLinearize_zero, starCounterexampleForm_absLinearize]
          have hpsi_one : starPsi (starX1 0) = 3 / 4 := by
            simp [starX1, starPsi]; norm_num
          have hpsid_one : starPsiDeriv (starX1 0) = 1 := by
            simp [starX1, starPsiDeriv]; norm_num
          have hphid_one : starPhiDeriv (starX1 0) = 3 / 4 := by
            simp [starX1, starPhiDeriv, starPsiDeriv]; norm_num
          have hα_pos : 0 < α (k + 1) := by
            dsimp [α]
            positivity
          have hα_le : α (k + 1) ≤ 2 / 3 := by
            dsimp [α]
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            push_cast
            linarith
          have harg_nonneg : 0 ≤ starPsi (starX1 0) +
              starPsiDeriv (starX1 0) * (α (k + 1) • (w - starX1)) 0 := by
            rw [hpsi_one, hpsid_one]
            simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, starX1, Matrix.cons_val_zero]
            nlinarith
          rw [abs_of_nonneg harg_nonneg, hpsi_one, hpsid_one, hphid_one,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
          simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, starX1, Matrix.cons_val_zero]
          nlinarith
    · intro t
      cases t with
      | zero =>
          change starX1 = (1 - α 0) • starX0 + α 0 • starX1
          have hα0 : α 0 = 1 := by simp [α]
          rw [hα0]
          ext i
          simp
      | succ k =>
          change starX1 = (1 - α (k + 1)) • starX1 + α (k + 1) • starX1
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
  have hstar : ∀ t : ℕ, R.absLinearize (starXSeq t) (xStar - starXSeq t) ≤
      R.eval xStar - R.eval (starXSeq t) := by
    intro t
    cases t with
    | zero =>
        change R.absLinearize starX0 (0 - starX0) ≤ R.eval 0 - R.eval starX0
        rw [starCounterexampleForm_absLinearize, heval_zero, heval_half]
        have hx0_val : starX0 0 = 1 / 2 := by simp [starX0]
        simp only [PiLp.sub_apply, PiLp.zero_apply, hx0_val]
        dsimp [starPsi, starPsiDeriv, starPhiDeriv]
        norm_num
    | succ k =>
        change R.absLinearize starX1 (0 - starX1) ≤ R.eval 0 - R.eval starX1
        rw [starCounterexampleForm_absLinearize, heval_zero, heval_one]
        have hx1_val : starX1 0 = 1 := by simp [starX1]
        simp only [PiLp.sub_apply, PiLp.zero_apply, hx1_val]
        dsimp [starPsi, starPsiDeriv, starPhiDeriv]
        norm_num
  have hstuck : ∀ t : ℕ, 1 ≤ t → R.eval (starXSeq t) - R.eval xStar = 1 / 16 := by
    intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    change R.eval starX1 - R.eval 0 = 1 / 16
    rw [heval_one, heval_zero]
    norm_num
  have hnot : ¬ ∃ C₀ > 0, ∀ t : ℕ, 1 ≤ t →
      R.eval (starXSeq t) - R.eval xStar ≤ C₀ / ((t : ℝ) + 2) := by
    rintro ⟨C₀, hC₀, hrate⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (16 * C₀)
    have ht1 : 1 ≤ N + 1 := by omega
    have h1 := hrate (N + 1) ht1
    rw [hstuck (N + 1) ht1] at h1
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) + 2 := by positivity
    rw [le_div_iff₀ hpos] at h1
    push_cast at h1
    linarith
  exact ⟨hC_ne, hC_comp, hC_conv, hxStar_mem, hmin, hseq, hstar, hstuck, hnot⟩

end StarConvexCounterexample

end Papers.arxiv_2303_09881
