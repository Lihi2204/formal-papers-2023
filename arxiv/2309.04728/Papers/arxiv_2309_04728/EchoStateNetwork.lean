module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Andrea Ceni, "Transitions in
   echo index and dependence on input repetitions", arXiv:2309.04728,
   https://arxiv.org/abs/2309.04728v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Leaky-Integrator Echo State Networks and Multiple-Attractor Switching

This module formalizes Section 3 (Sections 3.1 and 3.2) of Peter Ashwin and Andrea Ceni,
*"Transitions in echo index and dependence on input repetitions"*, `arXiv:2309.04728`, under
standard Lean axioms.

## Main declarations

- `rnnStep`, `leakyRnnStep`, `esnMap`: general discrete-time RNN state update, leaky-integrator
  RNN update with output feedback, and leaky-integrator Echo State Network (ESN) map
  $G_\alpha(x, u) = (1 - \alpha) x + \alpha \tanh(W_r x + W_{in} u)$.
- `esnHypercube`, `isCompact_esnHypercube`, `nonempty_esnHypercube`, `esnMap_mem_esnHypercube`:
  the compact state hypercube $[-1, 1]^r$ and its forward invariance under $G_\alpha(\cdot, u)$ for
  all $\alpha \in [0, 1]$.
- `hasDerivAt_tanh`, `abs_tanh_sub_tanh_le`, `abs_tanh_sub_tanh_le_of_lower_bound`,
  `abs_tanh_sub_tanh_le_of_upper_bound`: derivative, global $1$-Lipschitz bound, and saturating-tail
  $(1 - \tanh^2 M)$-Lipschitz bounds for `Real.tanh`.
- `lipschitzWith_esnMap_of_rowSum_lt_one`, `exists_unique_fixedPt_esnMap_of_rowSum_lt_one`,
  `lipschitzWith_esnMap_of_large_input`, `exists_unique_fixedPt_esnMap_of_large_input`: strict
  contraction and unique globally attracting fixed point on $[-1, 1]^r$ in the small-gain regime
  $\|W_r\|_\infty < 1$ and in the large-amplitude input forcing regime.
- `exampleWr`, `exampleWin`, `exampleU0`, `exampleU1`, `exampleF0`, `exampleF1`,
  `exampleUpperNode`, `exampleLowerNode`, `exampleSaddle`, `exampleXUp`, `exampleXDown`: the 2D
  diagonal ESN example, its three fixed points for $u_0$ across all $\alpha \in (0, 1]$, forward
  invariance of the upper and lower half-hypercubes $X^{\mathrm{up}}$ and $X^{\mathrm{down}}$ under
  $f_0$, global attraction of $f_1$ to a unique fixed point in $\mathrm{int}(X^{\mathrm{down}})$,
  and finite-time entry `exists_min_iterate_exampleF1_maps_exampleXUp`.

## Source correspondence

- , ,  (Section 3): `rnnStep`,
  `leakyRnnStep`, `leakyRnnStep_tanh_zero_feedback`.
-  (Section 3.1): `esnMap`, `esnHypercube`, `esnMap_mem_esnHypercube`,
  `exists_unique_fixedPt_esnMap_of_rowSum_lt_one`, `exists_unique_fixedPt_esnMap_of_large_input`.
- ,  (Section 3.2): `exampleWr`, `exampleWin`,
  `exampleU0`, `exampleU1`, `exampleF0`, `exampleF1`, `exampleUpperNode`, `exampleLowerNode`,
  `exampleSaddle`, `exampleXUp`, `exampleXDown`, `exampleF0_mapsTo_exampleXUp`,
  `exampleF0_mapsTo_exampleXDown`, `tendsto_iterate_exampleF1`, and
  `exists_min_iterate_exampleF1_maps_exampleXUp`.
-/

public section

namespace Papers.arxiv_2309_04728

open Set Filter
open scoped Matrix Topology

/-! ### Hyperbolic tangent analytical properties -/

/-- Algebraic expression `Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1)`. -/
theorem tanh_eq_one_sub_two_div (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq]
  have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have hden : Real.exp (2 * x) + 1 ≠ 0 := by positivity
  have hden' : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  rw [Real.exp_neg, two_mul, Real.exp_add]
  field_simp [hexp, hden, hden']
  ring

/-- Strict bound `|Real.tanh x| < 1` for every `x : ℝ`. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [abs_lt, tanh_eq_one_sub_two_div]
  have hpos : 0 < 2 / (Real.exp (2 * x) + 1) := by positivity
  have hlt2 : 2 / (Real.exp (2 * x) + 1) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [Real.exp_pos (2 * x)]
  constructor <;> linarith

/-- Non-strict bound `|Real.tanh x| ≤ 1` for every `x : ℝ`. -/
theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 :=
  (abs_tanh_lt_one x).le

/-- Strict upper bound `Real.tanh x < 1` for every `x : ℝ`. -/
theorem tanh_lt_one (x : ℝ) : Real.tanh x < 1 :=
  (abs_lt.mp (abs_tanh_lt_one x)).2

/-- Strict lower bound `-1 < Real.tanh x` for every `x : ℝ`. -/
theorem neg_one_lt_tanh (x : ℝ) : -1 < Real.tanh x :=
  (abs_lt.mp (abs_tanh_lt_one x)).1

/-- `Real.tanh` is strictly increasing on `ℝ`. -/
theorem strictMono_tanh : StrictMono Real.tanh := by
  intro x y hxy
  rw [tanh_eq_one_sub_two_div, tanh_eq_one_sub_two_div]
  have hexp : Real.exp (2 * x) < Real.exp (2 * y) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hdiv : 2 / (Real.exp (2 * y) + 1) < 2 / (Real.exp (2 * x) + 1) :=
    div_lt_div_of_pos_left zero_lt_two (by positivity) (by linarith)
  linarith

private lemma tanh_pos_iff {x : ℝ} : 0 < Real.tanh x ↔ 0 < x := by
  simpa only [Real.tanh_zero] using strictMono_tanh.lt_iff_lt (a := 0) (b := x)

private lemma tanh_neg_iff {x : ℝ} : Real.tanh x < 0 ↔ x < 0 := by
  simpa only [Real.tanh_zero] using strictMono_tanh.lt_iff_lt (a := x) (b := 0)

/-- Identity `1 - (Real.tanh x) ^ 2 = (Real.cosh x)⁻¹ ^ 2`. -/
theorem one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = (Real.cosh x)⁻¹ ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hid := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh]
  linarith

/-- Derivative of `Real.tanh` at `x` is `1 - (Real.tanh x) ^ 2`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have heq : (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh :=
    funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm
  rw [heq] at h
  convert h using 1
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hid := Real.cosh_sq_sub_sinh_sq x
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh]

/-- `Real.tanh` is continuous on `ℝ`. -/
theorem continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tanh x).continuousAt

/-- `Real.tanh` is globally `1`-Lipschitz on `ℝ`. -/
theorem abs_tanh_sub_tanh_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun z ↦ 1 - Real.tanh z ^ 2)
      hxy continuous_tanh.continuousOn (fun z _ ↦ hasDerivAt_tanh z)
    have hslope : Real.tanh y - Real.tanh x = (1 - Real.tanh c ^ 2) * (y - x) :=
      (div_eq_iff (sub_ne_zero.mpr hxy.ne')).mp hc.symm
    have htc := abs_le.mp (abs_tanh_le_one c)
    have hderiv_nonneg : 0 ≤ 1 - Real.tanh c ^ 2 := by nlinarith [htc.1, htc.2]
    have hderiv_le : 1 - Real.tanh c ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.tanh c)]
    rw [abs_sub_comm (Real.tanh x) (Real.tanh y), abs_sub_comm x y, abs_of_pos (sub_pos.mpr hxy),
      hslope, abs_of_nonneg (mul_nonneg hderiv_nonneg (sub_nonneg.mpr hxy.le))]
    nlinarith
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun z ↦ 1 - Real.tanh z ^ 2)
      hyx continuous_tanh.continuousOn (fun z _ ↦ hasDerivAt_tanh z)
    have hslope : Real.tanh x - Real.tanh y = (1 - Real.tanh c ^ 2) * (x - y) :=
      (div_eq_iff (sub_ne_zero.mpr hyx.ne')).mp hc.symm
    have htc := abs_le.mp (abs_tanh_le_one c)
    have hderiv_nonneg : 0 ≤ 1 - Real.tanh c ^ 2 := by nlinarith [htc.1, htc.2]
    have hderiv_le : 1 - Real.tanh c ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.tanh c)]
    rw [abs_of_pos (sub_pos.mpr hyx), hslope,
      abs_of_nonneg (mul_nonneg hderiv_nonneg (sub_nonneg.mpr hyx.le))]
    nlinarith

/-- Monotonicity of `1 - (Real.tanh x) ^ 2` away from `0`: if `0 ≤ M ≤ |x|`, then
`1 - Real.tanh x ^ 2 ≤ 1 - Real.tanh M ^ 2`. -/
theorem one_sub_tanh_sq_le_of_le_abs {M x : ℝ} (hM : 0 ≤ M) (hx : M ≤ |x|) :
    1 - Real.tanh x ^ 2 ≤ 1 - Real.tanh M ^ 2 := by
  rw [one_sub_tanh_sq, one_sub_tanh_sq]
  have hcosh : Real.cosh M ≤ Real.cosh x := Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg hM])
  have hinv : (Real.cosh x)⁻¹ ≤ (Real.cosh M)⁻¹ := inv_anti₀ (Real.cosh_pos M) hcosh
  exact sq_le_sq.mpr (by
    rw [abs_of_pos (inv_pos.mpr (Real.cosh_pos x)), abs_of_pos (inv_pos.mpr (Real.cosh_pos M))]
    exact hinv)

/-- Tail Lipschitz bound on `[M, ∞)`: for `0 ≤ M` and `x, y ≥ M`,
`|Real.tanh x - Real.tanh y| ≤ (1 - Real.tanh M ^ 2) * |x - y|`. -/
theorem abs_tanh_sub_tanh_le_of_lower_bound {M x y : ℝ} (hM : 0 ≤ M) (hx : M ≤ x) (hy : M ≤ y) :
    |Real.tanh x - Real.tanh y| ≤ (1 - Real.tanh M ^ 2) * |x - y| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨c, hcI, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun z ↦ 1 - Real.tanh z ^ 2)
      hxy continuous_tanh.continuousOn (fun z _ ↦ hasDerivAt_tanh z)
    have hslope : Real.tanh y - Real.tanh x = (1 - Real.tanh c ^ 2) * (y - x) :=
      (div_eq_iff (sub_ne_zero.mpr hxy.ne')).mp hc.symm
    have htc := abs_le.mp (abs_tanh_le_one c)
    have hderiv_nonneg : 0 ≤ 1 - Real.tanh c ^ 2 := by nlinarith [htc.1, htc.2]
    have hbound := one_sub_tanh_sq_le_of_le_abs hM (le_trans (hx.trans hcI.1.le) (le_abs_self c))
    rw [abs_sub_comm (Real.tanh x) (Real.tanh y), abs_sub_comm x y, abs_of_pos (sub_pos.mpr hxy),
      hslope, abs_of_nonneg (mul_nonneg hderiv_nonneg (sub_nonneg.mpr hxy.le))]
    exact mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr hxy.le)
  · simp
  · obtain ⟨c, hcI, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun z ↦ 1 - Real.tanh z ^ 2)
      hyx continuous_tanh.continuousOn (fun z _ ↦ hasDerivAt_tanh z)
    have hslope : Real.tanh x - Real.tanh y = (1 - Real.tanh c ^ 2) * (x - y) :=
      (div_eq_iff (sub_ne_zero.mpr hyx.ne')).mp hc.symm
    have htc := abs_le.mp (abs_tanh_le_one c)
    have hderiv_nonneg : 0 ≤ 1 - Real.tanh c ^ 2 := by nlinarith [htc.1, htc.2]
    have hbound := one_sub_tanh_sq_le_of_le_abs hM (le_trans (hy.trans hcI.1.le) (le_abs_self c))
    rw [abs_of_pos (sub_pos.mpr hyx), hslope,
      abs_of_nonneg (mul_nonneg hderiv_nonneg (sub_nonneg.mpr hyx.le))]
    exact mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr hyx.le)

/-- Tail Lipschitz bound on `(-∞, -M]`: for `0 ≤ M` and `x, y ≤ -M`,
`|Real.tanh x - Real.tanh y| ≤ (1 - Real.tanh M ^ 2) * |x - y|`. -/
theorem abs_tanh_sub_tanh_le_of_upper_bound {M x y : ℝ} (hM : 0 ≤ M) (hx : x ≤ -M) (hy : y ≤ -M) :
    |Real.tanh x - Real.tanh y| ≤ (1 - Real.tanh M ^ 2) * |x - y| := by
  have h := abs_tanh_sub_tanh_le_of_lower_bound hM (by linarith : M ≤ -x) (by linarith : M ≤ -y)
  have h1 : |-Real.tanh x - -Real.tanh y| = |Real.tanh x - Real.tanh y| := by
    rw [show -Real.tanh x - -Real.tanh y = -(Real.tanh x - Real.tanh y) by ring, abs_neg]
  have h2 : |-x - -y| = |x - y| := by
    rw [show -x - -y = -(x - y) by ring, abs_neg]
  rwa [Real.tanh_neg, Real.tanh_neg, h1, h2] at h

private lemma tanh_gt_of_exp_gt {x c : ℝ} (hc : 0 < 1 - c)
    (hexp : 2 / (1 - c) - 1 < Real.exp (2 * x)) : c < Real.tanh x := by
  rw [tanh_eq_one_sub_two_div]
  have h1 : 2 / (1 - c) < Real.exp (2 * x) + 1 := by linarith
  have h2 : 2 < (1 - c) * (Real.exp (2 * x) + 1) := by
    have := (div_lt_iff₀ hc).mp h1
    linarith
  have h3 : 2 / (Real.exp (2 * x) + 1) < 1 - c := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

private lemma tanh_lt_of_exp_lt {x c : ℝ} (hc : 0 < 1 - c)
    (hexp : Real.exp (2 * x) < 2 / (1 - c) - 1) : Real.tanh x < c := by
  rw [tanh_eq_one_sub_two_div]
  have h1 : Real.exp (2 * x) + 1 < 2 / (1 - c) := by linarith
  have h2 : (1 - c) * (Real.exp (2 * x) + 1) < 2 := by
    have := (lt_div_iff₀ hc).mp h1
    linarith
  have h3 : 1 - c < 2 / (Real.exp (2 * x) + 1) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  linarith

/-! ### General RNN, leaky-integrator ESN, and state hypercube -/

/-- Discrete-time recurrent neural network update step (`\eqref{eq:rnn}`):
`x ↦ ϕ (W_r x + W_i u + W_f ψ(x))`. -/
@[expose] def rnnStep {r p : ℕ} (ϕ : ℝ → ℝ) (ψ : (Fin r → ℝ) → (Fin r → ℝ))
    (W_r W_f : Matrix (Fin r) (Fin r) ℝ) (W_i : Matrix (Fin r) (Fin p) ℝ)
    (x : Fin r → ℝ) (u : Fin p → ℝ) : Fin r → ℝ :=
  fun i ↦ ϕ ((W_r *ᵥ x + W_i *ᵥ u + W_f *ᵥ ψ x) i)

theorem rnnStep_def {r p : ℕ} (ϕ : ℝ → ℝ) (ψ : (Fin r → ℝ) → (Fin r → ℝ))
    (W_r W_f : Matrix (Fin r) (Fin r) ℝ) (W_i : Matrix (Fin r) (Fin p) ℝ) :
    rnnStep ϕ ψ W_r W_f W_i =
      fun x u i ↦ ϕ ((W_r *ᵥ x + W_i *ᵥ u + W_f *ᵥ ψ x) i) :=
  rfl

@[simp]
theorem rnnStep_apply {r p : ℕ} (ϕ : ℝ → ℝ) (ψ : (Fin r → ℝ) → (Fin r → ℝ))
    (W_r W_f : Matrix (Fin r) (Fin r) ℝ) (W_i : Matrix (Fin r) (Fin p) ℝ)
    (x : Fin r → ℝ) (u : Fin p → ℝ) (i : Fin r) :
    rnnStep ϕ ψ W_r W_f W_i x u i = ϕ ((W_r *ᵥ x + W_i *ᵥ u + W_f *ᵥ ψ x) i) :=
  rfl

/-- Leaky-integrator RNN update step with leak rate `α` and output feedback `ψ`
(`\eqref{eq:leaky_rnn}`): `(1 - α) x + α ϕ (W_r x + W_i u + W_f ψ(x))`. -/
@[expose] def leakyRnnStep {r p : ℕ} (ϕ : ℝ → ℝ) (ψ : (Fin r → ℝ) → (Fin r → ℝ))
    (W_r W_f : Matrix (Fin r) (Fin r) ℝ) (W_i : Matrix (Fin r) (Fin p) ℝ)
    (α : ℝ) (x : Fin r → ℝ) (u : Fin p → ℝ) : Fin r → ℝ :=
  fun i ↦ (1 - α) * x i + α * rnnStep ϕ ψ W_r W_f W_i x u i

theorem leakyRnnStep_def {r p : ℕ} (ϕ : ℝ → ℝ) (ψ : (Fin r → ℝ) → (Fin r → ℝ))
    (W_r W_f : Matrix (Fin r) (Fin r) ℝ) (W_i : Matrix (Fin r) (Fin p) ℝ) (α : ℝ) :
    leakyRnnStep ϕ ψ W_r W_f W_i α =
      fun x u i ↦ (1 - α) * x i + α * rnnStep ϕ ψ W_r W_f W_i x u i :=
  rfl

@[simp]
theorem leakyRnnStep_apply {r p : ℕ} (ϕ : ℝ → ℝ) (ψ : (Fin r → ℝ) → (Fin r → ℝ))
    (W_r W_f : Matrix (Fin r) (Fin r) ℝ) (W_i : Matrix (Fin r) (Fin p) ℝ)
    (α : ℝ) (x : Fin r → ℝ) (u : Fin p → ℝ) (i : Fin r) :
    leakyRnnStep ϕ ψ W_r W_f W_i α x u i =
      (1 - α) * x i + α * rnnStep ϕ ψ W_r W_f W_i x u i :=
  rfl

/-- Leaky-integrator Echo State Network map (`\eqref{eq:map}`):
`G_α(x, u) = (1 - α) x + α tanh(W_r x + W_in u)`. -/
@[expose] noncomputable def esnMap {r p : ℕ} (W_r : Matrix (Fin r) (Fin r) ℝ)
    (W_in : Matrix (Fin r) (Fin p) ℝ) (α : ℝ) (x : Fin r → ℝ) (u : Fin p → ℝ) : Fin r → ℝ :=
  fun i ↦ (1 - α) * x i + α * Real.tanh ((W_r *ᵥ x + W_in *ᵥ u) i)

theorem esnMap_def {r p : ℕ} (W_r : Matrix (Fin r) (Fin r) ℝ) (W_in : Matrix (Fin r) (Fin p) ℝ)
    (α : ℝ) :
    esnMap W_r W_in α =
      fun x u i ↦ (1 - α) * x i + α * Real.tanh ((W_r *ᵥ x + W_in *ᵥ u) i) :=
  rfl

@[simp]
theorem esnMap_apply {r p : ℕ} (W_r : Matrix (Fin r) (Fin r) ℝ) (W_in : Matrix (Fin r) (Fin p) ℝ)
    (α : ℝ) (x : Fin r → ℝ) (u : Fin p → ℝ) (i : Fin r) :
    esnMap W_r W_in α x u i = (1 - α) * x i + α * Real.tanh ((W_r *ᵥ x + W_in *ᵥ u) i) :=
  rfl

/-- With `ϕ = Real.tanh` and zero feedback matrix `W_f = 0`, `leakyRnnStep` reduces to `esnMap`. -/
theorem leakyRnnStep_tanh_zero_feedback {r p : ℕ} (ψ : (Fin r → ℝ) → (Fin r → ℝ))
    (W_r : Matrix (Fin r) (Fin r) ℝ) (W_in : Matrix (Fin r) (Fin p) ℝ)
    (α : ℝ) (x : Fin r → ℝ) (u : Fin p → ℝ) :
    leakyRnnStep Real.tanh ψ W_r 0 W_in α x u = esnMap W_r W_in α x u := by
  ext i
  simp

/-- The closed state hypercube `X = [-1, 1]^r` in `Fin r → ℝ`. -/
@[expose] def esnHypercube (r : ℕ) : Set (Fin r → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1

theorem esnHypercube_def (r : ℕ) :
    esnHypercube r = Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 :=
  rfl

@[simp]
theorem mem_esnHypercube_iff {r : ℕ} {x : Fin r → ℝ} :
    x ∈ esnHypercube r ↔ ∀ i : Fin r, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [esnHypercube, Set.mem_pi, Set.mem_univ, forall_true_left]

/-- `esnHypercube r` is nonempty (containing `0`). -/
theorem nonempty_esnHypercube (r : ℕ) : (esnHypercube r).Nonempty :=
  ⟨0, mem_esnHypercube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- `esnHypercube r` is compact in the product sup-norm topology. -/
theorem isCompact_esnHypercube (r : ℕ) : IsCompact (esnHypercube r) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `esnHypercube r` is closed. -/
theorem isClosed_esnHypercube (r : ℕ) : IsClosed (esnHypercube r) :=
  (isCompact_esnHypercube r).isClosed

/-- Forward invariance of `[-1, 1]^r` under `esnMap` for every leak rate `α ∈ [0, 1]` and input `u`
(Ceni et al., Proposition B.1). -/
theorem esnMap_mem_esnHypercube {r p : ℕ} (W_r : Matrix (Fin r) (Fin r) ℝ)
    (W_in : Matrix (Fin r) (Fin p) ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {x : Fin r → ℝ} (hx : x ∈ esnHypercube r) (u : Fin p → ℝ) :
    esnMap W_r W_in α x u ∈ esnHypercube r := by
  rw [mem_esnHypercube_iff] at hx ⊢
  intro i
  obtain ⟨hxi_lo, hxi_hi⟩ := hx i
  obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp (abs_tanh_le_one ((W_r *ᵥ x + W_in *ᵥ u) i))
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  simp only [esnMap_apply, Set.mem_Icc]
  constructor <;> nlinarith

/-- Forward invariance of `[-1, 1]^r` under arbitrary `m`-fold iteration of `esnMap · u`. -/
theorem esnMap_iterate_mem_esnHypercube {r p : ℕ} (W_r : Matrix (Fin r) (Fin r) ℝ)
    (W_in : Matrix (Fin r) (Fin p) ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {x : Fin r → ℝ} (hx : x ∈ esnHypercube r) (u : Fin p → ℝ) (m : ℕ) :
    (fun y ↦ esnMap W_r W_in α y u)^[m] x ∈ esnHypercube r := by
  induction m generalizing x with
  | zero => exact hx
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (esnMap_mem_esnHypercube W_r W_in hα0 hα1 hx u)

/-! ### Small-gain and large-amplitude forcing contraction regimes (Section 3.1) -/

/-- The `ℓ^∞` operator norm `max_i ∑_j |W i j|` of a nonempty square matrix `W`. -/
@[expose] def maxRowAbsSum {r : ℕ} [NeZero r] (W : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : Fin r, |W i j|

theorem maxRowAbsSum_def {r : ℕ} [NeZero r] (W : Matrix (Fin r) (Fin r) ℝ) :
    maxRowAbsSum W = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : Fin r, |W i j| :=
  rfl

/-- Every row absolute sum is bounded above by `maxRowAbsSum W`. -/
theorem rowAbsSum_le_maxRowAbsSum {r : ℕ} [NeZero r] (W : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    ∑ j : Fin r, |W i j| ≤ maxRowAbsSum W :=
  Finset.le_sup' (fun k ↦ ∑ j : Fin r, |W k j|) (Finset.mem_univ i)

/-- `maxRowAbsSum W` is nonnegative. -/
theorem maxRowAbsSum_nonneg {r : ℕ} [NeZero r] (W : Matrix (Fin r) (Fin r) ℝ) :
    0 ≤ maxRowAbsSum W :=
  le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (rowAbsSum_le_maxRowAbsSum W ⟨0, NeZero.pos r⟩)

/-- Coordinatewise Lipschitz bound `|(W *ᵥ x - W *ᵥ y) i| ≤ maxRowAbsSum W * dist x y`. -/
theorem abs_mulVec_sub_mulVec_le {r : ℕ} [NeZero r] (W : Matrix (Fin r) (Fin r) ℝ)
    (x y : Fin r → ℝ) (i : Fin r) :
    |(W *ᵥ x - W *ᵥ y) i| ≤ maxRowAbsSum W * dist x y := by
  have hdiff : (W *ᵥ x - W *ᵥ y) i = ∑ j : Fin r, W i j * (x j - y j) := by
    simp only [Pi.sub_apply, Matrix.mulVec_apply_eq_sum, ← Finset.sum_sub_distrib, mul_sub]
  rw [hdiff]
  calc
    |∑ j : Fin r, W i j * (x j - y j)|
      ≤ ∑ j : Fin r, |W i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin r, |W i j| * |x j - y j| := by
      refine Finset.sum_congr rfl fun j _ ↦ abs_mul (W i j) (x j - y j)
    _ ≤ ∑ j : Fin r, |W i j| * dist x y := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (abs_nonneg _)
    _ = (∑ j : Fin r, |W i j|) * dist x y := (Finset.sum_mul _ _ _).symm
    _ ≤ maxRowAbsSum W * dist x y :=
      mul_le_mul_of_nonneg_right (rowAbsSum_le_maxRowAbsSum W i) dist_nonneg

/-- On the hypercube `[-1, 1]^r`, every coordinate of `W *ᵥ x` is bounded by `maxRowAbsSum W`. -/
theorem abs_mulVec_le_of_mem_esnHypercube {r : ℕ} [NeZero r] (W : Matrix (Fin r) (Fin r) ℝ)
    {x : Fin r → ℝ} (hx : x ∈ esnHypercube r) (i : Fin r) :
    |(W *ᵥ x) i| ≤ maxRowAbsSum W := by
  rw [Matrix.mulVec_apply_eq_sum]
  rw [mem_esnHypercube_iff] at hx
  calc
    |∑ j : Fin r, W i j * x j|
      ≤ ∑ j : Fin r, |W i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin r, |W i j| * |x j| := by
      refine Finset.sum_congr rfl fun j _ ↦ abs_mul (W i j) (x j)
    _ ≤ ∑ j : Fin r, |W i j| * 1 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (abs_le.mpr (hx j)) (abs_nonneg _)
    _ = ∑ j : Fin r, |W i j| := by simp
    _ ≤ maxRowAbsSum W := rowAbsSum_le_maxRowAbsSum W i

/-- Small-gain contraction: when `0 < α ≤ 1` and `maxRowAbsSum W_r < 1`, `esnMap W_r W_in α · u`
is a strict contraction on `Fin r → ℝ` with Lipschitz constant
`1 - α * (1 - maxRowAbsSum W_r) < 1`. -/
theorem contractingWith_esnMap_of_rowSum_lt_one {r p : ℕ} [NeZero r]
    (W_r : Matrix (Fin r) (Fin r) ℝ) (W_in : Matrix (Fin r) (Fin p) ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hW : maxRowAbsSum W_r < 1) (u : Fin p → ℝ) :
    ∃ K : NNReal, K < 1 ∧ ContractingWith K (fun x ↦ esnMap W_r W_in α x u) := by
  have hW0 : 0 ≤ maxRowAbsSum W_r := maxRowAbsSum_nonneg W_r
  have hk_nonneg : 0 ≤ 1 - α * (1 - maxRowAbsSum W_r) := by nlinarith
  have hk_lt_one : 1 - α * (1 - maxRowAbsSum W_r) < 1 := by nlinarith
  let K : NNReal := ⟨1 - α * (1 - maxRowAbsSum W_r), hk_nonneg⟩
  refine ⟨K, by exact_mod_cast hk_lt_one, ?_⟩
  refine ⟨by exact_mod_cast hk_lt_one, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hk_nonneg dist_nonneg)).2 fun i ↦ ?_
  rw [Real.dist_eq, esnMap_apply, esnMap_apply]
  have hcoord : (1 - α) * x i + α * Real.tanh ((W_r *ᵥ x + W_in *ᵥ u) i) -
      ((1 - α) * y i + α * Real.tanh ((W_r *ᵥ y + W_in *ᵥ u) i)) =
      (1 - α) * (x i - y i) +
        α * (Real.tanh ((W_r *ᵥ x + W_in *ᵥ u) i) - Real.tanh ((W_r *ᵥ y + W_in *ᵥ u) i)) := by
    ring
  rw [hcoord]
  have hxy : |x i - y i| ≤ dist x y := dist_le_pi_dist x y i
  have htanh : |Real.tanh ((W_r *ᵥ x + W_in *ᵥ u) i) - Real.tanh ((W_r *ᵥ y + W_in *ᵥ u) i)| ≤
      maxRowAbsSum W_r * dist x y := by
    calc
      |Real.tanh ((W_r *ᵥ x + W_in *ᵥ u) i) - Real.tanh ((W_r *ᵥ y + W_in *ᵥ u) i)|
        ≤ |(W_r *ᵥ x + W_in *ᵥ u) i - (W_r *ᵥ y + W_in *ᵥ u) i| := abs_tanh_sub_tanh_le _ _
      _ = |(W_r *ᵥ x - W_r *ᵥ y) i| := by simp [sub_eq_add_neg, add_assoc]
      _ ≤ maxRowAbsSum W_r * dist x y := abs_mulVec_sub_mulVec_le W_r x y i
  calc
    |(1 - α) * (x i - y i) +
        α * (Real.tanh ((W_r *ᵥ x + W_in *ᵥ u) i) - Real.tanh ((W_r *ᵥ y + W_in *ᵥ u) i))|
      ≤ |(1 - α) * (x i - y i)| +
        |α * (Real.tanh ((W_r *ᵥ x + W_in *ᵥ u) i) - Real.tanh ((W_r *ᵥ y + W_in *ᵥ u) i))| :=
      abs_add_le _ _
    _ = (1 - α) * |x i - y i| +
        α * |Real.tanh ((W_r *ᵥ x + W_in *ᵥ u) i) - Real.tanh ((W_r *ᵥ y + W_in *ᵥ u) i)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_pos hα0]
    _ ≤ (1 - α) * dist x y + α * (maxRowAbsSum W_r * dist x y) := by
      gcongr
    _ = (1 - α * (1 - maxRowAbsSum W_r)) * dist x y := by ring

/-- In the small-gain regime `maxRowAbsSum W_r < 1` with `0 < α ≤ 1`, `esnMap W_r W_in α · u`
has a unique globally attracting fixed point `x_* ∈ esnHypercube r` for every input `u`. -/
theorem exists_unique_fixedPt_esnMap_of_rowSum_lt_one {r p : ℕ} [NeZero r]
    (W_r : Matrix (Fin r) (Fin r) ℝ) (W_in : Matrix (Fin r) (Fin p) ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hW : maxRowAbsSum W_r < 1) (u : Fin p → ℝ) :
    ∃ x_star ∈ esnHypercube r,
      esnMap W_r W_in α x_star u = x_star ∧
      (∀ x : Fin r → ℝ, esnMap W_r W_in α x u = x → x = x_star) ∧
      (∀ x : Fin r → ℝ,
        Tendsto (fun n ↦ (fun y ↦ esnMap W_r W_in α y u)^[n] x) atTop (nhds x_star)) := by
  obtain ⟨K, _, hK⟩ := contractingWith_esnMap_of_rowSum_lt_one W_r W_in hα0 hα1 hW u
  let x_star := ContractingWith.fixedPoint (fun x ↦ esnMap W_r W_in α x u) hK
  have hfix : esnMap W_r W_in α x_star u = x_star := ContractingWith.fixedPoint_isFixedPt hK
  have hlim : ∀ x : Fin r → ℝ,
      Tendsto (fun n ↦ (fun y ↦ esnMap W_r W_in α y u)^[n] x) atTop (nhds x_star) :=
    fun x ↦ ContractingWith.tendsto_iterate_fixedPoint hK x
  have hmem : x_star ∈ esnHypercube r := by
    have h0 : 0 ∈ esnHypercube r := mem_esnHypercube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
    exact (isClosed_esnHypercube r).mem_of_tendsto (hlim 0)
      (Eventually.of_forall fun n ↦ esnMap_iterate_mem_esnHypercube W_r W_in hα0.le hα1 h0 u n)
  exact ⟨x_star, hmem, hfix, fun x hx ↦ ContractingWith.fixedPoint_unique hK hx, hlim⟩

/-- Large-amplitude forcing contraction on `[-1, 1]^r`: when `0 < α ≤ 1`, `M ≥ 0`,
`min_i |(W_in *ᵥ u) i| ≥ maxRowAbsSum W_r + M`, and `(1 - tanh^2 M) * maxRowAbsSum W_r < 1`,
the restriction of `esnMap W_r W_in α · u` to `esnHypercube r` is a strict contraction. -/
theorem contractingWith_esnMap_of_large_input {r p : ℕ} [NeZero r]
    (W_r : Matrix (Fin r) (Fin r) ℝ) (W_in : Matrix (Fin r) (Fin p) ℝ)
    {α M : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) (u : Fin p → ℝ)
    (hu : ∀ i : Fin r, maxRowAbsSum W_r + M ≤ |(W_in *ᵥ u) i|)
    (hcontr : (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r < 1) :
    ∃ K : NNReal, K < 1 ∧
      ContractingWith K
        (Set.MapsTo.restrict (fun x ↦ esnMap W_r W_in α x u) (esnHypercube r) (esnHypercube r)
          (show Set.MapsTo (fun x ↦ esnMap W_r W_in α x u) (esnHypercube r) (esnHypercube r)
            from fun _ hx ↦ esnMap_mem_esnHypercube W_r W_in hα0.le hα1 hx u)) := by
  have htM : -1 ≤ Real.tanh M ∧ Real.tanh M ≤ 1 := abs_le.mp (abs_tanh_le_one M)
  have hsech : 0 ≤ 1 - Real.tanh M ^ 2 := by nlinarith [htM.1, htM.2]
  have hprod0 : 0 ≤ (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r :=
    mul_nonneg hsech (maxRowAbsSum_nonneg W_r)
  have hk_nonneg : 0 ≤ 1 - α * (1 - (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r) := by nlinarith
  have hk_lt_one : 1 - α * (1 - (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r) < 1 := by nlinarith
  let K : NNReal := ⟨1 - α * (1 - (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r), hk_nonneg⟩
  refine ⟨K, by exact_mod_cast hk_lt_one, ?_⟩
  refine ⟨by exact_mod_cast hk_lt_one, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Subtype.dist_eq]
  refine (dist_pi_le_iff (mul_nonneg hk_nonneg dist_nonneg)).2 fun i ↦ ?_
  rw [Real.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply, esnMap_apply,
    esnMap_apply]
  have hcoord : (1 - α) * x.1 i + α * Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ u) i) -
      ((1 - α) * y.1 i + α * Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ u) i)) =
      (1 - α) * (x.1 i - y.1 i) +
        α * (Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ u) i) -
          Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ u) i)) := by
    ring
  rw [hcoord]
  have hxi : |(W_r *ᵥ x.1) i| ≤ maxRowAbsSum W_r := abs_mulVec_le_of_mem_esnHypercube W_r x.2 i
  have hyi : |(W_r *ᵥ y.1) i| ≤ maxRowAbsSum W_r := abs_mulVec_le_of_mem_esnHypercube W_r y.2 i
  have htanh_tail :
      |Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ u) i) - Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ u) i)| ≤
        (1 - Real.tanh M ^ 2) * |(W_r *ᵥ x.1 + W_in *ᵥ u) i - (W_r *ᵥ y.1 + W_in *ᵥ u) i| := by
    rcases le_abs.mp (hu i) with hpos | hneg
    · refine abs_tanh_sub_tanh_le_of_lower_bound hM ?_ ?_
      · have := (abs_le.mp hxi).1; simp only [Pi.add_apply]; linarith
      · have := (abs_le.mp hyi).1; simp only [Pi.add_apply]; linarith
    · refine abs_tanh_sub_tanh_le_of_upper_bound hM ?_ ?_
      · have := (abs_le.mp hxi).2; simp only [Pi.add_apply]; linarith
      · have := (abs_le.mp hyi).2; simp only [Pi.add_apply]; linarith
  have htanh :
      |Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ u) i) - Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ u) i)| ≤
        (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r * dist x.1 y.1 := by
    calc
      |Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ u) i) - Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ u) i)|
        ≤ (1 - Real.tanh M ^ 2) * |(W_r *ᵥ x.1 + W_in *ᵥ u) i - (W_r *ᵥ y.1 + W_in *ᵥ u) i| :=
        htanh_tail
      _ = (1 - Real.tanh M ^ 2) * |(W_r *ᵥ x.1 - W_r *ᵥ y.1) i| := by
        simp [sub_eq_add_neg, add_assoc]
      _ ≤ (1 - Real.tanh M ^ 2) * (maxRowAbsSum W_r * dist x.1 y.1) :=
        mul_le_mul_of_nonneg_left (abs_mulVec_sub_mulVec_le W_r x.1 y.1 i) hsech
      _ = (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r * dist x.1 y.1 := by ring
  have hxy : |x.1 i - y.1 i| ≤ dist x.1 y.1 := dist_le_pi_dist x.1 y.1 i
  calc
    |(1 - α) * (x.1 i - y.1 i) +
        α * (Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ u) i) -
          Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ u) i))|
      ≤ |(1 - α) * (x.1 i - y.1 i)| +
        |α * (Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ u) i) -
          Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ u) i))| := abs_add_le _ _
    _ = (1 - α) * |x.1 i - y.1 i| +
        α * |Real.tanh ((W_r *ᵥ x.1 + W_in *ᵥ u) i) -
          Real.tanh ((W_r *ᵥ y.1 + W_in *ᵥ u) i)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_pos hα0]
    _ ≤ (1 - α) * dist x.1 y.1 +
        α * ((1 - Real.tanh M ^ 2) * maxRowAbsSum W_r * dist x.1 y.1) := by
      gcongr
    _ = (1 - α * (1 - (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r)) * dist x y := by
      rw [Subtype.dist_eq]
      ring

/-- Under large-amplitude input forcing (`min_i |(W_in *ᵥ u) i| ≥ maxRowAbsSum W_r + M` with
`(1 - tanh^2 M) * maxRowAbsSum W_r < 1`), `esnMap W_r W_in α · u` has a unique globally
attracting fixed point in `esnHypercube r` for every initial state in `esnHypercube r`. -/
theorem exists_unique_fixedPt_esnMap_of_large_input {r p : ℕ} [NeZero r]
    (W_r : Matrix (Fin r) (Fin r) ℝ) (W_in : Matrix (Fin r) (Fin p) ℝ)
    {α M : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) (u : Fin p → ℝ)
    (hu : ∀ i : Fin r, maxRowAbsSum W_r + M ≤ |(W_in *ᵥ u) i|)
    (hcontr : (1 - Real.tanh M ^ 2) * maxRowAbsSum W_r < 1) :
    ∃ x_star ∈ esnHypercube r,
      esnMap W_r W_in α x_star u = x_star ∧
      (∀ x ∈ esnHypercube r, esnMap W_r W_in α x u = x → x = x_star) ∧
      (∀ x ∈ esnHypercube r,
        Tendsto (fun n ↦ (fun y ↦ esnMap W_r W_in α y u)^[n] x) atTop (nhds x_star)) := by
  obtain ⟨K, _, hK⟩ :=
    contractingWith_esnMap_of_large_input W_r W_in hα0 hα1 hM u hu hcontr
  have : CompleteSpace (esnHypercube r) := (isClosed_esnHypercube r).completeSpace_coe
  have : Nonempty (esnHypercube r) := (nonempty_esnHypercube r).to_subtype
  have hmaps : Set.MapsTo (fun x ↦ esnMap W_r W_in α x u) (esnHypercube r) (esnHypercube r) :=
    fun _ hx ↦ esnMap_mem_esnHypercube W_r W_in hα0.le hα1 hx u
  let f_sub := Set.MapsTo.restrict (fun x ↦ esnMap W_r W_in α x u) (esnHypercube r)
    (esnHypercube r) hmaps
  let x_sub := ContractingWith.fixedPoint f_sub hK
  have hfix_sub : f_sub x_sub = x_sub := ContractingWith.fixedPoint_isFixedPt hK
  have hfix : esnMap W_r W_in α x_sub.1 u = x_sub.1 := congrArg Subtype.val hfix_sub
  refine ⟨x_sub.1, x_sub.2, hfix, ?_, ?_⟩
  · intro x hx hfx
    have hsub : f_sub ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext hfx
    exact congrArg Subtype.val (ContractingWith.fixedPoint_unique hK hsub)
  · intro x hx
    have hlim_sub : Tendsto (fun n ↦ f_sub^[n] ⟨x, hx⟩) atTop (nhds x_sub) :=
      ContractingWith.tendsto_iterate_fixedPoint hK ⟨x, hx⟩
    have hval : ∀ n : ℕ, (f_sub^[n] ⟨x, hx⟩).1 = (fun y ↦ esnMap W_r W_in α y u)^[n] x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', MapsTo.val_restrict_apply,
          ih]
    have hcomp : Tendsto (fun n ↦ (f_sub^[n] ⟨x, hx⟩).1) atTop (nhds x_sub.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hlim_sub
    simpa only [hval] using hcomp

/-! ### Concrete 2D multiple-attractor ESN example (Section 3.2) -/

/-- Diagonal reservoir weight matrix `W_r = diag(1/2, 7/4)`. -/
@[expose] noncomputable def exampleWr : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 / 2 else 7 / 4) else 0

/-- Identity input weight matrix `W_in = I_2`. -/
@[expose] noncomputable def exampleWin : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- First input symbol `u_0 = (1/4, 1/20)` (`\eqref{eq:inputs}`). -/
@[expose] noncomputable def exampleU0 : Fin 2 → ℝ := ![1 / 4, 1 / 20]

/-- Second input symbol `u_1 = (-1/4, -1/2)` (`\eqref{eq:inputs}`). -/
@[expose] noncomputable def exampleU1 : Fin 2 → ℝ := ![-(1 / 4), -(1 / 2)]

/-- Default leak rate `α = 1/4` highlighted in Section 3.2. -/
@[expose] noncomputable def alphaDefault : ℝ := 1 / 4

/-- Autonomous map `f_0(x) = G_α(x, u_0)` of Section 3.2. -/
@[expose] noncomputable def exampleF0 (α : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  esnMap exampleWr exampleWin α x exampleU0

theorem exampleF0_def (α : ℝ) : exampleF0 α = fun x ↦ esnMap exampleWr exampleWin α x exampleU0 :=
  rfl

@[simp]
theorem exampleF0_apply (α : ℝ) (x : Fin 2 → ℝ) :
    exampleF0 α x = esnMap exampleWr exampleWin α x exampleU0 :=
  rfl

/-- Autonomous map `f_1(x) = G_α(x, u_1)` of Section 3.2. -/
@[expose] noncomputable def exampleF1 (α : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  esnMap exampleWr exampleWin α x exampleU1

theorem exampleF1_def (α : ℝ) : exampleF1 α = fun x ↦ esnMap exampleWr exampleWin α x exampleU1 :=
  rfl

@[simp]
theorem exampleF1_apply (α : ℝ) (x : Fin 2 → ℝ) :
    exampleF1 α x = esnMap exampleWr exampleWin α x exampleU1 :=
  rfl

private lemma exampleWr_mulVec_zero (x : Fin 2 → ℝ) : (exampleWr *ᵥ x) 0 = (1 / 2) * x 0 := by
  simp [exampleWr, Matrix.mulVec_apply_eq_sum]

private lemma exampleWr_mulVec_one (x : Fin 2 → ℝ) : (exampleWr *ᵥ x) 1 = (7 / 4) * x 1 := by
  simp [exampleWr, Matrix.mulVec_apply_eq_sum]

private lemma exampleWin_mulVec (u : Fin 2 → ℝ) : exampleWin *ᵥ u = u := by
  simp [exampleWin]

/-- Coordinate 0 decoupling for `f_0`: `f_0(x)_0 = (1 - α) x_0 + α tanh((1/2) x_0 + 1/4)`. -/
@[simp]
theorem exampleF0_apply_zero (α : ℝ) (x : Fin 2 → ℝ) :
    exampleF0 α x 0 = (1 - α) * x 0 + α * Real.tanh ((1 / 2) * x 0 + 1 / 4) := by
  simp [exampleF0, esnMap_apply, exampleWr_mulVec_zero, exampleWin_mulVec, exampleU0]

/-- Coordinate 1 decoupling for `f_0`: `f_0(x)_1 = (1 - α) x_1 + α tanh((7/4) x_1 + 1/20)`. -/
@[simp]
theorem exampleF0_apply_one (α : ℝ) (x : Fin 2 → ℝ) :
    exampleF0 α x 1 = (1 - α) * x 1 + α * Real.tanh ((7 / 4) * x 1 + 1 / 20) := by
  simp [exampleF0, esnMap_apply, exampleWr_mulVec_one, exampleWin_mulVec, exampleU0]

/-- Coordinate 0 decoupling for `f_1`: `f_1(x)_0 = (1 - α) x_0 + α tanh((1/2) x_0 - 1/4)`. -/
@[simp]
theorem exampleF1_apply_zero (α : ℝ) (x : Fin 2 → ℝ) :
    exampleF1 α x 0 = (1 - α) * x 0 + α * Real.tanh ((1 / 2) * x 0 - 1 / 4) := by
  simp [exampleF1, esnMap_apply, exampleWr_mulVec_zero, exampleWin_mulVec, exampleU1,
    sub_eq_add_neg]

/-- Coordinate 1 decoupling for `f_1`: `f_1(x)_1 = (1 - α) x_1 + α tanh((7/4) x_1 - 1/2)`. -/
@[simp]
theorem exampleF1_apply_one (α : ℝ) (x : Fin 2 → ℝ) :
    exampleF1 α x 1 = (1 - α) * x 1 + α * Real.tanh ((7 / 4) * x 1 - 1 / 2) := by
  simp [exampleF1, esnMap_apply, exampleWr_mulVec_one, exampleWin_mulVec, exampleU1,
    sub_eq_add_neg]

/-- Forward invariance of `[-1, 1]^2` under `exampleF0 α` for `α ∈ [0, 1]`. -/
theorem exampleF0_mem_esnHypercube {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {x : Fin 2 → ℝ} (hx : x ∈ esnHypercube 2) :
    exampleF0 α x ∈ esnHypercube 2 :=
  esnMap_mem_esnHypercube exampleWr exampleWin hα0 hα1 hx exampleU0

/-- Forward invariance of `[-1, 1]^2` under `exampleF1 α` for `α ∈ [0, 1]`. -/
theorem exampleF1_mem_esnHypercube {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {x : Fin 2 → ℝ} (hx : x ∈ esnHypercube 2) :
    exampleF1 α x ∈ esnHypercube 2 :=
  esnMap_mem_esnHypercube exampleWr exampleWin hα0 hα1 hx exampleU1

/-! #### Analysis of `f_0` and its three fixed points -/

private lemma strictAnti_tanh_half (c : ℝ) :
    StrictAnti fun x : ℝ ↦ Real.tanh ((1 / 2) * x + c) - x := by
  intro x y hxy
  dsimp only
  have h1 : |Real.tanh ((1 / 2) * y + c) - Real.tanh ((1 / 2) * x + c)| ≤ (1 / 2) * (y - x) := by
    calc
      |Real.tanh ((1 / 2) * y + c) - Real.tanh ((1 / 2) * x + c)|
        ≤ |((1 / 2) * y + c) - ((1 / 2) * x + c)| := abs_tanh_sub_tanh_le _ _
      _ = (1 / 2) * (y - x) := by
        rw [show ((1 / 2) * y + c) - ((1 / 2) * x + c) = (1 / 2) * (y - x) by ring,
          abs_of_pos (by linarith)]
  have h2 := (abs_le.mp h1).2
  linarith

private lemma exists_unique_root_tanh_half {a b c : ℝ} (hab : a ≤ b)
    (ha : a < Real.tanh ((1 / 2) * a + c)) (hb : Real.tanh ((1 / 2) * b + c) < b) :
    ∃! x : ℝ, Real.tanh ((1 / 2) * x + c) = x := by
  have hcont : Continuous fun x : ℝ ↦ Real.tanh ((1 / 2) * x + c) - x :=
    (continuous_tanh.comp (by fun_prop)).sub continuous_id
  obtain ⟨x, _, hgx⟩ :=
    intermediate_value_Icc' hab hcont.continuousOn ⟨sub_nonpos.mpr hb.le, sub_nonneg.mpr ha.le⟩
  have hroot : Real.tanh ((1 / 2) * x + c) = x := sub_eq_zero.mp hgx
  refine ⟨x, hroot, fun y hy ↦ (strictAnti_tanh_half c).injective ?_⟩
  rw [hroot, hy]; ring

private lemma root_tanh_half_mem_Ioo {a b c x : ℝ} (hroot : Real.tanh ((1 / 2) * x + c) = x)
    (ha : a < Real.tanh ((1 / 2) * a + c)) (hb : Real.tanh ((1 / 2) * b + c) < b) :
    x ∈ Set.Ioo a b := by
  have hgx : Real.tanh ((1 / 2) * x + c) - x = 0 := sub_eq_zero.mpr hroot
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hle' := (strictAnti_tanh_half c).antitone hle
    change Real.tanh ((1 / 2) * a + c) - a ≤ Real.tanh ((1 / 2) * x + c) - x at hle'
    linarith
  · by_contra hge
    push Not at hge
    have hge' := (strictAnti_tanh_half c).antitone hge
    change Real.tanh ((1 / 2) * x + c) - x ≤ Real.tanh ((1 / 2) * b + c) - b at hge'
    linarith

private lemma exists_unique_root_g00 :
    ∃! x : ℝ, Real.tanh ((1 / 2) * x + 1 / 4) = x :=
  exists_unique_root_tanh_half (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num [tanh_pos_iff]) (by linarith [tanh_lt_one ((1 / 2) * 1 + 1 / 4)])

private noncomputable def exampleX0Coord0 : ℝ :=
  Classical.choose exists_unique_root_g00

private lemma tanh_exampleX0Coord0 :
    Real.tanh ((1 / 2) * exampleX0Coord0 + 1 / 4) = exampleX0Coord0 :=
  (Classical.choose_spec exists_unique_root_g00).1

private lemma exampleX0Coord0_mem_Ioo : exampleX0Coord0 ∈ Set.Ioo (0 : ℝ) 1 :=
  root_tanh_half_mem_Ioo tanh_exampleX0Coord0
    (by norm_num [tanh_pos_iff]) (by linarith [tanh_lt_one ((1 / 2) * 1 + 1 / 4)])

private noncomputable def g01 (y : ℝ) : ℝ :=
  Real.tanh ((7 / 4) * y + 1 / 20) - y

private lemma continuous_g01 : Continuous g01 :=
  (continuous_tanh.comp (by fun_prop)).sub continuous_id

private lemma g01_neg_one_pos : 0 < g01 (-1) := by
  dsimp [g01]
  linarith [neg_one_lt_tanh ((7 / 4) * (-1) + 1 / 20)]

private lemma g01_neg_tenth_neg : g01 (-(1 / 10)) < 0 := by
  dsimp [g01]
  have h1 : (1 / 10 : ℝ) < Real.tanh (1 / 8) := by
    refine tanh_gt_of_exp_gt (by norm_num) ?_
    have hexp : (1 / 4 : ℝ) + 1 ≤ Real.exp (1 / 4) := Real.add_one_le_exp (1 / 4)
    linarith
  have h2 : Real.tanh ((7 / 4) * (-(1 / 10)) + 1 / 20) = -Real.tanh (1 / 8) := by
    rw [show (7 / 4) * (-(1 / 10 : ℝ)) + 1 / 20 = -(1 / 8) by norm_num, Real.tanh_neg]
  linarith

private lemma g01_zero_pos : 0 < g01 0 := by
  dsimp [g01]
  norm_num [tanh_pos_iff]

private lemma g01_one_neg : g01 1 < 0 := by
  dsimp [g01]
  linarith [tanh_lt_one ((7 / 4) * 1 + 1 / 20)]

private lemma exists_root_g01_pos_neg {a b : ℝ} (hab : a ≤ b) (ha : 0 < g01 a) (hb : g01 b < 0) :
    ∃ y ∈ Set.Ioo a b, Real.tanh ((7 / 4) * y + 1 / 20) = y := by
  obtain ⟨y, hyI, hgy⟩ := intermediate_value_Icc' hab continuous_g01.continuousOn ⟨hb.le, ha.le⟩
  refine ⟨y, ⟨lt_of_le_of_ne hyI.1 ?_, lt_of_le_of_ne hyI.2 ?_⟩, sub_eq_zero.mp hgy⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private lemma exists_root_g01_lower :
    ∃ y ∈ Set.Ioo (-1 : ℝ) (-(1 / 10)), Real.tanh ((7 / 4) * y + 1 / 20) = y :=
  exists_root_g01_pos_neg (by norm_num) g01_neg_one_pos g01_neg_tenth_neg

private lemma exists_root_g01_saddle :
    ∃ y ∈ Set.Ioo (-(1 / 10) : ℝ) 0, Real.tanh ((7 / 4) * y + 1 / 20) = y := by
  obtain ⟨y, hyI, hgy⟩ := intermediate_value_Icc (by norm_num : (-(1 / 10) : ℝ) ≤ 0)
    continuous_g01.continuousOn ⟨g01_neg_tenth_neg.le, g01_zero_pos.le⟩
  refine ⟨y, ⟨lt_of_le_of_ne hyI.1 ?_, lt_of_le_of_ne hyI.2 ?_⟩, sub_eq_zero.mp hgy⟩
  · rintro rfl; linarith [g01_neg_tenth_neg]
  · rintro rfl; linarith [g01_zero_pos]

private lemma exists_root_g01_upper :
    ∃ y ∈ Set.Ioo (0 : ℝ) 1, Real.tanh ((7 / 4) * y + 1 / 20) = y :=
  exists_root_g01_pos_neg (by norm_num) g01_zero_pos g01_one_neg

private noncomputable def exampleYLower : ℝ := Classical.choose exists_root_g01_lower
private noncomputable def exampleYSaddle : ℝ := Classical.choose exists_root_g01_saddle
private noncomputable def exampleYUpper : ℝ := Classical.choose exists_root_g01_upper

private lemma exampleYLower_spec :
    exampleYLower ∈ Set.Ioo (-1 : ℝ) (-(1 / 10)) ∧
      Real.tanh ((7 / 4) * exampleYLower + 1 / 20) = exampleYLower :=
  Classical.choose_spec exists_root_g01_lower

private lemma exampleYSaddle_spec :
    exampleYSaddle ∈ Set.Ioo (-(1 / 10) : ℝ) 0 ∧
      Real.tanh ((7 / 4) * exampleYSaddle + 1 / 20) = exampleYSaddle :=
  Classical.choose_spec exists_root_g01_saddle

private lemma exampleYUpper_spec :
    exampleYUpper ∈ Set.Ioo (0 : ℝ) 1 ∧
      Real.tanh ((7 / 4) * exampleYUpper + 1 / 20) = exampleYUpper :=
  Classical.choose_spec exists_root_g01_upper

/-- Upper stable node `x^* ∈ (0, 1)^2` of `exampleF0 α`. -/
noncomputable def exampleUpperNode : Fin 2 → ℝ :=
  ![exampleX0Coord0, exampleYUpper]

/-- Lower stable node `x_-^* ∈ (0, 1) × (-1, 0)` of `exampleF0 α`. -/
noncomputable def exampleLowerNode : Fin 2 → ℝ :=
  ![exampleX0Coord0, exampleYLower]

/-- Saddle fixed point `x_sad ∈ (0, 1) × (-1/10, 0)` of `exampleF0 α`. -/
noncomputable def exampleSaddle : Fin 2 → ℝ :=
  ![exampleX0Coord0, exampleYSaddle]

/-- `exampleUpperNode` lies in the positive quadrant `(0, 1)^2` (and hence in `esnHypercube 2`). -/
theorem exampleUpperNode_mem_quadrant :
    exampleUpperNode 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      exampleUpperNode 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      exampleUpperNode ∈ esnHypercube 2 := by
  have hx0 := exampleX0Coord0_mem_Ioo
  have hy1 := exampleYUpper_spec.1
  refine ⟨hx0, hy1, mem_esnHypercube_iff.mpr fun i ↦ ?_⟩
  fin_cases i
  · change exampleUpperNode 0 ∈ Set.Icc (-1 : ℝ) 1
    simp only [exampleUpperNode, Matrix.cons_val_zero]; exact ⟨by linarith [hx0.1], hx0.2.le⟩
  · change exampleUpperNode 1 ∈ Set.Icc (-1 : ℝ) 1
    simp only [exampleUpperNode, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith [hy1.1], hy1.2.le⟩

/-- `exampleLowerNode` lies in `(0, 1) × (-1, -1/10)` (and hence in `esnHypercube 2`). -/
theorem exampleLowerNode_mem_quadrant :
    exampleLowerNode 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      exampleLowerNode 1 ∈ Set.Ioo (-1 : ℝ) (-(1 / 10)) ∧
      exampleLowerNode ∈ esnHypercube 2 := by
  have hx0 := exampleX0Coord0_mem_Ioo
  have hy1 := exampleYLower_spec.1
  refine ⟨hx0, hy1, mem_esnHypercube_iff.mpr fun i ↦ ?_⟩
  fin_cases i
  · change exampleLowerNode 0 ∈ Set.Icc (-1 : ℝ) 1
    simp only [exampleLowerNode, Matrix.cons_val_zero]; exact ⟨by linarith [hx0.1], hx0.2.le⟩
  · change exampleLowerNode 1 ∈ Set.Icc (-1 : ℝ) 1
    simp only [exampleLowerNode, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨hy1.1.le, by linarith [hy1.2]⟩

/-- `exampleSaddle` lies in `(0, 1) × (-1/10, 0)` (and hence in `esnHypercube 2`). -/
theorem exampleSaddle_mem_quadrant :
    exampleSaddle 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      exampleSaddle 1 ∈ Set.Ioo (-(1 / 10) : ℝ) 0 ∧
      exampleSaddle ∈ esnHypercube 2 := by
  have hx0 := exampleX0Coord0_mem_Ioo
  have hy1 := exampleYSaddle_spec.1
  refine ⟨hx0, hy1, mem_esnHypercube_iff.mpr fun i ↦ ?_⟩
  fin_cases i
  · change exampleSaddle 0 ∈ Set.Icc (-1 : ℝ) 1
    simp only [exampleSaddle, Matrix.cons_val_zero]; exact ⟨by linarith [hx0.1], hx0.2.le⟩
  · change exampleSaddle 1 ∈ Set.Icc (-1 : ℝ) 1
    simp only [exampleSaddle, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith [hy1.1], by linarith [hy1.2]⟩

/-- The three fixed points `exampleLowerNode`, `exampleSaddle`, and `exampleUpperNode` of `f_0`
are pairwise distinct (ordered strictly in their second coordinate). -/
theorem exampleNodes_pairwise_ne :
    exampleLowerNode ≠ exampleSaddle ∧
      exampleSaddle ≠ exampleUpperNode ∧
      exampleLowerNode ≠ exampleUpperNode := by
  have h1 : exampleLowerNode 1 < exampleSaddle 1 :=
    lt_trans exampleYLower_spec.1.2 exampleYSaddle_spec.1.1
  have h2 : exampleSaddle 1 < exampleUpperNode 1 :=
    lt_trans exampleYSaddle_spec.1.2 exampleYUpper_spec.1.1
  refine ⟨fun h ↦ h1.ne (congrFun h 1), fun h ↦ h2.ne (congrFun h 1),
    fun h ↦ (lt_trans h1 h2).ne (congrFun h 1)⟩

/-- `exampleUpperNode` is a fixed point of `exampleF0 α` for every `α : ℝ`. -/
theorem exampleF0_exampleUpperNode (α : ℝ) :
    exampleF0 α exampleUpperNode = exampleUpperNode := by
  ext i
  fin_cases i
  · change exampleF0 α exampleUpperNode 0 = exampleUpperNode 0
    simp only [exampleF0_apply_zero, exampleUpperNode, Matrix.cons_val_zero, tanh_exampleX0Coord0]
    ring
  · change exampleF0 α exampleUpperNode 1 = exampleUpperNode 1
    simp only [exampleF0_apply_one, exampleUpperNode, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      exampleYUpper_spec.2]
    ring

/-- `exampleLowerNode` is a fixed point of `exampleF0 α` for every `α : ℝ`. -/
theorem exampleF0_exampleLowerNode (α : ℝ) :
    exampleF0 α exampleLowerNode = exampleLowerNode := by
  ext i
  fin_cases i
  · change exampleF0 α exampleLowerNode 0 = exampleLowerNode 0
    simp only [exampleF0_apply_zero, exampleLowerNode, Matrix.cons_val_zero, tanh_exampleX0Coord0]
    ring
  · change exampleF0 α exampleLowerNode 1 = exampleLowerNode 1
    simp only [exampleF0_apply_one, exampleLowerNode, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      exampleYLower_spec.2]
    ring

/-- `exampleSaddle` is a fixed point of `exampleF0 α` for every `α : ℝ`. -/
theorem exampleF0_exampleSaddle (α : ℝ) :
    exampleF0 α exampleSaddle = exampleSaddle := by
  ext i
  fin_cases i
  · change exampleF0 α exampleSaddle 0 = exampleSaddle 0
    simp only [exampleF0_apply_zero, exampleSaddle, Matrix.cons_val_zero, tanh_exampleX0Coord0]
    ring
  · change exampleF0 α exampleSaddle 1 = exampleSaddle 1
    simp only [exampleF0_apply_one, exampleSaddle, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      exampleYSaddle_spec.2]
    ring

/-- Upper half-hypercube `X^{up} = {x ∈ [-1, 1]^2 | y_sad ≤ x_1}` containing `exampleUpperNode`
and the horizontal stable manifold line `x_1 = y_sad`. -/
noncomputable def exampleXUp : Set (Fin 2 → ℝ) :=
  {x ∈ esnHypercube 2 | exampleSaddle 1 ≤ x 1}

/-- Lower half-hypercube `X^{down} = {x ∈ [-1, 1]^2 | x_1 ≤ y_sad}` containing
`exampleLowerNode` and the saddle boundary. -/
noncomputable def exampleXDown : Set (Fin 2 → ℝ) :=
  {x ∈ esnHypercube 2 | x 1 ≤ exampleSaddle 1}

/-- `X^{up}` and `X^{down}` cover the entire state hypercube `[-1, 1]^2`. -/
theorem exampleXUp_union_exampleXDown :
    exampleXUp ∪ exampleXDown = esnHypercube 2 := by
  ext x
  simp only [Set.mem_union, exampleXUp, exampleXDown, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    rcases le_total (exampleSaddle 1) (x 1) with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩

theorem exampleUpperNode_mem_exampleXUp : exampleUpperNode ∈ exampleXUp :=
  ⟨exampleUpperNode_mem_quadrant.2.2,
    (lt_trans exampleYSaddle_spec.1.2 exampleYUpper_spec.1.1).le⟩

theorem exampleLowerNode_mem_exampleXDown : exampleLowerNode ∈ exampleXDown :=
  ⟨exampleLowerNode_mem_quadrant.2.2,
    (lt_trans exampleYLower_spec.1.2 exampleYSaddle_spec.1.1).le⟩

theorem exampleSaddle_mem_exampleXUp : exampleSaddle ∈ exampleXUp :=
  ⟨exampleSaddle_mem_quadrant.2.2, le_rfl⟩

theorem exampleSaddle_mem_exampleXDown : exampleSaddle ∈ exampleXDown :=
  ⟨exampleSaddle_mem_quadrant.2.2, le_rfl⟩

/-- Forward invariance of `X^{up}` under `exampleF0 α` for every `α ∈ [0, 1]`. -/
theorem exampleF0_mapsTo_exampleXUp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Set.MapsTo (exampleF0 α) exampleXUp exampleXUp := by
  rintro x ⟨hx, hxsad⟩
  refine ⟨exampleF0_mem_esnHypercube hα0 hα1 hx, ?_⟩
  have hy_sad : exampleSaddle 1 = exampleYSaddle := rfl
  rw [hy_sad] at hxsad ⊢
  have hmono : exampleYSaddle ≤ Real.tanh ((7 / 4) * x 1 + 1 / 20) := by
    rw [← exampleYSaddle_spec.2]
    exact strictMono_tanh.monotone (by linarith)
  simp only [exampleF0_apply_one]
  nlinarith [sub_nonneg.mpr hα1]

/-- Forward invariance of `X^{down}` under `exampleF0 α` for every `α ∈ [0, 1]`. -/
theorem exampleF0_mapsTo_exampleXDown {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Set.MapsTo (exampleF0 α) exampleXDown exampleXDown := by
  rintro x ⟨hx, hxsad⟩
  refine ⟨exampleF0_mem_esnHypercube hα0 hα1 hx, ?_⟩
  have hy_sad : exampleSaddle 1 = exampleYSaddle := rfl
  rw [hy_sad] at hxsad ⊢
  have hmono : Real.tanh ((7 / 4) * x 1 + 1 / 20) ≤ exampleYSaddle := by
    rw [← exampleYSaddle_spec.2]
    exact strictMono_tanh.monotone (by linarith)
  simp only [exampleF0_apply_one]
  nlinarith [sub_nonneg.mpr hα1]

/-! #### Global attraction of `f_1` in `X^{down}` and finite-time entry from `X^{up}` -/

private lemma one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x + 1) ^ n ≤ Real.exp (n * x) := by
  calc
    (x + 1) ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) n
    _ = Real.exp (n * x) := (Real.exp_nat_mul x n).symm

private lemma exp_le_taylor3 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 * 2 / 9 := by
  have hb := Real.exp_bound' hx0 hx1 (by decide : 0 < 3)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  linarith

private lemma exp_nat_mul_le_of_le {x b : ℝ} (h : Real.exp x ≤ b) (n : ℕ) :
    Real.exp (n * x) ≤ b ^ n := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos x).le h n

private lemma tanh_gt_of_one_add_pow {x c t : ℝ} (hc : 0 < 1 - c) (ht0 : 0 ≤ t) (n : ℕ)
    (heq : (n : ℝ) * t = 2 * x) (hgt : 2 / (1 - c) - 1 < (t + 1) ^ n) :
    c < Real.tanh x := by
  refine tanh_gt_of_exp_gt hc ?_
  have hpow := one_add_pow_le_exp ht0 n
  rw [heq] at hpow
  linarith

private lemma tanh_lt_of_taylor3 {x c t : ℝ} (hc : 0 < 1 - c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq : (4 : ℝ) * t = 2 * x)
    (hlt : (1 + t + t ^ 2 / 2 + t ^ 3 * 2 / 9) ^ 4 < 2 / (1 - c) - 1) :
    Real.tanh x < c := by
  refine tanh_lt_of_exp_lt hc ?_
  have h4 := exp_nat_mul_le_of_le (exp_le_taylor3 ht0 ht1) 4
  have heq' : ((4 : ℕ) : ℝ) * t = 2 * x := by simpa using heq
  rw [heq'] at h4
  linarith

private noncomputable def f10 (α x : ℝ) : ℝ :=
  (1 - α) * x + α * Real.tanh ((1 / 2) * x - 1 / 4)

private lemma exists_unique_root_g10 :
    ∃! x : ℝ, Real.tanh ((1 / 2) * x - 1 / 4) = x :=
  exists_unique_root_tanh_half (by norm_num : (-1 : ℝ) ≤ 0)
    (by linarith [neg_one_lt_tanh ((1 / 2) * (-1) - 1 / 4)])
    (by have : Real.tanh (-(1 / 4)) < 0 := tanh_neg_iff.mpr (by norm_num); linarith)

private noncomputable def exampleX1Coord0 : ℝ :=
  Classical.choose exists_unique_root_g10

private lemma tanh_exampleX1Coord0 :
    Real.tanh ((1 / 2) * exampleX1Coord0 - 1 / 4) = exampleX1Coord0 :=
  (Classical.choose_spec exists_unique_root_g10).1

private lemma exampleX1Coord0_mem_Ioo : exampleX1Coord0 ∈ Set.Ioo (-1 : ℝ) 0 :=
  root_tanh_half_mem_Ioo tanh_exampleX1Coord0
    (by linarith [neg_one_lt_tanh ((1 / 2) * (-1) - 1 / 4)])
    (by have : Real.tanh (-(1 / 4)) < 0 := tanh_neg_iff.mpr (by norm_num); linarith)

private lemma f10_contraction {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x y : ℝ) :
    |f10 α x - f10 α y| ≤ (1 - α / 2) * |x - y| := by
  have hdiff : f10 α x - f10 α y =
      (1 - α) * (x - y) +
        α * (Real.tanh ((1 / 2) * x - 1 / 4) - Real.tanh ((1 / 2) * y - 1 / 4)) := by
    dsimp [f10]
    ring
  rw [hdiff]
  have ht : |Real.tanh ((1 / 2) * x - 1 / 4) - Real.tanh ((1 / 2) * y - 1 / 4)| ≤
      (1 / 2) * |x - y| := by
    calc
      |Real.tanh ((1 / 2) * x - 1 / 4) - Real.tanh ((1 / 2) * y - 1 / 4)|
        ≤ |((1 / 2) * x - 1 / 4) - ((1 / 2) * y - 1 / 4)| := abs_tanh_sub_tanh_le _ _
      _ = (1 / 2) * |x - y| := by
        rw [show ((1 / 2) * x - 1 / 4) - ((1 / 2) * y - 1 / 4) = (1 / 2) * (x - y) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    |(1 - α) * (x - y) +
        α * (Real.tanh ((1 / 2) * x - 1 / 4) - Real.tanh ((1 / 2) * y - 1 / 4))|
      ≤ |(1 - α) * (x - y)| +
        |α * (Real.tanh ((1 / 2) * x - 1 / 4) - Real.tanh ((1 / 2) * y - 1 / 4))| :=
      abs_add_le _ _
    _ = (1 - α) * |x - y| +
        α * |Real.tanh ((1 / 2) * x - 1 / 4) - Real.tanh ((1 / 2) * y - 1 / 4)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_pos hα0]
    _ ≤ (1 - α) * |x - y| + α * ((1 / 2) * |x - y|) := by gcongr
    _ = (1 - α / 2) * |x - y| := by ring

private lemma tendsto_iterate_f10 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    Tendsto (fun n ↦ (f10 α)^[n] x) atTop (nhds exampleX1Coord0) := by
  have hk_nonneg : 0 ≤ 1 - α / 2 := by linarith
  have hk_lt : 1 - α / 2 < 1 := by linarith
  let K : NNReal := ⟨1 - α / 2, hk_nonneg⟩
  have hK : ContractingWith K (f10 α) := by
    refine ⟨by exact_mod_cast hk_lt, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    change |f10 α a - f10 α b| ≤ (1 - α / 2) * |a - b|
    exact f10_contraction hα0 hα1 a b
  have hfix : f10 α exampleX1Coord0 = exampleX1Coord0 := by
    dsimp [f10]; rw [tanh_exampleX1Coord0]; ring
  rw [ContractingWith.fixedPoint_unique hK hfix]
  exact ContractingWith.tendsto_iterate_fixedPoint hK x

private noncomputable def f11 (α y : ℝ) : ℝ :=
  (1 - α) * y + α * Real.tanh ((7 / 4) * y - 1 / 2)

private noncomputable def g11 (y : ℝ) : ℝ :=
  Real.tanh ((7 / 4) * y - 1 / 2) - y

private lemma continuous_g11 : Continuous g11 :=
  (continuous_tanh.comp (by fun_prop)).sub continuous_id

private lemma g11_neg_on_Icc {a b y : ℝ} (h : Real.tanh ((7 / 4) * b - 1 / 2) < a)
    (hya : a ≤ y) (hyb : y ≤ b) : g11 y < 0 := by
  have ht := strictMono_tanh.monotone (by linarith : (7 / 4) * y - 1 / 2 ≤ (7 / 4) * b - 1 / 2)
  dsimp [g11]
  linarith

private lemma g11_neg_on_neg_Icc {a b y t : ℝ} (hc : 0 < 1 + a) (ht0 : 0 ≤ t) (n : ℕ)
    (heq : (n : ℝ) * t = 2 * (-((7 / 4) * b - 1 / 2)))
    (hgt : 2 / (1 + a) - 1 < (t + 1) ^ n) (hya : a ≤ y) (hyb : y ≤ b) : g11 y < 0 := by
  refine g11_neg_on_Icc ?_ hya hyb
  have hc' : 0 < 1 - (-a) := by linarith
  have hgt' : 2 / (1 - (-a)) - 1 < (t + 1) ^ n := by
    have : 1 - (-a) = 1 + a := by ring
    rwa [this]
  have hpos := tanh_gt_of_one_add_pow (c := -a) hc' ht0 n heq hgt'
  have hneg : Real.tanh ((7 / 4) * b - 1 / 2) = -Real.tanh (-((7 / 4) * b - 1 / 2)) := by
    rw [Real.tanh_neg, neg_neg]
  linarith

private lemma g11_neg_on_pos_Icc {a b y t : ℝ} (hc : 0 < 1 - a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq : (4 : ℝ) * t = 2 * ((7 / 4) * b - 1 / 2))
    (hlt : (1 + t + t ^ 2 / 2 + t ^ 3 * 2 / 9) ^ 4 < 2 / (1 - a) - 1)
    (hya : a ≤ y) (hyb : y ≤ b) : g11 y < 0 :=
  g11_neg_on_Icc (tanh_lt_of_taylor3 hc ht0 ht1 heq hlt) hya hyb

private lemma tanh_173_div_80_gt : (19 / 20 : ℝ) < Real.tanh (173 / 80) :=
  tanh_gt_of_one_add_pow (t := 173 / 2400) (by norm_num) (by norm_num) 60 (by norm_num)
    (by norm_num)

private lemma tanh_173_div_80_gt_15_div_17 : (15 / 17 : ℝ) < Real.tanh (173 / 80) := by
  linarith [tanh_173_div_80_gt]

private lemma g11_neg_of_mem_Icc_neg95_one {y : ℝ} (hy1 : -(19 / 20) ≤ y) (hy2 : y ≤ 1) :
    g11 y < 0 := by
  by_cases h1 : y ≤ -(4 / 5)
  · exact g11_neg_on_neg_Icc (t := 19 / 300) (by norm_num) (by norm_num) 60 (by norm_num)
      (by norm_num) hy1 h1
  · push Not at h1; by_cases h2 : y ≤ -(3 / 5)
    · exact g11_neg_on_neg_Icc (t := 31 / 60) (by norm_num) (by norm_num) 6 (by norm_num)
        (by norm_num) h1.le h2
    · push Not at h2; by_cases h3 : y ≤ -(1 / 3)
      · exact g11_neg_on_neg_Icc (t := 13 / 12) (by norm_num) (by norm_num) 2 (by norm_num)
          (by norm_num) h2.le h3
      · push Not at h3; by_cases h4 : y ≤ 0
        · exact g11_neg_on_neg_Icc (t := 1 / 2) (by norm_num) (by norm_num) 2 (by norm_num)
            (by norm_num) h3.le h4
        · push Not at h4; by_cases h5 : y ≤ 2 / 7
          · dsimp [g11]
            have ht : Real.tanh ((7 / 4) * y - 1 / 2) ≤ 0 := by
              rw [← Real.tanh_zero]
              exact strictMono_tanh.monotone (by linarith)
            linarith
          · push Not at h5; by_cases h6 : y ≤ 5 / 8
            · dsimp [g11]
              have hlin : Real.tanh ((7 / 4) * y - 1 / 2) ≤ (7 / 4) * y - 1 / 2 := by
                have h0 := (abs_le.mp (abs_tanh_sub_tanh_le ((7 / 4) * y - 1 / 2) 0)).2
                simp only [Real.tanh_zero, sub_zero] at h0
                rwa [abs_of_pos (by linarith)] at h0
              linarith
            · push Not at h6; by_cases h7 : y ≤ 2 / 3
              · exact g11_neg_on_pos_Icc (t := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) h6.le h7
              · push Not at h7; by_cases h8 : y ≤ 11 / 15
                · exact g11_neg_on_pos_Icc (t := 47 / 120) (by norm_num) (by norm_num)
                    (by norm_num) (by norm_num) (by norm_num) h7.le h8
                · push Not at h8; by_cases h9 : y ≤ 4 / 5
                  · exact g11_neg_on_pos_Icc (t := 9 / 20) (by norm_num) (by norm_num)
                      (by norm_num) (by norm_num) (by norm_num) h8.le h9
                  · push Not at h9; by_cases h10 : y ≤ 6 / 7
                    · refine g11_neg_on_Icc ?_ h9.le h10
                      rw [show (7 / 4) * (6 / 7 : ℝ) - 1 / 2 = 1 by norm_num]
                      refine tanh_lt_of_exp_lt (by norm_num) ?_
                      have h2 := exp_nat_mul_le_of_le
                        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 28 / 10) 2
                      have heq : ((2 : ℕ) : ℝ) * 1 = 2 * 1 := by norm_num
                      rw [heq] at h2
                      linarith [show (2 : ℝ) / (1 - 4 / 5) - 1 = 9 by norm_num]
                    · push Not at h10
                      exact g11_neg_on_pos_Icc (t := 5 / 8) (by norm_num) (by norm_num)
                        (by norm_num) (by norm_num) (by norm_num) h10.le hy2

private lemma f11_mem_lowerBox {α y : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hy1 : -1 ≤ y) (hy2 : y ≤ -(19 / 20)) :
    f11 α y ∈ Set.Icc (-1 : ℝ) (-(19 / 20)) := by
  have ht_lo : -1 ≤ Real.tanh ((7 / 4) * y - 1 / 2) := (neg_one_lt_tanh _).le
  have ht_hi : Real.tanh ((7 / 4) * y - 1 / 2) ≤ -(19 / 20) := by
    have hmono : Real.tanh ((7 / 4) * y - 1 / 2) ≤ Real.tanh (-(173 / 80)) :=
      strictMono_tanh.monotone (by linarith)
    rw [Real.tanh_neg] at hmono
    linarith [tanh_173_div_80_gt]
  dsimp [f11]
  constructor <;> nlinarith [sub_nonneg.mpr hα1]

private lemma f11_contraction_on_lowerBox {α y₁ y₂ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hy₁ : y₁ ∈ Set.Icc (-1 : ℝ) (-(19 / 20))) (hy₂ : y₂ ∈ Set.Icc (-1 : ℝ) (-(19 / 20))) :
    |f11 α y₁ - f11 α y₂| ≤ (1 - α * (177 / 289)) * |y₁ - y₂| := by
  have hdiff : f11 α y₁ - f11 α y₂ =
      (1 - α) * (y₁ - y₂) +
        α * (Real.tanh ((7 / 4) * y₁ - 1 / 2) - Real.tanh ((7 / 4) * y₂ - 1 / 2)) := by
    dsimp [f11]; ring
  rw [hdiff]
  have ht_bound : 1 - Real.tanh (173 / 80) ^ 2 ≤ 64 / 289 := by
    nlinarith [tanh_173_div_80_gt_15_div_17]
  have ht : |Real.tanh ((7 / 4) * y₁ - 1 / 2) - Real.tanh ((7 / 4) * y₂ - 1 / 2)| ≤
      (112 / 289) * |y₁ - y₂| := by
    calc
      |Real.tanh ((7 / 4) * y₁ - 1 / 2) - Real.tanh ((7 / 4) * y₂ - 1 / 2)|
        ≤ (1 - Real.tanh (173 / 80) ^ 2) * |((7 / 4) * y₁ - 1 / 2) - ((7 / 4) * y₂ - 1 / 2)| :=
        abs_tanh_sub_tanh_le_of_upper_bound (by norm_num) (by linarith [hy₁.2])
          (by linarith [hy₂.2])
      _ = (1 - Real.tanh (173 / 80) ^ 2) * ((7 / 4) * |y₁ - y₂|) := by
        rw [show ((7 / 4) * y₁ - 1 / 2) - ((7 / 4) * y₂ - 1 / 2) = (7 / 4) * (y₁ - y₂) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)]
      _ ≤ (64 / 289) * ((7 / 4) * |y₁ - y₂|) := by gcongr
      _ = (112 / 289) * |y₁ - y₂| := by ring
  calc
    |(1 - α) * (y₁ - y₂) +
        α * (Real.tanh ((7 / 4) * y₁ - 1 / 2) - Real.tanh ((7 / 4) * y₂ - 1 / 2))|
      ≤ |(1 - α) * (y₁ - y₂)| +
        |α * (Real.tanh ((7 / 4) * y₁ - 1 / 2) - Real.tanh ((7 / 4) * y₂ - 1 / 2))| :=
      abs_add_le _ _
    _ = (1 - α) * |y₁ - y₂| +
        α * |Real.tanh ((7 / 4) * y₁ - 1 / 2) - Real.tanh ((7 / 4) * y₂ - 1 / 2)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_pos hα0]
    _ ≤ (1 - α) * |y₁ - y₂| + α * ((112 / 289) * |y₁ - y₂|) := by gcongr
    _ = (1 - α * (177 / 289)) * |y₁ - y₂| := by ring

private lemma exists_unique_root_g11_Icc :
    ∃! y ∈ Set.Icc (-1 : ℝ) 1, Real.tanh ((7 / 4) * y - 1 / 2) = y := by
  have hg_neg1 : 0 < g11 (-1) := by
    dsimp [g11]; linarith [neg_one_lt_tanh ((7 / 4) * (-1) - 1 / 2)]
  have hg_neg95 : g11 (-(19 / 20)) < 0 := g11_neg_of_mem_Icc_neg95_one le_rfl (by norm_num)
  obtain ⟨y, hyI, hgy⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ -(19 / 20))
    continuous_g11.continuousOn ⟨hg_neg95.le, hg_neg1.le⟩
  have hroot : Real.tanh ((7 / 4) * y - 1 / 2) = y := sub_eq_zero.mp hgy
  refine ⟨y, ⟨⟨hyI.1, by linarith [hyI.2]⟩, hroot⟩, ?_⟩
  rintro z ⟨⟨hz1, hz2⟩, hzroot⟩
  have hz_box : z ∈ Set.Icc (-1 : ℝ) (-(19 / 20)) := by
    refine ⟨hz1, ?_⟩
    by_contra hgt; push Not at hgt
    have hneg := g11_neg_of_mem_Icc_neg95_one hgt.le hz2
    dsimp [g11] at hneg; linarith
  have hy_sub : f11 1 y = y := by dsimp [f11]; rw [hroot]; ring
  have hz_sub : f11 1 z = z := by dsimp [f11]; rw [hzroot]; ring
  have hcontr := f11_contraction_on_lowerBox zero_lt_one le_rfl hz_box hyI
  rw [hz_sub, hy_sub] at hcontr
  by_contra hne
  have hpos : 0 < |z - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith

private noncomputable def exampleX1Coord1 : ℝ :=
  Classical.choose exists_unique_root_g11_Icc

private lemma exampleX1Coord1_spec :
    exampleX1Coord1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      Real.tanh ((7 / 4) * exampleX1Coord1 - 1 / 2) = exampleX1Coord1 :=
  (Classical.choose_spec exists_unique_root_g11_Icc).1

private lemma exampleX1Coord1_mem_Ioo_lowerBox :
    exampleX1Coord1 ∈ Set.Ioo (-1 : ℝ) (-(19 / 20)) := by
  have hy := exampleX1Coord1_spec.1
  have hroot := exampleX1Coord1_spec.2
  refine ⟨lt_of_le_of_ne hy.1 ?_, ?_⟩
  · intro heq; rw [← heq] at hroot; linarith [neg_one_lt_tanh ((7 / 4) * (-1) - 1 / 2)]
  · by_contra hge; push Not at hge
    have hneg := g11_neg_of_mem_Icc_neg95_one hge hy.2
    dsimp [g11] at hneg; linarith

private lemma exists_entry_time_f11 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, (f11 α)^[N] y ∈ Set.Icc (-1 : ℝ) (-(19 / 20)) := by
  have hne : (Set.Icc (-(19 / 20) : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨ymax, hymax_mem, hymax⟩ := isCompact_Icc.exists_isMaxOn hne continuous_g11.continuousOn
  have hc_pos : 0 < -g11 ymax := neg_pos.mpr (g11_neg_of_mem_Icc_neg95_one hymax_mem.1 hymax_mem.2)
  set c := -g11 ymax
  have hstep_dec : ∀ y ∈ Set.Icc (-(19 / 20) : ℝ) 1, f11 α y ≤ y - α * c := by
    intro y hy
    have hle : g11 y ≤ g11 ymax := hymax hy
    dsimp [f11, g11, c] at hle ⊢; nlinarith
  have hinv_Icc : ∀ y ∈ Set.Icc (-1 : ℝ) 1, f11 α y ∈ Set.Icc (-1 : ℝ) 1 := by
    intro y hy
    obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp (abs_tanh_le_one ((7 / 4) * y - 1 / 2))
    dsimp [f11]; constructor <;> nlinarith [hy.1, hy.2, sub_nonneg.mpr hα1]
  have hinv_iter : ∀ (n : ℕ) (y : ℝ),
      y ∈ Set.Icc (-1 : ℝ) 1 → (f11 α)^[n] y ∈ Set.Icc (-1 : ℝ) 1 := by
    intro n; induction n with
    | zero => exact fun _ hy ↦ hy
    | succ n ih => exact fun y hy ↦ by rw [Function.iterate_succ_apply]; exact ih _ (hinv_Icc y hy)
  have hinv_lower : ∀ (n : ℕ) (y : ℝ),
      y ∈ Set.Icc (-1 : ℝ) (-(19 / 20)) → (f11 α)^[n] y ∈ Set.Icc (-1 : ℝ) (-(19 / 20)) := by
    intro n; induction n with
    | zero => exact fun _ hy ↦ hy
    | succ n ih =>
      intro y hy; rw [Function.iterate_succ_apply]
      exact ih _ (f11_mem_lowerBox hα0.le hα1 hy.1 hy.2)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / (α * c))
  refine ⟨max N0 1, le_max_right _ _, fun y hy ↦ ?_⟩
  by_contra hnot
  have hnot_k : ∀ k ≤ max N0 1, (f11 α)^[k] y ∉ Set.Icc (-1 : ℝ) (-(19 / 20)) := by
    intro k hk hmem
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd, add_comm, Function.iterate_add_apply] at hnot
    exact hnot (hinv_lower d _ hmem)
  have hdrift : ∀ k ≤ max N0 1, (f11 α)^[k] y ≤ y - k * (α * c) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_mem := hinv_iter k y hy
      have hk_not := hnot_k k (Nat.le_of_succ_le hk)
      have hk_gt : -(19 / 20) ≤ (f11 α)^[k] y := by
        by_contra hlt; push Not at hlt; exact hk_not ⟨hk_mem.1, hlt.le⟩
      rw [Function.iterate_succ_apply']
      have h1 := hstep_dec ((f11 α)^[k] y) ⟨hk_gt, hk_mem.2⟩
      have h2 := ih (Nat.le_of_succ_le hk)
      push_cast; linarith
  have hfinal := hdrift (max N0 1) le_rfl
  have hfinal_mem := hinv_iter (max N0 1) y hy
  have hN_ge : (N0 : ℝ) ≤ (max N0 1 : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
  have hprod : 2 < ((max N0 1 : ℕ) : ℝ) * (α * c) := by
    have h1 : 2 < (N0 : ℝ) * (α * c) := (div_lt_iff₀ (mul_pos hα0 hc_pos)).mp hN0
    nlinarith [mul_pos hα0 hc_pos]
  linarith [hy.2, hfinal_mem.1]

private lemma tendsto_iterate_f11 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    Tendsto (fun n ↦ (f11 α)^[n] y) atTop (nhds exampleX1Coord1) := by
  let S := Set.Icc (-1 : ℝ) (-(19 / 20))
  have : CompleteSpace S := isClosed_Icc.completeSpace_coe
  have : Nonempty S := ⟨⟨-1, by norm_num, by norm_num⟩⟩
  let g_sub : S → S := fun z ↦ ⟨f11 α z.1, f11_mem_lowerBox hα0.le hα1 z.2.1 z.2.2⟩
  have hk_nonneg : 0 ≤ 1 - α * (177 / 289) := by nlinarith
  have hk_lt : 1 - α * (177 / 289) < 1 := by nlinarith
  let K : NNReal := ⟨1 - α * (177 / 289), hk_nonneg⟩
  have hK : ContractingWith K g_sub := by
    refine ⟨by exact_mod_cast hk_lt, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    change |f11 α a.1 - f11 α b.1| ≤ (1 - α * (177 / 289)) * |a.1 - b.1|
    exact f11_contraction_on_lowerBox hα0 hα1 a.2 b.2
  have hy1_mem : exampleX1Coord1 ∈ S :=
    ⟨exampleX1Coord1_mem_Ioo_lowerBox.1.le, exampleX1Coord1_mem_Ioo_lowerBox.2.le⟩
  have hfix_sub : g_sub ⟨exampleX1Coord1, hy1_mem⟩ = ⟨exampleX1Coord1, hy1_mem⟩ := by
    ext; dsimp [g_sub, f11]; rw [exampleX1Coord1_spec.2]; ring
  obtain ⟨N, _, hN⟩ := exists_entry_time_f11 hα0 hα1
  have hlim_sub : Tendsto (fun m ↦ g_sub^[m] ⟨(f11 α)^[N] y, hN y hy⟩) atTop
      (nhds ⟨exampleX1Coord1, hy1_mem⟩) := by
    rw [ContractingWith.fixedPoint_unique hK hfix_sub]
    exact ContractingWith.tendsto_iterate_fixedPoint hK ⟨(f11 α)^[N] y, hN y hy⟩
  have hval : ∀ m : ℕ, (g_sub^[m] ⟨(f11 α)^[N] y, hN y hy⟩).1 = (f11 α)^[m + N] y := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Nat.succ_add, Function.iterate_succ_apply']
      change f11 α (g_sub^[m] ⟨(f11 α)^[N] y, hN y hy⟩).1 = f11 α ((f11 α)^[m + N] y)
      rw [ih]
  have hcomp : Tendsto (fun m ↦ (g_sub^[m] ⟨(f11 α)^[N] y, hN y hy⟩).1) atTop
      (nhds exampleX1Coord1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hlim_sub
  exact (tendsto_add_atTop_iff_nat N).mp (by simpa only [hval] using hcomp)

/-- Unique globally attracting fixed point `x^{(1)} ∈ (-1, 0)^2` of `exampleF1 α`. -/
noncomputable def exampleF1Node : Fin 2 → ℝ :=
  ![exampleX1Coord0, exampleX1Coord1]

/-- `exampleF1Node` lies in the negative quadrant `(-1, 0)^2` and strictly below the saddle
line `x_1 = exampleSaddle 1` (hence in the interior of `X^{down}`). -/
theorem exampleF1Node_mem_quadrant :
    exampleF1Node 0 ∈ Set.Ioo (-1 : ℝ) 0 ∧
      exampleF1Node 1 ∈ Set.Ioo (-1 : ℝ) (-(19 / 20)) ∧
      exampleF1Node 1 < exampleSaddle 1 ∧
      exampleF1Node ∈ esnHypercube 2 := by
  have hx0 := exampleX1Coord0_mem_Ioo
  have hy1 := exampleX1Coord1_mem_Ioo_lowerBox
  have hsad := exampleYSaddle_spec.1.1
  have h1 : exampleF1Node 1 < exampleSaddle 1 := by
    change exampleX1Coord1 < exampleYSaddle; linarith [hy1.2]
  refine ⟨hx0, hy1, h1, mem_esnHypercube_iff.mpr fun i ↦ ?_⟩
  fin_cases i
  · change exampleF1Node 0 ∈ Set.Icc (-1 : ℝ) 1
    simp only [exampleF1Node, Matrix.cons_val_zero]; exact ⟨hx0.1.le, by linarith [hx0.2]⟩
  · change exampleF1Node 1 ∈ Set.Icc (-1 : ℝ) 1
    simp only [exampleF1Node, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨hy1.1.le, by linarith [hy1.2]⟩

/-- `exampleF1Node` is a fixed point of `exampleF1 α` for every `α : ℝ`. -/
theorem exampleF1_exampleF1Node (α : ℝ) :
    exampleF1 α exampleF1Node = exampleF1Node := by
  ext i; fin_cases i
  · change exampleF1 α exampleF1Node 0 = exampleF1Node 0
    simp only [exampleF1_apply_zero, exampleF1Node, Matrix.cons_val_zero, tanh_exampleX1Coord0]
    ring
  · change exampleF1 α exampleF1Node 1 = exampleF1Node 1
    simp only [exampleF1_apply_one, exampleF1Node, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      exampleX1Coord1_spec.2]
    ring

/-- Uniqueness of `exampleF1Node` as a fixed point of `exampleF1 α` in `[-1, 1]^2` for `α ≠ 0`. -/
theorem exampleF1_fixedPt_unique {α : ℝ} (hα : α ≠ 0) {x : Fin 2 → ℝ}
    (hx : x ∈ esnHypercube 2) (hfix : exampleF1 α x = x) :
    x = exampleF1Node := by
  rw [mem_esnHypercube_iff] at hx
  ext i
  fin_cases i
  · change x 0 = exampleX1Coord0
    have h0 := congrFun hfix 0
    rw [exampleF1_apply_zero] at h0
    have hroot : Real.tanh ((1 / 2) * x 0 - 1 / 4) = x 0 := by
      have : α * (Real.tanh ((1 / 2) * x 0 - 1 / 4) - x 0) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hα)
    exact (Classical.choose_spec exists_unique_root_g10).2 (x 0) hroot
  · change x 1 = exampleX1Coord1
    have h1 := congrFun hfix 1
    rw [exampleF1_apply_one] at h1
    have hroot : Real.tanh ((7 / 4) * x 1 - 1 / 2) = x 1 := by
      have : α * (Real.tanh ((7 / 4) * x 1 - 1 / 2) - x 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hα)
    exact (Classical.choose_spec exists_unique_root_g11_Icc).2 (x 1) ⟨hx 1, hroot⟩

private lemma iterate_exampleF1_zero (α : ℝ) (m : ℕ) (x : Fin 2 → ℝ) :
    ((exampleF1 α)^[m] x) 0 = (f10 α)^[m] (x 0) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, exampleF1_apply_zero]
    rfl

private lemma iterate_exampleF1_one (α : ℝ) (m : ℕ) (x : Fin 2 → ℝ) :
    ((exampleF1 α)^[m] x) 1 = (f11 α)^[m] (x 1) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, exampleF1_apply_one]
    rfl

/-- Global attraction of `exampleF1 α` on `[-1, 1]^2` for every `α ∈ (0, 1]`: every trajectory
starting in `esnHypercube 2` converges to `exampleF1Node`. -/
theorem tendsto_iterate_exampleF1 {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {x : Fin 2 → ℝ} (hx : x ∈ esnHypercube 2) :
    Tendsto (fun m ↦ (exampleF1 α)^[m] x) atTop (nhds exampleF1Node) := by
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · change Tendsto (fun m ↦ ((exampleF1 α)^[m] x) 0) atTop (nhds (exampleF1Node 0))
    simp only [iterate_exampleF1_zero, exampleF1Node, Matrix.cons_val_zero]
    exact tendsto_iterate_f10 hα0 hα1 (x 0)
  · change Tendsto (fun m ↦ ((exampleF1 α)^[m] x) 1) atTop (nhds (exampleF1Node 1))
    simp only [iterate_exampleF1_one, exampleF1Node, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact tendsto_iterate_f11 hα0 hα1 ((mem_esnHypercube_iff.mp hx) 1)

/-- Finite-time entry of `X^{up}` into `{x ∈ [-1, 1]^2 | x_1 < exampleSaddle 1}` under iterates
of `exampleF1 α` (Section 3.2, line 498): for every `α ∈ (0, 1]`, there exists `m_min ≥ 1` such
that `(exampleF1 α)^[m] '' exampleXUp ⊆ {x ∈ esnHypercube 2 | x 1 < exampleSaddle 1}` for all
`m ≥ m_min`. -/
theorem exists_min_iterate_exampleF1_maps_exampleXUp {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ m_min : ℕ, 1 ≤ m_min ∧
      ∀ m : ℕ, m_min ≤ m →
        (exampleF1 α)^[m] '' exampleXUp ⊆ {x ∈ esnHypercube 2 | x 1 < exampleSaddle 1} := by
  obtain ⟨N, hN1, hN⟩ := exists_entry_time_f11 hα0 hα1
  refine ⟨N, hN1, fun m hm y hy ↦ ?_⟩
  rcases hy with ⟨x, hxUp, rfl⟩
  have hxCube : x ∈ esnHypercube 2 := hxUp.1
  refine ⟨?_, ?_⟩
  · exact esnMap_iterate_mem_esnHypercube exampleWr exampleWin hα0.le hα1 hxCube exampleU1 m
  · rw [iterate_exampleF1_one]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm, Function.iterate_add_apply]
    have hN_mem := hN (x 1) ((mem_esnHypercube_iff.mp hxCube) 1)
    have hd_mem : (f11 α)^[d] ((f11 α)^[N] (x 1)) ∈ Set.Icc (-1 : ℝ) (-(19 / 20)) := by
      clear hm
      induction d with
      | zero => exact hN_mem
      | succ d ih =>
        rw [Function.iterate_succ_apply']
        exact f11_mem_lowerBox hα0.le hα1 ih.1 ih.2
    have hsad := exampleYSaddle_spec.1.1
    change (f11 α)^[d] ((f11 α)^[N] (x 1)) < exampleYSaddle
    linarith [hd_mem.2]

end Papers.arxiv_2309_04728
