module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra May, Fabian Laakmann, "Accuracy
   analysis for explicit-implicit finite volume schemes on cut cell meshes", arXiv:2310.16101v1,
   https://arxiv.org/abs/2310.16101. Original paper copyright (c) 2023 Sandra May, Fabian
   Laakmann, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16101.BlockGrid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Temporal Quadrature, Quadratic-Exactness Framework, and Fourier Shift Helpers

Formalizes the temporal quadrature analysis of Section 2.2.1 (`paper.tex:986-1078`) of
`arXiv:2310.16101v1` (*Accuracy analysis for explicit-implicit finite volume schemes on cut cell
meshes* by Sandra May and Fabian Laakmann) under standard Lean axioms, together with shared
quadratic-exactness and complex Fourier mode utilities for `MUSCLmod-Trap` and `MPRKC-Trap`:

1. **Quadratic Taylor expansion**: `quadTaylorPoly`, integral remainder
   `sub_quadTaylorPoly_eq_integral`, and sharp cubic remainder bound `abs_sub_quadTaylorPoly_le`.
2. **Temporal quadrature analysis** (`paper.tex:1001-1078`): exact leading-order error expansions
   for explicit midpoint (`+dt^2/6 * s_tt + O(dt^3)`) and trapezoidal (`-dt^2/12 * s_tt + O(dt^3)`)
   time-averaged fluxes, matching-scheme leading-error cancellation
   `O(dt^2 * |x_R - x_L|) + O(dt^3)`, and non-cancellation `O(dt^2)` for mixed
   trapezoidal/midpoint and exact/midpoint interfaces.
3. **Uniform quadratic-exactness framework**: exact cell averages of shifted quadratics
   `cutCellAverage_one_quad`, canonical quadratic flux `quadExactFlux`, and the unified $O(h^3)$
   one-step truncation error theorem `abs_switched_oneStepError_le` for switched
   explicit/Trapezoidal finite-volume fluxes on $\alpha = 1$.
4. **Complex Fourier mode helpers**: Euler identities `exp_I_mul_real`, `exp_neg_I_mul_real`,
   `normSq_ofReal_add_I`, and discrete shift identity `fourierMode_shift`.

## Main declarations

- `Papers.arxiv_2310_16101.quadTaylorPoly`, `sub_quadTaylorPoly_eq_integral`,
  `abs_sub_quadTaylorPoly_le`
- `Papers.arxiv_2310_16101.trueFlux1D`, `explicitMidpointFlux1D`, `trapezoidalTimeFlux1D`,
  `dt_mul_trapezoidalTimeFlux1D_eq_trapezoidalRule`,
  `abs_trueFlux1D_sub_explicitMidpointFlux1D_le`, `abs_trueFlux1D_sub_trapezoidalTimeFlux1D_le`,
  `abs_trapezoidalTimeFlux1D_diff_error_le`, `abs_explicitMidpointFlux1D_diff_error_le`,
  `abs_mixedTrapMidpoint_diff_error_le`, `abs_mixedTrueMidpoint_diff_error_le`
- `Papers.arxiv_2310_16101.quadExactFlux`, `cutCellAverage_one_quad`, `quad_cellAvg_shift`,
  `abs_centralDiff_mul_half_le`, `abs_switched_oneStepError_le`
- `Papers.arxiv_2310_16101.exp_I_mul_real`, `exp_neg_I_mul_real`, `normSq_ofReal_add_I`,
  `fourierMode_shift`

## Source correspondence

- `paper.tex` (`arXiv:2310.16101v1`):
  - `\label{eq: cons update}`, `\label{eq: flux to be approx}` (L1001-1078): temporal quadrature.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_16101

open NumericalAnalysis.FiniteVolume MeasureTheory

/-! ### 1. Quadratic Taylor Polynomial and Temporal Quadrature Analysis -/

/-- Second-degree Taylor polynomial $g(z_0) + g'(z_0)(z - z_0) + \frac{1}{2}g''(z_0)(z - z_0)^2$. -/
noncomputable def quadTaylorPoly (g : ℝ → ℝ) (z₀ z : ℝ) : ℝ :=
  g z₀ + iteratedDeriv 1 g z₀ * (z - z₀) + iteratedDeriv 2 g z₀ / 2 * (z - z₀) ^ 2

theorem quadTaylorPoly_def (g : ℝ → ℝ) (z₀ z : ℝ) :
    quadTaylorPoly g z₀ z =
      g z₀ + iteratedDeriv 1 g z₀ * (z - z₀) + iteratedDeriv 2 g z₀ / 2 * (z - z₀) ^ 2 := by
  rfl

/-- Exact integral remainder for `quadTaylorPoly` on $C^3(\mathbb{R})$ functions. -/
theorem sub_quadTaylorPoly_eq_integral {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (z₀ z : ℝ) :
    g z - quadTaylorPoly g z₀ z =
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 / 2 * (z - z₀) ^ 3 * iteratedDeriv 3 g (z₀ + t * (z - z₀)) := by
  let d := z - z₀
  let φ : ℝ → ℝ := fun t ↦ z₀ + t * d
  have hφ : ∀ t : ℝ, HasDerivAt φ d t := fun t ↦ by
    have hm : HasDerivAt (fun τ ↦ τ * d) (1 * d) t := (hasDerivAt_id t).mul_const d
    have hadd := (hasDerivAt_const t z₀).add hm
    convert hadd using 1; ring
  have hd0 : ∀ y, HasDerivAt g (iteratedDeriv 1 g y) y := fun y ↦ by
    rw [iteratedDeriv_one]; exact (hg.differentiable (by norm_num) y).hasDerivAt
  have hd1 : ∀ y, HasDerivAt (iteratedDeriv 1 g) (iteratedDeriv 2 g y) y := fun y ↦ by
    have h := (hg.differentiable_iteratedDeriv 1
      (by norm_num : ((1 : ℕ) : WithTop ℕ∞) < 3) y).hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  have hd2 : ∀ y, HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g y) y := fun y ↦ by
    have h := (hg.differentiable_iteratedDeriv 2
      (by norm_num : ((2 : ℕ) : WithTop ℕ∞) < 3) y).hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  let H : ℝ → ℝ := fun t ↦
    g (φ t) + (1 - t) * d * iteratedDeriv 1 g (φ t) +
      (1 - t) ^ 2 / 2 * d ^ 2 * iteratedDeriv 2 g (φ t)
  have hH : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H ((1 - t) ^ 2 / 2 * d ^ 3 * iteratedDeriv 3 g (φ t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun τ ↦ 1 - τ) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have ht0 : HasDerivAt (fun τ ↦ g (φ τ)) (iteratedDeriv 1 g (φ t) * d) t :=
      (hd0 (φ t)).comp t (hφ t)
    have ht1 : HasDerivAt (fun τ ↦ (1 - τ) * d * iteratedDeriv 1 g (φ τ))
        ((-1) * d * iteratedDeriv 1 g (φ t) +
          (1 - t) * d * (iteratedDeriv 2 g (φ t) * d)) t :=
      (h1.mul_const d).mul ((hd1 (φ t)).comp t (hφ t))
    have ht2 : HasDerivAt (fun τ ↦ (1 - τ) ^ 2 / 2 * d ^ 2 * iteratedDeriv 2 g (φ τ))
        ((↑(2 : ℕ) * (1 - t) ^ (2 - 1) * (-1) / 2 * d ^ 2) * iteratedDeriv 2 g (φ t) +
          (1 - t) ^ 2 / 2 * d ^ 2 * (iteratedDeriv 3 g (φ t) * d)) t :=
      (((h1.pow 2).div_const 2).mul_const (d ^ 2)).mul ((hd2 (φ t)).comp t (hφ t))
    have hsum := (ht0.add ht1).add ht2
    convert hsum using 1
    push_cast; ring
  have hcont3 : Continuous (iteratedDeriv 3 g) := hg.continuous_iteratedDeriv 3 (by norm_num)
  have hint : IntervalIntegrable
      (fun t ↦ (1 - t) ^ 2 / 2 * d ^ 3 * iteratedDeriv 3 g (φ t)) volume 0 1 :=
    (by fun_prop : Continuous fun t ↦
      (1 - t) ^ 2 / 2 * d ^ 3 * iteratedDeriv 3 g (φ t)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH hint
  have hH1 : H 1 = g z := by
    dsimp [H, φ, d]; rw [show z₀ + 1 * (z - z₀) = z by ring]; ring
  have hH0 : H 0 = quadTaylorPoly g z₀ z := by
    dsimp [H, φ, d]; rw [quadTaylorPoly_def, show z₀ + 0 * (z - z₀) = z₀ by ring]; ring
  linarith

/-- Sharp cubic remainder bound $|g(z) - P_2(z)| \le \frac{M_3}{6} |z - z_0|^3$. -/
theorem abs_sub_quadTaylorPoly_le {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {M₃ : ℝ}
    (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 g y| ≤ M₃) (z₀ z : ℝ) :
    |g z - quadTaylorPoly g z₀ z| ≤ M₃ / 6 * |z - z₀| ^ 3 := by
  have hM₃_nonneg : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃ z₀)
  rw [sub_quadTaylorPoly_eq_integral hg z₀ z, ← Real.norm_eq_abs]
  let bnd : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 / 2 * |z - z₀| ^ 3 * M₃
  have hint_bnd : IntervalIntegrable bnd volume 0 1 :=
    (by fun_prop : Continuous bnd).intervalIntegrable 0 1
  have hint_le :
      ‖∫ t in (0 : ℝ)..1,
          (1 - t) ^ 2 / 2 * (z - z₀) ^ 3 * iteratedDeriv 3 g (z₀ + t * (z - z₀))‖ ≤
        ∫ t in (0 : ℝ)..1, bnd t :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (1 - t) ^ 2 / 2), abs_pow]
        exact mul_le_mul_of_nonneg_left (hM₃ _) (by positivity)) hint_bnd
  have hbnd_val : (∫ t in (0 : ℝ)..1, bnd t) = M₃ / 6 * |z - z₀| ^ 3 := by
    let G : ℝ → ℝ := fun t ↦ -((1 - t) ^ 3 / 6) * |z - z₀| ^ 3 * M₃
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (bnd t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun τ ↦ 1 - τ) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hp := (((h1.pow 3).div_const 6).neg.mul_const (|z - z₀| ^ 3)).mul_const M₃
      convert hp using 1; dsimp [bnd]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint_bnd]; dsimp [G]; ring
  linarith

/-- Exact time-averaged flux $F^{\text{true}}(x) = \frac{1}{\Delta t}\int_{t_0}^{t_0+\Delta t}
s(t, x)\,dt$ (`paper.tex:1011`). -/
noncomputable def trueFlux1D (dt t₀ x : ℝ) (s : ℝ → ℝ → ℝ) : ℝ :=
  dt⁻¹ * ∫ t in t₀..(t₀ + dt), s t x

/-- Explicit midpoint flux $F^{(M)}(x) = s(t_0, x) + \frac{\Delta t}{2} s_t(t_0, x)$
(`paper.tex:1022`). -/
noncomputable def explicitMidpointFlux1D (dt t₀ x : ℝ) (s : ℝ → ℝ → ℝ) : ℝ :=
  s t₀ x + (dt / 2) * deriv (fun τ ↦ s τ x) t₀

/-- Trapezoidal temporal flux $F^{(T)}(x) = \frac{1}{2}(s(t_0, x) + s(t_0 + \Delta t, x))$
(`paper.tex:1030`). -/
noncomputable def trapezoidalTimeFlux1D (dt t₀ x : ℝ) (s : ℝ → ℝ → ℝ) : ℝ :=
  (s t₀ x + s (t₀ + dt) x) / 2

theorem trueFlux1D_def (dt t₀ x : ℝ) (s : ℝ → ℝ → ℝ) :
    trueFlux1D dt t₀ x s = dt⁻¹ * ∫ t in t₀..(t₀ + dt), s t x := by rfl

theorem explicitMidpointFlux1D_def (dt t₀ x : ℝ) (s : ℝ → ℝ → ℝ) :
    explicitMidpointFlux1D dt t₀ x s = s t₀ x + (dt / 2) * deriv (fun τ ↦ s τ x) t₀ := by rfl

theorem trapezoidalTimeFlux1D_def (dt t₀ x : ℝ) (s : ℝ → ℝ → ℝ) :
    trapezoidalTimeFlux1D dt t₀ x s = (s t₀ x + s (t₀ + dt) x) / 2 := by rfl

/-- Bridge to canonical `intervalIntegral.trapezoidalRule`. -/
theorem dt_mul_trapezoidalTimeFlux1D_eq_trapezoidalRule (dt t₀ x : ℝ) (s : ℝ → ℝ → ℝ) :
    dt * trapezoidalTimeFlux1D dt t₀ x s =
      intervalIntegral.trapezoidalRule (fun t ↦ s t x) t₀ (t₀ + dt) := by
  rw [trapezoidalTimeFlux1D_def, intervalIntegral.trapezoidalRule_def]; ring

private theorem intervalAverage_quad_poly (a₀ a₁ a₂ z₀ a b : ℝ) (hab : a ≠ b) :
    (b - a)⁻¹ * (∫ z in a..b, (a₀ + a₁ * (z - z₀) + a₂ * (z - z₀) ^ 2)) =
      a₀ + a₁ * ((a + b) / 2 - z₀) + a₂ * (((a + b) / 2 - z₀) ^ 2 + (b - a) ^ 2 / 12) := by
  have hw : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  let F : ℝ → ℝ := fun z ↦ a₀ * (z - z₀) + a₁ / 2 * (z - z₀) ^ 2 + a₂ / 3 * (z - z₀) ^ 3
  have hF : ∀ z ∈ Set.uIcc a b, HasDerivAt F (a₀ + a₁ * (z - z₀) + a₂ * (z - z₀) ^ 2) z :=
    fun z _ ↦ by
      have hz : HasDerivAt (fun y ↦ y - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
      have hsum := ((hz.const_mul a₀).add ((hz.pow 2).const_mul (a₁ / 2))).add
        ((hz.pow 3).const_mul (a₂ / 3))
      convert hsum using 1; push_cast; ring
  have hint : IntervalIntegrable (fun z ↦ a₀ + a₁ * (z - z₀) + a₂ * (z - z₀) ^ 2) volume a b :=
    (by fun_prop : Continuous fun z ↦
      a₀ + a₁ * (z - z₀) + a₂ * (z - z₀) ^ 2).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]; dsimp [F]; field_simp; ring

/-- Explicit midpoint temporal quadrature error (`paper.tex:1026`):
$F^{\text{true}} - F^{(M)} = \frac{\Delta t^2}{6} s_{tt}(t_0, x) + O(\Delta t^3)$. -/
theorem abs_trueFlux1D_sub_explicitMidpointFlux1D_le {dt x M₃ : ℝ} (t₀ : ℝ) {s : ℝ → ℝ → ℝ}
    (hdt : 0 < dt) (hs : ContDiff ℝ 3 (fun τ ↦ s τ x))
    (hM₃ : ∀ τ : ℝ, |iteratedDeriv 3 (fun t ↦ s t x) τ| ≤ M₃) :
    |trueFlux1D dt t₀ x s - explicitMidpointFlux1D dt t₀ x s -
        dt ^ 2 / 6 * iteratedDeriv 2 (fun τ ↦ s τ x) t₀| ≤ M₃ / 6 * dt ^ 3 := by
  have hM₃_nonneg : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃ t₀)
  let g : ℝ → ℝ := fun τ ↦ s τ x
  let p : ℝ → ℝ := quadTaylorPoly g t₀
  have hp_fun : p = fun z ↦
      g t₀ + iteratedDeriv 1 g t₀ * (z - t₀) + iteratedDeriv 2 g t₀ / 2 * (z - t₀) ^ 2 := by
    ext z; exact quadTaylorPoly_def g t₀ z
  have havg_p : dt⁻¹ * (∫ t in t₀..(t₀ + dt), p t) =
      g t₀ + dt / 2 * iteratedDeriv 1 g t₀ + dt ^ 2 / 6 * iteratedDeriv 2 g t₀ := by
    have hq := intervalAverage_quad_poly (g t₀) (iteratedDeriv 1 g t₀)
      (iteratedDeriv 2 g t₀ / 2) t₀ t₀ (t₀ + dt) (by linarith)
    rw [show t₀ + dt - t₀ = dt by ring] at hq
    rw [hp_fun, hq]; ring
  have hint_g : IntervalIntegrable g volume t₀ (t₀ + dt) := hs.continuous.intervalIntegrable _ _
  have hint_p : IntervalIntegrable p volume t₀ (t₀ + dt) :=
    (by rw [hp_fun]; fun_prop : Continuous p).intervalIntegrable _ _
  have hdiff : trueFlux1D dt t₀ x s - explicitMidpointFlux1D dt t₀ x s -
      dt ^ 2 / 6 * iteratedDeriv 2 g t₀ = dt⁻¹ * ∫ t in t₀..(t₀ + dt), (g t - p t) := by
    rw [trueFlux1D_def, explicitMidpointFlux1D_def, intervalIntegral.integral_sub hint_g hint_p,
      mul_sub, havg_p, iteratedDeriv_one]; ring
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.2 hdt), ← Real.norm_eq_abs]
  have hint_bnd : ‖∫ t in t₀..(t₀ + dt), (g t - p t)‖ ≤ M₃ / 6 * dt ^ 3 * dt := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + dt)
      (C := M₃ / 6 * dt ^ 3) (f := fun t ↦ g t - p t) fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith)] at ht; rw [Real.norm_eq_abs]
        have habs : |t - t₀| ≤ dt := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        exact le_trans (abs_sub_quadTaylorPoly_le hs hM₃ t₀ t)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs 3) (by positivity))
    rwa [show t₀ + dt - t₀ = dt by ring, abs_of_pos hdt] at h1
  calc dt⁻¹ * ‖∫ t in t₀..(t₀ + dt), (g t - p t)‖ ≤ dt⁻¹ * (M₃ / 6 * dt ^ 3 * dt) :=
        mul_le_mul_of_nonneg_left hint_bnd (le_of_lt (inv_pos.2 hdt))
    _ = M₃ / 6 * dt ^ 3 := by field_simp

/-- Trapezoidal temporal quadrature error (`paper.tex:1034`):
$F^{\text{true}} - F^{(T)} = -\frac{\Delta t^2}{12} s_{tt}(t_0, x) + O(\Delta t^3)$. -/
theorem abs_trueFlux1D_sub_trapezoidalTimeFlux1D_le {dt x M₃ : ℝ} (t₀ : ℝ) {s : ℝ → ℝ → ℝ}
    (hdt : 0 < dt) (hs : ContDiff ℝ 3 (fun τ ↦ s τ x))
    (hM₃ : ∀ τ : ℝ, |iteratedDeriv 3 (fun t ↦ s t x) τ| ≤ M₃) :
    |trueFlux1D dt t₀ x s - trapezoidalTimeFlux1D dt t₀ x s -
        (-(dt ^ 2 / 12)) * iteratedDeriv 2 (fun τ ↦ s τ x) t₀| ≤ M₃ / 4 * dt ^ 3 := by
  let g : ℝ → ℝ := fun τ ↦ s τ x
  have hmid := abs_trueFlux1D_sub_explicitMidpointFlux1D_le t₀ hdt hs hM₃
  have hrem := abs_sub_quadTaylorPoly_le hs hM₃ t₀ (t₀ + dt)
  rw [show t₀ + dt - t₀ = dt by ring, abs_of_pos hdt] at hrem
  have hsplit : trueFlux1D dt t₀ x s - trapezoidalTimeFlux1D dt t₀ x s -
      (-(dt ^ 2 / 12)) * iteratedDeriv 2 g t₀ =
      (trueFlux1D dt t₀ x s - explicitMidpointFlux1D dt t₀ x s -
        dt ^ 2 / 6 * iteratedDeriv 2 g t₀) -
      (g (t₀ + dt) - quadTaylorPoly g t₀ (t₀ + dt)) / 2 := by
    rw [trapezoidalTimeFlux1D_def, explicitMidpointFlux1D_def, quadTaylorPoly_def,
      iteratedDeriv_one]; dsimp [g]; ring
  rw [hsplit]
  have htri := abs_sub (trueFlux1D dt t₀ x s - explicitMidpointFlux1D dt t₀ x s -
      dt ^ 2 / 6 * iteratedDeriv 2 g t₀) ((g (t₀ + dt) - quadTaylorPoly g t₀ (t₀ + dt)) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  linarith

private theorem abs_diff_cancel {aR aL c dR dL eR eL B_x B_t : ℝ}
    (hR : |aR - c * dR| ≤ B_t) (hL : |aL - c * dL| ≤ B_t)
    (hLip : |dR - dL| ≤ B_x) (heR : eR = aR - c * dR) (heL : eL = aL - c * dL) :
    |aR - aL| ≤ |c| * B_x + 2 * B_t := by
  have hdec : aR - aL = c * (dR - dL) + (eR - eL) := by rw [heR, heL]; ring
  rw [hdec]
  rw [← heR] at hR; rw [← heL] at hL
  have h1 := abs_add_le (c * (dR - dL)) (eR - eL)
  have h2 := abs_sub eR eL
  have h3 : |c * (dR - dL)| ≤ |c| * B_x := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hLip (abs_nonneg c)
  linarith

/-- Matching trapezoidal fluxes on both edges cancel the leading $O(\Delta t^2)$ temporal error,
leaving $O(\Delta t^2 |x_R - x_L|) + O(\Delta t^3)$ (`paper.tex:1041-1049`). -/
theorem abs_trapezoidalTimeFlux1D_diff_error_le {dt xL xR M₃ M_x : ℝ} (t₀ : ℝ) {s : ℝ → ℝ → ℝ}
    (hdt : 0 < dt)
    (hsL : ContDiff ℝ 3 (fun τ ↦ s τ xL)) (hsR : ContDiff ℝ 3 (fun τ ↦ s τ xR))
    (hM₃L : ∀ τ : ℝ, |iteratedDeriv 3 (fun t ↦ s t xL) τ| ≤ M₃)
    (hM₃R : ∀ τ : ℝ, |iteratedDeriv 3 (fun t ↦ s t xR) τ| ≤ M₃)
    (hLip : |iteratedDeriv 2 (fun τ ↦ s τ xR) t₀ - iteratedDeriv 2 (fun τ ↦ s τ xL) t₀| ≤
      M_x * |xR - xL|) :
    |(trueFlux1D dt t₀ xR s - trueFlux1D dt t₀ xL s) -
        (trapezoidalTimeFlux1D dt t₀ xR s - trapezoidalTimeFlux1D dt t₀ xL s)| ≤
      dt ^ 2 / 12 * M_x * |xR - xL| + M₃ / 2 * dt ^ 3 := by
  have h := abs_diff_cancel (abs_trueFlux1D_sub_trapezoidalTimeFlux1D_le t₀ hdt hsR hM₃R)
    (abs_trueFlux1D_sub_trapezoidalTimeFlux1D_le t₀ hdt hsL hM₃L) hLip rfl rfl
  rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ dt ^ 2 / 12)] at h
  have hrew : (trueFlux1D dt t₀ xR s - trueFlux1D dt t₀ xL s) -
      (trapezoidalTimeFlux1D dt t₀ xR s - trapezoidalTimeFlux1D dt t₀ xL s) =
      (trueFlux1D dt t₀ xR s - trapezoidalTimeFlux1D dt t₀ xR s) -
      (trueFlux1D dt t₀ xL s - trapezoidalTimeFlux1D dt t₀ xL s) := by ring
  rw [hrew]; linarith

/-- Matching explicit midpoint fluxes on both edges similarly cancel the leading $O(\Delta t^2)$
temporal error, leaving $O(\Delta t^2 |x_R - x_L|) + O(\Delta t^3)$. -/
theorem abs_explicitMidpointFlux1D_diff_error_le {dt xL xR M₃ M_x : ℝ} (t₀ : ℝ) {s : ℝ → ℝ → ℝ}
    (hdt : 0 < dt)
    (hsL : ContDiff ℝ 3 (fun τ ↦ s τ xL)) (hsR : ContDiff ℝ 3 (fun τ ↦ s τ xR))
    (hM₃L : ∀ τ : ℝ, |iteratedDeriv 3 (fun t ↦ s t xL) τ| ≤ M₃)
    (hM₃R : ∀ τ : ℝ, |iteratedDeriv 3 (fun t ↦ s t xR) τ| ≤ M₃)
    (hLip : |iteratedDeriv 2 (fun τ ↦ s τ xR) t₀ - iteratedDeriv 2 (fun τ ↦ s τ xL) t₀| ≤
      M_x * |xR - xL|) :
    |(trueFlux1D dt t₀ xR s - trueFlux1D dt t₀ xL s) -
        (explicitMidpointFlux1D dt t₀ xR s - explicitMidpointFlux1D dt t₀ xL s)| ≤
      dt ^ 2 / 6 * M_x * |xR - xL| + M₃ / 3 * dt ^ 3 := by
  have h := abs_diff_cancel (abs_trueFlux1D_sub_explicitMidpointFlux1D_le t₀ hdt hsR hM₃R)
    (abs_trueFlux1D_sub_explicitMidpointFlux1D_le t₀ hdt hsL hM₃L) hLip rfl rfl
  rw [abs_of_nonneg (by positivity : 0 ≤ dt ^ 2 / 6)] at h
  have hrew : (trueFlux1D dt t₀ xR s - trueFlux1D dt t₀ xL s) -
      (explicitMidpointFlux1D dt t₀ xR s - explicitMidpointFlux1D dt t₀ xL s) =
      (trueFlux1D dt t₀ xR s - explicitMidpointFlux1D dt t₀ xR s) -
      (trueFlux1D dt t₀ xL s - explicitMidpointFlux1D dt t₀ xL s) := by ring
  rw [hrew]; linarith

/-- Non-cancellation at a mixed midpoint/trapezoidal cell (`paper.tex:1055-1060`): the leading
$O(\Delta t^2)$ terms add with the same sign $-\frac{\Delta t^2}{12} s_{tt}(t_0, x_R) -
\frac{\Delta t^2}{6} s_{tt}(t_0, x_L)$. -/
theorem abs_mixedTrapMidpoint_diff_error_le {dt xL xR M₃ : ℝ} (t₀ : ℝ) {s : ℝ → ℝ → ℝ}
    (hdt : 0 < dt)
    (hsL : ContDiff ℝ 3 (fun τ ↦ s τ xL)) (hsR : ContDiff ℝ 3 (fun τ ↦ s τ xR))
    (hM₃L : ∀ τ : ℝ, |iteratedDeriv 3 (fun t ↦ s t xL) τ| ≤ M₃)
    (hM₃R : ∀ τ : ℝ, |iteratedDeriv 3 (fun t ↦ s t xR) τ| ≤ M₃) :
    |(trueFlux1D dt t₀ xR s - trueFlux1D dt t₀ xL s) -
        (trapezoidalTimeFlux1D dt t₀ xR s - explicitMidpointFlux1D dt t₀ xL s) -
        (-(dt ^ 2 / 12) * iteratedDeriv 2 (fun τ ↦ s τ xR) t₀ -
          dt ^ 2 / 6 * iteratedDeriv 2 (fun τ ↦ s τ xL) t₀)| ≤ 5 * M₃ / 12 * dt ^ 3 := by
  have hR := abs_trueFlux1D_sub_trapezoidalTimeFlux1D_le t₀ hdt hsR hM₃R
  have hL := abs_trueFlux1D_sub_explicitMidpointFlux1D_le t₀ hdt hsL hM₃L
  have hsplit : (trueFlux1D dt t₀ xR s - trueFlux1D dt t₀ xL s) -
      (trapezoidalTimeFlux1D dt t₀ xR s - explicitMidpointFlux1D dt t₀ xL s) -
      (-(dt ^ 2 / 12) * iteratedDeriv 2 (fun τ ↦ s τ xR) t₀ -
        dt ^ 2 / 6 * iteratedDeriv 2 (fun τ ↦ s τ xL) t₀) =
      (trueFlux1D dt t₀ xR s - trapezoidalTimeFlux1D dt t₀ xR s -
        (-(dt ^ 2 / 12)) * iteratedDeriv 2 (fun τ ↦ s τ xR) t₀) -
      (trueFlux1D dt t₀ xL s - explicitMidpointFlux1D dt t₀ xL s -
        dt ^ 2 / 6 * iteratedDeriv 2 (fun τ ↦ s τ xL) t₀) := by ring
  rw [hsplit]
  linarith [abs_sub (trueFlux1D dt t₀ xR s - trapezoidalTimeFlux1D dt t₀ xR s -
        (-(dt ^ 2 / 12)) * iteratedDeriv 2 (fun τ ↦ s τ xR) t₀)
      (trueFlux1D dt t₀ xL s - explicitMidpointFlux1D dt t₀ xL s -
        dt ^ 2 / 6 * iteratedDeriv 2 (fun τ ↦ s τ xL) t₀)]

/-- Non-cancellation when combining the exact flux $F^{\text{true}}$ at $x_R$ with explicit
midpoint $F^{(M)}$ at $x_L$ (`paper.tex:1063-1068`). -/
theorem abs_mixedTrueMidpoint_diff_error_le {dt xL xR M₃ : ℝ} (t₀ : ℝ) {s : ℝ → ℝ → ℝ}
    (hdt : 0 < dt) (hsL : ContDiff ℝ 3 (fun τ ↦ s τ xL))
    (hM₃L : ∀ τ : ℝ, |iteratedDeriv 3 (fun t ↦ s t xL) τ| ≤ M₃) :
    |(trueFlux1D dt t₀ xR s - trueFlux1D dt t₀ xL s) -
        (trueFlux1D dt t₀ xR s - explicitMidpointFlux1D dt t₀ xL s) -
        (-(dt ^ 2 / 6) * iteratedDeriv 2 (fun τ ↦ s τ xL) t₀)| ≤ M₃ / 6 * dt ^ 3 := by
  have hL := abs_trueFlux1D_sub_explicitMidpointFlux1D_le t₀ hdt hsL hM₃L
  have hsplit : (trueFlux1D dt t₀ xR s - trueFlux1D dt t₀ xL s) -
      (trueFlux1D dt t₀ xR s - explicitMidpointFlux1D dt t₀ xL s) -
      (-(dt ^ 2 / 6) * iteratedDeriv 2 (fun τ ↦ s τ xL) t₀) =
      -(trueFlux1D dt t₀ xL s - explicitMidpointFlux1D dt t₀ xL s -
        dt ^ 2 / 6 * iteratedDeriv 2 (fun τ ↦ s τ xL) t₀) := by ring
  rw [hsplit, abs_neg]; exact hL

/-! ### 2. Shared Quadratic-Exactness and $O(h^3)$ Remainder Machinery -/

private theorem cutCellLeftEdge_one (h : ℝ) (j : ℤ) : cutCellLeftEdge 1 h j = (j : ℝ) * h := by
  rw [cutCellLeftEdge_def]; split_ifs <;> ring

private theorem cutCellRightEdge_one (h : ℝ) (j : ℤ) :
    cutCellRightEdge 1 h j = ((j : ℝ) + 1) * h := by
  rw [cutCellRightEdge_def, cutCellLeftEdge_one]; push_cast; ring

/-- Exact cell average of a shifted quadratic polynomial on the uniform $\alpha = 1$ mesh. -/
theorem cutCellAverage_one_quad (a₀ a₁ a₂ z₀ d : ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    cutCellAverage 1 h (fun x ↦ a₀ + a₁ * (x - d - z₀) + a₂ * (x - d - z₀) ^ 2) j =
      a₀ + a₁ * (((j : ℝ) + 1 / 2) * h - d - z₀) +
        a₂ * ((((j : ℝ) + 1 / 2) * h - d - z₀) ^ 2 + h ^ 2 / 12) := by
  rw [cutCellAverage_def, cutCellWidth_one, cutCellLeftEdge_one, cutCellRightEdge_one]
  have hq := intervalAverage_quad_poly a₀ a₁ a₂ (z₀ + d) ((j : ℝ) * h) (((j : ℝ) + 1) * h)
    (fun heq ↦ hh (by nlinarith))
  rw [show ((j : ℝ) + 1) * h - (j : ℝ) * h = h by ring] at hq
  rw [show (fun x ↦ a₀ + a₁ * (x - d - z₀) + a₂ * (x - d - z₀) ^ 2) =
      (fun x ↦ a₀ + a₁ * (x - (z₀ + d)) + a₂ * (x - (z₀ + d)) ^ 2) by ext x; ring, hq]
  ring

/-- Canonical quadratic-exact edge flux shared by Trapezoidal, `MUSCLmod`, and `MPRKC`
discretizations on a uniform $\alpha = 1$ mesh. -/
noncomputable def quadExactFlux (u lam h a₀ a₁ a₂ : ℝ) (i k : ℤ) : ℝ :=
  u * (a₀ + a₁ * (((k - i : ℝ) + 1 / 2 - lam / 2) * h) +
    a₂ * (((k - i : ℝ) ^ 2 - (k - i : ℝ) * lam + (k - i : ℝ) +
      lam ^ 2 / 2 - lam / 2 + 1 / 12) * h ^ 2))

theorem quadExactFlux_def (u lam h a₀ a₁ a₂ : ℝ) (i k : ℤ) :
    quadExactFlux u lam h a₀ a₁ a₂ i k =
      u * (a₀ + a₁ * (((k - i : ℝ) + 1 / 2 - lam / 2) * h) +
        a₂ * (((k - i : ℝ) ^ 2 - (k - i : ℝ) * lam + (k - i : ℝ) +
          lam ^ 2 / 2 - lam / 2 + 1 / 12) * h ^ 2)) := by rfl

/-- Cell average of a quadratic centered at cell $i$ and advected by distance $d$. -/
theorem quad_cellAvg_shift (a₀ a₁ a₂ : ℝ) {h : ℝ} (hh : h ≠ 0) (d : ℝ) (i j : ℤ) :
    let z₀ := ((i : ℝ) + 1 / 2) * h
    let p := fun x ↦ a₀ + a₁ * (x - z₀) + a₂ * (x - z₀) ^ 2
    cutCellAverage 1 h (fun x ↦ p (x - d)) j =
      a₀ + a₁ * (((j - i : ℝ) * h) - d) + a₂ * ((((j - i : ℝ) * h) - d) ^ 2 + h ^ 2 / 12) := by
  intro z₀ p
  have h0 := cutCellAverage_one_quad a₀ a₁ a₂ z₀ d hh j
  dsimp [p, z₀] at h0 ⊢; rw [h0]; ring

private theorem trapFlux1D_quad (u lam a₀ a₁ a₂ : ℝ) {h : ℝ} (hh : h ≠ 0) (i k : ℤ) :
    let z₀ := ((i : ℝ) + 1 / 2) * h
    let p := fun x ↦ a₀ + a₁ * (x - z₀) + a₂ * (x - z₀) ^ 2
    trapFlux1D u 1 h (centralDiff h) (cutCellAverage 1 h p)
      (cutCellAverage 1 h (fun x ↦ p (x - lam * h))) k = quadExactFlux u lam h a₀ a₁ a₂ i k := by
  intro z₀ p
  have h0 : ∀ j, cutCellAverage 1 h p j =
      a₀ + a₁ * ((j - i : ℝ) * h) + a₂ * (((j - i : ℝ) * h) ^ 2 + h ^ 2 / 12) := fun j ↦ by
    have hq := quad_cellAvg_shift a₀ a₁ a₂ hh 0 i j
    simp only [sub_zero] at hq; rw [hq]
  have h1 : ∀ j, cutCellAverage 1 h (fun x ↦ p (x - lam * h)) j =
      a₀ + a₁ * (((j - i : ℝ) - lam) * h) + a₂ * ((((j - i : ℝ) - lam) * h) ^ 2 + h ^ 2 / 12) :=
    fun j ↦ by rw [quad_cellAvg_shift a₀ a₁ a₂ hh (lam * h) i j]; ring
  rw [trapFlux1D_def, cutCellWidth_one, centralDiff_def, centralDiff_def, smul_eq_mul, smul_eq_mul,
    h0 k, h0 (k + 1), h0 (k - 1), h1 k, h1 (k + 1), h1 (k - 1), quadExactFlux_def]
  push_cast; field_simp; ring

private theorem abs_cutCellAverage_rem_le {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 3 s₀) {M₃ h : ℝ}
    (lam : ℝ) (hh : 0 < h) (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 s₀ y| ≤ M₃) (i j : ℤ)
    (hm : -4 ≤ j - i ∧ j - i ≤ 2) (d : ℝ) (hd : |d| ≤ |lam| * h) :
    |cutCellAverage 1 h (fun x ↦ s₀ (x - d) - quadTaylorPoly s₀ (((i : ℝ) + 1 / 2) * h) (x - d))
        j| ≤ M₃ / 6 * ((5 + |lam|) * h) ^ 3 := by
  let z₀ := ((i : ℝ) + 1 / 2) * h
  have hM₃_nonneg : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃ z₀)
  rw [cutCellAverage_def, cutCellWidth_one, cutCellLeftEdge_one, cutCellRightEdge_one,
    abs_mul, abs_of_pos (inv_pos.2 hh), ← Real.norm_eq_abs]
  have hint_bnd : ‖∫ x in ((j : ℝ) * h)..(((j : ℝ) + 1) * h),
      (s₀ (x - d) - quadTaylorPoly s₀ z₀ (x - d))‖ ≤ M₃ / 6 * ((5 + |lam|) * h) ^ 3 * h := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (j : ℝ) * h)
      (b := ((j : ℝ) + 1) * h) (C := M₃ / 6 * ((5 + |lam|) * h) ^ 3)
      (f := fun x ↦ s₀ (x - d) - quadTaylorPoly s₀ z₀ (x - d)) fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hx; rw [Real.norm_eq_abs]
        have hji : |(j : ℝ) - (i : ℝ)| ≤ 4 := by
          have h1 : (-4 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by exact_mod_cast hm.1
          have h2 : (j : ℝ) - (i : ℝ) ≤ 2 := by exact_mod_cast hm.2
          rw [abs_le]; constructor <;> linarith
        have ha1 : |x - ((j : ℝ) + 1 / 2) * h| ≤ h / 2 := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        have ha2 : |((j : ℝ) - (i : ℝ)) * h| ≤ 4 * h := by rw [abs_mul, abs_of_pos hh]; nlinarith
        have hx_dist : |x - z₀| ≤ (9 / 2) * h := by
          rw [show x - z₀ = (x - ((j : ℝ) + 1 / 2) * h) + ((j : ℝ) - (i : ℝ)) * h by
            dsimp [z₀]; ring]
          linarith [abs_add_le (x - ((j : ℝ) + 1 / 2) * h) (((j : ℝ) - (i : ℝ)) * h)]
        have hxd : |x - d - z₀| ≤ (5 + |lam|) * h := by
          rw [show x - d - z₀ = (x - z₀) - d by ring]; linarith [abs_sub (x - z₀) d]
        exact le_trans (abs_sub_quadTaylorPoly_le hs₀ hM₃ z₀ (x - d))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxd 3) (by positivity))
    rwa [show ((j : ℝ) + 1) * h - (j : ℝ) * h = h by ring, abs_of_pos hh] at h1
  calc h⁻¹ * ‖∫ x in ((j : ℝ) * h)..(((j : ℝ) + 1) * h),
        (s₀ (x - d) - quadTaylorPoly s₀ z₀ (x - d))‖
      ≤ h⁻¹ * (M₃ / 6 * ((5 + |lam|) * h) ^ 3 * h) :=
        mul_le_mul_of_nonneg_left hint_bnd (le_of_lt (inv_pos.2 hh))
    _ = M₃ / 6 * ((5 + |lam|) * h) ^ 3 := by field_simp

private theorem cutCellAverage_split {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 3 s₀) (h z₀ d : ℝ) (j : ℤ) :
    cutCellAverage 1 h (fun x ↦ s₀ (x - d)) j =
      cutCellAverage 1 h (fun x ↦ quadTaylorPoly s₀ z₀ (x - d)) j +
        cutCellAverage 1 h (fun x ↦ s₀ (x - d) - quadTaylorPoly s₀ z₀ (x - d)) j := by
  have hc1 : Continuous fun x ↦ quadTaylorPoly s₀ z₀ (x - d) := by
    simp only [quadTaylorPoly_def]; fun_prop
  have hc2 : Continuous fun x ↦ s₀ (x - d) - quadTaylorPoly s₀ z₀ (x - d) :=
    (hs₀.continuous.comp (continuous_id.sub continuous_const)).sub hc1
  have hsum := cutCellAverage_add 1 h j (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
  convert hsum using 2; ext x; ring

/-- $L^\infty$ bound on the half-cell central-difference slope term. -/
theorem abs_centralDiff_mul_half_le {h B : ℝ} (hh : h ≠ 0) {U : ℤ → ℝ} {k : ℤ}
    (h1 : |U (k + 1)| ≤ B) (h2 : |U (k - 1)| ≤ B) :
    |centralDiff h U k * (h / 2)| ≤ B / 2 := by
  rw [show centralDiff h U k * (h / 2) = (U (k + 1) - U (k - 1)) / 4 by
    rw [centralDiff_def, smul_eq_mul]; field_simp; ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [abs_sub (U (k + 1)) (U (k - 1))]

private theorem abs_trapFlux1D_le {u h B : ℝ} (hh : h ≠ 0) {U V : ℤ → ℝ} {k : ℤ}
    (hUk : |U k| ≤ B) (hU1 : |U (k + 1)| ≤ B) (hUm1 : |U (k - 1)| ≤ B)
    (hVk : |V k| ≤ B) (hV1 : |V (k + 1)| ≤ B) (hVm1 : |V (k - 1)| ≤ B) :
    |trapFlux1D u 1 h (centralDiff h) U V k| ≤ |u| * (3 / 2) * B := by
  rw [trapFlux1D_def, cutCellWidth_one, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcU := abs_centralDiff_mul_half_le hh hU1 hUm1
  have hcV := abs_centralDiff_mul_half_le hh hV1 hVm1
  have hsum : |U k + centralDiff h U k * (h / 2) + V k + centralDiff h V k * (h / 2)| ≤ 3 * B := by
    have h1 := abs_add_le (U k + centralDiff h U k * (h / 2) + V k) (centralDiff h V k * (h / 2))
    have h2 := abs_add_le (U k + centralDiff h U k * (h / 2)) (V k)
    have h3 := abs_add_le (U k) (centralDiff h U k * (h / 2))
    linarith
  calc |u| / 2 * |U k + centralDiff h U k * (h / 2) + V k + centralDiff h V k * (h / 2)|
      ≤ |u| / 2 * (3 * B) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = |u| * (3 / 2) * B := by ring

/-- Unified $O(h^3)$ one-step truncation error for any switched explicit/Trapezoidal flux family
whose explicit flux matches `quadExactFlux` on quadratics and is $L^\infty$-bounded by
$|u| K_F B$ with $3/2 \le K_F$. -/
theorem abs_switched_oneStepError_le {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 3 s₀)
    {u dt lam h M₃ K_F : ℝ} (hu : 0 < u) (hh : 0 < h) (hdt : dt = lam * h / u)
    (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 s₀ y| ≤ M₃) (hKF : 3 / 2 ≤ K_F) (t₀ : ℝ)
    (P : ℤ → Prop) [DecidablePred P] (F_exp : (ℤ → ℝ) → ℤ → ℝ)
    (hF_add : ∀ U₁ U₂ k, F_exp (U₁ + U₂) k = F_exp U₁ k + F_exp U₂ k)
    (hF_quad : ∀ a₀ a₁ a₂ (i k : ℤ),
      F_exp (cutCellAverage 1 h (fun x ↦ a₀ + a₁ * (x - ((i : ℝ) + 1 / 2) * h) +
        a₂ * (x - ((i : ℝ) + 1 / 2) * h) ^ 2)) k = quadExactFlux u lam h a₀ a₁ a₂ i k)
    (hF_bnd : ∀ (U : ℤ → ℝ) (i k : ℤ) (B : ℝ), 0 ≤ B → (k = i ∨ k = i - 1) →
      (∀ j : ℤ, -4 ≤ j - i ∧ j - i ≤ 2 → |U j| ≤ B) → |F_exp U k| ≤ |u| * K_F * B)
    (i : ℤ) :
    let F := fun U V k ↦ if P k then trapFlux1D u 1 h (centralDiff h) U V k else F_exp U k
    let Sn := cutCellAverage 1 h (advectionSol1D u t₀ s₀ t₀)
    let Snp1 := cutCellAverage 1 h (advectionSol1D u t₀ s₀ (t₀ + dt))
    |(Sn i - (dt / h) * (F Sn Snp1 i - F Sn Snp1 (i - 1))) - Snp1 i| ≤
      (2 + 2 * |lam| * K_F) * (5 + |lam|) ^ 3 / 6 * M₃ * h ^ 3 := by
  intro F Sn Snp1
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hh_ne : h ≠ 0 := ne_of_gt hh
  let z₀ := ((i : ℝ) + 1 / 2) * h
  let a₀ := s₀ z₀; let a₁ := iteratedDeriv 1 s₀ z₀; let a₂ := iteratedDeriv 2 s₀ z₀ / 2
  let p : ℝ → ℝ := fun x ↦ a₀ + a₁ * (x - z₀) + a₂ * (x - z₀) ^ 2
  let r : ℝ → ℝ := fun x ↦ s₀ x - quadTaylorPoly s₀ z₀ x
  let Pn := cutCellAverage 1 h p
  let Pnp1 := cutCellAverage 1 h (fun x ↦ p (x - lam * h))
  let Rn := cutCellAverage 1 h r
  let Rnp1 := cutCellAverage 1 h (fun x ↦ r (x - lam * h))
  have hp_eq : p = quadTaylorPoly s₀ z₀ := by
    ext x; dsimp [p, a₀, a₁, a₂]; rw [quadTaylorPoly_def]
  have hSn_eq : Sn = Pn + Rn := by
    ext j; have h1 := cutCellAverage_split hs₀ h z₀ 0 j
    dsimp [Sn, Pn, Rn, r]; rw [hp_eq]
    have hfn : advectionSol1D u t₀ s₀ t₀ = fun x ↦ s₀ (x - 0) := by
      ext x; simp [advectionSol1D_apply]
    simpa [Pi.add_apply, hfn] using h1
  have hSnp1_eq : Snp1 = Pnp1 + Rnp1 := by
    ext j; have h1 := cutCellAverage_split hs₀ h z₀ (lam * h) j
    dsimp [Snp1, Pnp1, Rnp1, r]; rw [hp_eq]
    have hudt : u * dt = lam * h := by rw [hdt]; field_simp
    have hfn : advectionSol1D u t₀ s₀ (t₀ + dt) = fun x ↦ s₀ (x - lam * h) := by
      ext x; rw [advectionSol1D_apply]; congr 1; linarith
    simpa [Pi.add_apply, hfn] using h1
  have hF_add' : ∀ U₁ U₂ V₁ V₂ k, F (U₁ + U₂) (V₁ + V₂) k = F U₁ V₁ k + F U₂ V₂ k := by
    intro U₁ U₂ V₁ V₂ k; dsimp [F]; split_ifs
    · simp only [trapFlux1D_def, centralDiff_def, smul_eq_mul, Pi.add_apply]; ring
    · exact hF_add U₁ U₂ k
  have hF_q : ∀ k, F Pn Pnp1 k = quadExactFlux u lam h a₀ a₁ a₂ i k := fun k ↦ by
    dsimp [F, Pn, Pnp1, p, z₀]; split_ifs
    · exact trapFlux1D_quad u lam a₀ a₁ a₂ hh_ne i k
    · exact hF_quad a₀ a₁ a₂ i k
  have hPn_i : Pn i = a₀ + a₂ * (h ^ 2 / 12) := by
    have hq := quad_cellAvg_shift a₀ a₁ a₂ hh_ne 0 i i
    simp only [sub_zero] at hq; dsimp [Pn, p, z₀]; rw [hq]; ring
  have hPnp1_i : Pnp1 i = a₀ + a₁ * (-lam * h) + a₂ * ((-lam * h) ^ 2 + h ^ 2 / 12) := by
    dsimp [Pnp1, p, z₀]; rw [quad_cellAvg_shift a₀ a₁ a₂ hh_ne (lam * h) i i]; ring
  have hquad0 : (Pn i - (dt / h) * (F Pn Pnp1 i - F Pn Pnp1 (i - 1))) - Pnp1 i = 0 := by
    rw [hF_q i, hF_q (i - 1), hPn_i, hPnp1_i, hdt, quadExactFlux_def, quadExactFlux_def]
    push_cast; field_simp; ring
  have hlin : (Sn i - (dt / h) * (F Sn Snp1 i - F Sn Snp1 (i - 1))) - Snp1 i =
      (Rn i - (dt / h) * (F Rn Rnp1 i - F Rn Rnp1 (i - 1))) - Rnp1 i := by
    rw [hSn_eq, hSnp1_eq, hF_add' Pn Rn Pnp1 Rnp1 i, hF_add' Pn Rn Pnp1 Rnp1 (i - 1)]
    simp only [Pi.add_apply]; linarith
  rw [hlin]
  let B := M₃ / 6 * ((5 + |lam|) * h) ^ 3
  have hM₃_nonneg : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃ z₀)
  have hB_nonneg : 0 ≤ B := by positivity
  have hR : ∀ j : ℤ, -4 ≤ j - i ∧ j - i ≤ 2 → |Rn j| ≤ B ∧ |Rnp1 j| ≤ B := fun j hj ↦ by
    refine ⟨?_, abs_cutCellAverage_rem_le hs₀ lam hh hM₃ i j hj (lam * h)
      (by rw [abs_mul, abs_of_pos hh])⟩
    simpa [Rn, r, z₀] using abs_cutCellAverage_rem_le hs₀ lam hh hM₃ i j hj 0
      (by rw [abs_zero]; positivity)
  have hFb : ∀ k : ℤ, k = i ∨ k = i - 1 → |F Rn Rnp1 k| ≤ |u| * K_F * B := fun k hk ↦ by
    dsimp [F]; split_ifs
    · have hk0 := hR k (by omega); have hk1 := hR (k + 1) (by omega)
      have hkm1 := hR (k - 1) (by omega)
      calc |trapFlux1D u 1 h (centralDiff h) Rn Rnp1 k| ≤ |u| * (3 / 2) * B :=
            abs_trapFlux1D_le hh_ne hk0.1 hk1.1 hkm1.1 hk0.2 hk1.2 hkm1.2
        _ ≤ |u| * K_F * B := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hKF (abs_nonneg u)) hB_nonneg
    · exact hF_bnd Rn i k B hB_nonneg hk (fun j hj ↦ (hR j hj).1)
  have hdt_abs : |dt / h| * |u| = |lam| := by
    rw [← abs_mul, hdt, show lam * h / u / h * u = lam by field_simp]
  have hflux : |(dt / h) * (F Rn Rnp1 i - F Rn Rnp1 (i - 1))| ≤ 2 * |lam| * K_F * B := by
    rw [abs_mul]
    have hd : |F Rn Rnp1 i - F Rn Rnp1 (i - 1)| ≤ 2 * (|u| * K_F * B) := by
      linarith [abs_sub (F Rn Rnp1 i) (F Rn Rnp1 (i - 1)), hFb i (Or.inl rfl),
        hFb (i - 1) (Or.inr rfl)]
    calc |dt / h| * |F Rn Rnp1 i - F Rn Rnp1 (i - 1)|
        ≤ |dt / h| * (2 * (|u| * K_F * B)) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = 2 * (|dt / h| * |u|) * K_F * B := by ring
      _ = 2 * |lam| * K_F * B := by rw [hdt_abs]
  obtain ⟨hRni, hRnp1i⟩ := hR i (by omega)
  have h1 := abs_sub (Rn i - (dt / h) * (F Rn Rnp1 i - F Rn Rnp1 (i - 1))) (Rnp1 i)
  have h2 := abs_sub (Rn i) ((dt / h) * (F Rn Rnp1 i - F Rn Rnp1 (i - 1)))
  calc |(Rn i - (dt / h) * (F Rn Rnp1 i - F Rn Rnp1 (i - 1))) - Rnp1 i|
      ≤ (2 + 2 * |lam| * K_F) * B := by linarith
    _ = (2 + 2 * |lam| * K_F) * (5 + |lam|) ^ 3 / 6 * M₃ * h ^ 3 := by dsimp [B]; ring

/-! ### 3. Shared Complex Fourier Mode Helpers -/

/-- Euler formula $\exp(i \theta) = \cos\theta + i\sin\theta$. -/
theorem exp_I_mul_real (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

/-- Euler formula $\exp(-i \theta) = \cos\theta - i\sin\theta$. -/
theorem exp_neg_I_mul_real (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Squared modulus identity $|a + i b|^2 = a^2 + b^2$ for real $a, b$. -/
theorem normSq_ofReal_add_I (a b : ℝ) :
    Complex.normSq ((a : ℂ) + Complex.I * (b : ℂ)) = a ^ 2 + b ^ 2 := by
  simp [Complex.normSq_apply, sq]

/-- Discrete spatial shift identity for complex Fourier modes $e^{i\theta(j + k)}$. -/
theorem fourierMode_shift (θ : ℝ) (j k : ℤ) :
    ((Real.cos (θ * ((j + k : ℤ) : ℝ)) : ℂ) +
        Complex.I * (Real.sin (θ * ((j + k : ℤ) : ℝ)) : ℂ)) =
      Complex.exp (Complex.I * ((θ * (k : ℝ) : ℝ) : ℂ)) *
        ((Real.cos (θ * (j : ℝ)) : ℂ) + Complex.I * (Real.sin (θ * (j : ℝ)) : ℂ)) := by
  have h1 : ∀ m : ℤ, ((Real.cos (θ * (m : ℝ)) : ℂ) + Complex.I * (Real.sin (θ * (m : ℝ)) : ℂ)) =
      Complex.exp (Complex.I * ((θ * (m : ℝ) : ℝ) : ℂ)) := fun m ↦ (exp_I_mul_real _).symm
  rw [h1 (j + k), h1 j, ← Complex.exp_add]; congr 1; push_cast; ring

end Papers.arxiv_2310_16101
