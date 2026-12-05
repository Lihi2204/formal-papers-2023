module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12613.FiniteDimR0

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Black-Legged Tick Population FDE: Linearization, $\mathcal{R}_0$, and Monotone Semiflow

Formalization of the spatially homogeneous black-legged tick time-delayed population system `(4.1)`,
its zero-equilibrium linearization `(4.2)`, the operators $F, V$ and matrices $\hat{F}, \hat{V}$,
the exact basic reproduction number formula `(4.3)`, well-posedness, positivity,
method-of-steps monotone comparison, and positive equilibrium uniqueness for Section 4 of
Xiao-Qiang Zhao, *The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs*
(`arXiv:2302.12613v1`), under standard Lean axioms.

## Main declarations

* `BlackLeggedTickSystem`: parameter record (`b, rᵢ, dᵢ, τᵢ, N_cap, h > 0`), maximal delay
  `τ = max τ₁ τ₂`, Holling-type nonlinearity `g(L) = N_cap * L / (h + L)`, and exact `(4.3)` `R0`.
* `tickF`, `tickV`, `constEvalMatrix_tickF`, `constEvalMatrix_tickV`,
  `fdeBasicReprodNumber_tickF_tickV`, `sign_R0_sub_one_eq_fdeStabilityModulus`: linearization
  `(4.2)` and exact `R₀` identity.
* `integrating_factor_eq`, `integrating_factor_nonneg`, `integrating_factor_pos_of_forcing`,
  `integrating_factor_pos_of_init`: scalar variation-of-constants identities.
* `IsTickSol`, `tickSol`, `isTickSol_tickSol`, `isTickSol_nonneg`, `tickSol_nonneg`,
  `eqOn_tickSol_of_isTickSol`, `tickSol_shift`: global well-posedness and positivity on $C_+$.
* `tick_subsol_le_supersol`, `tickSol_mono`, `tickSol_le_linear`, `tickSol_le_const_of_supersol`,
  `const_le_tickSol_of_subsol`: method-of-steps monotone comparison principles.
* `posEquilib`, `posEquilib_pos`, `tickRhs_posEquilib`, `isTickSol_const_posEquilib`,
  `eq_posEquilib_of_tickRhs_eq_zero`: existence and uniqueness of $u^*$ when `1 < p.R0`.

## Source correspondence

* `main.tex`, Section 4 (lines 602–670):
  systems `\eqref{ApplE1}` and `\eqref{ApplE2}`, operators $F, V$, matrices $\hat{F}, \hat{V}$,
  formula `\eqref{ApplR0}`, sublinearity of $g$, and existence/uniqueness of $u^*$.

## Formalization notes

See `Papers/arxiv_2302_12613/TickThreshold.lean` and `Papers/arxiv_2302_12613/README.md` for Theorem
4.1(ii).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2302_12613

/-! ### Scalar variation-of-constants helpers for first-order linear inequalities -/

section IntegratingFactor

/-- Variation-of-constants identity on `[a, b]` (`0 ≤ a ≤ b`):
if `y' = f - c * y` on `[a, b]`, then
`y b = exp (-c * (b - a)) * y a + ∫ s in a..b, exp (-c * (b - s)) * f s`. -/
theorem integrating_factor_eq {y f : ℝ → ℝ} {c a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t - c * y t) (Ici 0) t) :
    y b = Real.exp (-c * (b - a)) * y a + ∫ s in a..b, Real.exp (-c * (b - s)) * f s := by
  let z : ℝ → ℝ := fun s ↦ Real.exp (c * s) * y s
  have hz_cont : ContinuousOn z (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hy
  have hz_deriv : ∀ t ∈ Ioo a b, HasDerivAt z (Real.exp (c * t) * f t) t := fun t ht ↦ by
    have ht_pos : 0 < t := ha.trans_lt ht.1
    have hy_at : HasDerivAt y (f t - c * y t) t :=
      (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Ici_mem_nhds ht_pos)
    have hexp_at : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul c).exp
    refine (hexp_at.mul hy_at).congr_deriv ?_
    ring
  have hint_z : IntervalIntegrable (fun s ↦ Real.exp (c * s) * f s) volume a b :=
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.mul hf).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hz_cont hz_deriv hint_z
  have hmul : y b = Real.exp (-c * b) * z b := by
    dsimp only [z]
    rw [← mul_assoc, ← Real.exp_add, show -c * b + c * b = 0 by ring, Real.exp_zero, one_mul]
  rw [hmul, show z b = z a + ∫ s in a..b, Real.exp (c * s) * f s by linarith [hftc], mul_add,
    ← intervalIntegral.integral_const_mul]
  congr 1
  · dsimp only [z]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Nonnegativity preservation: if `0 ≤ y a` and `0 ≤ f` on `[a, b]` with
`y' = f - c * y` on `[a, b]`, then `0 ≤ y t` for all `t ∈ [a, b]`. -/
theorem integrating_factor_nonneg {y f : ℝ → ℝ} {c a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hya : 0 ≤ y a) (hfn : ∀ s ∈ Icc a b, 0 ≤ f s)
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t - c * y t) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc a b) : 0 ≤ y t := by
  have heq := integrating_factor_eq ha ht.1 (hy.mono (Icc_subset_Icc_right ht.2))
    (hf.mono (Icc_subset_Icc_right ht.2)) fun s hs ↦ hderiv s (Icc_subset_Icc_right ht.2 hs)
  rw [heq]
  refine add_nonneg (mul_nonneg (Real.exp_nonneg _) hya) ?_
  exact intervalIntegral.integral_nonneg ht.1 fun s hs ↦
    mul_nonneg (Real.exp_nonneg _) (hfn s (Icc_subset_Icc_right ht.2 hs))

/-- Strict positivity propagation from positive forcing on `[a, b]`: if `0 ≤ y a`, `0 ≤ f` on
`[a, b]`, and `0 < f t₀` for some `t₀ ∈ [a, b]`, then `0 < y b`. -/
theorem integrating_factor_pos_of_forcing {y f : ℝ → ℝ} {c a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hy : ContinuousOn y (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hya : 0 ≤ y a) (hfn : ∀ s ∈ Icc a b, 0 ≤ f s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hft₀ : 0 < f t₀)
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t - c * y t) (Ici 0) t) :
    0 < y b := by
  rw [integrating_factor_eq ha hab.le hy hf hderiv]
  refine add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_nonneg _) hya) ?_
  let g : ℝ → ℝ := fun s ↦ Real.exp (-c * (b - s)) * f s
  have hg_cont : ContinuousOn g (Icc a b) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul hf
  have hg_nn : ∀ s ∈ Ioc a b, 0 ≤ g s := fun s hs ↦
    mul_nonneg (Real.exp_nonneg _) (hfn s (Ioc_subset_Icc_self hs))
  exact intervalIntegral.integral_pos hab hg_cont hg_nn ⟨t₀, ht₀, mul_pos (Real.exp_pos _) hft₀⟩

/-- Strict positivity propagation from `0 < y a`: if `0 < y a` and `0 ≤ f` on `[a, b]`, then
`0 < y t` for all `t ∈ [a, b]`. -/
theorem integrating_factor_pos_of_init {y f : ℝ → ℝ} {c a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hya : 0 < y a) (hfn : ∀ s ∈ Icc a b, 0 ≤ f s)
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt y (f t - c * y t) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc a b) : 0 < y t := by
  rw [integrating_factor_eq ha ht.1 (hy.mono (Icc_subset_Icc_right ht.2))
    (hf.mono (Icc_subset_Icc_right ht.2)) fun s hs ↦ hderiv s (Icc_subset_Icc_right ht.2 hs)]
  refine add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) hya) ?_
  exact intervalIntegral.integral_nonneg ht.1 fun s hs ↦
    mul_nonneg (Real.exp_nonneg _) (hfn s (Icc_subset_Icc_right ht.2 hs))

end IntegratingFactor

/-! ### Black-legged tick FDE parameters, operators `(4.1)`–`(4.2)`, and formula `(4.3)` -/

/-- Positive parameters of the spatially homogeneous black-legged tick population FDE
`\eqref{ApplE1}` (`main.tex` lines 605–614). -/
structure BlackLeggedTickSystem where
  /-- Egg-laying birth rate per fed adult female (`b > 0`). -/
  b : ℝ
  /-- Larval questing/feeding progression rate (`r₁ > 0`). -/
  r₁ : ℝ
  /-- Nymphal development/feeding progression rate (`r₂ > 0`). -/
  r₂ : ℝ
  /-- Questing adult feeding progression rate (`r₃ > 0`). -/
  r₃ : ℝ
  /-- Fed adult maturation/oviposition progression rate (`r₄ > 0`). -/
  r₄ : ℝ
  /-- Larval per-capita mortality rate (`d₁ > 0`). -/
  d₁ : ℝ
  /-- Nymphal per-capita mortality rate (`d₂ > 0`). -/
  d₂ : ℝ
  /-- Questing adult per-capita mortality rate (`d₃ > 0`). -/
  d₃ : ℝ
  /-- Fed adult per-capita mortality rate (`d₄ > 0`). -/
  d₄ : ℝ
  /-- Pre-oviposition / egg-to-larva delay (`τ₁ > 0`). -/
  τ₁ : ℝ
  /-- Adult feeding-to-oviposition delay (`τ₂ > 0`). -/
  τ₂ : ℝ
  /-- Host-saturation capacity constant (`N_cap > 0`). -/
  N_cap : ℝ
  /-- Host half-saturation constant (`h > 0`). -/
  h : ℝ
  hb : 0 < b
  hr₁ : 0 < r₁
  hr₂ : 0 < r₂
  hr₃ : 0 < r₃
  hr₄ : 0 < r₄
  hd₁ : 0 < d₁
  hd₂ : 0 < d₂
  hd₃ : 0 < d₃
  hd₄ : 0 < d₄
  hτ₁ : 0 < τ₁
  hτ₂ : 0 < τ₂
  hN_cap : 0 < N_cap
  hh : 0 < h

namespace BlackLeggedTickSystem

variable (p : BlackLeggedTickSystem)

/-- Maximal delay `τ = max τ₁ τ₂`. -/
def τ : ℝ := max p.τ₁ p.τ₂

theorem τ_def : p.τ = max p.τ₁ p.τ₂ := rfl

theorem τ_pos : 0 < p.τ := lt_max_of_lt_left p.hτ₁

theorem τ_nonneg : 0 ≤ p.τ := p.τ_pos.le

/-- Minimal positive delay `τ_min = min τ₁ τ₂`. -/
def τ_min : ℝ := min p.τ₁ p.τ₂

theorem τ_min_def : p.τ_min = min p.τ₁ p.τ₂ := rfl

theorem τ_min_pos : 0 < p.τ_min := lt_min p.hτ₁ p.hτ₂

theorem τ_min_le_τ₁ : p.τ_min ≤ p.τ₁ := min_le_left _ _

theorem τ_min_le_τ₂ : p.τ_min ≤ p.τ₂ := min_le_right _ _

theorem neg_τ₁_mem_Icc : -p.τ₁ ∈ Icc (-p.τ) 0 :=
  ⟨neg_le_neg (le_max_left _ _), neg_nonpos.mpr p.hτ₁.le⟩

theorem neg_τ₂_mem_Icc : -p.τ₂ ∈ Icc (-p.τ) 0 :=
  ⟨neg_le_neg (le_max_right _ _), neg_nonpos.mpr p.hτ₂.le⟩

theorem zero_mem_Icc : (0 : ℝ) ∈ Icc (-p.τ) 0 := ⟨neg_nonpos.mpr p.τ_nonneg, le_rfl⟩

/-- Nonlinear saturation function `g(L) = N_cap * L / (h + L)` (`main.tex` line 613). -/
def g (L : ℝ) : ℝ := p.N_cap * L / (p.h + L)

theorem g_def (L : ℝ) : p.g L = p.N_cap * L / (p.h + L) := rfl

@[simp] theorem g_zero : p.g 0 = 0 := by simp [g]

/-- Derivative `g'(0) = N_cap / h`. -/
def gDerivZero : ℝ := p.N_cap / p.h

theorem gDerivZero_def : p.gDerivZero = p.N_cap / p.h := rfl

theorem gDerivZero_pos : 0 < p.gDerivZero := div_pos p.hN_cap p.hh

theorem hasDerivAt_g_zero : HasDerivAt p.g p.gDerivZero 0 := by
  have h1 : HasDerivAt (fun L ↦ p.N_cap * L) p.N_cap 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id 0).const_mul p.N_cap
  have h2 : HasDerivAt (fun L ↦ p.h + L) 1 0 := by
    simpa only [id_eq] using (hasDerivAt_id 0).const_add p.h
  refine (h1.div h2 (by simp [p.hh.ne'])).congr_deriv ?_
  simp only [mul_zero, sub_zero, add_zero, mul_one, gDerivZero_def]
  field_simp [p.hh.ne']

theorem g_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ p.g L :=
  div_nonneg (mul_nonneg p.hN_cap.le hL) (by linarith [p.hh])

theorem g_pos {L : ℝ} (hL : 0 < L) : 0 < p.g L :=
  div_pos (mul_pos p.hN_cap hL) (by linarith [p.hh])

theorem g_le_linear {L : ℝ} (hL : 0 ≤ L) : p.g L ≤ p.gDerivZero * L := by
  rw [g_def, gDerivZero_def, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith [p.hh]) p.hh]
  nlinarith [mul_nonneg p.hN_cap.le hL]

theorem g_monotoneOn : MonotoneOn p.g (Ici 0) := fun x hx y hy hxy ↦ by
  rw [g_def, g_def, div_le_div_iff₀ (by linarith [p.hh, mem_Ici.mp hx])
    (by linarith [p.hh, mem_Ici.mp hy])]
  nlinarith [mul_nonneg (mul_nonneg p.hN_cap.le p.hh.le) (sub_nonneg.mpr hxy)]

/-- Strict subhomogeneity (`main.tex` line 668):
`s * g(x) < g(s * x)` for `x > 0` and `s ∈ (0, 1)`. -/
theorem g_strictly_subhomogeneous {x s : ℝ} (hx : 0 < x) (hs0 : 0 < s) (hs1 : s < 1) :
    s * p.g x < p.g (s * x) := by
  rw [g_def, g_def, mul_div_assoc',
    div_lt_div_iff₀ (by linarith [p.hh, hx]) (by nlinarith [p.hh, hx, hs0])]
  have h1 : 0 < p.N_cap * s * x * x * (1 - s) := by
    have := p.hN_cap; have : 0 < 1 - s := sub_pos.mpr hs1; positivity
  linarith [show p.N_cap * (s * x) * (p.h + x) - s * (p.N_cap * x) * (p.h + s * x) =
    p.N_cap * s * x * x * (1 - s) by ring]

theorem g_superhomogeneous_of_ge_one {x lam : ℝ} (hx : 0 ≤ x) (hlam : 1 ≤ lam) :
    p.g (lam * x) ≤ lam * p.g x := by
  rw [g_def, g_def, mul_div_assoc',
    div_le_div_iff₀ (by nlinarith [p.hh, hx, hlam]) (by linarith [p.hh, hx])]
  have h1 : 0 ≤ p.N_cap * lam * x * x * (lam - 1) := by
    have := p.hN_cap; have : 0 ≤ lam := by linarith
    have : 0 ≤ lam - 1 := sub_nonneg.mpr hlam; positivity
  linarith [show lam * (p.N_cap * x) * (p.h + lam * x) - p.N_cap * (lam * x) * (p.h + x) =
    p.N_cap * lam * x * x * (lam - 1) by ring]

theorem g_subhomogeneous_of_mem_Icc {x s : ℝ} (hx : 0 ≤ x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s * p.g x ≤ p.g (s * x) := by
  rw [g_def, g_def, mul_div_assoc',
    div_le_div_iff₀ (by linarith [p.hh, hx]) (by nlinarith [p.hh, hx, hs0])]
  have h1 : 0 ≤ p.N_cap * s * x * x * (1 - s) := by
    have := p.hN_cap; have : 0 ≤ 1 - s := sub_nonneg.mpr hs1; positivity
  linarith [show p.N_cap * (s * x) * (p.h + x) - s * (p.N_cap * x) * (p.h + s * x) =
    p.N_cap * s * x * x * (1 - s) by ring]

/-- Clamped Lipschitz nonlinearity `gClamped L = p.g (max L 0)`. -/
def gClamped (L : ℝ) : ℝ := p.g (max L 0)

theorem abs_gClamped_sub_le (x y : ℝ) : |p.gClamped x - p.gClamped y| ≤ p.gDerivZero * |x - y| := by
  set a := max x 0
  set b := max y 0
  have ha : 0 ≤ a := le_max_right x 0
  have hb : 0 ≤ b := le_max_right y 0
  have hdiff : p.g a - p.g b = p.N_cap * p.h * (a - b) / ((p.h + a) * (p.h + b)) := by
    rw [g_def, g_def]
    field_simp [(by linarith [p.hh] : p.h + a ≠ 0), (by linarith [p.hh] : p.h + b ≠ 0)]
    ring
  have hab_le : |a - b| ≤ |x - y| := abs_max_sub_max_le_abs x y 0
  have hden_pos : 0 < (p.h + a) * (p.h + b) :=
    mul_pos (by linarith [p.hh, ha]) (by linarith [p.hh, hb])
  rw [gClamped, gClamped, hdiff, abs_div, abs_mul, abs_mul,
    abs_of_pos p.hN_cap, abs_of_pos p.hh, abs_of_pos hden_pos]
  have hsq : p.h * p.h ≤ (p.h + a) * (p.h + b) :=
    mul_le_mul (le_add_of_nonneg_right ha) (le_add_of_nonneg_right hb) p.hh.le
      (by linarith [p.hh])
  have hdiv : p.N_cap * p.h * |a - b| / ((p.h + a) * (p.h + b)) ≤
      p.N_cap * p.h * |a - b| / (p.h * p.h) :=
    div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg p.hN_cap.le p.hh.le) (abs_nonneg _))
      (mul_pos p.hh p.hh) hsq
  refine hdiv.trans ?_
  rw [show p.N_cap * p.h * |a - b| / (p.h * p.h) = p.gDerivZero * |a - b| by
    rw [gDerivZero_def]; field_simp [p.hh.ne']]
  exact mul_le_mul_of_nonneg_left hab_le p.gDerivZero_pos.le

/-- Exact basic reproduction number formula `\eqref{ApplR0}` (`main.tex` line 665):
$\mathcal{R}_0 = \frac{1}{2} b g'(0) e^{-(d_4\tau_1 + d_3\tau_2)}
\prod_{i=1}^4 \frac{r_i}{d_i + r_i}$. -/
def R0 : ℝ :=
  (1 / 2 : ℝ) * p.b * p.gDerivZero * Real.exp (-(p.d₄ * p.τ₁ + p.d₃ * p.τ₂)) *
    ((p.r₁ / (p.d₁ + p.r₁)) * (p.r₂ / (p.d₂ + p.r₂)) *
      (p.r₃ / (p.d₃ + p.r₃)) * (p.r₄ / (p.d₄ + p.r₄)))

theorem R0_def : p.R0 =
    (1 / 2 : ℝ) * p.b * p.gDerivZero * Real.exp (-(p.d₄ * p.τ₁ + p.d₃ * p.τ₂)) *
      ((p.r₁ / (p.d₁ + p.r₁)) * (p.r₂ / (p.d₂ + p.r₂)) *
        (p.r₃ / (p.d₃ + p.r₃)) * (p.r₄ / (p.d₄ + p.r₄))) := rfl

theorem R0_pos : 0 < p.R0 := by
  dsimp only [R0]
  have := p.hb; have := p.gDerivZero_pos
  have := p.hr₁; have := p.hr₂; have := p.hr₃; have := p.hr₄
  have := p.hd₁; have := p.hd₂; have := p.hd₃; have := p.hd₄
  positivity

/-- Infection operator `F` (`main.tex` line 626) for the linearized system `\eqref{ApplE2}`. -/
def tickF : C(Icc (-p.τ) 0, Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ϕ ↦
        ![p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * ϕ ⟨-p.τ₁, p.neg_τ₁_mem_Icc⟩ 3, 0, 0, 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
    (p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁))
    (fun ϕ ↦ (pi_norm_le_iff_of_nonneg (by
      have := p.hb; have := p.hr₄; positivity)).mpr fun i ↦ by
      fin_cases i
      · change |p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * ϕ ⟨-p.τ₁, p.neg_τ₁_mem_Icc⟩ 3| ≤
            p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * ‖ϕ‖
        rw [abs_mul, abs_of_pos (mul_pos (mul_pos p.hb p.hr₄) (Real.exp_pos _))]
        exact mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm (ϕ _) 3).trans (ϕ.norm_coe_le_norm _))
          (mul_nonneg (mul_nonneg p.hb.le p.hr₄.le) (Real.exp_nonneg _))
      · change |(0 : ℝ)| ≤ p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * ‖ϕ‖
        rw [abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg p.hb.le p.hr₄.le) (Real.exp_nonneg _))
          (norm_nonneg ϕ)
      · change |(0 : ℝ)| ≤ p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * ‖ϕ‖
        rw [abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg p.hb.le p.hr₄.le) (Real.exp_nonneg _))
          (norm_nonneg ϕ)
      · change |(0 : ℝ)| ≤ p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * ‖ϕ‖
        rw [abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg p.hb.le p.hr₄.le) (Real.exp_nonneg _))
          (norm_nonneg ϕ))

/-- Internal transition operator `V` (`main.tex` lines 631–639) for `\eqref{ApplE2}`. -/
def tickV : C(Icc (-p.τ) 0, Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ϕ ↦
        ![(p.d₁ + p.r₁) * ϕ ⟨0, p.zero_mem_Icc⟩ 0,
          -p.r₁ * p.gDerivZero * ϕ ⟨0, p.zero_mem_Icc⟩ 0 +
            (p.d₂ + p.r₂) * ϕ ⟨0, p.zero_mem_Icc⟩ 1,
          -p.r₂ * ϕ ⟨0, p.zero_mem_Icc⟩ 1 + (p.d₃ + p.r₃) * ϕ ⟨0, p.zero_mem_Icc⟩ 2,
          -(p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * ϕ ⟨-p.τ₂, p.neg_τ₂_mem_Icc⟩ 2 +
            (p.d₄ + p.r₄) * ϕ ⟨0, p.zero_mem_Icc⟩ 3]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
    (max (p.d₁ + p.r₁) (max (p.r₁ * p.gDerivZero + (p.d₂ + p.r₂))
      (max (p.r₂ + (p.d₃ + p.r₃))
        ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) + (p.d₄ + p.r₄)))))
    (fun ϕ ↦ by
      have hc0 : 0 ≤ p.d₁ + p.r₁ := by linarith [p.hd₁, p.hr₁]
      set M := max (p.d₁ + p.r₁) (max (p.r₁ * p.gDerivZero + (p.d₂ + p.r₂))
        (max (p.r₂ + (p.d₃ + p.r₃))
          ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) + (p.d₄ + p.r₄))))
      have hM0 : p.d₁ + p.r₁ ≤ M := le_max_left _ _
      have hM1 : p.r₁ * p.gDerivZero + (p.d₂ + p.r₂) ≤ M :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hM2 : p.r₂ + (p.d₃ + p.r₃) ≤ M :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hM3 : (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) + (p.d₄ + p.r₄) ≤ M :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (hc0.trans hM0) (norm_nonneg ϕ))).mpr fun i ↦ ?_
      have hb0 : |ϕ ⟨0, p.zero_mem_Icc⟩ 0| ≤ ‖ϕ‖ :=
        (norm_le_pi_norm (ϕ _) 0).trans (ϕ.norm_coe_le_norm _)
      have hb1 : |ϕ ⟨0, p.zero_mem_Icc⟩ 1| ≤ ‖ϕ‖ :=
        (norm_le_pi_norm (ϕ _) 1).trans (ϕ.norm_coe_le_norm _)
      have hb2 : |ϕ ⟨0, p.zero_mem_Icc⟩ 2| ≤ ‖ϕ‖ :=
        (norm_le_pi_norm (ϕ _) 2).trans (ϕ.norm_coe_le_norm _)
      have hb2d : |ϕ ⟨-p.τ₂, p.neg_τ₂_mem_Icc⟩ 2| ≤ ‖ϕ‖ :=
        (norm_le_pi_norm (ϕ _) 2).trans (ϕ.norm_coe_le_norm _)
      have hb3 : |ϕ ⟨0, p.zero_mem_Icc⟩ 3| ≤ ‖ϕ‖ :=
        (norm_le_pi_norm (ϕ _) 3).trans (ϕ.norm_coe_le_norm _)
      fin_cases i
      · change |(p.d₁ + p.r₁) * ϕ ⟨0, p.zero_mem_Icc⟩ 0| ≤ M * ‖ϕ‖
        rw [abs_mul, abs_of_pos (by linarith [p.hd₁, p.hr₁] : 0 < p.d₁ + p.r₁)]
        nlinarith [norm_nonneg ϕ]
      · change |-p.r₁ * p.gDerivZero * ϕ ⟨0, p.zero_mem_Icc⟩ 0 +
            (p.d₂ + p.r₂) * ϕ ⟨0, p.zero_mem_Icc⟩ 1| ≤ M * ‖ϕ‖
        refine (abs_add_le _ _).trans ?_
        have hA_pos : 0 ≤ p.r₁ * p.gDerivZero := mul_nonneg p.hr₁.le p.gDerivZero_pos.le
        have hC_pos : 0 < p.d₂ + p.r₂ := by linarith [p.hd₂, p.hr₂]
        rw [abs_mul, show |-p.r₁ * p.gDerivZero| = p.r₁ * p.gDerivZero by
            rw [show -p.r₁ * p.gDerivZero = -(p.r₁ * p.gDerivZero) by ring, abs_neg,
              abs_of_nonneg hA_pos],
          abs_mul, abs_of_pos hC_pos]
        calc p.r₁ * p.gDerivZero * |ϕ ⟨0, p.zero_mem_Icc⟩ 0| +
              (p.d₂ + p.r₂) * |ϕ ⟨0, p.zero_mem_Icc⟩ 1|
            ≤ p.r₁ * p.gDerivZero * ‖ϕ‖ + (p.d₂ + p.r₂) * ‖ϕ‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hb0 hA_pos)
                (mul_le_mul_of_nonneg_left hb1 hC_pos.le)
          _ = (p.r₁ * p.gDerivZero + (p.d₂ + p.r₂)) * ‖ϕ‖ := by ring
          _ ≤ M * ‖ϕ‖ := mul_le_mul_of_nonneg_right hM1 (norm_nonneg ϕ)
      · change |-p.r₂ * ϕ ⟨0, p.zero_mem_Icc⟩ 1 + (p.d₃ + p.r₃) * ϕ ⟨0, p.zero_mem_Icc⟩ 2| ≤
            M * ‖ϕ‖
        refine (abs_add_le _ _).trans ?_
        have hC_pos : 0 < p.d₃ + p.r₃ := by linarith [p.hd₃, p.hr₃]
        rw [abs_mul, abs_neg, abs_of_pos p.hr₂, abs_mul, abs_of_pos hC_pos]
        nlinarith [p.hr₂.le, hC_pos.le, norm_nonneg ϕ]
      · change |-(p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * ϕ ⟨-p.τ₂, p.neg_τ₂_mem_Icc⟩ 2 +
            (p.d₄ + p.r₄) * ϕ ⟨0, p.zero_mem_Icc⟩ 3| ≤ M * ‖ϕ‖
        refine (abs_add_le _ _).trans ?_
        have hA_pos : 0 ≤ (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) :=
          mul_nonneg (half_pos p.hr₃).le (Real.exp_nonneg _)
        have hC_pos : 0 < p.d₄ + p.r₄ := by linarith [p.hd₄, p.hr₄]
        rw [abs_mul, show |-(p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂)| =
              (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) by
            rw [show -(p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) =
                -((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂)) by ring,
              abs_neg, abs_of_nonneg hA_pos],
          abs_mul, abs_of_pos hC_pos]
        calc (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * |ϕ ⟨-p.τ₂, p.neg_τ₂_mem_Icc⟩ 2| +
              (p.d₄ + p.r₄) * |ϕ ⟨0, p.zero_mem_Icc⟩ 3|
            ≤ (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * ‖ϕ‖ + (p.d₄ + p.r₄) * ‖ϕ‖ :=
              add_le_add (mul_le_mul_of_nonneg_left hb2d hA_pos)
                (mul_le_mul_of_nonneg_left hb3 hC_pos.le)
          _ = ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) + (p.d₄ + p.r₄)) * ‖ϕ‖ := by ring
          _ ≤ M * ‖ϕ‖ := mul_le_mul_of_nonneg_right hM3 (norm_nonneg ϕ))

theorem tickF_pos : ∀ ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ), 0 ≤ ϕ → 0 ≤ p.tickF ϕ :=
  fun ϕ hϕ i ↦ by
    fin_cases i
    · change 0 ≤ p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * ϕ ⟨-p.τ₁, p.neg_τ₁_mem_Icc⟩ 3
      have h3 : 0 ≤ ϕ ⟨-p.τ₁, p.neg_τ₁_mem_Icc⟩ 3 := hϕ _ 3
      exact mul_nonneg (mul_nonneg (mul_nonneg p.hb.le p.hr₄.le) (Real.exp_nonneg _)) h3
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl

theorem neg_tickV_isQuasimonotoneK : IsQuasimonotoneK p.τ_nonneg (-p.tickV) :=
  fun ϕ hϕ i hi ↦ by
    fin_cases i
    · have hi' : ϕ ⟨0, p.zero_mem_Icc⟩ 0 = 0 := by simpa using hi
      change 0 ≤ -((p.d₁ + p.r₁) * ϕ ⟨0, p.zero_mem_Icc⟩ 0)
      rw [hi', mul_zero, neg_zero]
    · have hi' : ϕ ⟨0, p.zero_mem_Icc⟩ 1 = 0 := by simpa using hi
      change 0 ≤ -(-p.r₁ * p.gDerivZero * ϕ ⟨0, p.zero_mem_Icc⟩ 0 +
        (p.d₂ + p.r₂) * ϕ ⟨0, p.zero_mem_Icc⟩ 1)
      rw [hi', mul_zero, add_zero, neg_mul, neg_mul, neg_neg]
      exact mul_nonneg (mul_nonneg p.hr₁.le p.gDerivZero_pos.le) (hϕ _ 0)
    · have hi' : ϕ ⟨0, p.zero_mem_Icc⟩ 2 = 0 := by simpa using hi
      change 0 ≤ -(-p.r₂ * ϕ ⟨0, p.zero_mem_Icc⟩ 1 + (p.d₃ + p.r₃) * ϕ ⟨0, p.zero_mem_Icc⟩ 2)
      rw [hi', mul_zero, add_zero, neg_mul, neg_neg]
      exact mul_nonneg p.hr₂.le (hϕ _ 1)
    · have hi' : ϕ ⟨0, p.zero_mem_Icc⟩ 3 = 0 := by simpa using hi
      change 0 ≤ -(-(p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * ϕ ⟨-p.τ₂, p.neg_τ₂_mem_Icc⟩ 2 +
        (p.d₄ + p.r₄) * ϕ ⟨0, p.zero_mem_Icc⟩ 3)
      rw [hi', mul_zero, add_zero, neg_mul, neg_mul, neg_neg]
      exact mul_nonneg (mul_nonneg (half_pos p.hr₃).le (Real.exp_nonneg _)) (hϕ _ 2)

theorem tick_sub_isQuasimonotoneK : IsQuasimonotoneK p.τ_nonneg (p.tickF - p.tickV) :=
  isQuasimonotoneK_sub_of_pos_of_isQuasimonotoneK p.τ_nonneg p.tickF_pos
    p.neg_tickV_isQuasimonotoneK

/-- Exact formula for `\hat{F}` (`main.tex` lines 643–650). -/
theorem constEvalMatrix_tickF :
    constEvalMatrix p.tickF =
      !![0, 0, 0, p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁);
         0, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  ext i j
  rw [constEvalMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [tickF]

/-- Exact formula for `\hat{V}` (`main.tex` lines 654–661). -/
theorem constEvalMatrix_tickV :
    constEvalMatrix p.tickV =
      !![p.d₁ + p.r₁, 0, 0, 0;
         -p.r₁ * p.gDerivZero, p.d₂ + p.r₂, 0, 0;
         0, -p.r₂, p.d₃ + p.r₃, 0;
         0, 0, -(p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂), p.d₄ + p.r₄] := by
  ext i j
  rw [constEvalMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [tickV]

private def tickVInv : Matrix (Fin 4) (Fin 4) ℝ :=
  let a₁ := p.d₁ + p.r₁
  let a₂ := p.d₂ + p.r₂
  let a₃ := p.d₃ + p.r₃
  let a₄ := p.d₄ + p.r₄
  let c₁ := p.r₁ * p.gDerivZero
  let c₂ := p.r₂
  let c₃ := (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂)
  !![1 / a₁, 0, 0, 0;
     c₁ / (a₁ * a₂), 1 / a₂, 0, 0;
     c₁ * c₂ / (a₁ * a₂ * a₃), c₂ / (a₂ * a₃), 1 / a₃, 0;
     c₁ * c₂ * c₃ / (a₁ * a₂ * a₃ * a₄), c₂ * c₃ / (a₂ * a₃ * a₄), c₃ / (a₃ * a₄), 1 / a₄]

private lemma inv_constEvalMatrix_tickV :
    (constEvalMatrix p.tickV)⁻¹ = p.tickVInv := by
  refine (Matrix.inv_eq_right_inv ?_).symm.symm
  rw [constEvalMatrix_tickV]
  have ha₁ : p.d₁ + p.r₁ ≠ 0 := by linarith [p.hd₁, p.hr₁]
  have ha₂ : p.d₂ + p.r₂ ≠ 0 := by linarith [p.hd₂, p.hr₂]
  have ha₃ : p.d₃ + p.r₃ ≠ 0 := by linarith [p.hd₃, p.hr₃]
  have ha₄ : p.d₄ + p.r₄ ≠ 0 := by linarith [p.hd₄, p.hr₄]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tickVInv, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

theorem fdeStabilityModulus_neg_tickV_lt_zero :
    fdeStabilityModulus p.τ_nonneg (-p.tickV) < 0 := by
  rw [fdeStabilityModulus_lt_zero_iff_of_isQuasimonotoneK p.τ_nonneg
    p.neg_tickV_isQuasimonotoneK, constEvalMatrix_neg]
  have heig : ∀ z : ℂ, IsComplexMatrixEigenvalue (-constEvalMatrix p.tickV) z ↔
      z = -(p.d₁ + p.r₁ : ℝ) ∨ z = -(p.d₂ + p.r₂ : ℝ) ∨
        z = -(p.d₃ + p.r₃ : ℝ) ∨ z = -(p.d₄ + p.r₄ : ℝ) := fun z ↦ by
    rw [isComplexMatrixEigenvalue_iff_det_eq_zero]
    have htri : (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (-constEvalMatrix p.tickV).map Complex.ofReal).IsLowerTriangular := fun i j hij ↦ by
      rw [OrderDual.toDual_lt_toDual] at hij
      rw [constEvalMatrix_tickV]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have hdiag0 : (-constEvalMatrix p.tickV) 0 0 = -(p.d₁ + p.r₁) := by
      rw [Matrix.neg_apply, constEvalMatrix_tickV]; rfl
    have hdiag1 : (-constEvalMatrix p.tickV) 1 1 = -(p.d₂ + p.r₂) := by
      rw [Matrix.neg_apply, constEvalMatrix_tickV]; rfl
    have hdiag2 : (-constEvalMatrix p.tickV) 2 2 = -(p.d₃ + p.r₃) := by
      rw [Matrix.neg_apply, constEvalMatrix_tickV]; rfl
    have hdiag3 : (-constEvalMatrix p.tickV) 3 3 = -(p.d₄ + p.r₄) := by
      rw [Matrix.neg_apply, constEvalMatrix_tickV]; rfl
    rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_four]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.map_apply, hdiag0, hdiag1, hdiag2, hdiag3, Complex.ofReal_neg,
      Complex.ofReal_add, sub_neg_eq_add, mul_eq_zero]
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl (eq_neg_of_add_eq_zero_left h)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
      · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h)))
      · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h)))
    · rintro (rfl | rfl | rfl | rfl)
      · left; left; left; ring
      · left; left; right; ring
      · left; right; ring
      · right; ring
  obtain ⟨z, hz, hz_re⟩ :=
    exists_isComplexMatrixEigenvalue_re_eq_matrixStabilityModulus (-constEvalMatrix p.tickV)
  rw [← hz_re]
  rcases (heig z).mp hz with rfl | rfl | rfl | rfl <;>
    simp [Complex.neg_re, Complex.ofReal_re] <;> linarith [p.hd₁, p.hr₁, p.hd₂, p.hr₂, p.hd₃,
      p.hr₃, p.hd₄, p.hr₄]

/-- Exact computation of `R₀ = r(\hat{F}\hat{V}^{-1})` matching `\eqref{ApplR0}` (`main.tex`
line 665). -/
theorem fdeBasicReprodNumber_tickF_tickV :
    fdeBasicReprodNumber p.tickF p.tickV = p.R0 := by
  rw [fdeBasicReprodNumber_def, fdeNextGenMatrix_def, constEvalMatrix_tickF,
    p.inv_constEvalMatrix_tickV]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 0, 0, p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁);
       0, 0, 0, 0;
       0, 0, 0, 0;
       0, 0, 0, 0] * p.tickVInv
  have hM_row : ∀ i j : Fin 4, i ≠ 0 → M i j = 0 := fun i j hi ↦ by
    dsimp only [M]
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i
    · exact absurd rfl hi
    · simp
    · simp
    · simp
  have hM00 : M 0 0 = p.R0 := by
    have ha₁ : p.d₁ + p.r₁ ≠ 0 := by linarith [p.hd₁, p.hr₁]
    have ha₂ : p.d₂ + p.r₂ ≠ 0 := by linarith [p.hd₂, p.hr₂]
    have ha₃ : p.d₃ + p.r₃ ≠ 0 := by linarith [p.hd₃, p.hr₃]
    have ha₄ : p.d₄ + p.r₄ ≠ 0 := by linarith [p.hd₄, p.hr₄]
    change ∑ k : Fin 4, (!![0, 0, 0, p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁);
        0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) 0 k * p.tickVInv k 0 =
      p.R0
    rw [Fin.sum_univ_four]
    have h00 : (!![0, 0, 0, p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁);
        0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) 0 0 = 0 := rfl
    have h01 : (!![0, 0, 0, p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁);
        0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) 0 1 = 0 := rfl
    have h02 : (!![0, 0, 0, p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁);
        0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) 0 2 = 0 := rfl
    have h03 : (!![0, 0, 0, p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁);
        0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) 0 3 =
        p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) := rfl
    have h30 : p.tickVInv 3 0 =
        (p.r₁ * p.gDerivZero) * p.r₂ * ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂)) /
          ((p.d₁ + p.r₁) * (p.d₂ + p.r₂) * (p.d₃ + p.r₃) * (p.d₄ + p.r₄)) := rfl
    rw [h00, h01, h02, h03, h30, R0_def,
      show -(p.d₄ * p.τ₁ + p.d₃ * p.τ₂) = -p.d₄ * p.τ₁ + -p.d₃ * p.τ₂ by ring, Real.exp_add]
    field_simp
    ring
  have hM_upper : M.IsUpperTriangular := fun i j hij ↦
    hM_row i j fun hi ↦ by rw [hi] at hij; exact Nat.not_lt_zero j.1 hij
  have heig : ∀ z : ℂ, IsComplexMatrixEigenvalue M z ↔ z = (p.R0 : ℂ) ∨ z = 0 := fun z ↦ by
    rw [isComplexMatrixEigenvalue_iff_det_eq_zero]
    have htri : (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - M.map Complex.ofReal).IsUpperTriangular :=
      fun i j hij ↦ by
        have hij' : j < i := OrderDual.toDual_lt_toDual.mp hij
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij'.ne', smul_zero,
          zero_sub, Matrix.map_apply, hM_upper hij, Complex.ofReal_zero, neg_zero]
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
    have hM11 : M 1 1 = 0 := hM_row 1 1 (by decide)
    have hM22 : M 2 2 = 0 := hM_row 2 2 (by decide)
    have hM33 : M 3 3 = 0 := hM_row 3 3 (by decide)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.map_apply, hM00, hM11, hM22, hM33, Complex.ofReal_zero, sub_zero, mul_eq_zero]
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr h
      · exact Or.inr h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · left; left; left; ring
      · right; rfl
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, hz_norm⟩ := (isGreatest_norm_matrixSpectralRadius M).1
    dsimp only at hz_norm
    rw [← hz_norm]
    rcases (heig z).mp hz with rfl | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.R0_pos]
    · simp [p.R0_pos.le]
  · have hle :=
      le_matrixSpectralRadius_of_isComplexMatrixEigenvalue ((heig (p.R0 : ℂ)).mpr (Or.inl rfl))
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.R0_pos] using hle

/-- Linear threshold equivalence on `\eqref{ApplE2}` via Theorem 2.2:
`sign (p.R0 - 1) = sign (s(F - V))`. -/
theorem sign_R0_sub_one_eq_fdeStabilityModulus :
    SignType.sign (p.R0 - 1) =
      SignType.sign (fdeStabilityModulus p.τ_nonneg (p.tickF - p.tickV)) := by
  rw [← p.fdeBasicReprodNumber_tickF_tickV]
  exact sign_fdeBasicReprodNumber_sub_one_eq p.τ_nonneg p.tickF_pos
    p.neg_tickV_isQuasimonotoneK p.fdeStabilityModulus_neg_tickV_lt_zero

/-! ### Nonlinear system `(4.1)`, well-posedness, positivity & comparison -/

/-- Exact nonlinear right-hand side of `\eqref{ApplE1}` (`main.tex` lines 605–610). -/
def tickRhs (u : ℝ → Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * u (-p.τ₁) 3 - (p.d₁ + p.r₁) * u 0 0,
    p.r₁ * p.g (u 0 0) - (p.d₂ + p.r₂) * u 0 1,
    p.r₂ * u 0 1 - (p.d₃ + p.r₃) * u 0 2,
    (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * u (-p.τ₂) 2 - (p.d₄ + p.r₄) * u 0 3]

theorem tickRhs_def (u : ℝ → Fin 4 → ℝ) :
    p.tickRhs u =
      ![p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * u (-p.τ₁) 3 - (p.d₁ + p.r₁) * u 0 0,
        p.r₁ * p.g (u 0 0) - (p.d₂ + p.r₂) * u 0 1,
        p.r₂ * u 0 1 - (p.d₃ + p.r₃) * u 0 2,
        (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * u (-p.τ₂) 2 - (p.d₄ + p.r₄) * u 0 3] := rfl

@[simp, grind =]
theorem tickRhs_apply_zero (u : ℝ → Fin 4 → ℝ) :
    p.tickRhs u 0 =
      p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * u (-p.τ₁) 3 - (p.d₁ + p.r₁) * u 0 0 := rfl

@[simp, grind =]
theorem tickRhs_apply_one (u : ℝ → Fin 4 → ℝ) :
    p.tickRhs u 1 = p.r₁ * p.g (u 0 0) - (p.d₂ + p.r₂) * u 0 1 := rfl

@[simp, grind =]
theorem tickRhs_apply_two (u : ℝ → Fin 4 → ℝ) :
    p.tickRhs u 2 = p.r₂ * u 0 1 - (p.d₃ + p.r₃) * u 0 2 := rfl

@[simp, grind =]
theorem tickRhs_apply_three (u : ℝ → Fin 4 → ℝ) :
    p.tickRhs u 3 =
      (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * u (-p.τ₂) 2 - (p.d₄ + p.r₄) * u 0 3 := rfl

/-- Clamped Lipschitz right-hand side matching `tickRhs` whenever `0 ≤ u 0 0`. -/
def tickRhsClamped (u : ℝ → Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * u (-p.τ₁) 3 - (p.d₁ + p.r₁) * u 0 0,
    p.r₁ * p.gClamped (u 0 0) - (p.d₂ + p.r₂) * u 0 1,
    p.r₂ * u 0 1 - (p.d₃ + p.r₃) * u 0 2,
    (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * u (-p.τ₂) 2 - (p.d₄ + p.r₄) * u 0 3]

@[simp, grind =]
theorem tickRhsClamped_apply_zero (u : ℝ → Fin 4 → ℝ) :
    p.tickRhsClamped u 0 =
      p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * u (-p.τ₁) 3 - (p.d₁ + p.r₁) * u 0 0 := rfl

@[simp, grind =]
theorem tickRhsClamped_apply_one (u : ℝ → Fin 4 → ℝ) :
    p.tickRhsClamped u 1 = p.r₁ * p.gClamped (u 0 0) - (p.d₂ + p.r₂) * u 0 1 := rfl

@[simp, grind =]
theorem tickRhsClamped_apply_two (u : ℝ → Fin 4 → ℝ) :
    p.tickRhsClamped u 2 = p.r₂ * u 0 1 - (p.d₃ + p.r₃) * u 0 2 := rfl

@[simp, grind =]
theorem tickRhsClamped_apply_three (u : ℝ → Fin 4 → ℝ) :
    p.tickRhsClamped u 3 =
      (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * u (-p.τ₂) 2 - (p.d₄ + p.r₄) * u 0 3 := rfl

theorem tickRhsClamped_eq_tickRhs {u : ℝ → Fin 4 → ℝ} (hu : 0 ≤ u 0 0) :
    p.tickRhsClamped u = p.tickRhs u := by
  ext i; fin_cases i <;> simp [gClamped, max_eq_left hu]

/-- Global Lipschitz constant for `p.tickRhsClamped`. -/
def tickLipConst : ℝ :=
  max (p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) + (p.d₁ + p.r₁))
    (max (p.r₁ * p.gDerivZero + (p.d₂ + p.r₂))
      (max (p.r₂ + (p.d₃ + p.r₃))
        ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) + (p.d₄ + p.r₄))))

theorem isRetardedLipschitz_tickRhsClamped :
    ODE.IsRetardedLipschitz p.tickRhsClamped p.τ p.tickLipConst := by
  have hc0 : 0 ≤ p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) + (p.d₁ + p.r₁) := by
    have := p.hb; have := p.hr₄; have := p.hd₁; have := p.hr₁; positivity
  have hL_nn : 0 ≤ p.tickLipConst := hc0.trans (le_max_left _ _)
  refine ⟨hL_nn, fun φ₁ φ₂ hφ₁ hφ₂ ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn
      (ODE.historySupNorm_nonneg _ _))).mpr fun i ↦ ?_⟩
  have hsub_00 : |φ₁ 0 0 - φ₂ 0 0| ≤ ODE.historySupNorm p.τ (φ₁ - φ₂) :=
    (norm_le_pi_norm ((φ₁ - φ₂) 0) 0).trans
      (ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂) p.zero_mem_Icc)
  have hsub_01 : |φ₁ 0 1 - φ₂ 0 1| ≤ ODE.historySupNorm p.τ (φ₁ - φ₂) :=
    (norm_le_pi_norm ((φ₁ - φ₂) 0) 1).trans
      (ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂) p.zero_mem_Icc)
  have hsub_02 : |φ₁ 0 2 - φ₂ 0 2| ≤ ODE.historySupNorm p.τ (φ₁ - φ₂) :=
    (norm_le_pi_norm ((φ₁ - φ₂) 0) 2).trans
      (ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂) p.zero_mem_Icc)
  have hsub_03 : |φ₁ 0 3 - φ₂ 0 3| ≤ ODE.historySupNorm p.τ (φ₁ - φ₂) :=
    (norm_le_pi_norm ((φ₁ - φ₂) 0) 3).trans
      (ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂) p.zero_mem_Icc)
  have hsub_d1 : |φ₁ (-p.τ₁) 3 - φ₂ (-p.τ₁) 3| ≤ ODE.historySupNorm p.τ (φ₁ - φ₂) :=
    (norm_le_pi_norm ((φ₁ - φ₂) (-p.τ₁)) 3).trans
      (ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂) p.neg_τ₁_mem_Icc)
  have hsub_d2 : |φ₁ (-p.τ₂) 2 - φ₂ (-p.τ₂) 2| ≤ ODE.historySupNorm p.τ (φ₁ - φ₂) :=
    (norm_le_pi_norm ((φ₁ - φ₂) (-p.τ₂)) 2).trans
      (ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂) p.neg_τ₂_mem_Icc)
  have hL0 : p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) + (p.d₁ + p.r₁) ≤ p.tickLipConst :=
    le_max_left _ _
  have hL1 : p.r₁ * p.gDerivZero + (p.d₂ + p.r₂) ≤ p.tickLipConst :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hL2 : p.r₂ + (p.d₃ + p.r₃) ≤ p.tickLipConst :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL3 : (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) + (p.d₄ + p.r₄) ≤ p.tickLipConst :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsn_nn : 0 ≤ ODE.historySupNorm p.τ (φ₁ - φ₂) := ODE.historySupNorm_nonneg _ _
  fin_cases i
  · change |p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * φ₁ (-p.τ₁) 3 - (p.d₁ + p.r₁) * φ₁ 0 0 -
      (p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * φ₂ (-p.τ₁) 3 - (p.d₁ + p.r₁) * φ₂ 0 0)| ≤ _
    rw [show p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * φ₁ (-p.τ₁) 3 - (p.d₁ + p.r₁) * φ₁ 0 0 -
        (p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * φ₂ (-p.τ₁) 3 - (p.d₁ + p.r₁) * φ₂ 0 0) =
        p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * (φ₁ (-p.τ₁) 3 - φ₂ (-p.τ₁) 3) -
          (p.d₁ + p.r₁) * (φ₁ 0 0 - φ₂ 0 0) by ring]
    refine (abs_sub _ _).trans ?_
    have hA_pos : 0 < p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) :=
      mul_pos (mul_pos p.hb p.hr₄) (Real.exp_pos _)
    have hC_pos : 0 < p.d₁ + p.r₁ := by linarith [p.hd₁, p.hr₁]
    rw [abs_mul, abs_of_pos hA_pos, abs_mul, abs_of_pos hC_pos]
    nlinarith [hA_pos.le, hC_pos.le]
  · change |p.r₁ * p.gClamped (φ₁ 0 0) - (p.d₂ + p.r₂) * φ₁ 0 1 -
      (p.r₁ * p.gClamped (φ₂ 0 0) - (p.d₂ + p.r₂) * φ₂ 0 1)| ≤ _
    rw [show p.r₁ * p.gClamped (φ₁ 0 0) - (p.d₂ + p.r₂) * φ₁ 0 1 -
        (p.r₁ * p.gClamped (φ₂ 0 0) - (p.d₂ + p.r₂) * φ₂ 0 1) =
        p.r₁ * (p.gClamped (φ₁ 0 0) - p.gClamped (φ₂ 0 0)) -
          (p.d₂ + p.r₂) * (φ₁ 0 1 - φ₂ 0 1) by ring]
    refine (abs_sub _ _).trans ?_
    have hC_pos : 0 < p.d₂ + p.r₂ := by linarith [p.hd₂, p.hr₂]
    rw [abs_mul, abs_of_pos p.hr₁, abs_mul, abs_of_pos hC_pos]
    have hg_lip := (p.abs_gClamped_sub_le (φ₁ 0 0) (φ₂ 0 0)).trans
      (mul_le_mul_of_nonneg_left hsub_00 p.gDerivZero_pos.le)
    nlinarith [p.hr₁.le, hC_pos.le]
  · change |p.r₂ * φ₁ 0 1 - (p.d₃ + p.r₃) * φ₁ 0 2 -
      (p.r₂ * φ₂ 0 1 - (p.d₃ + p.r₃) * φ₂ 0 2)| ≤ _
    rw [show p.r₂ * φ₁ 0 1 - (p.d₃ + p.r₃) * φ₁ 0 2 -
        (p.r₂ * φ₂ 0 1 - (p.d₃ + p.r₃) * φ₂ 0 2) =
        p.r₂ * (φ₁ 0 1 - φ₂ 0 1) - (p.d₃ + p.r₃) * (φ₁ 0 2 - φ₂ 0 2) by ring]
    refine (abs_sub _ _).trans ?_
    have hC_pos : 0 < p.d₃ + p.r₃ := by linarith [p.hd₃, p.hr₃]
    rw [abs_mul, abs_of_pos p.hr₂, abs_mul, abs_of_pos hC_pos]
    nlinarith [p.hr₂.le, hC_pos.le]
  · change |(p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * φ₁ (-p.τ₂) 2 - (p.d₄ + p.r₄) * φ₁ 0 3 -
      ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * φ₂ (-p.τ₂) 2 - (p.d₄ + p.r₄) * φ₂ 0 3)| ≤ _
    rw [show (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * φ₁ (-p.τ₂) 2 - (p.d₄ + p.r₄) * φ₁ 0 3 -
        ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * φ₂ (-p.τ₂) 2 - (p.d₄ + p.r₄) * φ₂ 0 3) =
        (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * (φ₁ (-p.τ₂) 2 - φ₂ (-p.τ₂) 2) -
          (p.d₄ + p.r₄) * (φ₁ 0 3 - φ₂ 0 3) by ring]
    refine (abs_sub _ _).trans ?_
    have hA_pos : 0 < (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) :=
      mul_pos (half_pos p.hr₃) (Real.exp_pos _)
    have hC_pos : 0 < p.d₄ + p.r₄ := by linarith [p.hd₄, p.hr₄]
    rw [abs_mul, abs_of_pos hA_pos, abs_mul, abs_of_pos hC_pos]
    nlinarith [hA_pos.le, hC_pos.le]

/-- Global retarded solution predicate for the nonlinear tick system `\eqref{ApplE1}`. -/
def IsTickSol (ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)) (u : ℝ → Fin 4 → ℝ) : Prop :=
  ODE.IsGlobalRetardedSol p.τ p.tickRhs
    (fun θ ↦ ϕ (projIcc (-p.τ) 0 (neg_nonpos.mpr p.τ_nonneg) θ)) u

theorem isTickSol_def (ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)) (u : ℝ → Fin 4 → ℝ) :
    p.IsTickSol ϕ u = ODE.IsGlobalRetardedSol p.τ p.tickRhs
      (fun θ ↦ ϕ (projIcc (-p.τ) 0 (neg_nonpos.mpr p.τ_nonneg) θ)) u := rfl

private theorem tickSol_nonneg_of_tick_or_clamped {u : ℝ → Fin 4 → ℝ}
    {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ)
    (heq : EqOn u (fun θ ↦ ϕ (projIcc (-p.τ) 0 (neg_nonpos.mpr p.τ_nonneg) θ)) (Icc (-p.τ) 0))
    (hc : ContinuousOn u (Ici (-p.τ)))
    (hd0 : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ u s 0)
      (p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * u (t - p.τ₁) 3 - (p.d₁ + p.r₁) * u t 0)
      (Ici 0) t)
    (hd1 : ∀ t ≥ 0, 0 ≤ u t 0 → HasDerivWithinAt (fun s ↦ u s 1)
      (p.r₁ * p.g (u t 0) - (p.d₂ + p.r₂) * u t 1) (Ici 0) t)
    (hd2 : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ u s 2)
      (p.r₂ * u t 1 - (p.d₃ + p.r₃) * u t 2) (Ici 0) t)
    (hd3 : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ u s 3)
      ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * u (t - p.τ₂) 2 - (p.d₄ + p.r₄) * u t 3)
      (Ici 0) t) :
    ∀ t ≥ -p.τ, 0 ≤ u t := by
  have hstep : ∀ k : ℕ, ∀ t ∈ Icc (-p.τ) ((k : ℝ) * p.τ_min), 0 ≤ u t := by
    intro k
    induction k with
    | zero =>
      intro t ht; rw [Nat.cast_zero, zero_mul] at ht
      intro i
      have h0 : 0 ≤ ϕ ⟨t, ht⟩ i := hϕ ⟨t, ht⟩ i
      change 0 ≤ u t i
      rw [heq ht]
      dsimp only
      rw [projIcc_of_mem (neg_nonpos.mpr p.τ_nonneg) ht]
      exact h0
    | succ k ih =>
      intro t ht
      set a := (k : ℝ) * p.τ_min; set b := ((k + 1 : ℕ) : ℝ) * p.τ_min
      have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) p.τ_min_pos.le
      have hab : a ≤ b := by dsimp only [a, b]; push_cast; nlinarith [p.τ_min_pos.le]
      by_cases hta : t ≤ a
      · exact ih t ⟨ht.1, hta⟩
      · have htab : t ∈ Icc a b := ⟨(not_le.mp hta).le, ht.2⟩
        have hIcc_Ici : Icc a b ⊆ Ici (-p.τ) := fun s hs ↦ by
          simp only [mem_Ici]; linarith [hs.1, ha_nn, p.τ_nonneg]
        have hcont : ∀ i : Fin 4, ContinuousOn (fun s ↦ u s i) (Icc a b) := fun i ↦
          (continuous_apply i).continuousOn.comp (hc.mono hIcc_Ici) (Set.mapsTo_univ _ _)
        have hdel3 : ∀ s ∈ Icc a b, 0 ≤ u (s - p.τ₁) 3 := fun s hs ↦
          ih (s - p.τ₁) ⟨by linarith [hs.1, ha_nn, show p.τ₁ ≤ p.τ from le_max_left _ _],
            by dsimp only [a]; dsimp only [b] at hs; push_cast at hs
               linarith [hs.2, p.τ_min_le_τ₁]⟩ 3
        have hdel2 : ∀ s ∈ Icc a b, 0 ≤ u (s - p.τ₂) 2 := fun s hs ↦
          ih (s - p.τ₂) ⟨by linarith [hs.1, ha_nn, show p.τ₂ ≤ p.τ from le_max_right _ _],
            by dsimp only [a]; dsimp only [b] at hs; push_cast at hs
               linarith [hs.2, p.τ_min_le_τ₂]⟩ 2
        have hu3_cont : ContinuousOn (fun s ↦ p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) *
            u (s - p.τ₁) 3) (Icc a b) :=
          continuousOn_const.mul ((continuous_apply 3).continuousOn.comp
            (hc.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦ by
              simp only [mem_Ici]; linarith [hs.1, ha_nn, show p.τ₁ ≤ p.τ from le_max_left _ _])
            (Set.mapsTo_univ _ _))
        have hu0 : ∀ s ∈ Icc a b, 0 ≤ u s 0 := fun s hs ↦
          integrating_factor_nonneg ha_nn hab (hcont 0) hu3_cont
            (ih a ⟨by linarith [p.τ_nonneg], le_rfl⟩ 0)
            (fun r hr ↦ mul_nonneg (mul_nonneg (mul_nonneg p.hb.le p.hr₄.le)
              (Real.exp_nonneg _)) (hdel3 r hr))
            (fun r hr ↦ hd0 r (ha_nn.trans hr.1)) hs
        have hg_cont : ContinuousOn (fun s ↦ p.r₁ * p.g (u s 0)) (Icc a b) :=
          continuousOn_const.mul ((continuousOn_const.mul (hcont 0)).div
            (continuousOn_const.add (hcont 0)) fun s hs ↦ by linarith [p.hh, hu0 s hs])
        have hu1 : ∀ s ∈ Icc a b, 0 ≤ u s 1 := fun s hs ↦
          integrating_factor_nonneg ha_nn hab (hcont 1) hg_cont
            (ih a ⟨by linarith [p.τ_nonneg], le_rfl⟩ 1)
            (fun r hr ↦ mul_nonneg p.hr₁.le (p.g_nonneg (hu0 r hr)))
            (fun r hr ↦ hd1 r (ha_nn.trans hr.1) (hu0 r hr)) hs
        have hu2 : ∀ s ∈ Icc a b, 0 ≤ u s 2 := fun s hs ↦
          integrating_factor_nonneg ha_nn hab (hcont 2) (continuousOn_const.mul (hcont 1))
            (ih a ⟨by linarith [p.τ_nonneg], le_rfl⟩ 2)
            (fun r hr ↦ mul_nonneg p.hr₂.le (hu1 r hr))
            (fun r hr ↦ hd2 r (ha_nn.trans hr.1)) hs
        have hu2d_cont : ContinuousOn (fun s ↦ (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) *
            u (s - p.τ₂) 2) (Icc a b) :=
          continuousOn_const.mul ((continuous_apply 2).continuousOn.comp
            (hc.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦ by
              simp only [mem_Ici]; linarith [hs.1, ha_nn, show p.τ₂ ≤ p.τ from le_max_right _ _])
            (Set.mapsTo_univ _ _))
        have hu3 : ∀ s ∈ Icc a b, 0 ≤ u s 3 := fun s hs ↦
          integrating_factor_nonneg ha_nn hab (hcont 3) hu2d_cont
            (ih a ⟨by linarith [p.τ_nonneg], le_rfl⟩ 3)
            (fun r hr ↦ mul_nonneg (mul_nonneg (half_pos p.hr₃).le (Real.exp_nonneg _))
              (hdel2 r hr))
            (fun r hr ↦ hd3 r (ha_nn.trans hr.1)) hs
        intro i; fin_cases i
        · exact hu0 t htab
        · exact hu1 t htab
        · exact hu2 t htab
        · exact hu3 t htab
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_gt (t / p.τ_min)
  exact hstep k t ⟨ht, (div_lt_iff₀ p.τ_min_pos).mp hk |>.le⟩

/-- Any `IsTickSol` starting from `ϕ ≥ 0` remains nonnegative on `[-τ, ∞)`. -/
theorem isTickSol_nonneg {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ) {u : ℝ → Fin 4 → ℝ}
    (hu : p.IsTickSol ϕ u) : ∀ t ≥ -p.τ, 0 ≤ u t := by
  have hcomp : ∀ i : Fin 4, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ u s i)
      (p.tickRhs (ODE.historySegment u t) i) (Ici 0) t := fun i t ht ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivWithinAt t (hu.hasDerivWithinAt t ht)
  exact p.tickSol_nonneg_of_tick_or_clamped hϕ hu.eqOn hu.continuousOn
    (fun t ht ↦ by
      simpa only [tickRhs_apply_zero, ODE.historySegment_apply, add_zero,
        sub_eq_add_neg] using hcomp 0 t ht)
    (fun t ht _ ↦ by
      simpa only [tickRhs_apply_one, ODE.historySegment_apply, add_zero] using hcomp 1 t ht)
    (fun t ht ↦ by
      simpa only [tickRhs_apply_two, ODE.historySegment_apply, add_zero] using hcomp 2 t ht)
    (fun t ht ↦ by
      simpa only [tickRhs_apply_three, ODE.historySegment_apply, add_zero,
        sub_eq_add_neg] using hcomp 3 t ht)

/-- Canonical global solution `tickSol p ϕ` of the clamped tick system (coinciding with the
exact unique solution of `\eqref{ApplE1}` on `[-τ, ∞)` whenever `0 ≤ ϕ`). -/
def tickSol (ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)) (t : ℝ) : Fin 4 → ℝ :=
  if t < -p.τ then ϕ ⟨-p.τ, le_rfl, neg_nonpos.mpr p.τ_nonneg⟩
  else Classical.choose (ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz p.τ_nonneg
    p.isRetardedLipschitz_tickRhsClamped
    (ϕ.continuous.comp (continuous_projIcc (h := neg_nonpos.mpr p.τ_nonneg))).continuousOn) t

private lemma isGlobalRetardedSol_clamped_tickSol (ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)) :
    ODE.IsGlobalRetardedSol p.τ p.tickRhsClamped
      (fun θ ↦ ϕ (projIcc (-p.τ) 0 (neg_nonpos.mpr p.τ_nonneg) θ)) (p.tickSol ϕ) := by
  set u := Classical.choose (ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz p.τ_nonneg
    p.isRetardedLipschitz_tickRhsClamped
    (ϕ.continuous.comp (continuous_projIcc (h := neg_nonpos.mpr p.τ_nonneg))).continuousOn)
  have hu := Classical.choose_spec (ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz
    p.τ_nonneg p.isRetardedLipschitz_tickRhsClamped
    (ϕ.continuous.comp (continuous_projIcc (h := neg_nonpos.mpr p.τ_nonneg))).continuousOn)
  have heq : EqOn (p.tickSol ϕ) u (Ici (-p.τ)) := fun t (ht : -p.τ ≤ t) ↦ by
    simp [tickSol, not_lt.mpr ht, u]
  refine ⟨fun θ hθ ↦ (heq hθ.1).trans (hu.eqOn hθ), hu.continuousOn.congr heq, fun t ht ↦ ?_⟩
  have hseg : EqOn (ODE.historySegment (p.tickSol ϕ) t) (ODE.historySegment u t)
      (Icc (-p.τ) 0) := fun θ hθ ↦ heq (show -p.τ ≤ t + θ by linarith [mem_Ici.mp ht, hθ.1])
  rw [p.isRetardedLipschitz_tickRhsClamped.congr
    (ODE.continuousOn_historySegment_of_continuousOn (hu.continuousOn.congr heq)
      fun θ hθ ↦ by simp only [mem_Ici]; linarith [mem_Ici.mp ht, hθ.1])
    (ODE.continuousOn_historySegment_of_continuousOn hu.continuousOn
      fun θ hθ ↦ by simp only [mem_Ici]; linarith [mem_Ici.mp ht, hθ.1]) hseg]
  exact (hu.hasDerivWithinAt t ht).congr
    (fun s (hs : 0 ≤ s) ↦ heq (show -p.τ ≤ s by linarith [p.τ_nonneg]))
    (heq (show -p.τ ≤ t by linarith [mem_Ici.mp ht, p.τ_nonneg]))

theorem tickSol_nonneg {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ) :
    ∀ t ≥ -p.τ, 0 ≤ p.tickSol ϕ t := by
  have hcl := p.isGlobalRetardedSol_clamped_tickSol ϕ
  have hcomp : ∀ i : Fin 4, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ p.tickSol ϕ s i)
      (p.tickRhsClamped (ODE.historySegment (p.tickSol ϕ) t) i) (Ici 0) t := fun i t ht ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivWithinAt t (hcl.hasDerivWithinAt t ht)
  exact p.tickSol_nonneg_of_tick_or_clamped hϕ hcl.eqOn hcl.continuousOn
    (fun t ht ↦ by
      simpa only [tickRhsClamped_apply_zero, ODE.historySegment_apply, add_zero,
        sub_eq_add_neg] using hcomp 0 t ht)
    (fun t ht h0 ↦ by
      have h1 := hcomp 1 t ht
      simpa only [tickRhsClamped_apply_one, gClamped, max_eq_left h0,
        ODE.historySegment_apply, add_zero] using h1)
    (fun t ht ↦ by
      simpa only [tickRhsClamped_apply_two, ODE.historySegment_apply, add_zero] using
        hcomp 2 t ht)
    (fun t ht ↦ by
      simpa only [tickRhsClamped_apply_three, ODE.historySegment_apply, add_zero,
        sub_eq_add_neg] using hcomp 3 t ht)

/-- For every `ϕ ∈ C_+`, `tickSol p ϕ` is a global solution of `\eqref{ApplE1}`. -/
theorem isTickSol_tickSol {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ) :
    p.IsTickSol ϕ (p.tickSol ϕ) := by
  have hcl := p.isGlobalRetardedSol_clamped_tickSol ϕ
  have hnn := p.tickSol_nonneg hϕ
  refine ⟨hcl.eqOn, hcl.continuousOn, fun t ht ↦ ?_⟩
  have h0 : 0 ≤ ODE.historySegment (p.tickSol ϕ) t 0 0 := by
    simpa [ODE.historySegment_apply] using hnn t (by linarith [mem_Ici.mp ht, p.τ_nonneg]) 0
  rw [← p.tickRhsClamped_eq_tickRhs h0]
  exact hcl.hasDerivWithinAt t ht

theorem continuous_tickSol (ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)) : Continuous (p.tickSol ϕ) := by
  have hcl := p.isGlobalRetardedSol_clamped_tickSol ϕ
  have hleft : ContinuousOn (p.tickSol ϕ) (Iic (-p.τ)) :=
    (continuousOn_const : ContinuousOn
      (fun _ : ℝ ↦ ϕ ⟨-p.τ, le_rfl, neg_nonpos.mpr p.τ_nonneg⟩) (Iic (-p.τ))).congr
      fun t ht ↦ by
        rcases (mem_Iic.mp ht).eq_or_lt with rfl | hlt
        · simpa [projIcc_of_mem (neg_nonpos.mpr p.τ_nonneg)
            ⟨le_rfl, neg_nonpos.mpr p.τ_nonneg⟩] using hcl.eqOn ⟨le_rfl, neg_nonpos.mpr p.τ_nonneg⟩
        · simp [tickSol, hlt]
  simpa [Iic_union_Ici] using hleft.union_of_isClosed hcl.continuousOn isClosed_Iic isClosed_Ici

@[simp] theorem tickSol_apply_init {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (θ : Icc (-p.τ) 0) :
    p.tickSol ϕ θ.1 = ϕ θ := by
  simpa only [projIcc_of_mem (neg_nonpos.mpr p.τ_nonneg) θ.2] using
    (p.isGlobalRetardedSol_clamped_tickSol ϕ).eqOn θ.2

/-- Uniqueness of solutions of `\eqref{ApplE1}` on `C_+`: any `IsTickSol` starting from `ϕ ≥ 0`
coincides with `tickSol p ϕ` on `[-τ, ∞)`. -/
theorem eqOn_tickSol_of_isTickSol {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ)
    {u : ℝ → Fin 4 → ℝ} (hu : p.IsTickSol ϕ u) : EqOn u (p.tickSol ϕ) (Ici (-p.τ)) := by
  have hu_nn := p.isTickSol_nonneg hϕ hu
  have hu_cl : ODE.IsGlobalRetardedSol p.τ p.tickRhsClamped
      (fun θ ↦ ϕ (projIcc (-p.τ) 0 (neg_nonpos.mpr p.τ_nonneg) θ)) u := by
    refine ⟨hu.eqOn, hu.continuousOn, fun t ht ↦ ?_⟩
    have h0 : 0 ≤ ODE.historySegment u t 0 0 := by
      simpa [ODE.historySegment_apply] using hu_nn t (by linarith [mem_Ici.mp ht, p.τ_nonneg]) 0
    rw [p.tickRhsClamped_eq_tickRhs h0]
    exact hu.hasDerivWithinAt t ht
  exact ODE.eqOn_of_isGlobalRetardedSol p.τ_nonneg p.isRetardedLipschitz_tickRhsClamped
    hu_cl (p.isGlobalRetardedSol_clamped_tickSol ϕ) (eqOn_refl _ _)

/-- Semiflow shift property for `\eqref{ApplE1}` on `C_+`. -/
theorem tickSol_shift {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : -p.τ ≤ t) :
    p.tickSol ϕ (s + t) =
      p.tickSol (historyMap (p.tickSol ϕ) (p.continuous_tickSol ϕ).continuousOn s hs) t := by
  have hsh : p.IsTickSol (historyMap (p.tickSol ϕ) (p.continuous_tickSol ϕ).continuousOn s hs)
      (ODE.historySegment (p.tickSol ϕ) s) := by
    have h1 := ((p.isTickSol_tickSol hϕ).shift hs)
    refine h1.of_eqOn_init fun θ hθ ↦ ?_
    simp [ODE.historySegment_apply, historyMap_apply, projIcc_of_mem (neg_nonpos.mpr p.τ_nonneg) hθ]
  have hψ_nn : 0 ≤ historyMap (p.tickSol ϕ) (p.continuous_tickSol ϕ).continuousOn s hs :=
    fun (θ : Icc (-p.τ) 0) ↦ p.tickSol_nonneg hϕ _ (by linarith [hs, θ.2.1])
  exact p.eqOn_tickSol_of_isTickSol hψ_nn hsh ht

/-- **Method-of-steps subsolution–supersolution comparison lemma** for `\eqref{ApplE1}`:
if `u ≤ v` on `[-τ, 0]`, `0 ≤ u`, `0 ≤ v` on `[-τ, ∞)`, `u'(t) ≤ tickRhs(u_t)`, and
`tickRhs(v_t) ≤ v'(t)` on `[0, ∞)`, then `u(t) ≤ v(t)` for all `t ≥ -τ`. -/
theorem tick_subsol_le_supersol {u v du dv : ℝ → Fin 4 → ℝ}
    (hu_c : ContinuousOn u (Ici (-p.τ))) (hv_c : ContinuousOn v (Ici (-p.τ)))
    (hdu_c : ContinuousOn du (Ici 0)) (hdv_c : ContinuousOn dv (Ici 0))
    (hinit : ∀ θ ∈ Icc (-p.τ) 0, u θ ≤ v θ)
    (hu_nn : ∀ t ≥ -p.τ, 0 ≤ u t 0) (hv_nn : ∀ t ≥ -p.τ, 0 ≤ v t 0)
    (hdu_deriv : ∀ t ≥ 0, ∀ i : Fin 4, HasDerivWithinAt (fun s ↦ u s i) (du t i) (Ici 0) t)
    (hdv_deriv : ∀ t ≥ 0, ∀ i : Fin 4, HasDerivWithinAt (fun s ↦ v s i) (dv t i) (Ici 0) t)
    (hdu_le : ∀ t ≥ 0, du t ≤ p.tickRhs (ODE.historySegment u t))
    (hdv_ge : ∀ t ≥ 0, p.tickRhs (ODE.historySegment v t) ≤ dv t) :
    ∀ t ≥ -p.τ, u t ≤ v t := by
  let w : ℝ → Fin 4 → ℝ := fun s i ↦ v s i - u s i
  have hstep : ∀ k : ℕ, ∀ t ∈ Icc (-p.τ) ((k : ℝ) * p.τ_min), u t ≤ v t := by
    intro k
    induction k with
    | zero => intro t ht; rw [Nat.cast_zero, zero_mul] at ht; exact hinit t ht
    | succ k ih =>
      intro t ht
      set a := (k : ℝ) * p.τ_min; set b := ((k + 1 : ℕ) : ℝ) * p.τ_min
      have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) p.τ_min_pos.le
      have hab : a ≤ b := by dsimp only [a, b]; push_cast; nlinarith [p.τ_min_pos.le]
      by_cases hta : t ≤ a
      · exact ih t ⟨ht.1, hta⟩
      · have htab : t ∈ Icc a b := ⟨(not_le.mp hta).le, ht.2⟩
        have hIcc_Ici : Icc a b ⊆ Ici (-p.τ) := fun s hs ↦ by
          simp only [mem_Ici]; linarith [hs.1, ha_nn, p.τ_nonneg]
        have hIcc_Ici0 : Icc a b ⊆ Ici 0 := fun s hs ↦ ha_nn.trans hs.1
        have hcont : ∀ i : Fin 4, ContinuousOn (fun s ↦ w s i) (Icc a b) := fun i ↦
          ((continuous_apply i).continuousOn.comp (hv_c.mono hIcc_Ici)
            (Set.mapsTo_univ _ _)).sub
            ((continuous_apply i).continuousOn.comp (hu_c.mono hIcc_Ici)
              (Set.mapsTo_univ _ _))
        have hw_deriv : ∀ i : Fin 4, ∀ c : ℝ, ∀ s ∈ Icc a b,
            HasDerivWithinAt (fun r ↦ w r i) ((dv s i - du s i + c * w s i) - c * w s i)
              (Ici 0) s := fun i c s hs ↦ by
          have hs0 := ha_nn.trans hs.1
          convert (hdv_deriv s hs0 i).sub (hdu_deriv s hs0 i) using 1
          ring
        have hf_cont : ∀ i : Fin 4, ∀ c : ℝ,
            ContinuousOn (fun s ↦ dv s i - du s i + c * w s i) (Icc a b) := fun i c ↦
          (((continuous_apply i).continuousOn.comp (hdv_c.mono hIcc_Ici0)
              (Set.mapsTo_univ _ _)).sub
            ((continuous_apply i).continuousOn.comp (hdu_c.mono hIcc_Ici0)
              (Set.mapsTo_univ _ _))).add
            (continuousOn_const.mul (hcont i))
        have hwa : ∀ i : Fin 4, 0 ≤ w a i := fun i ↦
          sub_nonneg.mpr (ih a ⟨by linarith [p.τ_nonneg], le_rfl⟩ i)
        have hd3 : ∀ s ∈ Icc a b, 0 ≤ w (s - p.τ₁) 3 := fun s hs ↦ sub_nonneg.mpr <|
          ih (s - p.τ₁) ⟨by linarith [hs.1, ha_nn, show p.τ₁ ≤ p.τ from le_max_left _ _],
            by dsimp only [a]; dsimp only [b] at hs; push_cast at hs
               linarith [hs.2, p.τ_min_le_τ₁]⟩ 3
        have hd2 : ∀ s ∈ Icc a b, 0 ≤ w (s - p.τ₂) 2 := fun s hs ↦ sub_nonneg.mpr <|
          ih (s - p.τ₂) ⟨by linarith [hs.1, ha_nn, show p.τ₂ ≤ p.τ from le_max_right _ _],
            by dsimp only [a]; dsimp only [b] at hs; push_cast at hs
               linarith [hs.2, p.τ_min_le_τ₂]⟩ 2
        have hw0 : ∀ s ∈ Icc a b, 0 ≤ w s 0 := fun s hs ↦
          integrating_factor_nonneg ha_nn hab (hcont 0) (hf_cont 0 (p.d₁ + p.r₁)) (hwa 0)
            (fun r hr ↦ by
              have h1 := hdu_le r (ha_nn.trans hr.1) 0
              have h2 := hdv_ge r (ha_nn.trans hr.1) 0
              simp only [tickRhs_apply_zero, ODE.historySegment_apply, add_zero] at h1 h2
              rw [← sub_eq_add_neg] at h1 h2
              have hw3 := mul_nonneg (mul_nonneg (mul_nonneg p.hb.le p.hr₄.le)
                (Real.exp_nonneg (-p.d₄ * p.τ₁))) (hd3 r hr)
              dsimp only [w] at hw3 ⊢
              linarith)
            (hw_deriv 0 (p.d₁ + p.r₁)) hs
        have hw1 : ∀ s ∈ Icc a b, 0 ≤ w s 1 := fun s hs ↦
          integrating_factor_nonneg ha_nn hab (hcont 1) (hf_cont 1 (p.d₂ + p.r₂)) (hwa 1)
            (fun r hr ↦ by
              have h1 := hdu_le r (ha_nn.trans hr.1) 1
              have h2 := hdv_ge r (ha_nn.trans hr.1) 1
              simp only [tickRhs_apply_one, ODE.historySegment_apply, add_zero] at h1 h2
              have hg_mono := p.g_monotoneOn (hu_nn r (by linarith [ha_nn, hr.1, p.τ_nonneg]))
                (hv_nn r (by linarith [ha_nn, hr.1, p.τ_nonneg]))
                (sub_nonneg.mp (hw0 r hr))
              have hrg := mul_nonneg p.hr₁.le (sub_nonneg.mpr hg_mono)
              dsimp only [w]
              linarith)
            (hw_deriv 1 (p.d₂ + p.r₂)) hs
        have hw2 : ∀ s ∈ Icc a b, 0 ≤ w s 2 := fun s hs ↦
          integrating_factor_nonneg ha_nn hab (hcont 2) (hf_cont 2 (p.d₃ + p.r₃)) (hwa 2)
            (fun r hr ↦ by
              have h1 := hdu_le r (ha_nn.trans hr.1) 2
              have h2 := hdv_ge r (ha_nn.trans hr.1) 2
              simp only [tickRhs_apply_two, ODE.historySegment_apply, add_zero] at h1 h2
              have hr2 := mul_nonneg p.hr₂.le (hw1 r hr)
              dsimp only [w] at hr2 ⊢
              linarith)
            (hw_deriv 2 (p.d₃ + p.r₃)) hs
        have hw3 : ∀ s ∈ Icc a b, 0 ≤ w s 3 := fun s hs ↦
          integrating_factor_nonneg ha_nn hab (hcont 3) (hf_cont 3 (p.d₄ + p.r₄)) (hwa 3)
            (fun r hr ↦ by
              have h1 := hdu_le r (ha_nn.trans hr.1) 3
              have h2 := hdv_ge r (ha_nn.trans hr.1) 3
              simp only [tickRhs_apply_three, ODE.historySegment_apply, add_zero] at h1 h2
              rw [← sub_eq_add_neg] at h1 h2
              have hr3 := mul_nonneg (mul_nonneg (half_pos p.hr₃).le
                (Real.exp_nonneg (-p.d₃ * p.τ₂))) (hd2 r hr)
              dsimp only [w] at hr3 ⊢
              linarith)
            (hw_deriv 3 (p.d₄ + p.r₄)) hs
        intro i; fin_cases i
        · exact sub_nonneg.mp (hw0 t htab)
        · exact sub_nonneg.mp (hw1 t htab)
        · exact sub_nonneg.mp (hw2 t htab)
        · exact sub_nonneg.mp (hw3 t htab)
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_gt (t / p.τ_min)
  exact hstep k t ⟨ht, (div_lt_iff₀ p.τ_min_pos).mp hk |>.le⟩

theorem continuousOn_tickRhs_historySegment {u : ℝ → Fin 4 → ℝ}
    (hu_c : ContinuousOn u (Ici (-p.τ))) (hu_nn : ∀ t ≥ -p.τ, 0 ≤ u t 0) :
    ContinuousOn (fun t ↦ p.tickRhs (ODE.historySegment u t)) (Ici 0) := by
  have hu_cl := p.isRetardedLipschitz_tickRhsClamped.continuousOn_historySegment_Ici p.τ_nonneg hu_c
  refine hu_cl.congr fun t ht ↦ ?_
  exact (p.tickRhsClamped_eq_tickRhs
    (by
      have h0 := hu_nn t (by linarith [mem_Ici.mp ht, p.τ_nonneg])
      simpa [ODE.historySegment_apply] using h0)).symm

/-- **Monotonicity of the nonlinear semiflow `\eqref{ApplE1}` on `C_+`**:
`0 ≤ ϕ₁ ≤ ϕ₂ ⟹ tickSol p ϕ₁ t ≤ tickSol p ϕ₂ t` for all `t ≥ -τ`. -/
theorem tickSol_mono {ϕ₁ ϕ₂ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ₁ : 0 ≤ ϕ₁) (hle : ϕ₁ ≤ ϕ₂) :
    ∀ t ≥ -p.τ, p.tickSol ϕ₁ t ≤ p.tickSol ϕ₂ t := by
  have hϕ₂ : 0 ≤ ϕ₂ := fun θ i ↦ (hϕ₁ θ i).trans (hle θ i)
  have hs₁ := p.isTickSol_tickSol hϕ₁
  have hs₂ := p.isTickSol_tickSol hϕ₂
  have hnn₁ := p.tickSol_nonneg hϕ₁
  have hnn₂ := p.tickSol_nonneg hϕ₂
  refine p.tick_subsol_le_supersol hs₁.continuousOn hs₂.continuousOn
    (p.continuousOn_tickRhs_historySegment hs₁.continuousOn fun t ht ↦ hnn₁ t ht 0)
    (p.continuousOn_tickRhs_historySegment hs₂.continuousOn fun t ht ↦ hnn₂ t ht 0)
    (fun θ hθ ↦ by
      rw [hs₁.eqOn hθ, hs₂.eqOn hθ]
      dsimp only
      rw [projIcc_of_mem (neg_nonpos.mpr p.τ_nonneg) hθ]
      exact hle ⟨θ, hθ⟩)
    (fun t ht ↦ hnn₁ t ht 0) (fun t ht ↦ hnn₂ t ht 0)
    (fun t ht i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivWithinAt t (hs₁.hasDerivWithinAt t ht))
    (fun t ht i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivWithinAt t (hs₂.hasDerivWithinAt t ht))
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)

/-- **Comparison with the linearized system `\eqref{ApplE2}`**: for every `ϕ ∈ C_+`,
`tickSol p ϕ t ≤ fdeSolution p.τ_nonneg (p.tickF - p.tickV) ϕ t` for all `t ≥ -τ`. -/
theorem tickSol_le_linear {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)} (hϕ : 0 ≤ ϕ) :
    ∀ t ≥ -p.τ, p.tickSol ϕ t ≤ fdeSolution p.τ_nonneg (p.tickF - p.tickV) ϕ t := by
  have hs₁ := p.isTickSol_tickSol hϕ
  have hnn₁ := p.tickSol_nonneg hϕ
  let v := fdeSolution p.τ_nonneg (p.tickF - p.tickV) ϕ
  obtain ⟨hv_init, hv_c, hv_d⟩ := isLinearFdeSol_fdeSolution p.τ_nonneg (p.tickF - p.tickV) ϕ
  have hv_nn : ∀ t ≥ -p.τ, 0 ≤ v t := fun t ht ↦ by
    by_cases ht0 : 0 ≤ t
    · have hp := isPositive_fdeSemigroup_of_isQuasimonotoneK p.τ_nonneg p.tick_sub_isQuasimonotoneK
        t.toNNReal hϕ ⟨0, neg_nonpos.mpr p.τ_nonneg, le_rfl⟩
      simpa [v, fdeSemigroup_apply, Real.coe_toNNReal t ht0] using hp
    · have hmem : t ∈ Icc (-p.τ) 0 := ⟨ht, (not_le.mp ht0).le⟩
      simpa [v, hv_init ⟨t, hmem⟩] using hϕ ⟨t, hmem⟩
  have hdv_c : ContinuousOn (fun t ↦ (p.tickF - p.tickV)
      (historyMap v hv_c (max t 0) (le_max_right t 0))) (Ici 0) :=
    (p.tickF - p.tickV).continuous.comp_continuousOn
      ((ContinuousMap.curry ⟨fun p' : ℝ × Icc (-p.τ) 0 ↦ v (max p'.1 0 + p'.2.1),
        (continuous_fdeSolution p.τ_nonneg (p.tickF - p.tickV) ϕ).comp
          (((continuous_id.max continuous_const).comp continuous_fst).add
            (continuous_subtype_val.comp continuous_snd))⟩).continuous.continuousOn.congr
        fun t _ ↦ by ext θ i; rfl)
  have hdv_eq : ContinuousOn (fun t ↦
      if ht : 0 ≤ t then (p.tickF - p.tickV) (historyMap v hv_c t ht) else 0) (Ici 0) :=
    hdv_c.congr fun t (ht : 0 ≤ t) ↦ by
      rw [dite_eq_left ht]
      have hhm : historyMap v hv_c t ht = historyMap v hv_c (max t 0) (le_max_right t 0) := by
        ext θ i; simp [historyMap_apply, max_eq_left ht]
      rw [hhm]
  refine p.tick_subsol_le_supersol hs₁.continuousOn hv_c
    (p.continuousOn_tickRhs_historySegment hs₁.continuousOn fun t ht ↦ hnn₁ t ht 0) hdv_eq
    (fun θ hθ ↦ by
      rw [hs₁.eqOn hθ]
      dsimp only
      rw [projIcc_of_mem (neg_nonpos.mpr p.τ_nonneg) hθ, hv_init ⟨θ, hθ⟩])
    (fun t ht ↦ hnn₁ t ht 0) (fun t ht ↦ hv_nn t ht 0)
    (fun t ht i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivWithinAt t (hs₁.hasDerivWithinAt t ht))
    (fun t ht i ↦ by
      rw [dite_eq_left ht]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivWithinAt t (hv_d t ht))
    (fun _ _ ↦ le_rfl)
    (fun t ht i ↦ by
      rw [dite_eq_left ht, sub_apply, Pi.sub_apply]
      have hlin_val : p.tickF (historyMap v hv_c t ht) i - p.tickV (historyMap v hv_c t ht) i =
          (match i with
          | 0 => p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * v (t - p.τ₁) 3 - (p.d₁ + p.r₁) * v t 0
          | 1 => p.r₁ * (p.gDerivZero * v t 0) - (p.d₂ + p.r₂) * v t 1
          | 2 => p.r₂ * v t 1 - (p.d₃ + p.r₃) * v t 2
          | 3 => (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * v (t - p.τ₂) 2 -
              (p.d₄ + p.r₄) * v t 3) := by
        fin_cases i <;>
          simp [tickF, tickV, historyMap_apply, sub_eq_add_neg] <;> ring
      rw [hlin_val]
      rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
        rfl | rfl | rfl | rfl
      · dsimp only [v]
        simp only [tickRhs_apply_zero, ODE.historySegment_apply, add_zero, sub_eq_add_neg]
        exact le_rfl
      · simp only [tickRhs_apply_one, ODE.historySegment_apply, add_zero]
        have hg := p.g_le_linear (hv_nn t (by linarith [p.τ_nonneg]) 0)
        nlinarith [p.hr₁.le]
      · dsimp only [v]
        simp only [tickRhs_apply_two, ODE.historySegment_apply, add_zero]
        exact le_rfl
      · dsimp only [v]
        simp only [tickRhs_apply_three, ODE.historySegment_apply, add_zero, sub_eq_add_neg]
        exact le_rfl)

/-- Constant supersolution upper bound: if `0 ≤ c`, `tickRhs (fun _ ↦ c) ≤ 0`, and `ϕ ≤ c`,
then `tickSol p ϕ t ≤ c` for all `t ≥ -τ`. -/
theorem tickSol_le_const_of_supersol {c : Fin 4 → ℝ} (hc : 0 ≤ c)
    (hsuper : p.tickRhs (fun _ ↦ c) ≤ 0) {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)}
    (hϕ : 0 ≤ ϕ) (hle : ∀ θ, ϕ θ ≤ c) :
    ∀ t ≥ -p.τ, p.tickSol ϕ t ≤ c := by
  have hs := p.isTickSol_tickSol hϕ
  have hnn := p.tickSol_nonneg hϕ
  refine p.tick_subsol_le_supersol hs.continuousOn continuousOn_const
    (p.continuousOn_tickRhs_historySegment hs.continuousOn fun t ht ↦ hnn t ht 0)
    continuousOn_const
    (fun θ hθ ↦ by
      rw [hs.eqOn hθ]
      dsimp only
      rw [projIcc_of_mem (neg_nonpos.mpr p.τ_nonneg) hθ]
      exact hle _)
    (fun t ht ↦ hnn t ht 0) (fun _ _ ↦ hc 0)
    (fun t ht i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivWithinAt t (hs.hasDerivWithinAt t ht))
    (fun t _ _ ↦ hasDerivWithinAt_const t (Ici 0) (c _))
    (fun _ _ ↦ le_rfl)
    (fun t _ i ↦ by
      have hseg : ODE.historySegment (fun _ : ℝ ↦ c) t = fun _ ↦ c := rfl
      rw [hseg]
      exact hsuper i)

/-- Constant subsolution lower bound: if `0 ≤ c`, `0 ≤ tickRhs (fun _ ↦ c)`, and `c ≤ ϕ`,
then `c ≤ tickSol p ϕ t` for all `t ≥ -τ`. -/
theorem const_le_tickSol_of_subsol {c : Fin 4 → ℝ} (hc : 0 ≤ c)
    (hsub : 0 ≤ p.tickRhs (fun _ ↦ c)) {ϕ : C(Icc (-p.τ) 0, Fin 4 → ℝ)}
    (hle : ∀ θ, c ≤ ϕ θ) :
    ∀ t ≥ -p.τ, c ≤ p.tickSol ϕ t := by
  have hϕ : 0 ≤ ϕ := fun θ i ↦ (hc i).trans (hle θ i)
  have hs := p.isTickSol_tickSol hϕ
  have hnn := p.tickSol_nonneg hϕ
  refine p.tick_subsol_le_supersol continuousOn_const hs.continuousOn
    continuousOn_const
    (p.continuousOn_tickRhs_historySegment hs.continuousOn fun t ht ↦ hnn t ht 0)
    (fun θ hθ ↦ by
      rw [hs.eqOn hθ]
      dsimp only
      rw [projIcc_of_mem (neg_nonpos.mpr p.τ_nonneg) hθ]
      exact hle _)
    (fun _ _ ↦ hc 0) (fun t ht ↦ hnn t ht 0)
    (fun t _ _ ↦ hasDerivWithinAt_const t (Ici 0) (c _))
    (fun t ht i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
      i).hasFDerivAt.comp_hasDerivWithinAt t (hs.hasDerivWithinAt t ht))
    (fun t _ i ↦ by
      have hseg : ODE.historySegment (fun _ : ℝ ↦ c) t = fun _ ↦ c := rfl
      rw [hseg]
      exact hsub i)
    (fun _ _ ↦ le_rfl)

/-! ### Existence and uniqueness of the positive equilibrium $u^*$ for $\mathcal{R}_0 > 1$ -/

/-- Explicit positive equilibrium $u^* = (L^*, N^*, A_q^*, A_f^*)$ when $\mathcal{R}_0 > 1$. -/
def posEquilib : Fin 4 → ℝ :=
  let LStar := p.h * (p.R0 - 1)
  let NStar := (p.r₁ / (p.d₂ + p.r₂)) * p.g LStar
  let AqStar := (p.r₂ / (p.d₃ + p.r₃)) * NStar
  let AfStar := ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) / (p.d₄ + p.r₄)) * AqStar
  ![LStar, NStar, AqStar, AfStar]

@[simp, grind =]
theorem posEquilib_apply_zero : p.posEquilib 0 = p.h * (p.R0 - 1) := rfl

@[simp, grind =]
theorem posEquilib_apply_one :
    p.posEquilib 1 = (p.r₁ / (p.d₂ + p.r₂)) * p.g (p.h * (p.R0 - 1)) := rfl

@[simp, grind =]
theorem posEquilib_apply_two :
    p.posEquilib 2 = (p.r₂ / (p.d₃ + p.r₃)) * p.posEquilib 1 := rfl

@[simp, grind =]
theorem posEquilib_apply_three :
    p.posEquilib 3 =
      ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) / (p.d₄ + p.r₄)) * p.posEquilib 2 := rfl

theorem posEquilib_pos (hR₀ : 1 < p.R0) : ∀ i : Fin 4, 0 < p.posEquilib i := fun i ↦ by
  have hL : 0 < p.h * (p.R0 - 1) := mul_pos p.hh (sub_pos.mpr hR₀)
  have hgL : 0 < p.g (p.h * (p.R0 - 1)) := p.g_pos hL
  have hr₁ := p.hr₁; have hr₂ := p.hr₂; have hr₃ := p.hr₃
  have hd₂ := p.hd₂; have hd₃ := p.hd₃; have hd₄ := p.hd₄; have hr₄ := p.hr₄
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact hL
  · rw [posEquilib_apply_one]; positivity
  · rw [posEquilib_apply_two, posEquilib_apply_one]; positivity
  · rw [posEquilib_apply_three, posEquilib_apply_two, posEquilib_apply_one]; positivity

theorem tickRhs_posEquilib (hR₀ : 1 < p.R0) : p.tickRhs (fun _ ↦ p.posEquilib) = 0 := by
  have ha₁ : p.d₁ + p.r₁ ≠ 0 := by linarith [p.hd₁, p.hr₁]
  have ha₂ : p.d₂ + p.r₂ ≠ 0 := by linarith [p.hd₂, p.hr₂]
  have ha₃ : p.d₃ + p.r₃ ≠ 0 := by linarith [p.hd₃, p.hr₃]
  have ha₄ : p.d₄ + p.r₄ ≠ 0 := by linarith [p.hd₄, p.hr₄]
  have hR₀_ne : p.R0 ≠ 0 := p.R0_pos.ne'
  have hh_ne : p.h ≠ 0 := p.hh.ne'
  ext i
  rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · simp only [tickRhs_apply_zero, posEquilib_apply_three, posEquilib_apply_two,
      posEquilib_apply_one, posEquilib_apply_zero, Pi.zero_apply, g_def]
    have hexp : Real.exp (-p.d₄ * p.τ₁) * Real.exp (-p.d₃ * p.τ₂) =
        Real.exp (-(p.d₄ * p.τ₁ + p.d₃ * p.τ₂)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdenom : p.h + p.h * (p.R0 - 1) = p.h * p.R0 := by ring
    rw [hdenom]
    calc p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) *
          (p.r₃ / 2 * Real.exp (-p.d₃ * p.τ₂) / (p.d₄ + p.r₄) *
            (p.r₂ / (p.d₃ + p.r₃) * (p.r₁ / (p.d₂ + p.r₂) *
              (p.N_cap * (p.h * (p.R0 - 1)) / (p.h * p.R0))))) -
          (p.d₁ + p.r₁) * (p.h * (p.R0 - 1))
        = (p.d₁ + p.r₁) * ((1 / 2 : ℝ) * p.b * (p.N_cap / p.h) *
            (Real.exp (-p.d₄ * p.τ₁) * Real.exp (-p.d₃ * p.τ₂)) *
            ((p.r₁ / (p.d₁ + p.r₁)) * (p.r₂ / (p.d₂ + p.r₂)) *
              (p.r₃ / (p.d₃ + p.r₃)) * (p.r₄ / (p.d₄ + p.r₄)))) *
            (p.h * (p.R0 - 1) / p.R0) -
          (p.d₁ + p.r₁) * (p.h * (p.R0 - 1)) := by field_simp
      _ = (p.d₁ + p.r₁) * p.R0 * (p.h * (p.R0 - 1) / p.R0) -
          (p.d₁ + p.r₁) * (p.h * (p.R0 - 1)) := by
            rw [hexp]; simp only [R0_def, gDerivZero_def]
      _ = 0 := by field_simp [hR₀_ne]; ring
  · simp only [tickRhs_apply_one, posEquilib_apply_one, posEquilib_apply_zero, Pi.zero_apply]
    field_simp [ha₂]; ring
  · simp only [tickRhs_apply_two, posEquilib_apply_two, Pi.zero_apply]
    field_simp [ha₃]; ring
  · simp only [tickRhs_apply_three, posEquilib_apply_three, Pi.zero_apply]
    field_simp [ha₄]; ring

theorem isTickSol_const_posEquilib (hR₀ : 1 < p.R0) :
    p.IsTickSol (constHistory p.τ 4 p.posEquilib) (fun _ ↦ p.posEquilib) := by
  refine ⟨fun θ hθ ↦ by simp [constHistory_apply], continuousOn_const, fun t _ ↦ ?_⟩
  have hseg : ODE.historySegment (fun _ : ℝ ↦ p.posEquilib) t = fun _ ↦ p.posEquilib := rfl
  rw [hseg, p.tickRhs_posEquilib hR₀]
  exact hasDerivWithinAt_const t (Ici 0) p.posEquilib

/-- Uniqueness of the positive equilibrium (`main.tex` line 669): any nonzero
nonnegative equilibrium `u` of `\eqref{ApplE1}` equals `p.posEquilib`. -/
theorem eq_posEquilib_of_tickRhs_eq_zero {u : Fin 4 → ℝ}
    (hu_nn : 0 ≤ u) (hu_ne : u ≠ 0) (heq : p.tickRhs (fun _ ↦ u) = 0) :
    u = p.posEquilib := by
  have ha₁ : p.d₁ + p.r₁ ≠ 0 := by linarith [p.hd₁, p.hr₁]
  have ha₂ : p.d₂ + p.r₂ ≠ 0 := by linarith [p.hd₂, p.hr₂]
  have ha₃ : p.d₃ + p.r₃ ≠ 0 := by linarith [p.hd₃, p.hr₃]
  have ha₄ : p.d₄ + p.r₄ ≠ 0 := by linarith [p.hd₄, p.hr₄]
  have he1 : p.r₁ * p.g (u 0) - (p.d₂ + p.r₂) * u 1 = 0 := congrFun heq 1
  have he2 : p.r₂ * u 1 - (p.d₃ + p.r₃) * u 2 = 0 := congrFun heq 2
  have he3 : (p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) * u 2 - (p.d₄ + p.r₄) * u 3 = 0 :=
    congrFun heq 3
  have he0 : p.b * p.r₄ * Real.exp (-p.d₄ * p.τ₁) * u 3 - (p.d₁ + p.r₁) * u 0 = 0 :=
    congrFun heq 0
  have hu1 : u 1 = (p.r₁ / (p.d₂ + p.r₂)) * p.g (u 0) := by
    rw [div_mul_eq_mul_div, eq_div_iff ha₂]; linarith
  have hu2 : u 2 = (p.r₂ / (p.d₃ + p.r₃)) * u 1 := by
    rw [div_mul_eq_mul_div, eq_div_iff ha₃]; linarith
  have hu3 : u 3 = ((p.r₃ / 2) * Real.exp (-p.d₃ * p.τ₂) / (p.d₄ + p.r₄)) * u 2 := by
    rw [div_mul_eq_mul_div, eq_div_iff ha₄]; linarith
  have hu0_pos : 0 < u 0 := by
    rcases (hu_nn 0).eq_or_lt with hu00 | hpos
    · exfalso
      have h0 : u 0 = 0 := hu00.symm
      rw [h0, p.g_zero, mul_zero] at hu1
      rw [hu1, mul_zero] at hu2
      rw [hu2, mul_zero] at hu3
      exact hu_ne (funext fun i ↦ by fin_cases i <;> assumption)
    · exact hpos
  have hexp : Real.exp (-p.d₄ * p.τ₁) * Real.exp (-p.d₃ * p.τ₂) =
      Real.exp (-(p.d₄ * p.τ₁ + p.d₃ * p.τ₂)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hu0_eq : u 0 = p.h * (p.R0 - 1) := by
    have hsub := he0
    rw [hu3, hu2, hu1, g_def] at hsub
    have hprod : (p.d₁ + p.r₁) * u 0 * (p.R0 * p.h / (p.h + u 0) - 1) = 0 := by
      rw [← hsub, R0_def, gDerivZero_def, ← hexp]
      have hh0 : p.h ≠ 0 := p.hh.ne'
      have hhu : p.h + u 0 ≠ 0 := by linarith [p.hh, hu0_pos]
      field_simp
    rcases mul_eq_zero.mp hprod with hleft | hfrac
    · exfalso; have := p.hd₁; have := p.hr₁; nlinarith
    · have hfrac' : p.R0 * p.h / (p.h + u 0) = 1 := sub_eq_zero.mp hfrac
      have hhu : p.h + u 0 ≠ 0 := by linarith [p.hh, hu0_pos]
      rw [div_eq_one_iff_eq hhu] at hfrac'
      linarith
  ext i; fin_cases i
  · exact hu0_eq
  · simp [hu1, hu0_eq]
  · simp [hu2, hu1, hu0_eq]
  · simp [hu3, hu2, hu1, hu0_eq]

end BlackLeggedTickSystem

end Papers.arxiv_2302_12613
