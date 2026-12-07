module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanshui Zhang, Hongxia Wang, "Optimization
   Methods Rooting in Optimal Control", arXiv:2312.01334v3, https://arxiv.org/abs/2312.01334v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01334.ExplicitAlgorithm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic

/-!
# Linear Convergence and Second-Derivative Error Bound for Fixed-Gain Iteration

This module formalizes the backward-induction derivative formulas (Eqs. (15), (23), (28)),
Theorem 1, the parameter monotonicity and large-horizon limits (Remarks 5 and 6), and the
second-derivative Newton comparison $|\phi^{(2)}(x_*)| < |f^{(3)}(x_*)/f^{(2)}(x_*)|$
(Remark 7) from Section 3 of Zhang and Wang (`arXiv:2312.01334v3`).

## Main declarations

* `hasDerivAt_explicitGain_at_crit`: backward-induction derivative formula
  $\bar g'_l(x_*) = 1 - (R / (R + f^{(2)}(x_*)))^{N - l + 1}$ at a critical point $x_*$.
* `hasDerivAt_fixedGainStep_at_crit` / `hasDerivAt_alg1Step_at_crit`: first derivatives
  $\phi'(x_*)$ (Eq. (15)) and $\psi'_i(x_*)$ (Eq. (28)).
* `fixedGainRate`: contraction constant $q = (R / (R + f^{(2)}(x_*)))^{N+1}$.
* `fixedGainRate_strictMono_weight` / `fixedGainRate_strictAnti_horizon`: parameter monotonicity
  in $R$ and $N$ (Remark 5).
* `fixedGainIter_linear_convergence`: Theorem 1, establishing local convergence
  to $x_*$ with asymptotic linear rate $(R / (R + f^{(2)}(x_*)))^{N+1}$.
* `secondDeriv_fixedGainStep_at_crit` / `abs_secondDeriv_fixedGainStep_lt_newton`: exact formula
  for $\phi^{(2)}(x_*)$ (Eq. (25)) and strict bound
  $|\phi^{(2)}(x_*)| < |f^{(3)}(x_*)/f^{(2)}(x_*)|$ (Remark 7).

## Source correspondence

* `main.tex:363-450` (Theorem 1, Eqs. (11)–(24)): linear convergence rate and backward induction.
* `main.tex:452-458` (Remarks 5 and 6): monotonicity in $R, N$ and near-quadratic regime.
* `main.tex:461-473` (Eq. (25) and Remark 7): $\phi^{(2)}(x_*)$ identity and Newton bound.
-/

@[expose] public section

namespace Papers.arxiv_2312_01334

open scoped Topology
open Filter

private lemma hasDerivAt_explicitGainAux_at_crit {f : ℝ → ℝ} {xStar : ℝ}
    (hf1 : DifferentiableAt ℝ (deriv f) xStar)
    (hf2 : DifferentiableAt ℝ (deriv (deriv f)) xStar)
    (hcrit : deriv f xStar = 0)
    {R : ℝ} (hden : R + deriv (deriv f) xStar ≠ 0) (m : ℕ) :
    HasDerivAt (fun x ↦ explicitGainAux f R x m)
      (1 - (R / (R + deriv (deriv f) xStar)) ^ (m + 1)) xStar := by
  set a := deriv (deriv f) xStar
  set d := R + a
  set r := R / d
  induction m with
  | zero =>
    have hnum : HasDerivAt (deriv f) a xStar := hf1.hasDerivAt
    have hbot : HasDerivAt (fun x ↦ R + deriv (deriv f) x) (deriv (deriv (deriv f)) xStar) xStar :=
      hf2.hasDerivAt.const_add R
    have hdiv := hnum.div hbot hden
    have heq : (fun x ↦ explicitGainAux f R x 0) =
        fun x ↦ deriv f x / (R + deriv (deriv f) x) := rfl
    rw [heq]
    convert hdiv using 1
    have hden' : R + deriv (deriv f) xStar ≠ 0 := hden
    simp only [hcrit, zero_mul, sub_zero, zero_add, pow_one, r, d, a]
    field_simp [hden']
    ring
  | succ m ih =>
    have haux0 : explicitGainAux f R xStar m = 0 := by
      have h0 := explicitGain_eq_zero_of_deriv_zero hcrit R m 0
      simpa [explicitGain_def] using h0
    have htop : HasDerivAt (fun x ↦ deriv f x + R * explicitGainAux f R x m)
        (a + R * (1 - r ^ (m + 1))) xStar :=
      hf1.hasDerivAt.add (ih.const_mul R)
    have hbot : HasDerivAt (fun x ↦ R + deriv (deriv f) x) (deriv (deriv (deriv f)) xStar) xStar :=
      hf2.hasDerivAt.const_add R
    have hdiv := htop.div hbot hden
    have heq : (fun x ↦ explicitGainAux f R x (m + 1)) =
        fun x ↦ (deriv f x + R * explicitGainAux f R x m) / (R + deriv (deriv f) x) := rfl
    rw [heq]
    convert hdiv using 1
    have hden' : R + deriv (deriv f) xStar ≠ 0 := hden
    simp only [hcrit, haux0, mul_zero, add_zero, zero_mul, sub_zero, r, d, a]
    rw [pow_succ']
    field_simp [hden']
    ring

/-- Backward-induction derivative formula (Eq. (23), `main.tex:407-423`):
at a critical point $x_*$ with $f'(x_*) = 0$ and $R + f^{(2)}(x_*) \neq 0$,
$\bar g'_l(x_*) = 1 - (R / (R + f^{(2)}(x_*)))^{N - l + 1}$. -/
theorem hasDerivAt_explicitGain_at_crit {f : ℝ → ℝ} {xStar : ℝ}
    (hf1 : DifferentiableAt ℝ (deriv f) xStar)
    (hf2 : DifferentiableAt ℝ (deriv (deriv f)) xStar)
    (hcrit : deriv f xStar = 0)
    {R : ℝ} (hden : R + deriv (deriv f) xStar ≠ 0) (N l : ℕ) :
    HasDerivAt (explicitGain f R N l)
      (1 - (R / (R + deriv (deriv f) xStar)) ^ (N - l + 1)) xStar := by
  have heq : explicitGain f R N l = fun x ↦ explicitGainAux f R x (N - l) := rfl
  rw [heq]
  exact hasDerivAt_explicitGainAux_at_crit hf1 hf2 hcrit hden (N - l)

/-- First derivative (Eq. (15)) of the fixed-gain step map $\phi(x) = x - \bar g_0(x)$:
$\phi'(x_*) = (R / (R + f^{(2)}(x_*)))^{N+1}$. -/
theorem hasDerivAt_fixedGainStep_at_crit {f : ℝ → ℝ} {xStar : ℝ}
    (hf1 : DifferentiableAt ℝ (deriv f) xStar)
    (hf2 : DifferentiableAt ℝ (deriv (deriv f)) xStar)
    (hcrit : deriv f xStar = 0)
    {R : ℝ} (hden : R + deriv (deriv f) xStar ≠ 0) (N : ℕ) :
    HasDerivAt (fixedGainStep f R N)
      ((R / (R + deriv (deriv f) xStar)) ^ (N + 1)) xStar := by
  have h0 := hasDerivAt_explicitGain_at_crit hf1 hf2 hcrit hden N 0
  simp only [Nat.sub_zero] at h0
  change HasDerivAt (id - explicitGain f R N 0)
    ((R / (R + deriv (deriv f) xStar)) ^ (N + 1)) xStar
  convert (hasDerivAt_id xStar).sub h0 using 1
  ring

/-- First derivative (Eq. (28)) of the $i$-th Algorithm 1 step map
$\psi_i(x) = x - \bar g_i(x)$: $\psi'_i(x_*) = (R / (R + f^{(2)}(x_*)))^{N - i + 1}$. -/
theorem hasDerivAt_alg1Step_at_crit {f : ℝ → ℝ} {xStar : ℝ}
    (hf1 : DifferentiableAt ℝ (deriv f) xStar)
    (hf2 : DifferentiableAt ℝ (deriv (deriv f)) xStar)
    (hcrit : deriv f xStar = 0)
    {R : ℝ} (hden : R + deriv (deriv f) xStar ≠ 0) (N i : ℕ) :
    HasDerivAt (alg1Step f R N i)
      ((R / (R + deriv (deriv f) xStar)) ^ (N - i + 1)) xStar := by
  have hi' := hasDerivAt_explicitGain_at_crit hf1 hf2 hcrit hden N i
  change HasDerivAt (id - explicitGain f R N i)
    ((R / (R + deriv (deriv f) xStar)) ^ (N - i + 1)) xStar
  convert (hasDerivAt_id xStar).sub hi' using 1
  ring

/-- Linear convergence constant $q = (R / (R + f^{(2)}(x_*)))^{N+1}$ of the fixed-gain
iteration Eqs. (11)–(12) in Theorem 1. -/
noncomputable def fixedGainRate (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (xStar : ℝ) : ℝ :=
  (R / (R + deriv (deriv f) xStar)) ^ (N + 1)

lemma fixedGainRate_def (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (xStar : ℝ) :
    fixedGainRate f R N xStar = (R / (R + deriv (deriv f) xStar)) ^ (N + 1) :=
  rfl

/-- For positive control weight $R > 0$ and strong local convexity $f^{(2)}(x_*) > 0$, the
convergence constant satisfies $0 < q < 1$. -/
theorem fixedGainRate_pos_and_lt_one {f : ℝ → ℝ} {xStar : ℝ}
    (hpos : 0 < deriv (deriv f) xStar) {R : ℝ} (hR : 0 < R) (N : ℕ) :
    0 < fixedGainRate f R N xStar ∧ fixedGainRate f R N xStar < 1 := by
  rw [fixedGainRate_def]
  have hden : 0 < R + deriv (deriv f) xStar := add_pos hR hpos
  have hr_pos : 0 < R / (R + deriv (deriv f) xStar) := div_pos hR hden
  have hr_lt : R / (R + deriv (deriv f) xStar) < 1 := (div_lt_one hden).mpr (by linarith)
  exact ⟨pow_pos hr_pos _, pow_lt_one₀ hr_pos.le hr_lt (Nat.succ_ne_zero N)⟩

/-- Remark 5: for fixed horizon $N$ and $f^{(2)}(x_*) > 0$, the convergence
constant $q(R, N)$ is strictly increasing in $R > 0$ (smaller $R$ gives faster convergence). -/
theorem fixedGainRate_strictMono_weight {f : ℝ → ℝ} {xStar : ℝ}
    (hpos : 0 < deriv (deriv f) xStar) (N : ℕ) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hlt : R₁ < R₂) :
    fixedGainRate f R₁ N xStar < fixedGainRate f R₂ N xStar := by
  simp only [fixedGainRate_def]
  have hd₁ : 0 < R₁ + deriv (deriv f) xStar := add_pos hR₁ hpos
  have hd₂ : 0 < R₂ + deriv (deriv f) xStar := add_pos (lt_trans hR₁ hlt) hpos
  have hr_nonneg : 0 ≤ R₁ / (R₁ + deriv (deriv f) xStar) := (div_pos hR₁ hd₁).le
  have hr_lt : R₁ / (R₁ + deriv (deriv f) xStar) < R₂ / (R₂ + deriv (deriv f) xStar) := by
    rw [div_lt_div_iff₀ hd₁ hd₂]
    nlinarith
  exact pow_lt_pow_left₀ hr_lt hr_nonneg (Nat.succ_ne_zero N)

/-- Remark 5: for fixed $R > 0$ and $f^{(2)}(x_*) > 0$, the convergence
constant $q(R, N)$ is strictly decreasing in the control horizon $N$. -/
theorem fixedGainRate_strictAnti_horizon {f : ℝ → ℝ} {xStar : ℝ}
    (hpos : 0 < deriv (deriv f) xStar) {R : ℝ} (hR : 0 < R) {N₁ N₂ : ℕ} (hlt : N₁ < N₂) :
    fixedGainRate f R N₂ xStar < fixedGainRate f R N₁ xStar := by
  simp only [fixedGainRate_def]
  have hden : 0 < R + deriv (deriv f) xStar := add_pos hR hpos
  have hr_pos : 0 < R / (R + deriv (deriv f) xStar) := div_pos hR hden
  have hr_lt : R / (R + deriv (deriv f) xStar) < 1 := (div_lt_one hden).mpr (by linarith)
  exact pow_lt_pow_right_of_lt_one₀ hr_pos hr_lt (by omega)

/-- Remark 6: as the control horizon $N \to \infty$, the
linear convergence constant decays exponentially to $0$. -/
theorem tendsto_fixedGainRate_horizon_atTop {f : ℝ → ℝ} {xStar : ℝ}
    (hpos : 0 < deriv (deriv f) xStar) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun N ↦ fixedGainRate f R N xStar) atTop (𝓝 0) := by
  simp only [fixedGainRate_def]
  have hden : 0 < R + deriv (deriv f) xStar := add_pos hR hpos
  have hr_nonneg : 0 ≤ R / (R + deriv (deriv f) xStar) := (div_pos hR hden).le
  have hr_lt : R / (R + deriv (deriv f) xStar) < 1 := (div_lt_one hden).mpr (by linarith)
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).comp (tendsto_add_atTop_nat 1)

/-- Theorem 1 (`main.tex:363-370`, Eqs. (11)–(12)): if $f'(x_*) = 0$ and $f^{(2)}(x_*) > 0$
with $R > 0$, then for every initial point $x_0$ in a neighborhood of $x_*$, the iteration
$x_{k+1} = x_k - \bar g_0(x_k)$ converges geometrically to $x_*$, and whenever $x_k \neq x_*$
for all $k$, the exact linear convergence factor is $(R / (R + f^{(2)}(x_*)))^{N+1}$. -/
theorem fixedGainIter_linear_convergence {f : ℝ → ℝ} {xStar : ℝ}
    (hf1 : DifferentiableAt ℝ (deriv f) xStar)
    (hf2 : DifferentiableAt ℝ (deriv (deriv f)) xStar)
    (hcrit : deriv f xStar = 0)
    (hpos : 0 < deriv (deriv f) xStar)
    {R : ℝ} (hR : 0 < R) (N : ℕ) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - xStar| < δ →
      (∀ k : ℕ, |fixedGainIter f R N x₀ k - xStar| ≤
        ((1 + fixedGainRate f R N xStar) / 2) ^ k * |x₀ - xStar|) ∧
      Tendsto (fixedGainIter f R N x₀) atTop (𝓝 xStar) ∧
      ((∀ k : ℕ, fixedGainIter f R N x₀ k ≠ xStar) →
        Tendsto (fun k ↦
          |fixedGainIter f R N x₀ (k + 1) - xStar| / |fixedGainIter f R N x₀ k - xStar|)
          atTop (𝓝 (fixedGainRate f R N xStar))) := by
  set q := fixedGainRate f R N xStar
  obtain ⟨hq_pos, hq_lt⟩ := fixedGainRate_pos_and_lt_one hpos hR N
  have hden : R + deriv (deriv f) xStar ≠ 0 := (add_pos hR hpos).ne'
  have hd_phi : HasDerivAt (fixedGainStep f R N) q xStar :=
    hasDerivAt_fixedGainStep_at_crit hf1 hf2 hcrit hden N
  have hphi_fix : fixedGainStep f R N xStar = xStar := by
    simp [fixedGainStep_def, explicitGain_eq_zero_of_deriv_zero hcrit]
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd_phi
  have heps : 0 < (1 - q) / 2 := by linarith
  rcases Metric.tendsto_nhdsWithin_nhds.mp hslope ((1 - q) / 2) heps with ⟨δ, hδ_pos, hδ⟩
  have hρ_nonneg : 0 ≤ (1 + q) / 2 := by linarith
  have hρ_lt : (1 + q) / 2 < 1 := by linarith
  set ρ := (1 + q) / 2
  refine ⟨δ, hδ_pos, fun x₀ hx₀ ↦ ?_⟩
  have hstep_bound : ∀ x : ℝ, |x - xStar| < δ →
      |fixedGainStep f R N x - xStar| ≤ ρ * |x - xStar| := by
    intro x hx
    by_cases hxeq : x = xStar
    · subst hxeq
      simp [hphi_fix]
    · have hdist : dist x xStar < δ := by rwa [Real.dist_eq]
      have hsl := hδ hxeq hdist
      rw [Real.dist_eq, slope_def_field, hphi_fix] at hsl
      have hsl' : |((fixedGainStep f R N x - xStar) / (x - xStar)) - q| < (1 - q) / 2 := by
        simpa [div_eq_inv_mul, smul_eq_mul] using hsl
      have habs := abs_lt.mp hsl'
      have hdiv_abs : |(fixedGainStep f R N x - xStar) / (x - xStar)| ≤ ρ := by
        dsimp only [ρ]
        rw [abs_le]
        constructor <;> linarith
      rw [abs_div] at hdiv_abs
      rwa [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxeq))] at hdiv_abs
  have hgeom : ∀ k : ℕ, |fixedGainIter f R N x₀ k - xStar| ≤ ρ ^ k * |x₀ - xStar| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : |fixedGainIter f R N x₀ k - xStar| < δ := by
        calc
          |fixedGainIter f R N x₀ k - xStar| ≤ ρ ^ k * |x₀ - xStar| := ih
          _ ≤ 1 * |x₀ - xStar| :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hρ_nonneg hρ_lt.le) (abs_nonneg _)
          _ = |x₀ - xStar| := one_mul _
          _ < δ := hx₀
      rw [fixedGainIter_succ]
      calc
        |fixedGainStep f R N (fixedGainIter f R N x₀ k) - xStar|
          ≤ ρ * |fixedGainIter f R N x₀ k - xStar| := hstep_bound _ hk_lt
        _ ≤ ρ * (ρ ^ k * |x₀ - xStar|) := mul_le_mul_of_nonneg_left ih hρ_nonneg
        _ = ρ ^ (k + 1) * |x₀ - xStar| := by rw [pow_succ']; ring
  have htend : Tendsto (fixedGainIter f R N x₀) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) hgeom ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).mul_const |x₀ - xStar|
  refine ⟨hgeom, htend, fun hne ↦ ?_⟩
  have htend_within : Tendsto (fixedGainIter f R N x₀) atTop (𝓝[≠] xStar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Filter.Eventually.of_forall hne)
  have hratio_nhds :
      Tendsto (fun x ↦ |fixedGainStep f R N x - xStar| / |x - xStar|) (𝓝[≠] xStar) (𝓝 q) := by
    have h1 := hslope.norm
    simp only [Real.norm_eq_abs, slope_def_field, hphi_fix, abs_div] at h1
    rw [abs_of_pos hq_pos] at h1
    exact h1
  have hcomp := hratio_nhds.comp htend_within
  simpa [Function.comp_def, fixedGainIter_succ] using hcomp

private lemma geom_deriv_sum_identity (N : ℕ) (r : ℝ) :
    (1 - r) ^ 2 * ∑ j ∈ Finset.range (N + 1), ((j + 1 : ℕ) : ℝ) * r ^ j =
      1 - ((N + 2 : ℕ) : ℝ) * r ^ (N + 1) + ((N + 1 : ℕ) : ℝ) * r ^ (N + 2) := by
  induction N with
  | zero =>
    simp
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ r (N + 1), pow_succ r (N + 2)]
    ring

private lemma geom_sum_value {R a : ℝ} (ha : a ≠ 0) (hd : R + a ≠ 0) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), R ^ j / (R + a) ^ (j + 1)) =
      (1 - (R / (R + a)) ^ (N + 1)) / a := by
  set r := R / (R + a)
  have hr1 : r ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hd] at h
    apply ha
    linarith
  have h1r : 1 - r = a / (R + a) := by
    simp only [r]
    field_simp [hd]
    ring
  have hsum : ∑ j ∈ Finset.range (N + 1), R ^ j / (R + a) ^ (j + 1) =
      (1 / (R + a)) * ∑ j ∈ Finset.range (N + 1), r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [r, pow_succ, div_eq_mul_inv, mul_inv]
    ring
  have hgeom_rw : (r ^ (N + 1) - 1) / (r - 1) = (1 - r ^ (N + 1)) / (1 - r) := by
    rw [← neg_sub (1 : ℝ) (r ^ (N + 1)), ← neg_sub (1 : ℝ) r, neg_div_neg_eq]
  rw [hsum, geom_sum_eq hr1, hgeom_rw, h1r]
  field_simp [ha, hd]

private lemma contDiffAt_three_nbhd {f : ℝ → ℝ} {xStar : ℝ} (hf : ContDiffAt ℝ 3 f xStar) :
    ∃ U : Set ℝ, IsOpen U ∧ xStar ∈ U ∧
      (∀ x ∈ U, DifferentiableAt ℝ (deriv f) x) ∧
      (∀ x ∈ U, DifferentiableAt ℝ (deriv (deriv f)) x) ∧
      ContinuousAt (deriv (deriv (deriv f))) xStar := by
  rcases eventually_nhds_iff.mp (hf.eventually (by decide)) with ⟨U, hU_c3, hU_open, hxU⟩
  have hU_c3' : ContDiffOn ℝ 3 f U := fun y hy ↦ (hU_c3 y hy).contDiffWithinAt
  have hU_c2 : ContDiffOn ℝ 2 (deriv f) U := hU_c3'.deriv_of_isOpen hU_open (by norm_num)
  have hU_c1 : ContDiffOn ℝ 1 (deriv (deriv f)) U := hU_c2.deriv_of_isOpen hU_open (by norm_num)
  have hU_c0 : ContDiffOn ℝ 0 (deriv (deriv (deriv f))) U := hU_c1.deriv_of_isOpen hU_open le_rfl
  refine ⟨U, hU_open, hxU,
    fun x hx ↦ (hU_c2.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hx),
    fun x hx ↦ (hU_c1.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hx),
    hU_c0.continuousOn.continuousAt (hU_open.mem_nhds hxU)⟩

/-- Exact formula for the second derivative of $\bar g_0(x)$ at a critical point $x_*$
(`main.tex:463-466`):
$\bar g_0^{(2)}(x_*) = \frac{f^{(3)}(x_*)}{f^{(2)}(x_*)}
\frac{[(2N+3)f^{(2)}(x_*) + R]R^{N+1} - (R + f^{(2)}(x_*))^{N+2}}{(R + f^{(2)}(x_*))^{N+2}}$. -/
theorem secondDeriv_explicitGain_zero_at_crit {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar)
    (hcrit : deriv f xStar = 0)
    (hf2 : deriv (deriv f) xStar ≠ 0)
    {R : ℝ} (hden : R + deriv (deriv f) xStar ≠ 0) (N : ℕ) :
    deriv (deriv (explicitGain f R N 0)) xStar =
      (deriv (deriv (deriv f)) xStar / deriv (deriv f) xStar) *
        ((((2 * N + 3 : ℕ) : ℝ) * deriv (deriv f) xStar + R) * R ^ (N + 1) -
          (R + deriv (deriv f) xStar) ^ (N + 2)) /
        (R + deriv (deriv f) xStar) ^ (N + 2) := by
  set a := deriv (deriv f) xStar
  set b := deriv (deriv (deriv f)) xStar
  set d := R + a
  set r := R / d
  obtain ⟨U, hU_open, hxU, hd1_U, hd2_U, hd3_cont⟩ := contDiffAt_three_nbhd hf
  have hf_diff2 : DifferentiableAt ℝ (deriv f) xStar := hd1_U xStar hxU
  have hf_diff3 : DifferentiableAt ℝ (deriv (deriv f)) xStar := hd2_U xStar hxU
  have hd1_nhds : ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ (deriv f) x :=
    Filter.mem_of_superset (hU_open.mem_nhds hxU) hd1_U
  have hd2_nhds : ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ (deriv (deriv f)) x :=
    Filter.mem_of_superset (hU_open.mem_nhds hxU) hd2_U
  set H : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (N + 1), R ^ j / (R + deriv (deriv f) x) ^ (j + 1)
  have hH_term_deriv : ∀ j ∈ Finset.range (N + 1),
      HasDerivAt (fun x ↦ R ^ j / (R + deriv (deriv f) x) ^ (j + 1))
        (-((j + 1 : ℕ) : ℝ) * b * R ^ j / d ^ (j + 2)) xStar := by
    intro j _
    have hbot1 : HasDerivAt (fun x ↦ R + deriv (deriv f) x) b xStar :=
      hf_diff3.hasDerivAt.const_add R
    have hbot : HasDerivAt (fun x ↦ (R + deriv (deriv f) x) ^ (j + 1))
        (((j + 1 : ℕ) : ℝ) * d ^ j * b) xStar := by
      convert hbot1.pow (j + 1) using 1
      simp only [Nat.add_sub_cancel]; rfl
    have hpow_ne : d ^ (j + 1) ≠ 0 := pow_ne_zero _ hden
    have hdiv := (hasDerivAt_const xStar (R ^ j)).div hbot hpow_ne
    convert hdiv using 1
    simp only [zero_mul, zero_sub]
    rw [pow_succ d (j + 1), pow_succ d j]
    field_simp [hden]
  have hH_deriv : HasDerivAt H
      (∑ j ∈ Finset.range (N + 1), -((j + 1 : ℕ) : ℝ) * b * R ^ j / d ^ (j + 2)) xStar := by
    convert HasDerivAt.sum
      (fun j (_ : j ∈ Finset.range (N + 1)) ↦ hH_term_deriv j ‹_›) using 1
    ext x
    exact (Finset.sum_apply x (Finset.range (N + 1))
      (fun j y ↦ R ^ j / (R + deriv (deriv f) y) ^ (j + 1))).symm
  have hprod_deriv : ∀ᶠ x in 𝓝 xStar,
      deriv (fun y ↦ deriv f y * H y) x =
        deriv (deriv f) x * H x + deriv f x * deriv H x := by
    have hcont2 : ContinuousAt (deriv (deriv f)) xStar := hf_diff3.continuousAt
    have hne_nhds : ∀ᶠ x in 𝓝 xStar, R + deriv (deriv f) x ≠ 0 :=
      (continuousAt_const.add hcont2).eventually_ne hden
    filter_upwards [hne_nhds, hd1_nhds, hd2_nhds] with x hne hd1 hd2
    have hH_x : DifferentiableAt ℝ H x := by
      have hs : DifferentiableAt ℝ
          (∑ j ∈ Finset.range (N + 1), fun y ↦ R ^ j / (R + deriv (deriv f) y) ^ (j + 1)) x :=
        DifferentiableAt.sum fun j _ ↦
          (differentiableAt_const _).div ((hd2.const_add R).pow _) (pow_ne_zero _ hne)
      convert hs using 1
      ext y
      exact (Finset.sum_apply y (Finset.range (N + 1))
        (fun j z ↦ R ^ j / (R + deriv (deriv f) z) ^ (j + 1))).symm
    change deriv (deriv f * H) x = deriv (deriv f) x * H x + deriv f x * deriv H x
    rw [deriv_mul hd1 hH_x]
  have heq_g0 : explicitGain f R N 0 = fun x ↦ deriv f x * H x := by
    ext x
    simpa [H] using explicitGain_eq_geom_sum f R N 0 x
  have h2nd_eq : deriv (deriv (explicitGain f R N 0)) xStar =
      deriv (fun x ↦ deriv (deriv f) x * H x + deriv f x * deriv H x) xStar := by
    rw [heq_g0]
    exact Filter.EventuallyEq.deriv_eq hprod_deriv
  have hH_val : H xStar = (1 - r ^ (N + 1)) / a :=
    geom_sum_value hf2 hden N
  have hr1 : r ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hden] at h
    apply hf2
    linarith
  have hH'_val : deriv H xStar =
      -(b / a ^ 2) * (1 - ((N + 2 : ℕ) : ℝ) * r ^ (N + 1) + ((N + 1 : ℕ) : ℝ) * r ^ (N + 2)) := by
    rw [hH_deriv.deriv]
    have hsum_r : (∑ j ∈ Finset.range (N + 1), -((j + 1 : ℕ) : ℝ) * b * R ^ j / d ^ (j + 2)) =
        -(b / d ^ 2) * ∑ j ∈ Finset.range (N + 1), ((j + 1 : ℕ) : ℝ) * r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [r, pow_add d j 2, div_eq_mul_inv, mul_inv]
      ring
    rw [hsum_r]
    have h1r : 1 - r = a / d := by
      simp only [r]
      field_simp [hden]
      ring
    have h1r_ne : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hr1.symm)
    have hsum_closed : ∑ j ∈ Finset.range (N + 1), ((j + 1 : ℕ) : ℝ) * r ^ j =
        (1 - ((N + 2 : ℕ) : ℝ) * r ^ (N + 1) + ((N + 1 : ℕ) : ℝ) * r ^ (N + 2)) / (1 - r) ^ 2 := by
      rw [eq_div_iff h1r_ne, mul_comm]
      exact geom_deriv_sum_identity N r
    rw [hsum_closed, h1r]
    field_simp [hf2, hden]
  have hd_prod1 : HasDerivAt (fun x ↦ deriv (deriv f) x * H x)
      (b * H xStar + a * deriv H xStar) xStar :=
    hf_diff3.hasDerivAt.mul hH_deriv.differentiableAt.hasDerivAt
  have hd_prod2 : HasDerivAt (fun x ↦ deriv f x * deriv H x)
      (a * deriv H xStar) xStar := by
    have hH'_cont : ContinuousAt (deriv H) xStar := by
      have hH'_eq : ∀ᶠ x in 𝓝 xStar, deriv H x =
          ∑ j ∈ Finset.range (N + 1),
            -((j + 1 : ℕ) : ℝ) * deriv (deriv (deriv f)) x * R ^ j /
              (R + deriv (deriv f) x) ^ (j + 2) := by
        have hcont2 : ContinuousAt (deriv (deriv f)) xStar := hf_diff3.continuousAt
        have hne_nhds : ∀ᶠ x in 𝓝 xStar, R + deriv (deriv f) x ≠ 0 :=
          (continuousAt_const.add hcont2).eventually_ne hden
        filter_upwards [hne_nhds, hd2_nhds] with x hne hd2
        have hsum_d : HasDerivAt H
            (∑ j ∈ Finset.range (N + 1),
              -((j + 1 : ℕ) : ℝ) * deriv (deriv (deriv f)) x * R ^ j /
                (R + deriv (deriv f) x) ^ (j + 2)) x := by
          convert HasDerivAt.sum
            (fun j (_ : j ∈ Finset.range (N + 1)) ↦
              show HasDerivAt (fun y ↦ R ^ j / (R + deriv (deriv f) y) ^ (j + 1))
                (-((j + 1 : ℕ) : ℝ) * deriv (deriv (deriv f)) x * R ^ j /
                  (R + deriv (deriv f) x) ^ (j + 2)) x from by
                have hbot : HasDerivAt (fun y ↦ (R + deriv (deriv f) y) ^ (j + 1))
                    (((j + 1 : ℕ) : ℝ) * (R + deriv (deriv f) x) ^ j *
                      deriv (deriv (deriv f)) x) x := by
                  convert (hd2.hasDerivAt.const_add R).pow (j + 1) using 1
                  simp only [Nat.add_sub_cancel]
                have hdiv := (hasDerivAt_const x (R ^ j)).div hbot (pow_ne_zero _ hne)
                convert hdiv using 1
                simp only [zero_mul, zero_sub]
                rw [pow_succ (R + deriv (deriv f) x) (j + 1),
                  pow_succ (R + deriv (deriv f) x) j]
                field_simp [hne]) using 1
          ext y
          exact (Finset.sum_apply y (Finset.range (N + 1))
            (fun j z ↦ R ^ j / (R + deriv (deriv f) z) ^ (j + 1))).symm
        exact hsum_d.deriv
      have hd2_cont : ContinuousAt (deriv (deriv f)) xStar := hf_diff3.continuousAt
      refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hH'_eq)
      have hsum_cont : ∀ k : ℕ, ContinuousAt
          (fun x ↦ ∑ j ∈ Finset.range k,
            -((j + 1 : ℕ) : ℝ) * deriv (deriv (deriv f)) x * R ^ j /
              (R + deriv (deriv f) x) ^ (j + 2)) xStar := by
        intro k
        induction k with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact continuousAt_const
        | succ k ih =>
          simp only [Finset.sum_range_succ]
          have hnum_c : ContinuousAt
              (fun x ↦ -((k + 1 : ℕ) : ℝ) * deriv (deriv (deriv f)) x * R ^ k) xStar :=
            ((continuousAt_const.mul hd3_cont).mul continuousAt_const)
          have hden_c : ContinuousAt (fun x ↦ (R + deriv (deriv f) x) ^ (k + 2)) xStar :=
            (continuousAt_const.add hd2_cont).pow (k + 2)
          exact ih.add (hnum_c.div hden_c (pow_ne_zero _ hden))
      exact hsum_cont (N + 1)
    rw [hasDerivAt_iff_tendsto_slope]
    have hsl1 := hasDerivAt_iff_tendsto_slope.mp hf_diff2.hasDerivAt
    have hsl_eq : slope (fun x ↦ deriv f x * deriv H x) xStar =
        fun x ↦ slope (deriv f) xStar x * deriv H x := by
      ext x
      simp only [slope_def_field, hcrit, zero_mul, sub_zero]
      ring
    rw [hsl_eq]
    exact hsl1.mul (hH'_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have hsum_prod : deriv (fun x ↦ deriv (deriv f) x * H x + deriv f x * deriv H x) xStar =
      (b * H xStar + a * deriv H xStar) + a * deriv H xStar :=
    (hd_prod1.add hd_prod2).deriv
  rw [h2nd_eq, hsum_prod, hH_val, hH'_val]
  have hr_pow1 : r ^ (N + 1) = R ^ (N + 1) / d ^ (N + 1) := div_pow R d (N + 1)
  have hr_pow2 : r ^ (N + 2) = R ^ (N + 2) / d ^ (N + 2) := div_pow R d (N + 2)
  rw [hr_pow1, hr_pow2]
  have hd_pow : d ^ (N + 2) ≠ 0 := pow_ne_zero _ hden
  have hd_pow1 : d ^ (N + 1) ≠ 0 := pow_ne_zero _ hden
  push_cast
  field_simp [hf2, hden, hd_pow, hd_pow1]
  simp only [d]
  rw [pow_succ (R + a) (N + 1), pow_succ R (N + 1)]
  ring

/-- Second derivative of $\phi(x) = x - \bar g_0(x)$ at a critical point $x_*$:
$\phi^{(2)}(x_*) = -\bar g_0^{(2)}(x_*)$. -/
theorem secondDeriv_fixedGainStep_at_crit {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar)
    (hcrit : deriv f xStar = 0)
    (hf2 : deriv (deriv f) xStar ≠ 0)
    {R : ℝ} (hden : R + deriv (deriv f) xStar ≠ 0) (N : ℕ) :
    deriv (deriv (fixedGainStep f R N)) xStar =
      -(deriv (deriv (deriv f)) xStar / deriv (deriv f) xStar) *
        ((((2 * N + 3 : ℕ) : ℝ) * deriv (deriv f) xStar + R) * R ^ (N + 1) -
          (R + deriv (deriv f) xStar) ^ (N + 2)) /
        (R + deriv (deriv f) xStar) ^ (N + 2) := by
  obtain ⟨U, hU_open, hxU, hd1_U, hd2_U, hd3_cont⟩ := contDiffAt_three_nbhd hf
  have hf_diff2 : DifferentiableAt ℝ (deriv f) xStar := hd1_U xStar hxU
  have hf_diff3 : DifferentiableAt ℝ (deriv (deriv f)) xStar := hd2_U xStar hxU
  have hcont2 : ContinuousAt (deriv (deriv f)) xStar := hf_diff3.continuousAt
  have hne_nhds : ∀ᶠ x in 𝓝 xStar, R + deriv (deriv f) x ≠ 0 :=
    (continuousAt_const.add hcont2).eventually_ne hden
  have hd1_nhds : ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ (deriv f) x :=
    Filter.mem_of_superset (hU_open.mem_nhds hxU) hd1_U
  have hd2_nhds : ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ (deriv (deriv f)) x :=
    Filter.mem_of_superset (hU_open.mem_nhds hxU) hd2_U
  set H : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (N + 1), R ^ j / (R + deriv (deriv f) x) ^ (j + 1)
  have hg_diff : ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ (explicitGain f R N 0) x := by
    filter_upwards [hne_nhds, hd1_nhds, hd2_nhds] with x hne hd1 hd2
    have heq : explicitGain f R N 0 = fun y ↦ deriv f y * H y := by
      ext y
      simpa [H] using explicitGain_eq_geom_sum f R N 0 y
    rw [heq]
    have hs : DifferentiableAt ℝ
        (∑ j ∈ Finset.range (N + 1), fun y ↦ R ^ j / (R + deriv (deriv f) y) ^ (j + 1)) x :=
      DifferentiableAt.sum fun j _ ↦
        (differentiableAt_const _).div ((hd2.const_add R).pow _) (pow_ne_zero _ hne)
    have hs' : DifferentiableAt ℝ H x := by
      convert hs using 1
      ext y
      exact (Finset.sum_apply y (Finset.range (N + 1))
        (fun j z ↦ R ^ j / (R + deriv (deriv f) z) ^ (j + 1))).symm
    exact hd1.mul hs'
  have h1 : ∀ᶠ x in 𝓝 xStar,
      deriv (fixedGainStep f R N) x = 1 - deriv (explicitGain f R N 0) x := by
    filter_upwards [hg_diff] with x hgx
    exact ((hasDerivAt_id x).sub hgx.hasDerivAt).deriv
  have h2 : deriv (deriv (fixedGainStep f R N)) xStar =
      -deriv (deriv (explicitGain f R N 0)) xStar := by
    rw [Filter.EventuallyEq.deriv_eq h1]
    have hg_diff2 : DifferentiableAt ℝ (deriv (explicitGain f R N 0)) xStar := by
      have hH_deriv : HasDerivAt H
          (∑ j ∈ Finset.range (N + 1),
            -((j + 1 : ℕ) : ℝ) * deriv (deriv (deriv f)) xStar * R ^ j /
              (R + deriv (deriv f) xStar) ^ (j + 2)) xStar := by
        convert HasDerivAt.sum
          (fun j (_ : j ∈ Finset.range (N + 1)) ↦
            show HasDerivAt (fun y ↦ R ^ j / (R + deriv (deriv f) y) ^ (j + 1))
              (-((j + 1 : ℕ) : ℝ) * deriv (deriv (deriv f)) xStar * R ^ j /
                (R + deriv (deriv f) xStar) ^ (j + 2)) xStar from by
              have hbot : HasDerivAt (fun y ↦ (R + deriv (deriv f) y) ^ (j + 1))
                  (((j + 1 : ℕ) : ℝ) * (R + deriv (deriv f) xStar) ^ j *
                    deriv (deriv (deriv f)) xStar) xStar := by
                convert (hf_diff3.hasDerivAt.const_add R).pow (j + 1) using 1
                simp only [Nat.add_sub_cancel]
              have hdiv := (hasDerivAt_const xStar (R ^ j)).div hbot (pow_ne_zero _ hden)
              convert hdiv using 1
              simp only [zero_mul, zero_sub]
              rw [pow_succ (R + deriv (deriv f) xStar) (j + 1),
                pow_succ (R + deriv (deriv f) xStar) j]
              field_simp [hden]) using 1
        ext y
        exact (Finset.sum_apply y (Finset.range (N + 1))
          (fun j z ↦ R ^ j / (R + deriv (deriv f) z) ^ (j + 1))).symm
      have hprod_deriv : ∀ᶠ x in 𝓝 xStar,
          deriv (explicitGain f R N 0) x =
            deriv (deriv f) x * H x + deriv f x * deriv H x := by
        filter_upwards [hne_nhds, hd1_nhds, hd2_nhds] with x hne hd1 hd2
        have heq : explicitGain f R N 0 = fun y ↦ deriv f y * H y := by
          ext y
          simpa [H] using explicitGain_eq_geom_sum f R N 0 y
        have hH_x : DifferentiableAt ℝ H x := by
          have hs : DifferentiableAt ℝ
              (∑ j ∈ Finset.range (N + 1), fun y ↦ R ^ j / (R + deriv (deriv f) y) ^ (j + 1)) x :=
            DifferentiableAt.sum fun j _ ↦
              (differentiableAt_const _).div ((hd2.const_add R).pow _) (pow_ne_zero _ hne)
          convert hs using 1
          ext y
          exact (Finset.sum_apply y (Finset.range (N + 1))
            (fun j z ↦ R ^ j / (R + deriv (deriv f) z) ^ (j + 1))).symm
        rw [heq]
        change deriv (deriv f * H) x = deriv (deriv f) x * H x + deriv f x * deriv H x
        rw [deriv_mul hd1 hH_x]
      have hd_prod1 : DifferentiableAt ℝ (fun x ↦ deriv (deriv f) x * H x) xStar :=
        (hf_diff3.hasDerivAt.mul hH_deriv.differentiableAt.hasDerivAt).differentiableAt
      have hd_prod2 : DifferentiableAt ℝ (fun x ↦ deriv f x * deriv H x) xStar := by
        have hH'_cont : ContinuousAt (deriv H) xStar := by
          have hH'_eq : ∀ᶠ x in 𝓝 xStar, deriv H x =
              ∑ j ∈ Finset.range (N + 1),
                -((j + 1 : ℕ) : ℝ) * deriv (deriv (deriv f)) x * R ^ j /
                  (R + deriv (deriv f) x) ^ (j + 2) := by
            filter_upwards [hne_nhds, hd2_nhds] with x hne hd2
            have hsum_d : HasDerivAt H
                (∑ j ∈ Finset.range (N + 1),
                  -((j + 1 : ℕ) : ℝ) * deriv (deriv (deriv f)) x * R ^ j /
                    (R + deriv (deriv f) x) ^ (j + 2)) x := by
              convert HasDerivAt.sum
                (fun j (_ : j ∈ Finset.range (N + 1)) ↦
                  show HasDerivAt (fun y ↦ R ^ j / (R + deriv (deriv f) y) ^ (j + 1))
                    (-((j + 1 : ℕ) : ℝ) * deriv (deriv (deriv f)) x * R ^ j /
                      (R + deriv (deriv f) x) ^ (j + 2)) x from by
                    have hbot : HasDerivAt (fun y ↦ (R + deriv (deriv f) y) ^ (j + 1))
                        (((j + 1 : ℕ) : ℝ) * (R + deriv (deriv f) x) ^ j *
                          deriv (deriv (deriv f)) x) x := by
                      convert (hd2.hasDerivAt.const_add R).pow (j + 1) using 1
                      simp only [Nat.add_sub_cancel]
                    have hdiv := (hasDerivAt_const x (R ^ j)).div hbot (pow_ne_zero _ hne)
                    convert hdiv using 1
                    simp only [zero_mul, zero_sub]
                    rw [pow_succ (R + deriv (deriv f) x) (j + 1),
                      pow_succ (R + deriv (deriv f) x) j]
                    field_simp [hne]) using 1
              ext y
              exact (Finset.sum_apply y (Finset.range (N + 1))
                (fun j z ↦ R ^ j / (R + deriv (deriv f) z) ^ (j + 1))).symm
            exact hsum_d.deriv
          refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hH'_eq)
          have hsum_cont : ∀ k : ℕ, ContinuousAt
              (fun x ↦ ∑ j ∈ Finset.range k,
                -((j + 1 : ℕ) : ℝ) * deriv (deriv (deriv f)) x * R ^ j /
                  (R + deriv (deriv f) x) ^ (j + 2)) xStar := by
            intro k
            induction k with
            | zero =>
              simp only [Finset.range_zero, Finset.sum_empty]
              exact continuousAt_const
            | succ k ih =>
              simp only [Finset.sum_range_succ]
              have hnum_c : ContinuousAt
                  (fun x ↦ -((k + 1 : ℕ) : ℝ) * deriv (deriv (deriv f)) x * R ^ k) xStar :=
                ((continuousAt_const.mul hd3_cont).mul continuousAt_const)
              have hden_c : ContinuousAt (fun x ↦ (R + deriv (deriv f) x) ^ (k + 2)) xStar :=
                (continuousAt_const.add hcont2).pow (k + 2)
              exact ih.add (hnum_c.div hden_c (pow_ne_zero _ hden))
          exact hsum_cont (N + 1)
        have hd_p2 : HasDerivAt (fun x ↦ deriv f x * deriv H x)
            (deriv (deriv f) xStar * deriv H xStar) xStar := by
          rw [hasDerivAt_iff_tendsto_slope]
          have hsl1 := hasDerivAt_iff_tendsto_slope.mp hf_diff2.hasDerivAt
          have hsl_eq : slope (fun x ↦ deriv f x * deriv H x) xStar =
              fun x ↦ slope (deriv f) xStar x * deriv H x := by
            ext x
            simp only [slope_def_field, hcrit, zero_mul, sub_zero]
            ring
          rw [hsl_eq]
          exact hsl1.mul (hH'_cont.tendsto.mono_left nhdsWithin_le_nhds)
        exact hd_p2.differentiableAt
      exact (hd_prod1.add hd_prod2).congr_of_eventuallyEq hprod_deriv
    have hsub_d : deriv (fun x ↦ 1 - deriv (explicitGain f R N 0) x) xStar =
        0 - deriv (deriv (explicitGain f R N 0)) xStar :=
      ((hasDerivAt_const xStar (1 : ℝ)).sub hg_diff2.hasDerivAt).deriv
    linarith
  rw [h2, secondDeriv_explicitGain_zero_at_crit hf hcrit hf2 hden N]
  ring

/-- Polynomial inequality (`main.tex:468`): for $R > 0$, $a > 0$, and $N \in \mathbb{N}$,
$|[(2N+3)a + R]R^{N+1} - (R + a)^{N+2}| < (R + a)^{N+2}$. -/
theorem abs_secondDeriv_numerator_lt {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (N : ℕ) :
    |(((2 * N + 3 : ℕ) : ℝ) * a + R) * R ^ (N + 1) - (R + a) ^ (N + 2)| < (R + a) ^ (N + 2) := by
  have hden : 0 < (R + a) ^ (N + 2) := pow_pos (add_pos hR ha) _
  have hpos1 : 0 < (((2 * N + 3 : ℕ) : ℝ) * a + R) * R ^ (N + 1) := by
    positivity
  have hbin : (R + a) ^ (N + 2) =
      ∑ k ∈ Finset.range (N + 3), R ^ k * a ^ (N + 2 - k) * ((N + 2).choose k : ℝ) :=
    add_pow R a (N + 2)
  have hmem1 : N + 1 ∈ Finset.range (N + 3) := Finset.mem_range.mpr (by omega)
  have hmem2 : N + 2 ∈ Finset.range (N + 3) := Finset.mem_range.mpr (by omega)
  have hne12 : N + 2 ≠ N + 1 := by omega
  have hsum_ge :
      R ^ (N + 1) * a ^ (N + 2 - (N + 1)) * ((N + 2).choose (N + 1) : ℝ) +
        R ^ (N + 2) * a ^ (N + 2 - (N + 2)) * ((N + 2).choose (N + 2) : ℝ) ≤
      ∑ k ∈ Finset.range (N + 3), R ^ k * a ^ (N + 2 - k) * ((N + 2).choose k : ℝ) := by
    rw [← Finset.add_sum_erase _ _ hmem1]
    have hmem2' : N + 2 ∈ (Finset.range (N + 3)).erase (N + 1) :=
      Finset.mem_erase.mpr ⟨hne12, hmem2⟩
    rw [← Finset.add_sum_erase _ _ hmem2']
    have hrest : 0 ≤ ∑ k ∈ ((Finset.range (N + 3)).erase (N + 1)).erase (N + 2),
        R ^ k * a ^ (N + 2 - k) * ((N + 2).choose k : ℝ) :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    linarith
  have hchoose1 : (N + 2).choose (N + 1) = N + 2 := by
    rw [← Nat.choose_symm (by omega : N + 1 ≤ N + 2)]
    simp
  have hchoose2 : (N + 2).choose (N + 2) = 1 := Nat.choose_self (N + 2)
  have hsub1 : N + 2 - (N + 1) = 1 := by omega
  have hsub2 : N + 2 - (N + 2) = 0 := by omega
  rw [hsub1, hsub2, hchoose1, hchoose2, ← hbin] at hsum_ge
  simp only [pow_one, pow_zero, mul_one, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hsum_ge
  have hupper : (((2 * N + 3 : ℕ) : ℝ) * a + R) * R ^ (N + 1) < 2 * (R + a) ^ (N + 2) := by
    push_cast
    have hRa : 0 < R ^ (N + 1) * a := mul_pos (pow_pos hR _) ha
    have hR2 : 0 < R ^ (N + 2) := pow_pos hR _
    have hRpow : R ^ (N + 2) = R ^ (N + 1) * R := pow_succ R (N + 1)
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [hRpow] at hsum_ge hR2
    have hstep : ((2 * (N : ℝ) + 3) * a + R) * R ^ (N + 1) <
        2 * (R ^ (N + 1) * a * ((N : ℝ) + 2) + R ^ (N + 1) * R) := by
      nlinarith
    linarith
  rw [abs_lt]
  constructor <;> linarith

/-- Remark 7 (`main.tex:469-473`): for $R > 0$ and $f^{(2)}(x_*) > 0$,
the second-order error coefficient satisfies $|\phi^{(2)}(x_*)| \le |f^{(3)}(x_*)/f^{(2)}(x_*)|$,
with strict inequality whenever $f^{(3)}(x_*) \neq 0$. -/
theorem abs_secondDeriv_fixedGainStep_le_newton {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar)
    (hcrit : deriv f xStar = 0)
    (hpos : 0 < deriv (deriv f) xStar)
    {R : ℝ} (hR : 0 < R) (N : ℕ) :
    |deriv (deriv (fixedGainStep f R N)) xStar| ≤
      |deriv (deriv (deriv f)) xStar / deriv (deriv f) xStar| := by
  have hden : R + deriv (deriv f) xStar ≠ 0 := (add_pos hR hpos).ne'
  rw [secondDeriv_fixedGainStep_at_crit hf hcrit hpos.ne' hden N]
  set num := (((2 * N + 3 : ℕ) : ℝ) * deriv (deriv f) xStar + R) * R ^ (N + 1) -
    (R + deriv (deriv f) xStar) ^ (N + 2)
  set den := (R + deriv (deriv f) xStar) ^ (N + 2)
  have hden_pos : 0 < den := pow_pos (add_pos hR hpos) _
  have hnum_lt : |num| < den := abs_secondDeriv_numerator_lt hR hpos N
  have hfrac_le : |num / den| ≤ 1 := by
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    exact hnum_lt.le
  calc
    |-(deriv (deriv (deriv f)) xStar / deriv (deriv f) xStar) * num / den|
      = |deriv (deriv (deriv f)) xStar / deriv (deriv f) xStar| * |num / den| := by
        rw [neg_mul, neg_div, abs_neg, mul_div_assoc, abs_mul]
    _ ≤ |deriv (deriv (deriv f)) xStar / deriv (deriv f) xStar| * 1 :=
        mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg _)
    _ = |deriv (deriv (deriv f)) xStar / deriv (deriv f) xStar| := mul_one _

/-- Strict second-derivative inequality in Remark 7 when $f^{(3)}(x_*) \neq 0$. -/
theorem abs_secondDeriv_fixedGainStep_lt_newton {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar)
    (hcrit : deriv f xStar = 0)
    (hpos : 0 < deriv (deriv f) xStar)
    (hf3 : deriv (deriv (deriv f)) xStar ≠ 0)
    {R : ℝ} (hR : 0 < R) (N : ℕ) :
    |deriv (deriv (fixedGainStep f R N)) xStar| <
      |deriv (deriv (deriv f)) xStar / deriv (deriv f) xStar| := by
  have hden : R + deriv (deriv f) xStar ≠ 0 := (add_pos hR hpos).ne'
  rw [secondDeriv_fixedGainStep_at_crit hf hcrit hpos.ne' hden N]
  set num := (((2 * N + 3 : ℕ) : ℝ) * deriv (deriv f) xStar + R) * R ^ (N + 1) -
    (R + deriv (deriv f) xStar) ^ (N + 2)
  set den := (R + deriv (deriv f) xStar) ^ (N + 2)
  have hden_pos : 0 < den := pow_pos (add_pos hR hpos) _
  have hnum_lt : |num| < den := abs_secondDeriv_numerator_lt hR hpos N
  have hfrac_lt : |num / den| < 1 := by
    rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
    exact hnum_lt
  have hratio_pos : 0 < |deriv (deriv (deriv f)) xStar / deriv (deriv f) xStar| :=
    abs_pos.mpr (div_ne_zero hf3 hpos.ne')
  calc
    |-(deriv (deriv (deriv f)) xStar / deriv (deriv f) xStar) * num / den|
      = |deriv (deriv (deriv f)) xStar / deriv (deriv f) xStar| * |num / den| := by
        rw [neg_mul, neg_div, abs_neg, mul_div_assoc, abs_mul]
    _ < |deriv (deriv (deriv f)) xStar / deriv (deriv f) xStar| * 1 :=
        mul_lt_mul_of_pos_left hfrac_lt hratio_pos
    _ = |deriv (deriv (deriv f)) xStar / deriv (deriv f) xStar| := mul_one _

end Papers.arxiv_2312_01334

end
