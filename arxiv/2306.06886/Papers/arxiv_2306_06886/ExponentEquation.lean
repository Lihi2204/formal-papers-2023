module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Brown-Sarre, Gerardo González Robert,
   Mumtaz Hussain, "Metrical properties of weighted products of consecutive L\"uroth digits",
   arXiv:2306.06886 (arXiv:2306.06886v1), https://arxiv.org/abs/2306.06886v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06886.LurothBasics

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Weight Exponent Function and Pressure Root Equations

This module develops the analytic theory of the two-weight exponent function $f_{t_0, t_1}$,
the finite and infinite Lüroth pressure series $g_n^{\mathbf{t}}(\rho; B)$ and
$g^{\mathbf{t}}(\rho; B)$, their unique positive roots $s_n(B)$ and $s_0(B)$, continuity and
monotonicity of $B \mapsto s_0(B)$, the single-weight coincidence regime, and the upper/lower
bound balance base $A$ and Cantor-set parameters $\alpha_0, \alpha_1$ from Brown-Sarre,
González Robert, and Hussain (`arXiv:2306.06886v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_06886.twoWeightExp`: the two-weight exponent function
  $f_{t_0, t_1}(s) = \frac{s^2}{t_0 t_1 \max\{s / t_1 + (1 - s) / t_0, s / t_0\}}$, together with
  its piecewise regimes, bounds, continuity, and strict monotonicity on $[0, \infty)$
  (`strictMonoOn_twoWeightExp`, `continuousOn_twoWeightExp`).
* `Papers.arxiv_2306_06886.genFinitePressure`, `Papers.arxiv_2306_06886.genInfinitePressure`,
  `Papers.arxiv_2306_06886.finitePressure`, `Papers.arxiv_2306_06886.infinitePressure`:
  finite pressure sums in $\mathbb{R}$ and infinite pressure series in $\mathbb{R}_{\ge 0}^\infty$,
  both for general positive strictly increasing continuous exponent functions $f$ and specialized
  to $f_{t_0, t_1}$.
* `Papers.arxiv_2306_06886.genTruncPressureRoot`, `Papers.arxiv_2306_06886.genInfPressureRoot`,
  `Papers.arxiv_2306_06886.truncPairDimRoot`, `Papers.arxiv_2306_06886.pairDimRoot`:
  unique positive roots $s_n(B, f)$, $s_0(B, f)$, $s_n(B)$, and $s_0(B)$, strict monotonicity in
  $n$, convergence $s_n \to s_0$ (`tendsto_genTruncPressureRoot`, `tendsto_truncPairDimRoot`),
  bounds $\frac{1}{2} < s_0(B) < 1$ (`half_lt_pairDimRoot_and_lt_one`), and continuity and strict
  antitonicity of $B \mapsto s_0(B)$ on $(1, \infty)$ (`continuousOn_pairDimRoot`,
  `strictAntiOn_pairDimRoot`).
* `Papers.arxiv_2306_06886.pairDimRoot_is_unique_single_solution`,
  `Papers.arxiv_2306_06886.balanceBase`,
  `Papers.arxiv_2306_06886.cantorBase_bounds_and_identities`:
  coincidence of $s_0(B)$ with the single-weight pressure root when
  $\frac{s_0(B)}{t_1} - \frac{2 s_0(B) - 1}{t_0} \le 0$, the balance base $A \in (1, B)$, and the
  fundamental-interval exponent identities for $\alpha_0 = A^{1 / t_0}$ and
  $\alpha_1 = (B / A)^{1 / t_1}$.

## Source correspondence

* Section 1 (`\label{TEO:03}`, lines 179–188): definition of $f_{t_0, t_1}$ (`twoWeightExp`) and
  pressure root characterization (`pairDimRoot`, `existsUnique_pairDimRoot`).
* Section 5.1 (`\label{Lemft0t1strictincre}`,
  lines 821–977): strict monotonicity of $f_{t_0, t_1}$ on $[0, \infty)$
  (`strictMonoOn_twoWeightExp`), pressure functions (`finitePressure`, `infinitePressure`,
  `genFinitePressure`, `genInfinitePressure`), root convergence (`tendsto_truncPairDimRoot`,
  `tendsto_genTruncPressureRoot`), and continuity of $s_0$ (`continuousOn_pairDimRoot`).
* Section 5.2 (`\label{LE:LEM:TEO:Aux:01}`, lines 1065–1135, 1183–1193,
  1567–1577): balance base $A$ (`balanceBase`, `one_lt_balanceBase_and_lt_B`,
  `max_one_balanceBase_rpow_div`), single-weight solution
  (`pairDimRoot_is_unique_single_solution`), and Cantor parameter identities
  (`cantorBase_bounds_and_identities`).

## Formalization Notes

* In Section 5.1 (`\label{Lemft0t1strictincre}`, line 830), the lemma statement omits the domain
  hypothesis $s \ge 0$ introduced at the start of its proof on line 833; on $\mathbb{R}$,
  $f_{1, 1}(-2) = 4 > 1 = f_{1, 1}(-1)$ (`not_strictMono_twoWeightExp_real`).
* In Section 5.1 (line 864), the display writes $B^{1 / t_1}$ for $B^{f_{t_0, t_1}(1)}$, whereas
  $f_{t_0, t_1}(1) = 1 / \max(t_0, t_1)$ (`twoWeightExp_one`), which differs when $t_0 > t_1$
  (e.g. $f_{2, 1}(1) = 1 / 2 \ne 1$, `twoWeightExp_two_one_one_ne`); since
  $1 / \max(t_0, t_1) > 0$, $g^{\mathbf{t}}(1; B) < 1$ and $\frac{1}{2} < s_0(B) < 1$ still hold.
* In Section 5.1 (unlabelled theorem, lines 966–976; cf. lines 887–891), unique positive
  solvability of $\sum_{d=2}^n d^{-s}(d - 1)^{-s} B^{-f(s)} = 1$ requires
  $n > B^{\inf_{s > 0} f(s)} + 1$ (and $n \ge 3$ for $s_n(B)$): at $n = 2$, $B = 2$,
  $f = \mathrm{id}$, every $s > 0$ gives $(1 / 4)^s < 1$
  (`no_pos_solution_genFinitePressure_two`, `no_pos_solution_finitePressure_two`).
* In Section 5.2 (line 1185), the Cantor-set parameter display writes
  $f_{t_0, t_1}(s) \log A = f_{t_0}(s) \log B$, transposing $\log A$ and $\log B$ relative to the
  balance equation $f_{t_0, t_1}(s) \log B = f_{t_0}(s) \log A$ on line 1078 (`balanceBase`),
  under which $1 < A < B$ and the identities of `\label{Lem511}` hold.
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Two-Weight Exponent Function $f_{t_0, t_1}$ -/

/-- The two-weight exponent function
$f_{t_0, t_1}(s) = \frac{s^2}{t_0 t_1 \max\{s / t_1 + (1 - s) / t_0, s / t_0\}}$. -/
noncomputable def twoWeightExp (t₀ t₁ s : ℝ) : ℝ :=
  s ^ 2 / (t₀ * t₁ * max (s / t₁ + (1 - s) / t₀) (s / t₀))

theorem twoWeightExp_def (t₀ t₁ s : ℝ) :
    twoWeightExp t₀ t₁ s = s ^ 2 / (t₀ * t₁ * max (s / t₁ + (1 - s) / t₀) (s / t₀)) := by rfl

@[simp, grind =] theorem twoWeightExp_zero (t₀ t₁ : ℝ) : twoWeightExp t₀ t₁ 0 = 0 := by
  simp [twoWeightExp_def]

/-- At $s = 1$ with $t_0, t_1 > 0$, one has $f_{t_0, t_1}(1) = 1 / \max(t_0, t_1)$. -/
@[simp, grind =] theorem twoWeightExp_one {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    twoWeightExp t₀ t₁ 1 = 1 / max t₀ t₁ := by
  rw [twoWeightExp_def, sub_self, zero_div, add_zero, mul_max_of_nonneg _ _ (by positivity)]
  have h1 : t₀ * t₁ * (1 / t₁) = t₀ := by field_simp
  have h2 : t₀ * t₁ * (1 / t₀) = t₁ := by field_simp
  rw [one_pow, h1, h2]

/-- When $0 < t_0 \le t_1$, one has $f_{t_0, t_1}(1) = 1 / t_1$. -/
theorem twoWeightExp_one_of_le {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hle : t₀ ≤ t₁) :
    twoWeightExp t₀ t₁ 1 = 1 / t₁ := by
  rw [twoWeightExp_one ht₀ ht₁, max_eq_right hle]

/-- Counterexample showing $f_{t_0, t_1}(1) \ne 1 / t_1$ when $t_0 = 2 > 1 = t_1$. -/
theorem twoWeightExp_two_one_one_ne : twoWeightExp 2 1 1 ≠ 1 / (1 : ℝ) := by
  rw [twoWeightExp_one (by norm_num) (by norm_num)]; norm_num

/-- Positivity of $\max\{s / t_1 + (1 - s) / t_0, s / t_0\}$ for $t_0, t_1, s > 0$. -/
theorem max_twoWeightExp_denom_pos {t₀ t₁ s : ℝ} (ht₀ : 0 < t₀) (_ht₁ : 0 < t₁) (hs : 0 < s) :
    0 < max (s / t₁ + (1 - s) / t₀) (s / t₀) :=
  lt_of_lt_of_le (div_pos hs ht₀) (le_max_right _ _)

private lemma mul_max_twoWeightExp_denom {t₀ t₁ s : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    t₀ * t₁ * max (s / t₁ + (1 - s) / t₀) (s / t₀) =
      max (t₀ * s + (1 - s) * t₁) (t₁ * s) := by
  rw [mul_max_of_nonneg _ _ (by positivity)]
  congr 1 <;> field_simp

/-- For $t_0, t_1 > 0$ and $s > 0$, the two-weight exponent $f_{t_0, t_1}(s)$ is strictly
positive. -/
theorem twoWeightExp_pos {t₀ t₁ s : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hs : 0 < s) :
    0 < twoWeightExp t₀ t₁ s := by
  rw [twoWeightExp_def]
  have hmax := max_twoWeightExp_denom_pos ht₀ ht₁ hs
  positivity

/-- For $t_0, t_1 > 0$ and $s \ge 0$, the two-weight exponent $f_{t_0, t_1}(s)$ is nonnegative. -/
theorem twoWeightExp_nonneg {t₀ t₁ s : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hs : 0 ≤ s) :
    0 ≤ twoWeightExp t₀ t₁ s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · exact (twoWeightExp_pos ht₀ ht₁ hs_pos).le

/-- Upper bound $f_{t_0, t_1}(s) \le s / t_1$ for $t_0, t_1 > 0$ and $s \ge 0$. -/
theorem twoWeightExp_le_div_right {t₀ t₁ s : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hs : 0 ≤ s) :
    twoWeightExp t₀ t₁ s ≤ s / t₁ := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · rw [twoWeightExp_def, mul_max_twoWeightExp_denom ht₀ ht₁]
    exact (div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) (le_max_right _ _)).trans_eq
      (by field_simp)

/-- Strict upper bound $f_{t_0, t_1}(s) < s / t_0$ for $t_0, t_1 > 0$ and $s \in (0, 1)$. -/
theorem twoWeightExp_lt_div_left {t₀ t₁ s : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    twoWeightExp t₀ t₁ s < s / t₀ := by
  rw [twoWeightExp_def, mul_max_twoWeightExp_denom ht₀ ht₁]
  have hlt : t₀ * s < max (t₀ * s + (1 - s) * t₁) (t₁ * s) :=
    lt_of_lt_of_le (by linarith [mul_pos (sub_pos.2 hs₁) ht₁]) (le_max_left _ _)
  exact (div_lt_div_of_pos_left (sq_pos_of_pos hs₀) (by positivity) hlt).trans_eq (by field_simp)

private lemma sub_twoWeightExp_branches {t₀ t₁ s : ℝ} :
    (s / t₁ + (1 - s) / t₀) - s / t₀ = s / t₁ - (2 * s - 1) / t₀ := by ring

/-- In the regime $s / t_1 - (2 s - 1) / t_0 \le 0$ with $s > 0$, one has
$f_{t_0, t_1}(s) = s / t_1$. -/
theorem twoWeightExp_eq_div_right_of_nonpos {t₀ t₁ s : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (hs : 0 < s) (h : s / t₁ - (2 * s - 1) / t₀ ≤ 0) :
    twoWeightExp t₀ t₁ s = s / t₁ := by
  have hle : s / t₁ + (1 - s) / t₀ ≤ s / t₀ := by
    linarith [sub_twoWeightExp_branches (t₀ := t₀) (t₁ := t₁) (s := s)]
  have hs_ne : s ≠ 0 := hs.ne'
  rw [twoWeightExp_def, max_eq_right hle]; field_simp

/-- In the regime $0 \le s / t_1 - (2 s - 1) / t_0$ with $s > 0$ and $t_0, t_1 > 0$, the linear
denominator $t_0 s + (1 - s) t_1$ is strictly positive. -/
theorem linear_denom_pos_of_sub_nonneg {t₀ t₁ s : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (hs : 0 < s) (h : 0 ≤ s / t₁ - (2 * s - 1) / t₀) :
    0 < t₀ * s + (1 - s) * t₁ := by
  have hle : s / t₀ ≤ s / t₁ + (1 - s) / t₀ := by
    linarith [sub_twoWeightExp_branches (t₀ := t₀) (t₁ := t₁) (s := s)]
  have hmul := mul_le_mul_of_nonneg_left hle (mul_pos ht₀ ht₁).le
  have hlhs : t₀ * t₁ * (s / t₀) = t₁ * s := by field_simp
  have hrhs : t₀ * t₁ * (s / t₁ + (1 - s) / t₀) = t₀ * s + (1 - s) * t₁ := by field_simp
  rw [hlhs, hrhs] at hmul
  exact lt_of_lt_of_le (by positivity) hmul

/-- In the regime $0 \le s / t_1 - (2 s - 1) / t_0$ with $s > 0$, one has
$f_{t_0, t_1}(s) = \frac{s^2}{t_0 s + (1 - s) t_1}$. -/
theorem twoWeightExp_eq_sq_div_of_nonneg {t₀ t₁ s : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (_hs : 0 < s) (h : 0 ≤ s / t₁ - (2 * s - 1) / t₀) :
    twoWeightExp t₀ t₁ s = s ^ 2 / (t₀ * s + (1 - s) * t₁) := by
  have hle : s / t₀ ≤ s / t₁ + (1 - s) / t₀ := by
    linarith [sub_twoWeightExp_branches (t₀ := t₀) (t₁ := t₁) (s := s)]
  rw [twoWeightExp_def, max_eq_left hle]
  congr 1; field_simp

/-- Strict monotonicity of $f_{t_0, t_1}$ on $[0, \infty)$ for $t_0, t_1 > 0$. -/
theorem strictMonoOn_twoWeightExp {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    StrictMonoOn (twoWeightExp t₀ t₁) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [Set.mem_Ici] at hs₁ hs₂
  rcases eq_or_lt_of_le hs₁ with rfl | hs₁_pos
  · simpa using twoWeightExp_pos ht₀ ht₁ hlt
  · have hs₂_pos : 0 < s₂ := hs₁_pos.trans hlt
    rw [twoWeightExp_def, twoWeightExp_def, mul_max_twoWeightExp_denom ht₀ ht₁,
      mul_max_twoWeightExp_denom ht₀ ht₁]
    let M₁ : ℝ := max (t₀ * s₁ + (1 - s₁) * t₁) (t₁ * s₁)
    let M₂ : ℝ := max (t₀ * s₂ + (1 - s₂) * t₁) (t₁ * s₂)
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hM₂_pos : 0 < M₂ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    rw [div_lt_div_iff₀ hM₁_pos hM₂_pos]
    rcases le_total (t₀ * s₂ + (1 - s₂) * t₁) (t₁ * s₂) with hcase | hcase
    · rw [show M₂ = t₁ * s₂ from max_eq_right hcase]
      have h2 : s₁ ^ 2 * (t₁ * s₂) < s₂ ^ 2 * (t₁ * s₁) := by
        have hdiff : s₂ ^ 2 * (t₁ * s₁) - s₁ ^ 2 * (t₁ * s₂) =
            t₁ * s₁ * s₂ * (s₂ - s₁) := by ring
        linarith [show 0 < t₁ * s₁ * s₂ * (s₂ - s₁) by positivity]
      exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg s₂))
    · rw [show M₂ = t₀ * s₂ + (1 - s₂) * t₁ from max_eq_left hcase]
      have hlin₂_pos : 0 < t₀ * s₂ + (1 - s₂) * t₁ := lt_of_lt_of_le (by positivity) hcase
      have h2 : s₁ ^ 2 * (t₀ * s₂ + (1 - s₂) * t₁) < s₂ ^ 2 * (t₀ * s₁ + (1 - s₁) * t₁) := by
        have hdiff : s₂ ^ 2 * (t₀ * s₁ + (1 - s₁) * t₁) -
            s₁ ^ 2 * (t₀ * s₂ + (1 - s₂) * t₁) =
            (s₂ - s₁) * (s₁ * (t₀ * s₂ + (1 - s₂) * t₁) + t₁ * s₂) := by ring
        linarith [mul_pos (sub_pos.2 hlt)
          (add_pos (mul_pos hs₁_pos hlin₂_pos) (mul_pos ht₁ hs₂_pos))]
      exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg s₂))

/-- Continuity of $f_{t_0, t_1}$ on $[0, \infty)$ for $t_0, t_1 > 0$. -/
theorem continuousOn_twoWeightExp {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    ContinuousOn (twoWeightExp t₀ t₁) (Set.Ici 0) := by
  intro s hs
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [ContinuousWithinAt, twoWeightExp_zero]
    have hcont : ContinuousWithinAt (fun x : ℝ ↦ x / t₁) (Set.Ici 0) 0 :=
      (continuousAt_id.div_const t₁).continuousWithinAt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hcont.tendsto)
      (eventually_nhdsWithin_of_forall fun x hx ↦ twoWeightExp_nonneg ht₀ ht₁ hx)
      (eventually_nhdsWithin_of_forall fun x hx ↦ twoWeightExp_le_div_right ht₀ ht₁ hx)
  · refine ContinuousAt.continuousWithinAt ((continuousAt_id.pow 2).div ?_ ?_)
    · exact continuousAt_const.mul
        (((continuousAt_id.div_const t₁).add
          ((continuousAt_const.sub continuousAt_id).div_const t₀)).max
          (continuousAt_id.div_const t₀))
    · exact (mul_pos (mul_pos ht₀ ht₁) (max_twoWeightExp_denom_pos ht₀ ht₁ hs_pos)).ne'

/-- Negative-argument benchmark showing that $f_{1, 1}(-2) = 4 > 1 = f_{1, 1}(-1)$, so $s \ge 0$ is
required for strict monotonicity of $f_{t_0, t_1}$. -/
theorem not_strictMono_twoWeightExp_real :
    twoWeightExp 1 1 (-2) = 4 ∧ twoWeightExp 1 1 (-1) = 1 ∧ ¬ StrictMono (twoWeightExp 1 1) := by
  have h2 : twoWeightExp 1 1 (-2) = 4 := by rw [twoWeightExp_def]; norm_num
  have h1 : twoWeightExp 1 1 (-1) = 1 := by rw [twoWeightExp_def]; norm_num
  exact ⟨h2, h1, fun hmono ↦ by linarith [hmono (by norm_num : (-2 : ℝ) < -1)]⟩

/-! ### 2. Finite & Infinite Pressure Functions and General Root Theory -/

/-- General finite pressure sum $\sum_{d=2}^n \frac{1}{d^\rho (d - 1)^\rho B^{f(\rho)}}$. -/
noncomputable def genFinitePressure (B : ℝ) (f : ℝ → ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 2 n, 1 / ((d : ℝ) ^ ρ * ((d : ℝ) - 1) ^ ρ * B ^ (f ρ))
theorem genFinitePressure_def (B : ℝ) (f : ℝ → ℝ) (n : ℕ) (ρ : ℝ) :
    genFinitePressure B f n ρ =
      ∑ d ∈ Finset.Icc 2 n, 1 / ((d : ℝ) ^ ρ * ((d : ℝ) - 1) ^ ρ * B ^ (f ρ)) := by rfl
@[simp, grind =] theorem genFinitePressure_zero (B : ℝ) (f : ℝ → ℝ) (ρ : ℝ) :
    genFinitePressure B f 0 ρ = 0 := by simp [genFinitePressure_def]
@[simp, grind =] theorem genFinitePressure_one (B : ℝ) (f : ℝ → ℝ) (ρ : ℝ) :
    genFinitePressure B f 1 ρ = 0 := by simp [genFinitePressure_def]

/-- General infinite pressure series
$\sum_{d=0}^\infty \mathrm{ofReal}\bigl(\frac{1}{(d + 2)^\rho (d + 1)^\rho B^{f(\rho)}}\bigr)$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def genInfinitePressure (B : ℝ) (f : ℝ → ℝ) (ρ : ℝ) : ℝ≥0∞ :=
  ∑' d : ℕ, ENNReal.ofReal (1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ)))
theorem genInfinitePressure_def (B : ℝ) (f : ℝ → ℝ) (ρ : ℝ) :
    genInfinitePressure B f ρ =
      ∑' d : ℕ,
        ENNReal.ofReal (1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ))) := by
  rfl

/-- Two-weight finite pressure function $g_n^{\mathbf{t}}(\rho; B)$. -/
noncomputable def finitePressure (t : Fin 2 → ℝ) (B : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  genFinitePressure B (twoWeightExp (t 0) (t 1)) n ρ
theorem finitePressure_def (t : Fin 2 → ℝ) (B : ℝ) (n : ℕ) (ρ : ℝ) :
    finitePressure t B n ρ = genFinitePressure B (twoWeightExp (t 0) (t 1)) n ρ := by rfl
@[simp, grind =] theorem finitePressure_zero (t : Fin 2 → ℝ) (B : ℝ) (ρ : ℝ) :
    finitePressure t B 0 ρ = 0 := by simp [finitePressure_def]
@[simp, grind =] theorem finitePressure_one (t : Fin 2 → ℝ) (B : ℝ) (ρ : ℝ) :
    finitePressure t B 1 ρ = 0 := by simp [finitePressure_def]

/-- Two-weight infinite pressure function $g^{\mathbf{t}}(\rho; B)$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def infinitePressure (t : Fin 2 → ℝ) (B : ℝ) (ρ : ℝ) : ℝ≥0∞ :=
  genInfinitePressure B (twoWeightExp (t 0) (t 1)) ρ
theorem infinitePressure_def (t : Fin 2 → ℝ) (B : ℝ) (ρ : ℝ) :
    infinitePressure t B ρ = genInfinitePressure B (twoWeightExp (t 0) (t 1)) ρ := by rfl

private lemma baseZetaTerm_pos (ρ : ℝ) (d : ℕ) :
    0 < (1 : ℝ) / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ)) := by
  have : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
  have : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  positivity

private lemma pressureTerm_pos {B : ℝ} (hB : 0 < B) (f : ℝ → ℝ) (ρ : ℝ) (d : ℕ) :
    0 < (1 : ℝ) / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ)) := by
  have : 0 < B ^ (f ρ) := Real.rpow_pos_of_pos hB (f ρ)
  have : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
  have : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  positivity

private lemma sum_Icc_two_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (g : ℕ → α) :
    ∑ d ∈ Finset.Icc 2 n, g d = ∑ d ∈ Finset.range (n - 1), g (d + 2) := by
  symm
  refine Finset.sum_nbij (· + 2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro d hd; rw [Finset.mem_range] at hd; rw [Finset.mem_Icc]; omega
  · intro d₁ _ d₂ _ h; dsimp at h; omega
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_Icc] at hd
    exact ⟨d - 2, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), by dsimp; omega⟩

private lemma genFinitePressure_eq_sum_range (B : ℝ) (f : ℝ → ℝ) (n : ℕ) (ρ : ℝ) :
    genFinitePressure B f n ρ =
      ∑ d ∈ Finset.range (n - 1),
        1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ)) := by
  rw [genFinitePressure_def, sum_Icc_two_eq_sum_range]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [show ((d + 2 : ℕ) : ℝ) - 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring]

private lemma ofReal_genFinitePressure_eq_sum_range {B : ℝ} (hB : 0 < B) (f : ℝ → ℝ)
    (n : ℕ) (ρ : ℝ) :
    ENNReal.ofReal (genFinitePressure B f n ρ) =
      ∑ d ∈ Finset.range (n - 1),
        ENNReal.ofReal (1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ))) := by
  rw [genFinitePressure_eq_sum_range,
    ENNReal.ofReal_sum_of_nonneg fun d _ ↦ (pressureTerm_pos hB f ρ d).le]

/-- For $0 < B$, the finite pressure sums converge in $\mathbb{R}_{\ge 0}^\infty$ to the infinite
pressure as $n \to \infty$. -/
theorem tendsto_ofReal_genFinitePressure {B : ℝ} (hB : 0 < B) (f : ℝ → ℝ) (ρ : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (genFinitePressure B f n ρ))
      Filter.atTop (𝓝 (genInfinitePressure B f ρ)) := by
  simp_rw [ofReal_genFinitePressure_eq_sum_range hB, genInfinitePressure_def]
  exact (ENNReal.tendsto_nat_tsum _).comp
    (Filter.tendsto_atTop_atTop.2 fun k ↦ ⟨k + 1, fun n hn ↦ by omega⟩)

/-- For $0 < B$ and $2 \le n$, `genFinitePressure` increases strictly with $n$. -/
theorem genFinitePressure_strictMono_nat {B : ℝ} (hB : 0 < B) (f : ℝ → ℝ)
    {m n : ℕ} (hn : 2 ≤ n) (hmn : m < n) (ρ : ℝ) :
    genFinitePressure B f m ρ < genFinitePressure B f n ρ := by
  have hpos : ∀ {d : ℕ}, 2 ≤ d → 0 < (1 : ℝ) / ((d : ℝ) ^ ρ * ((d : ℝ) - 1) ^ ρ * B ^ (f ρ)) := by
    intro d hd
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : 0 < (d : ℝ) - 1 := by linarith
    have : 0 < B ^ (f ρ) := Real.rpow_pos_of_pos hB (f ρ)
    positivity
  rw [genFinitePressure_def, genFinitePressure_def]
  exact Finset.sum_lt_sum_of_subset (Finset.Icc_subset_Icc_right hmn.le)
    (Finset.mem_Icc.2 ⟨hn, le_rfl⟩) (by simp [hmn.not_ge]) (hpos hn)
    fun _ hd _ ↦ (hpos (Finset.mem_Icc.1 hd).1).le

/-- For $0 < B$, every finite pressure sum is strictly smaller than the infinite pressure in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem ofReal_genFinitePressure_lt_genInfinitePressure {B : ℝ} (hB : 0 < B) (f : ℝ → ℝ)
    (n : ℕ) (ρ : ℝ) : ENNReal.ofReal (genFinitePressure B f n ρ) < genInfinitePressure B f ρ := by
  let N : ℕ := max n 2 + 1
  have hlt : genFinitePressure B f n ρ < genFinitePressure B f N ρ :=
    genFinitePressure_strictMono_nat hB f (by dsimp [N]; omega) (by dsimp [N]; omega) ρ
  have h0_le : 0 ≤ genFinitePressure B f n ρ := by
    rw [genFinitePressure_eq_sum_range]
    exact Finset.sum_nonneg fun d _ ↦ (pressureTerm_pos hB f ρ d).le
  refine ((ENNReal.ofReal_lt_ofReal_iff (h0_le.trans_lt hlt)).2 hlt).trans_le ?_
  rw [ofReal_genFinitePressure_eq_sum_range hB, genInfinitePressure_def]; exact sum_le_tsum _

/-- For $\rho \le 1 / 2$ and $0 < B$, the general infinite pressure diverges to $\top$. -/
theorem genInfinitePressure_eq_top_of_le_half {B : ℝ} (hB : 0 < B) (f : ℝ → ℝ)
    {ρ : ℝ} (hρ : ρ ≤ 1 / 2) : genInfinitePressure B f ρ = ⊤ := by
  by_contra hne
  rw [genInfinitePressure_def] at hne
  have hBne : B ^ (f ρ) ≠ 0 := (Real.rpow_pos_of_pos hB (f ρ)).ne'
  have hsum' : Summable (fun d : ℕ ↦
      1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ))) :=
    (ENNReal.summable_toReal hne).congr fun d ↦ ENNReal.toReal_ofReal (pressureTerm_pos hB f ρ d).le
  have hmul : Summable (fun d : ℕ ↦ 1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ))) :=
    (hsum'.mul_right (B ^ (f ρ))).congr fun _ ↦ by field_simp
  have hharm : Summable (fun d : ℕ ↦ 1 / ((d + 2 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun d ↦ ?_) hmul
    have hd2_ge1 : (1 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 2)
    have hd1_ge1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
    have hd1_le2 : ((d + 1 : ℕ) : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : d + 1 ≤ d + 2)
    have h1 := Real.rpow_le_rpow_of_exponent_le hd2_ge1 hρ
    have h2 := (Real.rpow_le_rpow_of_exponent_le hd1_ge1 hρ).trans
      (Real.rpow_le_rpow (by positivity) hd1_le2 (by norm_num))
    have hprod : ((d + 2 : ℕ) : ℝ) ^ ρ * ((d + 1 : ℕ) : ℝ) ^ ρ ≤ ((d + 2 : ℕ) : ℝ) :=
      (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
        (by rw [← Real.rpow_add (by positivity)]; norm_num)
    exact one_div_le_one_div_of_le (one_div_pos.1 (baseZetaTerm_pos ρ d)) hprod
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 hharm)

private lemma summable_baseZeta {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    Summable (fun d : ℕ ↦ 1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ))) := by
  have hp : Summable (fun d : ℕ ↦ 1 / ((d + 1 : ℕ) : ℝ) ^ (2 * ρ)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * ρ)) 1).2
      (Real.summable_one_div_nat_rpow.2 (by linarith))
  refine Summable.of_nonneg_of_le (fun d ↦ (baseZetaTerm_pos ρ d).le) (fun d ↦ ?_) hp
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hd1_le2 : ((d + 1 : ℕ) : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : d + 1 ≤ d + 2)
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [show (2 * ρ : ℝ) = ρ + ρ by ring, Real.rpow_add hd1_pos]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd1_pos.le hd1_le2 (by linarith))
    (by positivity)

private lemma baseZeta_pos {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    0 < ∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ)) :=
  (summable_baseZeta hρ).tsum_pos (fun d ↦ (baseZetaTerm_pos ρ d).le) 0 (baseZetaTerm_pos ρ 0)

/-- For $\rho > 1 / 2$ and $0 < B$, the real series defining `genInfinitePressure` is summable. -/
theorem summable_genInfinitePressureTerm {B : ℝ} (_hB : 0 < B) (f : ℝ → ℝ)
    {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    Summable (fun d : ℕ ↦
      1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ))) :=
  ((summable_baseZeta hρ).mul_right (1 / B ^ (f ρ))).congr fun _ ↦ by ring

/-- Bridge between `genInfinitePressure` in $\mathbb{R}_{\ge 0}^\infty$ and the real `tsum` on
$\rho > 1 / 2$. -/
theorem genInfinitePressure_eq_ofReal_tsum {B : ℝ} (hB : 0 < B) (f : ℝ → ℝ)
    {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    genInfinitePressure B f ρ = ENNReal.ofReal
      (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ))) := by
  rw [genInfinitePressure_def,
    ← ENNReal.ofReal_tsum_of_nonneg (fun d ↦ (pressureTerm_pos hB f ρ d).le)
      (summable_genInfinitePressureTerm hB f hρ)]

private lemma tsum_genInfinitePressureTerm_eq_div (B : ℝ) (f : ℝ → ℝ) (ρ : ℝ) :
    (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ))) =
      (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ))) / B ^ (f ρ) := by
  have hcongr : (fun d : ℕ ↦
      1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ))) =
      fun d : ℕ ↦ (1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ))) *
        (1 / B ^ (f ρ)) := funext fun _ ↦ by ring
  rw [hcongr, tsum_mul_right]; ring

/-- For $\rho > 1 / 2$ and $0 < B$, the general infinite pressure is finite. -/
theorem genInfinitePressure_lt_top_of_half_lt {B : ℝ} (hB : 0 < B) (f : ℝ → ℝ)
    {ρ : ℝ} (hρ : 1 / 2 < ρ) : genInfinitePressure B f ρ < ⊤ := by
  rw [genInfinitePressure_eq_ofReal_tsum hB f hρ]; exact ENNReal.ofReal_lt_top

private lemma hasSum_one_div_nat_add_two_mul_add_one :
    HasSum (fun d : ℕ ↦ (1 : ℝ) / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have hsum : ∀ N : ℕ,
      (∑ d ∈ Finset.range N, (1 : ℝ) / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) =
        1 - 1 / ((N + 1 : ℕ) : ℝ) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hd1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd2 : ((N + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      linarith [show (1 : ℝ) / (((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) =
        1 / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 1 + 1 : ℕ) : ℝ) by push_cast; field_simp; ring]
  simp_rw [hsum]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma tsum_one_div_nat_add_two_mul_add_one :
    (∑' d : ℕ, (1 : ℝ) / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))) = 1 :=
  hasSum_one_div_nat_add_two_mul_add_one.tsum_eq

private lemma genInfinitePressure_one_eq {B : ℝ} (hB : 0 < B) (f : ℝ → ℝ) :
    genInfinitePressure B f 1 = ENNReal.ofReal (1 / B ^ (f 1)) := by
  rw [genInfinitePressure_eq_ofReal_tsum hB f (by norm_num), tsum_genInfinitePressureTerm_eq_div]
  congr 2; simpa using tsum_one_div_nat_add_two_mul_add_one

private lemma tsum_baseZeta_le_two_rpow {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ))) ≤ (2 : ℝ) ^ (1 - ρ) := by
  have hsum1 := hasSum_one_div_nat_add_two_mul_add_one.summable
  refine ((summable_baseZeta (by linarith)).tsum_le_tsum (fun d ↦ ?_)
    (hsum1.mul_left ((2 : ℝ) ^ (1 - ρ)))).trans_eq
    (by rw [tsum_mul_left, tsum_one_div_nat_add_two_mul_add_one, mul_one])
  have hd2_ge2 : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 2)
  have hd1_ge1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
  have hpow2 : (2 : ℝ) ^ (ρ - 1) * ((d + 2 : ℕ) : ℝ) ≤ ((d + 2 : ℕ) : ℝ) ^ ρ := by
    calc
      (2 : ℝ) ^ (ρ - 1) * ((d + 2 : ℕ) : ℝ)
        ≤ ((d + 2 : ℕ) : ℝ) ^ (ρ - 1) * ((d + 2 : ℕ) : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by norm_num) hd2_ge2 (by linarith)) (by positivity)
      _ = ((d + 2 : ℕ) : ℝ) ^ ρ := by rw [← Real.rpow_add (by positivity)]; ring_nf
  have hpow1 : ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ ρ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hd1_ge1 hρ
  have hden : (2 : ℝ) ^ (ρ - 1) * (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) ≤
      ((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) := by
    simpa [mul_assoc] using mul_le_mul hpow2 hpow1 (by positivity) (by positivity)
  refine (one_div_le_one_div_of_le (by positivity) hden).trans_eq ?_
  rw [one_div, mul_inv, show (1 - ρ : ℝ) = -(ρ - 1) by ring, Real.rpow_neg (by norm_num)]; ring

/-- Continuity on $(1 / 2, \infty)$ of the real series defining `genInfinitePressure` when
$0 < B$ and $f$ is continuous on $(0, \infty)$. -/
theorem continuousOn_tsum_genInfinitePressureTerm {B : ℝ} (hB : 0 < B) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) :
    ContinuousOn (fun ρ : ℝ ↦ ∑' d : ℕ,
      1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ))) (Set.Ioi (1 / 2)) := by
  intro ρ₀ hρ₀
  rw [Set.mem_Ioi] at hρ₀
  let a : ℝ := (1 / 2 + ρ₀) / 2
  let b : ℝ := ρ₀ + 1
  have ha_half : 1 / 2 < a := by dsimp [a]; linarith
  have ha_lt : a < ρ₀ := by dsimp [a]; linarith
  have ha_pos : 0 < a := by linarith
  have hρ₀_lt_b : ρ₀ < b := by dsimp [b]; linarith
  have hBf_cont : ContinuousOn (fun x : ℝ ↦ B ^ (f x)) (Set.Icc a b) :=
    continuousOn_const.rpow (hf.mono fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1)
      fun _ _ ↦ Or.inl hB.ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_const.div hBf_cont fun x _ ↦ (Real.rpow_pos_of_pos hB (f x)).ne' :
      ContinuousOn (fun x : ℝ ↦ 1 / B ^ (f x)) (Set.Icc a b))
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, by linarith⟩)
  have hcont_Icc : ContinuousOn (fun ρ : ℝ ↦ ∑' d : ℕ,
      1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ))) (Set.Icc a b) := by
    refine continuousOn_tsum (u := fun d : ℕ ↦ M * (1 / ((d + 1 : ℕ) : ℝ) ^ (2 * a))) ?_ ?_ ?_
    · intro d
      exact continuousOn_const.div
        (((continuousOn_const.rpow continuousOn_id fun _ _ ↦ Or.inl (by positivity)).mul
          (continuousOn_const.rpow continuousOn_id fun _ _ ↦ Or.inl (by positivity))).mul hBf_cont)
        fun x _ ↦ (one_div_pos.1 (pressureTerm_pos hB f x d)).ne'
    · exact ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * a)) 1).2
        (Real.summable_one_div_nat_rpow.2 (by linarith))).mul_left M
    · intro d x hx
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have hd1_ge1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
      have hd1_le2 : ((d + 1 : ℕ) : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : d + 1 ≤ d + 2)
      rw [Real.norm_of_nonneg (pressureTerm_pos hB f x d).le]
      have hM_bound : 1 / B ^ (f x) ≤ M :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM x hx)
      have hbase_bound : 1 / (((d + 2 : ℕ) : ℝ) ^ x * (((d + 1 : ℕ) : ℝ) ^ x)) ≤
          1 / ((d + 1 : ℕ) : ℝ) ^ (2 * a) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [show (2 * a : ℝ) = a + a by ring, Real.rpow_add hd1_pos]
        exact mul_le_mul ((Real.rpow_le_rpow hd1_pos.le hd1_le2 ha_pos.le).trans
          (Real.rpow_le_rpow_of_exponent_le (hd1_ge1.trans hd1_le2) hx.1))
          (Real.rpow_le_rpow_of_exponent_le hd1_ge1 hx.1) (by positivity) (by positivity)
      simpa [div_mul_div_comm] using
        mul_le_mul hM_bound hbase_bound (baseZetaTerm_pos x d).le hM_nonneg
  exact (hcont_Icc.continuousAt (Icc_mem_nhds ha_lt hρ₀_lt_b)).continuousWithinAt

/-- Continuity of `genFinitePressure B f n` on $(0, \infty)$ when $0 < B$ and $f$ is continuous on
$(0, \infty)$. -/
theorem continuousOn_genFinitePressure {B : ℝ} (hB : 0 < B) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) (n : ℕ) :
    ContinuousOn (genFinitePressure B f n) (Set.Ioi 0) := by
  change ContinuousOn
    (fun ρ : ℝ ↦ ∑ d ∈ Finset.Icc 2 n, 1 / ((d : ℝ) ^ ρ * ((d : ℝ) - 1) ^ ρ * B ^ (f ρ)))
    (Set.Ioi 0)
  refine continuousOn_finsetSum _ fun d hd ↦ ?_
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hd).1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  exact continuousOn_const.div
    (((continuousOn_const.rpow continuousOn_id fun _ _ ↦ Or.inl hd_pos.ne').mul
      (continuousOn_const.rpow continuousOn_id fun _ _ ↦ Or.inl hd1_pos.ne')).mul
      (continuousOn_const.rpow hf fun _ _ ↦ Or.inl hB.ne'))
    fun ρ _ ↦ (mul_pos (mul_pos (Real.rpow_pos_of_pos hd_pos _) (Real.rpow_pos_of_pos hd1_pos _))
      (Real.rpow_pos_of_pos hB _)).ne'

/-- Continuity of `genInfinitePressure B f : ℝ → ℝ≥0∞` when $0 < B$ and $f$ is continuous on
$(0, \infty)$. -/
theorem continuous_genInfinitePressure {B : ℝ} (hB : 0 < B) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) : Continuous (genInfinitePressure B f) := by
  rw [continuous_iff_continuousAt]
  intro ρ₀
  rcases lt_trichotomy ρ₀ (1 / 2) with hlt | rfl | hgt
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (⊤ : ℝ≥0∞)) ρ₀).congr ?_
    filter_upwards [gt_mem_nhds hlt] with ρ hρ
    exact (genInfinitePressure_eq_top_of_le_half hB f hρ.le).symm
  · rw [ContinuousAt, genInfinitePressure_eq_top_of_le_half hB f le_rfl,
      ENNReal.tendsto_nhds_top_iff_nnreal]
    intro y
    have htend := tendsto_ofReal_genFinitePressure hB f (1 / 2)
    rw [genInfinitePressure_eq_top_of_le_half hB f le_rfl] at htend
    obtain ⟨N, hN⟩ :=
      (htend.eventually (lt_mem_nhds (ENNReal.coe_lt_top : (y : ℝ≥0∞) < ⊤))).exists
    have hcont_fin : ContinuousAt (fun ρ : ℝ ↦ ENNReal.ofReal (genFinitePressure B f N ρ))
        (1 / 2) := ENNReal.continuous_ofReal.continuousAt.comp
      ((continuousOn_genFinitePressure hB hf N).continuousAt (Ioi_mem_nhds (by norm_num)))
    filter_upwards [hcont_fin.eventually (lt_mem_nhds hN)] with ρ hρ
    rw [ofReal_genFinitePressure_eq_sum_range hB] at hρ
    exact hρ.trans_le (by rw [genInfinitePressure_def]; exact sum_le_tsum _)
  · refine (ENNReal.continuous_ofReal.continuousAt.comp
      ((continuousOn_tsum_genInfinitePressureTerm hB hf).continuousAt (Ioi_mem_nhds hgt))).congr ?_
    filter_upwards [lt_mem_nhds hgt] with ρ hρ
    exact (genInfinitePressure_eq_ofReal_tsum hB f hρ).symm

/-- Right-hand limit $\lim_{\rho \to (1/2)^+} g(\rho; B) = \top$. -/
theorem tendsto_genInfinitePressure_nhdsWithin_half {B : ℝ} (hB : 0 < B) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) :
    Filter.Tendsto (genInfinitePressure B f) (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (𝓝 ⊤) := by
  have h := ((continuous_genInfinitePressure hB hf).continuousAt (x := 1 / 2)).continuousWithinAt
    (s := Set.Ioi (1 / 2)).tendsto
  rwa [genInfinitePressure_eq_top_of_le_half hB f le_rfl] at h

/-- Limit $\lim_{\rho \to +\infty} g(\rho; B) = 0$ when $1 < B$ and $f > 0$ on $(0, \infty)$. -/
theorem tendsto_genInfinitePressure_atTop {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_pos : ∀ s > 0, 0 < f s) :
    Filter.Tendsto (genInfinitePressure B f) Filter.atTop (𝓝 0) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hreal : Filter.Tendsto (fun ρ : ℝ ↦ (2 : ℝ) ^ (1 - ρ)) Filter.atTop (𝓝 0) := by
    have hsub : Filter.Tendsto (fun ρ : ℝ ↦ ρ - 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Filter.tendsto_id
    refine (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hsub)).congr fun ρ ↦ ?_
    change ((2 : ℝ) ^ (ρ - 1))⁻¹ = (2 : ℝ) ^ (1 - ρ)
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hpow_enn : Filter.Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal ((2 : ℝ) ^ (1 - ρ)))
      Filter.atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_enn
    (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with ρ hρ
  rw [genInfinitePressure_eq_ofReal_tsum hB0 f (by linarith), tsum_genInfinitePressureTerm_eq_div]
  exact ENNReal.ofReal_le_ofReal ((div_le_self (tsum_nonneg fun d ↦ (baseZetaTerm_pos ρ d).le)
    (Real.one_lt_rpow hB (hf_pos ρ (by linarith))).le).trans (tsum_baseZeta_le_two_rpow hρ))

private lemma pressureSummand_strictAnti {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0)) {d : ℕ} (hd : 2 ≤ d) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hlt : ρ₁ < ρ₂) :
    1 / ((d : ℝ) ^ ρ₂ * ((d : ℝ) - 1) ^ ρ₂ * B ^ (f ρ₂)) <
      1 / ((d : ℝ) ^ ρ₁ * ((d : ℝ) - 1) ^ ρ₁ * B ^ (f ρ₁)) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (d : ℝ) ^ ρ₁ < (d : ℝ) ^ ρ₂ := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hlt
  have h2 : ((d : ℝ) - 1) ^ ρ₁ ≤ ((d : ℝ) - 1) ^ ρ₂ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hlt.le
  have h3 : B ^ (f ρ₁) < B ^ (f ρ₂) :=
    Real.rpow_lt_rpow_of_exponent_lt hB (hf hρ₁ (hρ₁.trans hlt) hlt)
  have hp2 : 0 < ((d : ℝ) - 1) ^ ρ₁ := Real.rpow_pos_of_pos (by linarith) ρ₁
  have hp3 : 0 < B ^ (f ρ₁) := Real.rpow_pos_of_pos hB0 (f ρ₁)
  have hq1 : 0 < (d : ℝ) ^ ρ₂ := Real.rpow_pos_of_pos (by linarith) ρ₂
  have hq2 : 0 < ((d : ℝ) - 1) ^ ρ₂ := Real.rpow_pos_of_pos (by linarith) ρ₂
  have h12 : (d : ℝ) ^ ρ₁ * ((d : ℝ) - 1) ^ ρ₁ < (d : ℝ) ^ ρ₂ * ((d : ℝ) - 1) ^ ρ₂ := by nlinarith
  have hq12 : 0 < (d : ℝ) ^ ρ₂ * ((d : ℝ) - 1) ^ ρ₂ := mul_pos hq1 hq2
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

/-- Strict antitonicity of `genFinitePressure B f n` on $(0, \infty)$ when $1 < B$, $2 \le n$, and
$f$ is strictly increasing on $(0, \infty)$. -/
theorem strictAntiOn_genFinitePressure {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0)) {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (genFinitePressure B f n) (Set.Ioi 0) := by
  intro ρ₁ hρ₁ _ _ hlt
  rw [genFinitePressure_def, genFinitePressure_def]
  exact Finset.sum_lt_sum_of_nonempty ⟨2, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩ fun d hd ↦
    pressureSummand_strictAnti hB hf (Finset.mem_Icc.1 hd).1 hρ₁ hlt

/-- Strict antitonicity of the real infinite pressure series on $(1 / 2, \infty)$. -/
theorem strictAntiOn_tsum_genInfinitePressureTerm {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0)) :
    StrictAntiOn (fun ρ : ℝ ↦ ∑' d : ℕ,
      1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ))) (Set.Ioi (1 / 2)) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hsum₁ := summable_genInfinitePressureTerm hB0 f hρ₁
  have hsum₂ := summable_genInfinitePressureTerm hB0 f hρ₂
  have hterm : ∀ d : ℕ,
      1 / (((d + 2 : ℕ) : ℝ) ^ ρ₂ * (((d + 1 : ℕ) : ℝ) ^ ρ₂) * B ^ (f ρ₂)) <
        1 / (((d + 2 : ℕ) : ℝ) ^ ρ₁ * (((d + 1 : ℕ) : ℝ) ^ ρ₁) * B ^ (f ρ₁)) := fun d ↦ by
    have h := pressureSummand_strictAnti hB hf (d := d + 2) (by omega)
      (by linarith [Set.mem_Ioi.1 hρ₁]) hlt
    rwa [show ((d + 2 : ℕ) : ℝ) - 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring] at h
  dsimp only; rw [hsum₂.tsum_eq_zero_add, hsum₁.tsum_eq_zero_add]
  linarith [hterm 0, (hsum₂.comp_injective Nat.succ_injective).tsum_le_tsum
    (fun d ↦ (hterm (d + 1)).le) (hsum₁.comp_injective Nat.succ_injective)]

/-- Strict antitonicity of `genInfinitePressure B f` on $(1 / 2, \infty)$. -/
theorem strictAntiOn_genInfinitePressure {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0)) :
    StrictAntiOn (genInfinitePressure B f) (Set.Ioi (1 / 2)) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hreal := strictAntiOn_tsum_genInfinitePressureTerm hB hf hρ₁ hρ₂ hlt
  dsimp only at hreal
  rw [genInfinitePressure_eq_ofReal_tsum hB0 f hρ₂, genInfinitePressure_eq_ofReal_tsum hB0 f hρ₁]
  exact (ENNReal.ofReal_lt_ofReal_iff
    ((tsum_nonneg fun d ↦ (pressureTerm_pos hB0 f ρ₂ d).le).trans_lt hreal)).2 hreal

/-- The root $s_0(B, f) = \inf\{\rho > 1 / 2 \mid g(\rho; B) \le 1\}$ of the general infinite
pressure equation. -/
noncomputable def genInfPressureRoot (B : ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {ρ : ℝ | 1 / 2 < ρ ∧ genInfinitePressure B f ρ ≤ 1}
theorem genInfPressureRoot_def (B : ℝ) (f : ℝ → ℝ) :
    genInfPressureRoot B f = sInf {ρ : ℝ | 1 / 2 < ρ ∧ genInfinitePressure B f ρ ≤ 1} := by rfl

/-- The truncated root $s_n(B, f) = \inf\{\rho > 0 \mid g_n(\rho; B) \le 1\}$ of the general finite
pressure equation. -/
noncomputable def genTruncPressureRoot (B : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  sInf {ρ : ℝ | 0 < ρ ∧ genFinitePressure B f n ρ ≤ 1}
theorem genTruncPressureRoot_def (B : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    genTruncPressureRoot B f n = sInf {ρ : ℝ | 0 < ρ ∧ genFinitePressure B f n ρ ≤ 1} := by rfl
@[simp, grind =] theorem genTruncPressureRoot_zero (B : ℝ) (f : ℝ → ℝ) :
    genTruncPressureRoot B f 0 = 0 := by
  have h : {ρ : ℝ | 0 < ρ ∧ genFinitePressure B f 0 ρ ≤ 1} = Set.Ioi 0 := by ext; simp
  rw [genTruncPressureRoot_def, h, csInf_Ioi]
@[simp, grind =] theorem genTruncPressureRoot_one (B : ℝ) (f : ℝ → ℝ) :
    genTruncPressureRoot B f 1 = 0 := by
  have h : {ρ : ℝ | 0 < ρ ∧ genFinitePressure B f 1 ρ ≤ 1} = Set.Ioi 0 := by ext; simp
  rw [genTruncPressureRoot_def, h, csInf_Ioi]

/-- Specification of `genInfPressureRoot B f`: it lies strictly between $1 / 2$ and $1$ and solves
`genInfinitePressure B f s = 1`. -/
theorem genInfPressureRoot_spec {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) :
    1 / 2 < genInfPressureRoot B f ∧ genInfPressureRoot B f < 1 ∧
      genInfinitePressure B f (genInfPressureRoot B f) = 1 := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  let G : ℝ → ℝ := fun ρ ↦
    ∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ ρ * (((d + 1 : ℕ) : ℝ) ^ ρ) * B ^ (f ρ))
  have hG1_lt : G 1 < 1 := by
    have h := genInfinitePressure_one_eq hB0 f
    rw [genInfinitePressure_eq_ofReal_tsum hB0 f (by norm_num)] at h
    have hto := congr_arg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun d ↦ (pressureTerm_pos hB0 f 1 d).le),
      ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto.trans_lt ((div_lt_one (by positivity)).2 (Real.one_lt_rpow hB (hf_pos 1 zero_lt_one)))
  obtain ⟨a, ha_gt, ha_Ioo⟩ :=
    (((tendsto_genInfinitePressure_nhdsWithin_half hB0 hf_cont).eventually
      (lt_mem_nhds ENNReal.one_lt_top)).and
      (Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have ha_G : 1 < G a := by
    rw [genInfinitePressure_eq_ofReal_tsum hB0 f ha_Ioo.1] at ha_gt
    by_contra hle; push Not at hle; exact (ENNReal.ofReal_le_one.2 hle).not_gt ha_gt
  obtain ⟨s₀, hs₀_Icc, hs₀_eq⟩ := intermediate_value_Icc' ha_Ioo.2.le
    ((continuousOn_tsum_genInfinitePressureTerm hB0 hf_cont).mono fun _ hx ↦
      lt_of_lt_of_le ha_Ioo.1 hx.1)
    ⟨hG1_lt.le, ha_G.le⟩
  have hs₀_half : 1 / 2 < s₀ := lt_of_lt_of_le ha_Ioo.1 hs₀_Icc.1
  have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀_Icc.2 fun h ↦ by subst h; linarith
  have hs₀_inf : genInfinitePressure B f s₀ = 1 := by
    dsimp only at hs₀_eq
    rw [genInfinitePressure_eq_ofReal_tsum hB0 f hs₀_half, hs₀_eq, ENNReal.ofReal_one]
  have hset : {ρ : ℝ | 1 / 2 < ρ ∧ genInfinitePressure B f ρ ≤ 1} = Set.Ici s₀ := by
    ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hρ_half, hρ_le⟩ ↦ ?_, fun hle ↦ ⟨lt_of_lt_of_le hs₀_half hle, ?_⟩⟩
    · by_contra hlt; push Not at hlt
      exact (strictAntiOn_genInfinitePressure hB hf_mono hρ_half hs₀_half hlt).not_ge
        (hs₀_inf ▸ hρ_le)
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hs₀_inf.le
      · exact ((strictAntiOn_genInfinitePressure hB hf_mono hs₀_half (hs₀_half.trans hlt)
          hlt).trans_eq hs₀_inf).le
  have hroot : genInfPressureRoot B f = s₀ := by rw [genInfPressureRoot_def, hset, csInf_Ici]
  exact ⟨hroot ▸ hs₀_half, hroot ▸ hs₀_lt1, hroot ▸ hs₀_inf⟩

/-- Real `tsum` form of `genInfPressureRoot_spec`. -/
theorem tsum_genInfPressureRoot_eq_one {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) :
    (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ (genInfPressureRoot B f) *
      (((d + 1 : ℕ) : ℝ) ^ (genInfPressureRoot B f)) *
        B ^ (f (genInfPressureRoot B f)))) = 1 := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  obtain ⟨hhalf, _, heq⟩ := genInfPressureRoot_spec hB hf_mono hf_cont hf_pos
  rw [genInfinitePressure_eq_ofReal_tsum hB0 f hhalf] at heq
  have hto := congr_arg ENNReal.toReal heq
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun d ↦ (pressureTerm_pos hB0 f _ d).le),
    ENNReal.toReal_one] at hto

/-- Any positive solution of `genInfinitePressure B f s = 1` equals `genInfPressureRoot B f`. -/
theorem genInfPressureRoot_eq_of_eq_one {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) {s : ℝ} (hs : genInfinitePressure B f s = 1) :
    s = genInfPressureRoot B f := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  obtain ⟨hhalf, _, hroot⟩ := genInfPressureRoot_spec hB hf_mono hf_cont hf_pos
  have hs_half : 1 / 2 < s := by
    by_contra hle; push Not at hle
    exact ENNReal.top_ne_one (genInfinitePressure_eq_top_of_le_half hB0 f hle ▸ hs)
  rcases lt_trichotomy s (genInfPressureRoot B f) with hlt | heq | hgt
  · have h := strictAntiOn_genInfinitePressure hB hf_mono hs_half hhalf hlt
    rw [hs, hroot] at h; exact (lt_irrefl 1 h).elim
  · exact heq
  · have h := strictAntiOn_genInfinitePressure hB hf_mono hhalf hs_half hgt
    rw [hs, hroot] at h; exact (lt_irrefl 1 h).elim

/-- Existence and uniqueness of a positive root of `genInfinitePressure B f s = 1`. -/
theorem existsUnique_genInfPressureRoot {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) : ∃! s : ℝ, 0 < s ∧ genInfinitePressure B f s = 1 := by
  obtain ⟨hhalf, _, hroot⟩ := genInfPressureRoot_spec hB hf_mono hf_cont hf_pos
  exact ⟨genInfPressureRoot B f, ⟨by linarith, hroot⟩, fun _ ⟨_, hs⟩ ↦
    genInfPressureRoot_eq_of_eq_one hB hf_mono hf_cont hf_pos hs⟩

/-- Comparison characterization: $s < s_0(B, f)$ iff $1 < g(s; B)$. -/
theorem lt_genInfPressureRoot_iff {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) {s : ℝ} :
    s < genInfPressureRoot B f ↔ 1 < genInfinitePressure B f s := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  obtain ⟨hhalf, _, hroot⟩ := genInfPressureRoot_spec hB hf_mono hf_cont hf_pos
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · rcases le_or_gt s (1 / 2) with hle | hs_half
    · rw [genInfinitePressure_eq_top_of_le_half hB0 f hle]; exact ENNReal.one_lt_top
    · rw [← hroot]; exact strictAntiOn_genInfinitePressure hB hf_mono hs_half hhalf hlt
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact (lt_irrefl _ (hroot ▸ hgt)).elim
    · exact (strictAntiOn_genInfinitePressure hB hf_mono hhalf (hhalf.trans hlt) hlt).not_gt
        (hroot ▸ hgt)

/-- Comparison characterization: $s_0(B, f) < s$ iff $g(s; B) < 1$. -/
theorem genInfPressureRoot_lt_iff {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) {s : ℝ} :
    genInfPressureRoot B f < s ↔ genInfinitePressure B f s < 1 := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  obtain ⟨hhalf, _, hroot⟩ := genInfPressureRoot_spec hB hf_mono hf_cont hf_pos
  refine ⟨fun hlt ↦ hroot ▸ strictAntiOn_genInfinitePressure hB hf_mono hhalf
    (hhalf.trans hlt) hlt, fun hlt ↦ ?_⟩
  have hs_half : 1 / 2 < s := by
    by_contra hle; push Not at hle
    exact not_top_lt (genInfinitePressure_eq_top_of_le_half hB0 f hle ▸ hlt)
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hgt
  · exact (lt_irrefl _ (hroot ▸ hlt)).elim
  · exact (strictAntiOn_genInfinitePressure hB hf_mono hs_half hhalf hgt).not_gt (hroot ▸ hlt)

private lemma bddBelow_image_Ioi {f : ℝ → ℝ} (hf_pos : ∀ s > 0, 0 < f s) :
    BddBelow (f '' Set.Ioi 0) :=
  ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (hf_pos s hs).le⟩

private lemma sInf_image_Ioi_nonneg {f : ℝ → ℝ} (hf_pos : ∀ s > 0, 0 < f s) :
    0 ≤ sInf (f '' Set.Ioi 0) :=
  le_csInf ⟨f 1, 1, zero_lt_one, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact (hf_pos s hs).le)

private lemma two_le_of_thresh_lt {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ} (hf_pos : ∀ s > 0, 0 < f s)
    {n : ℕ} (hn : B ^ (sInf (f '' Set.Ioi 0)) + 1 < (n : ℝ)) : 2 ≤ n := by
  have hB_ge1 : 1 ≤ B ^ (sInf (f '' Set.Ioi 0)) :=
    Real.one_le_rpow hB.le (sInf_image_Ioi_nonneg hf_pos)
  have h2 : 2 < n := by exact_mod_cast (show (2 : ℝ) < (n : ℝ) by linarith)
  omega

private lemma tendsto_nhdsWithin_zero_sInf {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) :
    Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (sInf (f '' Set.Ioi 0))) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ha.trans_le (csInf_le (bddBelow_image_Ioi hf_pos) ⟨x, hx, rfl⟩)
  · obtain ⟨_, ⟨δ, hδ, rfl⟩, hδ_lt⟩ :=
      exists_lt_of_csInf_lt (⟨f 1, 1, zero_lt_one, rfl⟩ : (f '' Set.Ioi 0).Nonempty) hb
    filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
    exact (hf_mono hx.1 hδ hx.2).trans hδ_lt

private lemma genFinitePressure_lt_limit_zero {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_pos : ∀ s > 0, 0 < f s) {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    genFinitePressure B f n ρ < ((n : ℝ) - 1) / B ^ (sInf (f '' Set.Ioi 0)) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  let L₀ : ℝ := sInf (f '' Set.Ioi 0)
  have hL₀_le : L₀ ≤ f ρ := csInf_le (bddBelow_image_Ioi hf_pos) ⟨ρ, hρ, rfl⟩
  have hsum_lt : genFinitePressure B f n ρ < ∑ _d ∈ Finset.Icc 2 n, (1 / B ^ L₀) := by
    rw [genFinitePressure_def]
    refine Finset.sum_lt_sum_of_nonempty ⟨2, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩ fun d hd ↦ ?_
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hd).1
    have h1 : 1 < (d : ℝ) ^ ρ := Real.one_lt_rpow (by linarith) hρ
    have h2 : 1 ≤ ((d : ℝ) - 1) ^ ρ := Real.one_le_rpow (by linarith) hρ.le
    have h3 : B ^ L₀ ≤ B ^ (f ρ) := Real.rpow_le_rpow_of_exponent_le hB.le hL₀_le
    have hB_pos : 0 < B ^ L₀ := Real.rpow_pos_of_pos hB0 L₀
    have h12 : 1 < (d : ℝ) ^ ρ * ((d : ℝ) - 1) ^ ρ := by nlinarith
    exact one_div_lt_one_div_of_lt hB_pos
      ((by simpa using mul_lt_mul_of_pos_right h12 hB_pos :
          B ^ L₀ < ((d : ℝ) ^ ρ * ((d : ℝ) - 1) ^ ρ) * B ^ L₀).trans_le
        (mul_le_mul_of_nonneg_left h3 (by positivity)))
  have hcard : (∑ _d ∈ Finset.Icc 2 n, (1 / B ^ L₀)) = ((n : ℝ) - 1) / B ^ L₀ := by
    rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 2 = n - 1 by omega, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  exact hsum_lt.trans_eq hcard

private lemma tendsto_genFinitePressure_nhdsWithin_zero {B : ℝ} (hB : 0 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_pos : ∀ s > 0, 0 < f s) {n : ℕ} (hn : 2 ≤ n) :
    Filter.Tendsto (genFinitePressure B f n) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (((n : ℝ) - 1) / B ^ (sInf (f '' Set.Ioi 0)))) := by
  let L₀ : ℝ := sInf (f '' Set.Ioi 0)
  have hfac : genFinitePressure B f n = fun ρ : ℝ ↦
      (∑ d ∈ Finset.Icc 2 n, 1 / ((d : ℝ) ^ ρ * ((d : ℝ) - 1) ^ ρ)) / B ^ (f ρ) := by
    ext ρ; rw [genFinitePressure_def, Finset.sum_div]; congr 1 with d; ring
  have hnum_cont : Continuous
      (fun ρ : ℝ ↦ ∑ d ∈ Finset.Icc 2 n, 1 / ((d : ℝ) ^ ρ * ((d : ℝ) - 1) ^ ρ)) := by
    refine continuous_finsetSum _ fun d hd ↦ ?_
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    exact continuous_const.div
      ((continuous_const.rpow continuous_id fun _ ↦ Or.inl hd_pos.ne').mul
        (continuous_const.rpow continuous_id fun _ ↦ Or.inl hd1_pos.ne'))
      fun ρ ↦ (mul_pos (Real.rpow_pos_of_pos hd_pos ρ) (Real.rpow_pos_of_pos hd1_pos ρ)).ne'
  have hnum0 : (∑ d ∈ Finset.Icc 2 n, 1 / ((d : ℝ) ^ (0 : ℝ) * ((d : ℝ) - 1) ^ (0 : ℝ))) =
      (n : ℝ) - 1 := by
    simp [Nat.card_Icc, show n + 1 - 2 = n - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n)]
  have hnum : Filter.Tendsto
      (fun ρ : ℝ ↦ ∑ d ∈ Finset.Icc 2 n, 1 / ((d : ℝ) ^ ρ * ((d : ℝ) - 1) ^ ρ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((n : ℝ) - 1)) := by
    have h := hnum_cont.continuousAt.continuousWithinAt.tendsto (s := Set.Ioi 0) (x := 0)
    rwa [hnum0] at h
  have hden : Filter.Tendsto (fun ρ : ℝ ↦ B ^ (f ρ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (B ^ L₀)) :=
    (continuousAt_const.rpow continuousAt_id (Or.inl hB.ne')).tendsto.comp
      (tendsto_nhdsWithin_zero_sInf hf_mono hf_pos)
  rw [hfac]; exact hnum.div hden (Real.rpow_pos_of_pos hB L₀).ne'

/-- Below the threshold $n \le B^{\inf_{s > 0} f(s)} + 1$, `genTruncPressureRoot B f n = 0` and no
positive root exists. -/
theorem genTruncPressureRoot_eq_zero_of_le {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_pos : ∀ s > 0, 0 < f s) {n : ℕ} (hn : (n : ℝ) ≤ B ^ (sInf (f '' Set.Ioi 0)) + 1) :
    genTruncPressureRoot B f n = 0 ∧ ¬ ∃ s : ℝ, 0 < s ∧ genFinitePressure B f n s = 1 := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n <;> simp
  · have hlt_all : ∀ s > 0, genFinitePressure B f n s < 1 := fun s hs ↦
      (genFinitePressure_lt_limit_zero hB hf_pos hn2 hs).trans_le
        ((div_le_one (Real.rpow_pos_of_pos hB0 _)).2 (by linarith))
    have hset : {ρ : ℝ | 0 < ρ ∧ genFinitePressure B f n ρ ≤ 1} = Set.Ioi 0 := by
      ext ρ; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hlt_all ρ h).le⟩⟩
    exact ⟨by rw [genTruncPressureRoot_def, hset, csInf_Ioi], fun ⟨s, hs, heq⟩ ↦
      (hlt_all s hs).ne heq⟩

/-- Above the threshold $B^{\inf_{s > 0} f(s)} + 1 < n$, `genTruncPressureRoot B f n` is strictly
positive, $< 1$, and solves `genFinitePressure B f n s = 1`. -/
theorem genTruncPressureRoot_spec {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) {n : ℕ} (hn : B ^ (sInf (f '' Set.Ioi 0)) + 1 < (n : ℝ)) :
    0 < genTruncPressureRoot B f n ∧ genTruncPressureRoot B f n < 1 ∧
      genFinitePressure B f n (genTruncPressureRoot B f n) = 1 := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  let L₀ : ℝ := sInf (f '' Set.Ioi 0)
  have hn2 : 2 ≤ n := two_le_of_thresh_lt hB hf_pos hn
  have hlim_gt1 : 1 < ((n : ℝ) - 1) / B ^ L₀ :=
    (one_lt_div (Real.rpow_pos_of_pos hB0 L₀)).2 (by linarith)
  obtain ⟨a, ha_gt, ha_Ioo⟩ :=
    (((tendsto_genFinitePressure_nhdsWithin_zero hB0 hf_mono hf_pos hn2).eventually
      (lt_mem_nhds hlim_gt1)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have h1_lt : genFinitePressure B f n 1 < 1 := by
    have hlt_inf := ofReal_genFinitePressure_lt_genInfinitePressure hB0 f n 1
    rw [genInfinitePressure_one_eq hB0 f] at hlt_inf
    have hlt_one : ENNReal.ofReal (genFinitePressure B f n 1) < 1 :=
      hlt_inf.trans (ENNReal.ofReal_lt_one.2 ((div_lt_one (by positivity)).2
        (Real.one_lt_rpow hB (hf_pos 1 zero_lt_one))))
    by_contra hge; push Not at hge; exact (ENNReal.one_le_ofReal.2 hge).not_gt hlt_one
  obtain ⟨sₙ, hsₙ_Icc, hsₙ_eq⟩ := intermediate_value_Icc' ha_Ioo.2.le
    ((continuousOn_genFinitePressure hB0 hf_cont n).mono fun _ hx ↦ lt_of_lt_of_le ha_Ioo.1 hx.1)
    ⟨h1_lt.le, ha_gt.le⟩
  have hsₙ_pos : 0 < sₙ := lt_of_lt_of_le ha_Ioo.1 hsₙ_Icc.1
  have hsₙ_lt1 : sₙ < 1 := lt_of_le_of_ne hsₙ_Icc.2 fun h ↦ by subst h; linarith
  have hset : {ρ : ℝ | 0 < ρ ∧ genFinitePressure B f n ρ ≤ 1} = Set.Ici sₙ := by
    ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hρ_pos, hρ_le⟩ ↦ ?_, fun hle ↦ ⟨lt_of_lt_of_le hsₙ_pos hle, ?_⟩⟩
    · by_contra hlt; push Not at hlt
      exact (strictAntiOn_genFinitePressure hB hf_mono hn2 hρ_pos hsₙ_pos hlt).not_ge
        (hsₙ_eq ▸ hρ_le)
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hsₙ_eq.le
      · exact ((strictAntiOn_genFinitePressure hB hf_mono hn2 hsₙ_pos (hsₙ_pos.trans hlt)
          hlt).trans_eq hsₙ_eq).le
  have hroot : genTruncPressureRoot B f n = sₙ := by rw [genTruncPressureRoot_def, hset, csInf_Ici]
  exact ⟨hroot ▸ hsₙ_pos, hroot ▸ hsₙ_lt1, hroot ▸ hsₙ_eq⟩

/-- Uniqueness of the positive root `genTruncPressureRoot B f n` above the threshold. -/
theorem genTruncPressureRoot_eq_of_eq_one {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) {n : ℕ} (hn : B ^ (sInf (f '' Set.Ioi 0)) + 1 < (n : ℝ))
    {s : ℝ} (hs_pos : 0 < s) (hs : genFinitePressure B f n s = 1) :
    s = genTruncPressureRoot B f n := by
  have hn2 : 2 ≤ n := two_le_of_thresh_lt hB hf_pos hn
  obtain ⟨hpos, _, hroot⟩ := genTruncPressureRoot_spec hB hf_mono hf_cont hf_pos hn
  rcases lt_trichotomy s (genTruncPressureRoot B f n) with hlt | heq | hgt
  · linarith [strictAntiOn_genFinitePressure hB hf_mono hn2 hs_pos hpos hlt]
  · exact heq
  · linarith [strictAntiOn_genFinitePressure hB hf_mono hn2 hpos hs_pos hgt]

/-- Existence and uniqueness of the positive root of `genFinitePressure B f n s = 1` when
$B^{\inf_{s > 0} f(s)} + 1 < n$. -/
theorem existsUnique_genTruncPressureRoot {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) {n : ℕ} (hn : B ^ (sInf (f '' Set.Ioi 0)) + 1 < (n : ℝ)) :
    ∃! s : ℝ, 0 < s ∧ genFinitePressure B f n s = 1 := by
  obtain ⟨hpos, _, hroot⟩ := genTruncPressureRoot_spec hB hf_mono hf_cont hf_pos hn
  exact ⟨genTruncPressureRoot B f n, ⟨hpos, hroot⟩, fun _ ⟨hs_pos, hs⟩ ↦
    genTruncPressureRoot_eq_of_eq_one hB hf_mono hf_cont hf_pos hn hs_pos hs⟩

/-- Every truncated pressure root is strictly bounded above by `genInfPressureRoot B f`. -/
theorem genTruncPressureRoot_lt_genInfPressureRoot {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) (n : ℕ) :
    genTruncPressureRoot B f n < genInfPressureRoot B f := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  obtain ⟨hhalf, _, _⟩ := genInfPressureRoot_spec hB hf_mono hf_cont hf_pos
  rcases le_or_gt (n : ℝ) (B ^ (sInf (f '' Set.Ioi 0)) + 1) with hle | hgt
  · rw [(genTruncPressureRoot_eq_zero_of_le hB hf_pos hle).1]; linarith
  · obtain ⟨_, _, hfin⟩ := genTruncPressureRoot_spec hB hf_mono hf_cont hf_pos hgt
    rw [lt_genInfPressureRoot_iff hB hf_mono hf_cont hf_pos]
    simpa [hfin] using
      ofReal_genFinitePressure_lt_genInfinitePressure hB0 f n (genTruncPressureRoot B f n)

/-- Strict monotonicity $s_m(B, f) < s_n(B, f) < s_0(B, f)$ for
$B^{\inf_{s > 0} f(s)} + 1 < m$ and $m < n$. -/
theorem genTruncPressureRoot_strictMono_and_lt {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) {m n : ℕ}
    (hm : B ^ (sInf (f '' Set.Ioi 0)) + 1 < (m : ℝ)) (hmn : m < n) :
    genTruncPressureRoot B f m < genTruncPressureRoot B f n ∧
      genTruncPressureRoot B f n < genInfPressureRoot B f := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hn : B ^ (sInf (f '' Set.Ioi 0)) + 1 < (n : ℝ) := hm.trans (by exact_mod_cast hmn)
  have hn2 : 2 ≤ n := two_le_of_thresh_lt hB hf_pos hn
  obtain ⟨hm_pos, _, hm_eq⟩ := genTruncPressureRoot_spec hB hf_mono hf_cont hf_pos hm
  obtain ⟨hn_pos, _, hn_eq⟩ := genTruncPressureRoot_spec hB hf_mono hf_cont hf_pos hn
  refine ⟨?_, genTruncPressureRoot_lt_genInfPressureRoot hB hf_mono hf_cont hf_pos n⟩
  have hval : 1 < genFinitePressure B f n (genTruncPressureRoot B f m) := by
    simpa [hm_eq] using genFinitePressure_strictMono_nat hB0 f hn2 hmn (genTruncPressureRoot B f m)
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · rw [← heq, hn_eq] at hval; exact lt_irrefl 1 hval
  · linarith [strictAntiOn_genFinitePressure hB hf_mono hn2 hn_pos hm_pos hlt]

/-- Convergence $\lim_{n \to \infty} s_n(B, f) = s_0(B, f)$ for every strictly increasing
continuous positive function $f$ on $(0, \infty)$ and $B > 1$. -/
theorem tendsto_genTruncPressureRoot {B : ℝ} (hB : 1 < B) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) :
    Filter.Tendsto (genTruncPressureRoot B f) Filter.atTop (𝓝 (genInfPressureRoot B f)) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  obtain ⟨hhalf, _, _⟩ := genInfPressureRoot_spec hB hf_mono hf_cont hf_pos
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun n ↦
    (genTruncPressureRoot_lt_genInfPressureRoot hB hf_mono hf_cont hf_pos n).trans hb⟩
  let a' : ℝ := max a (1 / 4)
  have ha'_pos : 0 < a' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hgt1 : 1 < genInfinitePressure B f a' :=
    (lt_genInfPressureRoot_iff hB hf_mono hf_cont hf_pos).1 (max_lt ha (by linarith))
  filter_upwards [(tendsto_ofReal_genFinitePressure hB0 f a').eventually (lt_mem_nhds hgt1),
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_gt_atTop
      (B ^ (sInf (f '' Set.Ioi 0)) + 1)), Filter.eventually_ge_atTop 2] with n hn_gt hn_thresh hn2
  have hfin_gt : 1 < genFinitePressure B f n a' := by
    by_contra hle; push Not at hle; exact (ENNReal.ofReal_le_one.2 hle).not_gt hn_gt
  obtain ⟨hsₙ_pos, _, hsₙ_eq⟩ := genTruncPressureRoot_spec hB hf_mono hf_cont hf_pos hn_thresh
  have ha'_lt_sn : a' < genTruncPressureRoot B f n := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hsₙ_eq; linarith
    · linarith [strictAntiOn_genFinitePressure hB hf_mono hn2 hsₙ_pos ha'_pos hlt]
  exact (le_max_left a (1 / 4)).trans_lt ha'_lt_sn

/-- Strict antitonicity of $B \mapsto s_0(B, f)$ on $(1, \infty)$. -/
theorem strictAntiOn_genInfPressureRoot {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) :
    StrictAntiOn (fun B : ℝ ↦ genInfPressureRoot B f) (Set.Ioi 1) := by
  intro B₁ hB₁ B₂ hB₂ hlt
  have hB₁0 : 0 < B₁ := zero_lt_one.trans hB₁
  have hB₂0 : 0 < B₂ := zero_lt_one.trans hB₂
  obtain ⟨hs₁_half, _, hs₁_eq⟩ := genInfPressureRoot_spec hB₁ hf_mono hf_cont hf_pos
  rw [genInfPressureRoot_lt_iff hB₂ hf_mono hf_cont hf_pos]
  let s₁ : ℝ := genInfPressureRoot B₁ f
  let Z : ℝ := ∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s₁ * (((d + 1 : ℕ) : ℝ) ^ s₁))
  have hZ_pos : 0 < Z := baseZeta_pos hs₁_half
  have hB₁_pos : 0 < B₁ ^ (f s₁) := Real.rpow_pos_of_pos hB₁0 (f s₁)
  rw [genInfinitePressure_eq_ofReal_tsum hB₂0 f hs₁_half, tsum_genInfinitePressureTerm_eq_div]
  rw [genInfinitePressure_eq_ofReal_tsum hB₁0 f hs₁_half, tsum_genInfinitePressureTerm_eq_div]
    at hs₁_eq
  have hZ_eq : Z / B₁ ^ (f s₁) = 1 := by
    have := congr_arg ENNReal.toReal hs₁_eq
    rwa [ENNReal.toReal_ofReal (div_pos hZ_pos hB₁_pos).le, ENNReal.toReal_one] at this
  exact ENNReal.ofReal_lt_one.2 ((div_lt_div_of_pos_left hZ_pos hB₁_pos
    (Real.rpow_lt_rpow hB₁0.le hlt (hf_pos s₁ (by linarith)))).trans_eq hZ_eq)

/-- Continuity of $B \mapsto s_0(B, f)$ on $(1, \infty)$. -/
theorem continuousOn_genInfPressureRoot {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ioi 0)) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ s > 0, 0 < f s) :
    ContinuousOn (fun B : ℝ ↦ genInfPressureRoot B f) (Set.Ioi 1) := by
  intro B₀ hB₀
  rw [Set.mem_Ioi] at hB₀
  have hB₀_pos : 0 < B₀ := zero_lt_one.trans hB₀
  have hcont_div : ∀ (Z c : ℝ), ContinuousAt (fun B : ℝ ↦ Z / B ^ c) B₀ := fun Z c ↦
    continuousAt_const.div (continuousAt_id.rpow continuousAt_const (Or.inl hB₀_pos.ne'))
      (Real.rpow_pos_of_pos hB₀_pos c).ne'
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_order]
  obtain ⟨hs₀_half, _, _⟩ := genInfPressureRoot_spec hB₀ hf_mono hf_cont hf_pos
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let s' : ℝ := (max a (1 / 2) + genInfPressureRoot B₀ f) / 2
    have hs'_half : 1 / 2 < s' := by dsimp [s']; linarith [le_max_right a (1 / 2)]
    have ha_lt_s' : a < s' := by dsimp [s']; linarith [le_max_left a (1 / 2), max_lt ha hs₀_half]
    have hgt1 : 1 < genInfinitePressure B₀ f s' :=
      (lt_genInfPressureRoot_iff hB₀ hf_mono hf_cont hf_pos).1
        (by dsimp [s']; linarith [max_lt ha hs₀_half])
    rw [genInfinitePressure_eq_ofReal_tsum hB₀_pos f hs'_half,
      tsum_genInfinitePressureTerm_eq_div] at hgt1
    have hdiv_gt1 : 1 < (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s' *
        (((d + 1 : ℕ) : ℝ) ^ s'))) / B₀ ^ (f s') := by
      by_contra hle; push Not at hle; exact (ENNReal.ofReal_le_one.2 hle).not_gt hgt1
    filter_upwards [lt_mem_nhds hB₀, (hcont_div _ _).eventually (lt_mem_nhds hdiv_gt1)]
      with B hB hdiv
    refine ha_lt_s'.trans ((lt_genInfPressureRoot_iff hB hf_mono hf_cont hf_pos).2 ?_)
    rw [genInfinitePressure_eq_ofReal_tsum (zero_lt_one.trans hB) f hs'_half,
      tsum_genInfinitePressureTerm_eq_div]
    exact ENNReal.one_lt_ofReal.2 hdiv
  · let s' : ℝ := (genInfPressureRoot B₀ f + b) / 2
    have hs₀_lt_s' : genInfPressureRoot B₀ f < s' := by dsimp [s']; linarith
    have hs'_lt_b : s' < b := by dsimp [s']; linarith
    have hs'_half : 1 / 2 < s' := hs₀_half.trans hs₀_lt_s'
    have hlt1 : genInfinitePressure B₀ f s' < 1 :=
      (genInfPressureRoot_lt_iff hB₀ hf_mono hf_cont hf_pos).1 hs₀_lt_s'
    rw [genInfinitePressure_eq_ofReal_tsum hB₀_pos f hs'_half,
      tsum_genInfinitePressureTerm_eq_div] at hlt1
    filter_upwards [lt_mem_nhds hB₀,
      (hcont_div _ _).eventually (gt_mem_nhds (ENNReal.ofReal_lt_one.1 hlt1))] with B hB hdiv
    refine ((genInfPressureRoot_lt_iff hB hf_mono hf_cont hf_pos).2 ?_).trans hs'_lt_b
    rw [genInfinitePressure_eq_ofReal_tsum (zero_lt_one.trans hB) f hs'_half,
      tsum_genInfinitePressureTerm_eq_div]
    exact ENNReal.ofReal_lt_one.2 hdiv

/-- Counterexample showing that for $B = 2 > 1$, $f = \mathrm{id}$, and $n = 2$, the finite
pressure equation `genFinitePressure 2 id 2 s = 1` has no positive solution $s > 0$. -/
theorem no_pos_solution_genFinitePressure_two :
    ¬ ∃ s : ℝ, 0 < s ∧ genFinitePressure 2 id 2 s = 1 :=
  (genTruncPressureRoot_eq_zero_of_le (by norm_num) (fun _ hs ↦ hs) (by simp; norm_num)).2

/-! ### 3. Specializations to $f_{t_0, t_1}$: $s_n(B)$ and $s_0(B)$ -/

/-- Truncated two-weight dimension root $s_n(B)$. -/
noncomputable def truncPairDimRoot (t : Fin 2 → ℝ) (B : ℝ) (n : ℕ) : ℝ :=
  genTruncPressureRoot B (twoWeightExp (t 0) (t 1)) n
theorem truncPairDimRoot_def (t : Fin 2 → ℝ) (B : ℝ) (n : ℕ) :
    truncPairDimRoot t B n = genTruncPressureRoot B (twoWeightExp (t 0) (t 1)) n := by rfl
@[simp, grind =] theorem truncPairDimRoot_zero (t : Fin 2 → ℝ) (B : ℝ) :
    truncPairDimRoot t B 0 = 0 := by simp [truncPairDimRoot_def]
@[simp, grind =] theorem truncPairDimRoot_one (t : Fin 2 → ℝ) (B : ℝ) :
    truncPairDimRoot t B 1 = 0 := by simp [truncPairDimRoot_def]

/-- Two-weight Hausdorff dimension root $s_0(B)$. -/
noncomputable def pairDimRoot (t : Fin 2 → ℝ) (B : ℝ) : ℝ :=
  genInfPressureRoot B (twoWeightExp (t 0) (t 1))
theorem pairDimRoot_def (t : Fin 2 → ℝ) (B : ℝ) :
    pairDimRoot t B = genInfPressureRoot B (twoWeightExp (t 0) (t 1)) := by rfl

private lemma twoWeightExp_strictMono_Ioi {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) :
    StrictMonoOn (twoWeightExp (t 0) (t 1)) (Set.Ioi 0) :=
  (strictMonoOn_twoWeightExp (ht 0) (ht 1)).mono Set.Ioi_subset_Ici_self

private lemma twoWeightExp_cont_Ioi {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) :
    ContinuousOn (twoWeightExp (t 0) (t 1)) (Set.Ioi 0) :=
  (continuousOn_twoWeightExp (ht 0) (ht 1)).mono Set.Ioi_subset_Ici_self

private lemma twoWeightExp_pos_Ioi {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) :
    ∀ s > 0, 0 < twoWeightExp (t 0) (t 1) s := fun _ hs ↦ twoWeightExp_pos (ht 0) (ht 1) hs

private lemma sInf_image_twoWeightExp_eq_zero {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    sInf (twoWeightExp t₀ t₁ '' Set.Ioi 0) = 0 := by
  have htend1 := tendsto_nhdsWithin_zero_sInf
    ((strictMonoOn_twoWeightExp ht₀ ht₁).mono Set.Ioi_subset_Ici_self)
    (fun _ hs ↦ twoWeightExp_pos ht₀ ht₁ hs)
  have hc : ContinuousWithinAt (twoWeightExp t₀ t₁) (Set.Ici 0) 0 :=
    continuousOn_twoWeightExp ht₀ ht₁ 0 le_rfl
  have htend2 : Filter.Tendsto (twoWeightExp t₀ t₁) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa using hc.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsGT_neBot 0
  exact tendsto_nhds_unique htend1 htend2

private lemma twoWeightExp_thresh_lt {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) (B : ℝ)
    {n : ℕ} (hn : 3 ≤ n) :
    B ^ (sInf (twoWeightExp (t 0) (t 1) '' Set.Ioi 0)) + 1 < (n : ℝ) := by
  rw [sInf_image_twoWeightExp_eq_zero (ht 0) (ht 1), Real.rpow_zero]
  have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- For $t_0, t_1 > 0$ and $B > 1$, one has $g^{\mathbf{t}}(1; B) < 1$. -/
theorem infinitePressure_one_lt_one {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B : ℝ} (hB : 1 < B) :
    infinitePressure t B 1 < 1 := by
  rw [infinitePressure_def, genInfinitePressure_one_eq (zero_lt_one.trans hB)]
  exact ENNReal.ofReal_lt_one.2 ((div_lt_one (by positivity)).2
    (Real.one_lt_rpow hB (twoWeightExp_pos (ht 0) (ht 1) zero_lt_one)))

/-- Bounds $\frac{1}{2} < s_0(B) < 1$ for $t_0, t_1 > 0$ and $B > 1$. -/
theorem half_lt_pairDimRoot_and_lt_one {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B : ℝ} (hB : 1 < B) :
    1 / 2 < pairDimRoot t B ∧ pairDimRoot t B < 1 := by
  obtain ⟨h1, h2, _⟩ := genInfPressureRoot_spec hB (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht)
  exact ⟨h1, h2⟩

/-- `pairDimRoot t B` solves `infinitePressure t B (pairDimRoot t B) = 1`. -/
theorem infinitePressure_pairDimRoot {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B : ℝ} (hB : 1 < B) :
    infinitePressure t B (pairDimRoot t B) = 1 :=
  (genInfPressureRoot_spec hB (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht)).2.2

/-- Real `tsum` equation solved by `pairDimRoot t B`. -/
theorem tsum_pairDimRoot_eq_one {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B : ℝ} (hB : 1 < B) :
    (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ (pairDimRoot t B) *
      (((d + 1 : ℕ) : ℝ) ^ (pairDimRoot t B)) *
        B ^ (twoWeightExp (t 0) (t 1) (pairDimRoot t B)))) = 1 :=
  tsum_genInfPressureRoot_eq_one hB (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht)

/-- Uniqueness of `pairDimRoot t B` in both $\mathbb{R}_{\ge 0}^\infty$ and real `tsum` forms. -/
theorem existsUnique_pairDimRoot {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B : ℝ} (hB : 1 < B) :
    (∃! s : ℝ, 0 < s ∧ infinitePressure t B s = 1) ∧
    (∃! s : ℝ, 1 / 2 < s ∧ (∑' d : ℕ, 1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s) *
      B ^ (twoWeightExp (t 0) (t 1) s))) = 1) := by
  refine ⟨existsUnique_genInfPressureRoot hB (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht), pairDimRoot t B,
    ⟨(half_lt_pairDimRoot_and_lt_one ht hB).1, tsum_pairDimRoot_eq_one ht hB⟩,
    fun s ⟨hs_half, hs_sum⟩ ↦ ?_⟩
  have hinf : genInfinitePressure B (twoWeightExp (t 0) (t 1)) s = 1 := by
    rw [genInfinitePressure_eq_ofReal_tsum (zero_lt_one.trans hB) _ hs_half, hs_sum,
      ENNReal.ofReal_one]
  exact genInfPressureRoot_eq_of_eq_one hB (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht) hinf

/-- Comparison characterization for `pairDimRoot`: $s < s_0(B) \iff 1 < g^{\mathbf{t}}(s; B)$. -/
theorem lt_pairDimRoot_iff {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B : ℝ} (hB : 1 < B) {s : ℝ} :
    s < pairDimRoot t B ↔ 1 < infinitePressure t B s :=
  lt_genInfPressureRoot_iff hB (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht)

/-- Comparison characterization for `pairDimRoot`: $s_0(B) < s \iff g^{\mathbf{t}}(s; B) < 1$. -/
theorem pairDimRoot_lt_iff {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B : ℝ} (hB : 1 < B) {s : ℝ} :
    pairDimRoot t B < s ↔ infinitePressure t B s < 1 :=
  genInfPressureRoot_lt_iff hB (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht)

/-- At $n = 2$, `finitePressure t B 2 s = 1` has no positive solution for $t_0, t_1 > 0$,
$B > 1$. -/
theorem no_pos_solution_finitePressure_two {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B) :
    truncPairDimRoot t B 2 = 0 ∧ ¬ ∃ s : ℝ, 0 < s ∧ finitePressure t B 2 s = 1 :=
  genTruncPressureRoot_eq_zero_of_le hB (twoWeightExp_pos_Ioi ht)
    (by rw [sInf_image_twoWeightExp_eq_zero (ht 0) (ht 1)]; norm_num)

/-- Positivity of `truncPairDimRoot t B n` for $n \ge 3$. -/
theorem truncPairDimRoot_pos {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B : ℝ} (hB : 1 < B)
    {n : ℕ} (hn : 3 ≤ n) : 0 < truncPairDimRoot t B n :=
  (genTruncPressureRoot_spec hB (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht) (twoWeightExp_thresh_lt ht B hn)).1

/-- `truncPairDimRoot t B n` solves `finitePressure t B n (truncPairDimRoot t B n) = 1` for
$n \ge 3$. -/
theorem finitePressure_truncPairDimRoot {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B : ℝ} (hB : 1 < B)
    {n : ℕ} (hn : 3 ≤ n) : finitePressure t B n (truncPairDimRoot t B n) = 1 :=
  (genTruncPressureRoot_spec hB (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht) (twoWeightExp_thresh_lt ht B hn)).2.2

/-- Unique positive solvability of `finitePressure t B n s = 1` for $n \ge 3$. -/
theorem existsUnique_truncPairDimRoot {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B : ℝ} (hB : 1 < B)
    {n : ℕ} (hn : 3 ≤ n) : ∃! s : ℝ, 0 < s ∧ finitePressure t B n s = 1 :=
  existsUnique_genTruncPressureRoot hB (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht) (twoWeightExp_thresh_lt ht B hn)

/-- Strict monotonicity $s_m(B) < s_n(B) < s_0(B)$ for $3 \le m < n$. -/
theorem truncPairDimRoot_strictMono_and_lt {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B) {m n : ℕ} (hm : 3 ≤ m) (hmn : m < n) :
    truncPairDimRoot t B m < truncPairDimRoot t B n ∧ truncPairDimRoot t B n < pairDimRoot t B :=
  genTruncPressureRoot_strictMono_and_lt hB (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht) (twoWeightExp_thresh_lt ht B hm) hmn

/-- Convergence $\lim_{n \to \infty} s_n(B) = s_0(B)$. -/
theorem tendsto_truncPairDimRoot {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) {B : ℝ} (hB : 1 < B) :
    Filter.Tendsto (truncPairDimRoot t B) Filter.atTop (𝓝 (pairDimRoot t B)) :=
  tendsto_genTruncPressureRoot hB (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht)

/-- Strict antitonicity of $B \mapsto s_0(B)$ on $(1, \infty)$. -/
theorem strictAntiOn_pairDimRoot {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) :
    StrictAntiOn (pairDimRoot t) (Set.Ioi 1) :=
  strictAntiOn_genInfPressureRoot (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht)

/-- Continuity of $B \mapsto s_0(B)$ on $(1, \infty)$. -/
theorem continuousOn_pairDimRoot {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i) :
    ContinuousOn (pairDimRoot t) (Set.Ioi 1) :=
  continuousOn_genInfPressureRoot (twoWeightExp_strictMono_Ioi ht)
    (twoWeightExp_cont_Ioi ht) (twoWeightExp_pos_Ioi ht)

/-! ### 4. Single-Weight Coincidence, Balance Base, and Cantor Parameters -/

private lemma singleWeightTerm_eq {B t₁ s : ℝ} (hB : 0 < B) (d : ℕ) :
    (1 / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * B ^ (1 / t₁))) ^ s =
      1 / (((d + 2 : ℕ) : ℝ) ^ s * (((d + 1 : ℕ) : ℝ) ^ s) * B ^ (s / t₁)) := by
  have hd2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
  have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hB1 : 0 < B ^ (1 / t₁) := Real.rpow_pos_of_pos hB (1 / t₁)
  rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (mul_pos hd2 hd1).le hB1.le,
    Real.mul_rpow hd2.le hd1.le, ← Real.rpow_mul hB.le, show 1 / t₁ * s = s / t₁ by ring, one_div]

/-- When $\frac{s_0(B)}{t_1} - \frac{2 s_0(B) - 1}{t_0} \le 0$, $s = s_0(B)$ is the unique positive
solution of $\sum_{d=2}^\infty \bigl(\frac{1}{d(d - 1) B^{1 / t_1}}\bigr)^s = 1$ (both in
$\mathbb{R}_{\ge 0}^\infty$ and in real `Summable ∧ tsum = 1` form). -/
theorem pairDimRoot_is_unique_single_solution {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B)
    (hcase : pairDimRoot t B / t 1 - (2 * pairDimRoot t B - 1) / t 0 ≤ 0) :
    (∑' d : ℕ, ENNReal.ofReal
      ((1 / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * B ^ (1 / t 1))) ^ (pairDimRoot t B))) = 1 ∧
    (∀ s : ℝ, 0 < s → (∑' d : ℕ, ENNReal.ofReal
      ((1 / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * B ^ (1 / t 1))) ^ s)) = 1 →
      s = pairDimRoot t B) ∧
    (∃! s : ℝ, 0 < s ∧
      Summable (fun d : ℕ ↦
        (1 / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * B ^ (1 / t 1))) ^ s) ∧
      (∑' d : ℕ, (1 / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * B ^ (1 / t 1))) ^ s) = 1) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  let f₁ : ℝ → ℝ := fun s ↦ s / t 1
  have hf₁_mono : StrictMonoOn f₁ (Set.Ioi 0) := fun _ _ _ _ hxy ↦
    div_lt_div_of_pos_right hxy (ht 1)
  have hf₁_cont : ContinuousOn f₁ (Set.Ioi 0) := continuousOn_id.div_const (t 1)
  have hf₁_pos : ∀ s > 0, 0 < f₁ s := fun s hs ↦ div_pos hs (ht 1)
  have hseries_eq : ∀ s : ℝ, (∑' d : ℕ, ENNReal.ofReal
      ((1 / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * B ^ (1 / t 1))) ^ s)) =
      genInfinitePressure B f₁ s := fun s ↦ by
    rw [genInfinitePressure_def]; congr 1 with d; rw [singleWeightTerm_eq hB0 d]
  have hs₀_half : 1 / 2 < pairDimRoot t B := (half_lt_pairDimRoot_and_lt_one ht hB).1
  have hs₀_pos : 0 < pairDimRoot t B := by linarith
  have hf_eq := twoWeightExp_eq_div_right_of_nonpos (ht 0) (ht 1) hs₀_pos hcase
  have hs₀_sol : genInfinitePressure B f₁ (pairDimRoot t B) = 1 := by
    have h := infinitePressure_pairDimRoot ht hB
    rw [infinitePressure_def, genInfinitePressure_def] at h
    simpa [genInfinitePressure_def, f₁, hf_eq] using h
  have hroot_eq : genInfPressureRoot B f₁ = pairDimRoot t B :=
    (genInfPressureRoot_eq_of_eq_one hB hf₁_mono hf₁_cont hf₁_pos hs₀_sol).symm
  refine ⟨by rw [hseries_eq, hs₀_sol], fun s _ hs ↦ ?_, pairDimRoot t B, ⟨hs₀_pos, ?_, ?_⟩,
    fun s ⟨_, hs_sum, hs_tsum⟩ ↦ ?_⟩
  · rw [hseries_eq] at hs
    exact (genInfPressureRoot_eq_of_eq_one hB hf₁_mono hf₁_cont hf₁_pos hs).trans hroot_eq
  · exact (summable_genInfinitePressureTerm hB0 f₁ hs₀_half).congr fun d ↦
      (singleWeightTerm_eq hB0 d).symm
  · have h := tsum_genInfPressureRoot_eq_one hB hf₁_mono hf₁_cont hf₁_pos
    rw [hroot_eq] at h; exact (tsum_congr fun d ↦ singleWeightTerm_eq hB0 d).trans h
  · have henn : (∑' d : ℕ, ENNReal.ofReal
        ((1 / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * B ^ (1 / t 1))) ^ s)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun d ↦ by
        rw [singleWeightTerm_eq hB0 d]; exact (pressureTerm_pos hB0 f₁ s d).le) hs_sum,
        hs_tsum, ENNReal.ofReal_one]
    rw [hseries_eq] at henn
    exact (genInfPressureRoot_eq_of_eq_one hB hf₁_mono hf₁_cont hf₁_pos henn).trans hroot_eq

/-- The balance base $A = B^{(t_0 / s) f_{t_0, t_1}(s)}$ solving
$\frac{s}{t_0} \log A = f_{t_0, t_1}(s) \log B$. -/
noncomputable def balanceBase (t : Fin 2 → ℝ) (B s : ℝ) : ℝ :=
  B ^ ((t 0 / s) * twoWeightExp (t 0) (t 1) s)
theorem balanceBase_def (t : Fin 2 → ℝ) (B s : ℝ) :
    balanceBase t B s = B ^ ((t 0 / s) * twoWeightExp (t 0) (t 1) s) := by rfl
@[simp, grind =] theorem balanceBase_one_left (t : Fin 2 → ℝ) (s : ℝ) :
    balanceBase t 1 s = 1 := by simp [balanceBase_def]

/-- For $t_0, t_1 > 0$, $B > 1$, and $s \in (1 / 2, 1)$, the balance base satisfies
$1 < A < B$. -/
theorem one_lt_balanceBase_and_lt_B {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B s : ℝ} (hB : 1 < B) (hs : s ∈ Set.Ioo (1 / 2) 1) :
    1 < balanceBase t B s ∧ balanceBase t B s < B := by
  rw [balanceBase_def]
  have hs_pos : 0 < s := by linarith [hs.1]
  have hexp_pos : 0 < (t 0 / s) * twoWeightExp (t 0) (t 1) s :=
    mul_pos (div_pos (ht 0) hs_pos) (twoWeightExp_pos (ht 0) (ht 1) hs_pos)
  have hexp_lt : (t 0 / s) * twoWeightExp (t 0) (t 1) s < 1 := by
    have ht0_ne : t 0 ≠ 0 := (ht 0).ne'
    have hs_ne : s ≠ 0 := hs_pos.ne'
    exact (mul_lt_mul_of_pos_left (twoWeightExp_lt_div_left (ht 0) (ht 1) hs_pos hs.2)
      (div_pos (ht 0) hs_pos)).trans_eq (by field_simp)
  exact ⟨Real.one_lt_rpow hB hexp_pos,
    (Real.rpow_lt_rpow_of_exponent_lt hB hexp_lt).trans_eq (Real.rpow_one B)⟩

/-- Power identity $A^{s / t_0} = B^{f_{t_0, t_1}(s)}$ for `balanceBase`. -/
theorem balanceBase_rpow_div {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B s : ℝ} (hB : 1 < B) (hs : s ∈ Set.Ioo (1 / 2) 1) :
    (balanceBase t B s) ^ (s / t 0) = B ^ (twoWeightExp (t 0) (t 1) s) := by
  have hs_pos : 0 < s := by linarith [hs.1]
  have ht0_ne : t 0 ≠ 0 := (ht 0).ne'
  have hs_ne : s ≠ 0 := hs_pos.ne'
  rw [balanceBase_def, ← Real.rpow_mul (zero_lt_one.trans hB).le]; congr 1; field_simp

/-- Upper-bound balance equation
$\frac{\max\{1, A^{(1 - s(2 - t_0 / t_1)) / t_0}\}}{B^{s / t_1}} = \frac{1}{B^{f_{t_0, t_1}(s)}}$
for $A = \mathrm{balanceBase}\, \mathbf{t}\, B\, s$. -/
theorem max_one_balanceBase_rpow_div {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B s : ℝ} (hB : 1 < B) (hs : s ∈ Set.Ioo (1 / 2) 1) :
    max 1 ((balanceBase t B s) ^ ((1 - s * (2 - t 0 / t 1)) / t 0)) / B ^ (s / t 1) =
      1 / B ^ (twoWeightExp (t 0) (t 1) s) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hs_pos : 0 < s := by linarith [hs.1]
  have ht0_ne : t 0 ≠ 0 := (ht 0).ne'
  have ht1_ne : t 1 ≠ 0 := (ht 1).ne'
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hA1 : 1 < balanceBase t B s := (one_lt_balanceBase_and_lt_B ht hB hs).1
  rw [show (1 - s * (2 - t 0 / t 1)) / t 0 = s / t 1 - (2 * s - 1) / t 0 by field_simp; ring]
  rcases le_total (s / t 1 - (2 * s - 1) / t 0) 0 with hcase | hcase
  · rw [max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos hA1.le hcase),
      twoWeightExp_eq_div_right_of_nonpos (ht 0) (ht 1) hs_pos hcase]
  · have hden_ne : t 0 * s + (1 - s) * t 1 ≠ 0 :=
      (linear_denom_pos_of_sub_nonneg (ht 0) (ht 1) hs_pos hcase).ne'
    rw [max_eq_right (Real.one_le_rpow hA1.le hcase), balanceBase_def, ← Real.rpow_mul hB0.le,
      ← Real.rpow_sub hB0, twoWeightExp_eq_sq_div_of_nonneg (ht 0) (ht 1) hs_pos hcase,
      one_div, ← Real.rpow_neg hB0.le]
    congr 1; field_simp; ring

/-- Cantor-set parameter bounds and fundamental-interval measure identities in the second
lower-bound regime $0 < \frac{s}{t_1} - \frac{2 s - 1}{t_0}$: for
$A = \mathrm{balanceBase}\, \mathbf{t}\, B\, s$, $\alpha_0 = A^{1 / t_0}$, and
$\alpha_1 = (B / A)^{1 / t_1}$, one has $1 < \alpha_0$, $1 < \alpha_1$,
$\frac{1}{\alpha_0} = \bigl(\frac{1}{\alpha_0 \alpha_1}\bigr)^s$, and
$\frac{1}{\alpha_0 \alpha_1} \le \bigl(\frac{1}{\alpha_0 \alpha_1^2}\bigr)^s$. -/
theorem cantorBase_bounds_and_identities {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B s : ℝ} (hB : 1 < B) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hcase : 0 < s / t 1 - (2 * s - 1) / t 0) :
    let A := balanceBase t B s
    let α₀ := A ^ (1 / t 0)
    let α₁ := (B / A) ^ (1 / t 1)
    1 < α₀ ∧ 1 < α₁ ∧ 1 / α₀ = (1 / (α₀ * α₁)) ^ s ∧
      1 / (α₀ * α₁) ≤ (1 / (α₀ * α₁ ^ 2)) ^ s := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hs_pos : 0 < s := by linarith [hs.1]
  have ht0_ne : t 0 ≠ 0 := (ht 0).ne'
  have ht1_ne : t 1 ≠ 0 := (ht 1).ne'
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let A : ℝ := balanceBase t B s
  let α₀ : ℝ := A ^ (1 / t 0)
  let α₁ : ℝ := (B / A) ^ (1 / t 1)
  obtain ⟨h1A, hAB⟩ := one_lt_balanceBase_and_lt_B ht hB hs
  have hα₀_gt1 : 1 < α₀ := Real.one_lt_rpow h1A (div_pos zero_lt_one (ht 0))
  have hα₁_gt1 : 1 < α₁ :=
    Real.one_lt_rpow ((one_lt_div (zero_lt_one.trans h1A)).2 hAB) (div_pos zero_lt_one (ht 1))
  let D : ℝ := t 0 * s + (1 - s) * t 1
  have hD_pos : 0 < D := linear_denom_pos_of_sub_nonneg (ht 0) (ht 1) hs_pos hcase.le
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hD_def : D = t 0 * s + (1 - s) * t 1 := rfl
  have hA_eq : A = B ^ (t 0 * s / D) := by
    change balanceBase t B s = B ^ (t 0 * s / D)
    rw [balanceBase_def, twoWeightExp_eq_sq_div_of_nonneg (ht 0) (ht 1) hs_pos hcase.le, ← hD_def]
    congr 1; field_simp
  have hα₀_eq : α₀ = B ^ (s / D) := by
    change A ^ (1 / t 0) = B ^ (s / D)
    rw [hA_eq, ← Real.rpow_mul hB0.le]; congr 1; field_simp
  have hα₁_eq : α₁ = B ^ ((1 - s) / D) := by
    change (B / A) ^ (1 / t 1) = B ^ ((1 - s) / D)
    rw [show B / A = B ^ (1 : ℝ) / B ^ (t 0 * s / D) by rw [Real.rpow_one, hA_eq],
      ← Real.rpow_sub hB0, ← Real.rpow_mul hB0.le]
    congr 1; field_simp; rw [hD_def]; ring
  have hprod1 : α₀ * α₁ = B ^ (1 / D) := by
    rw [hα₀_eq, hα₁_eq, ← Real.rpow_add hB0]; congr 1; field_simp; ring
  have hprod2 : α₀ * α₁ ^ 2 = B ^ ((2 - s) / D) := by
    rw [hα₀_eq, hα₁_eq, sq, ← Real.rpow_add hB0, ← Real.rpow_add hB0]; congr 1; field_simp; ring
  have hid1 : 1 / α₀ = (1 / (α₀ * α₁)) ^ s := by
    rw [hprod1, hα₀_eq]; simp only [one_div]
    rw [Real.inv_rpow (by positivity), ← Real.rpow_mul hB0.le]; congr 2; ring
  have hid2 : 1 / (α₀ * α₁) ≤ (1 / (α₀ * α₁ ^ 2)) ^ s := by
    rw [hprod1, hprod2]; simp only [one_div]
    rw [Real.inv_rpow (by positivity), ← Real.rpow_mul hB0.le]
    refine inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hB.le ?_)
    rw [show (2 - s) / D * s = (s * (2 - s)) / D by ring, ← one_div]
    exact (div_le_div_iff_of_pos_right hD_pos).2 (by nlinarith [sq_nonneg (1 - s)])
  exact ⟨hα₀_gt1, hα₁_gt1, hid1, hid2⟩

end Papers.arxiv_2306_06886
end
