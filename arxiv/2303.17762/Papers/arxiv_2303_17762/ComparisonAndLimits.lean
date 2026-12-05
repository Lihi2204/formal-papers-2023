module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vudtiwat Ngampruetikorn, David J. Schwab,
   "Generalized Information Bottleneck for Gaussian Variables", arXiv:2303.17762 (v1),
   https://arxiv.org/abs/2303.17762v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17762.Defs
public import Papers.arxiv_2303_17762.GaussianInformation
public import Papers.arxiv_2303_17762.RenyiEncoder
public import Papers.arxiv_2303_17762.RenyiBottleneck
public import Papers.arxiv_2303_17762.JeffreysBottleneck

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Generalized IB Frontier Comparison, SDPI, Shannon Gap Asymptotics, and Markov Chain Rule

This module formalizes the analytical claims of Figures 1–2 and Section 6 (*Discussion &
Conclusion*) of Ngampruetikorn and Schwab (`arXiv:2303.17762v1`) under standard Lean axioms:

1. **Data processing and Gaussian strong data processing inequalities (Figure 1a)**:
   mode-wise and multi-mode frontier inequalities $\Omega(T; Y) \le (1 - \lambda_{\min})
   \Omega(T; X) \le \Omega(T; X)$ across Shannon (`shannon_sdpi_mode`, `shannon_frontier_sdpi`),
   Jeffreys (`jeffreys_sdpi_mode`, `jeffreys_frontier_sdpi`), and Rényi orders
   $q \in (0, 1) \cup (1, 2]$ (`convexOn_renyiModeTY`, `renyi_sdpi_mode`, `renyi_frontier_sdpi`),
   plus vanishing below the shared critical threshold $\beta_c(\lambda_{\min}) =
   (1 - \lambda_{\min})^{-1}$ and monotonicity of `jeffreysOptWeight` (Figure 1b–c).
2. **Distinctness of optimal encoders at identical critical thresholds (Sections 4–6)**:
   strict separation between Jeffreys/Rényi ($q \in (0, 1) \cup (1, 2)$) optimal mode weights
   and Shannon optimal weights (`jeffreysOptWeight_lt_shannon`, `renyiModeGain_two`,
   `renyiOptWeight_lt_shannon_of_lt_one`, `shannon_lt_renyiOptWeight_of_gt_one`).
3. **Shannon information plane gap asymptotics (Figure 2, Section 6)**:
   vanishing of the Shannon optimality gap in both the low-information limit
   (`tendsto_shannonFrontier_jeffreys_low`) and the high-information limit
   (`tendsto_shannonFrontierTY_jeffreys_high`, `tendsto_shannonFrontierTY_renyi_high`).
4. **Markov chain rule (Section 6)**:
   for any noisy linear Gaussian Markov chain $T$--$X$--$Y$, Shannon information satisfies
   $I(T; X \mid Y) = I(T; X) - I(T; Y)$ (`shannon_markov_chain_rule`), whereas both Jeffreys
   information (`jeffreys_chain_rule_fails`) and Rényi $1/2$-information
   (`renyi_half_chain_rule_fails`) strictly violate the chain rule on explicit correlated
   Gaussian laws.
5. **Non-degenerate 2-mode witness**:
   `gaussianIB_twoMode_witness` instantiates all joint hypotheses of the Rényi and Jeffreys
   Gaussian IB theorems on an explicit positive-definite 2-mode covariance with distinct
   eigenvalues $\lambda_0 = 9/25$ and $\lambda_1 = 16/25$.

## Source correspondence

* `main.tex`:
  - `\label{fig:ib}` (Figure 1a–c): `shannon_sdpi_mode`, `jeffreys_sdpi_mode`,
    `renyi_sdpi_mode`, `shannon_frontier_sdpi`, `jeffreys_frontier_sdpi`,
    `renyi_frontier_sdpi`, `monotoneOn_jeffreysOptWeight`,
    `renyiFrontier_eq_zero_of_le_criticalBeta`.
  - `\label{fig:shannon}` (Figure 2) and Section 6 (lines 551–562):
    `jeffreysOptWeight_lt_shannon`, `renyiOptWeight_lt_shannon_of_lt_one`,
    `shannon_lt_renyiOptWeight_of_gt_one`, `tendsto_shannonFrontier_jeffreys_low`,
    `tendsto_shannonFrontierTY_jeffreys_high`, `tendsto_shannonFrontierTY_renyi_high`,
    `shannon_markov_chain_rule`, `jeffreys_chain_rule_fails`, `renyi_half_chain_rule_fails`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory Matrix MeasureTheory Real Set Topology
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2303_17762

/-! ### 1. Mode-wise information functions and Gaussian SDPI (Figure 1) -/

section ModeFunctionsAndSDPI

/-- Single-mode Shannon extracted information $\tfrac{1}{2}\ln(1 + u)$. -/
noncomputable def shannonModeTX (u : ℝ) : ℝ :=
  2⁻¹ * Real.log (1 + u)

/-- Definitional unfolding of `shannonModeTX`. -/
theorem shannonModeTX_def (u : ℝ) : shannonModeTX u = 2⁻¹ * Real.log (1 + u) := by rfl

/-- Single-mode Shannon relevant information $\tfrac{1}{2}\ln\frac{1 + u}{1 + \lambda u}$. -/
noncomputable def shannonModeTY (u lam : ℝ) : ℝ :=
  2⁻¹ * Real.log ((1 + u) / (1 + lam * u))

/-- Definitional unfolding of `shannonModeTY`. -/
theorem shannonModeTY_def (u lam : ℝ) :
    shannonModeTY u lam = 2⁻¹ * Real.log ((1 + u) / (1 + lam * u)) := by rfl

/-- Single-mode Jeffreys extracted information $\tfrac{1}{2} u$. -/
noncomputable def jeffreysModeTX (u : ℝ) : ℝ :=
  2⁻¹ * u

/-- Definitional unfolding of `jeffreysModeTX`. -/
theorem jeffreysModeTX_def (u : ℝ) : jeffreysModeTX u = 2⁻¹ * u := by rfl

/-- Single-mode Jeffreys relevant information
$\tfrac{1}{2}\bigl(\frac{1 + u}{1 + \lambda u} - 1\bigr)$. -/
noncomputable def jeffreysModeTY (u lam : ℝ) : ℝ :=
  2⁻¹ * ((1 + u) / (1 + lam * u) - 1)

/-- Definitional unfolding of `jeffreysModeTY`. -/
theorem jeffreysModeTY_def (u lam : ℝ) :
    jeffreysModeTY u lam = 2⁻¹ * ((1 + u) / (1 + lam * u) - 1) := by rfl

/-- Single-mode Rényi $q$-information extracted contribution
$\frac{-1}{2\bar{q}} \ln\frac{(1 + u)^q}{1 + (1 - \bar{q}^2) u}$. -/
noncomputable def renyiModeTX (q u : ℝ) : ℝ :=
  let qbar := 1 - q
  (-1 / (2 * qbar)) * Real.log (((1 + u) ^ q) / (1 + (1 - qbar ^ 2) * u))

/-- Definitional unfolding of `renyiModeTX`. -/
theorem renyiModeTX_def (q u : ℝ) :
    renyiModeTX q u =
      (-1 / (2 * (1 - q))) * Real.log (((1 + u) ^ q) / (1 + (1 - (1 - q) ^ 2) * u)) := by rfl

/-- Single-mode Rényi $q$-information relevant contribution
$\frac{-1}{2\bar{q}} \ln\frac{(1 + \lambda u)^{\bar{q}}(1 + u)^q}
{1 + (1 - \bar{q}^2(1 - \lambda)) u}$. -/
noncomputable def renyiModeTY (q u lam : ℝ) : ℝ :=
  let qbar := 1 - q
  (-1 / (2 * qbar)) *
    Real.log ((((1 + lam * u) ^ qbar) * ((1 + u) ^ q)) /
      (1 + (1 - qbar ^ 2 * (1 - lam)) * u))

/-- Definitional unfolding of `renyiModeTY`. -/
theorem renyiModeTY_def (q u lam : ℝ) :
    renyiModeTY q u lam =
      (-1 / (2 * (1 - q))) *
        Real.log ((((1 + lam * u) ^ (1 - q)) * ((1 + u) ^ q)) /
          (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u)) := by rfl

/-- Multi-mode Shannon extracted information $\sum_i \tfrac{1}{2} \ln(1 + u_i)$. -/
noncomputable def shannonFrontierTX {ιX : Type*} [Fintype ιX] (u : ιX → ℝ) : ℝ :=
  ∑ i : ιX, shannonModeTX (u i)

/-- Definitional unfolding of `shannonFrontierTX`. -/
theorem shannonFrontierTX_def {ιX : Type*} [Fintype ιX] (u : ιX → ℝ) :
    shannonFrontierTX u = ∑ i : ιX, shannonModeTX (u i) := by rfl

/-- Multi-mode Shannon relevant information
$\sum_i \tfrac{1}{2} \ln\frac{1 + u_i}{1 + \lambda_i u_i}$. -/
noncomputable def shannonFrontierTY {ιX : Type*} [Fintype ιX] (lam u : ιX → ℝ) : ℝ :=
  ∑ i : ιX, shannonModeTY (u i) (lam i)

/-- Definitional unfolding of `shannonFrontierTY`. -/
theorem shannonFrontierTY_def {ιX : Type*} [Fintype ιX] (lam u : ιX → ℝ) :
    shannonFrontierTY lam u = ∑ i : ιX, shannonModeTY (u i) (lam i) := by rfl

/-- Nonnegativity of single-mode Shannon extracted information for $u \ge 0$. -/
theorem shannonModeTX_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ shannonModeTX u := by
  rw [shannonModeTX_def]
  exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))

/-- **Mode-wise Shannon Gaussian strong data processing inequality** (Figure 1a):
$I(T_i; Y_i) \le (1 - \lambda_i) I(T_i; X_i)$ for $u \ge 0$ and $\lambda \in [0, 1]$. -/
theorem shannon_sdpi_mode {u lam : ℝ} (hu : 0 ≤ u) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    shannonModeTY u lam ≤ (1 - lam) * shannonModeTX u := by
  have h1u : 0 < 1 + u := by linarith
  have h1lu : 0 < 1 + lam * u := by nlinarith [hlam.1]
  have ham : (1 + u) ^ lam ≤ 1 + lam * u := by
    have h := Real.geom_mean_le_arith_mean2_weighted hlam.1 (sub_nonneg.mpr hlam.2) h1u.le
      zero_le_one (by ring)
    simpa [Real.one_rpow, mul_one] using h.trans_eq (by ring)
  have hlog : lam * Real.log (1 + u) ≤ Real.log (1 + lam * u) := by
    rw [← Real.log_rpow h1u]
    exact Real.log_le_log (Real.rpow_pos_of_pos h1u lam) ham
  rw [shannonModeTY_def, shannonModeTX_def, Real.log_div h1u.ne' h1lu.ne']
  linarith

/-- **Mode-wise Jeffreys Gaussian strong data processing inequality** (Figure 1a):
$J(T_i; Y_i) \le (1 - \lambda_i) J(T_i; X_i)$ for $u \ge 0$ and $\lambda \in [0, 1]$. -/
theorem jeffreys_sdpi_mode {u lam : ℝ} (hu : 0 ≤ u) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    jeffreysModeTY u lam ≤ (1 - lam) * jeffreysModeTX u := by
  have h1lu : 1 ≤ 1 + lam * u := by nlinarith [hlam.1]
  have h1lu_pos : 0 < 1 + lam * u := by linarith
  rw [jeffreysModeTY_def, jeffreysModeTX_def]
  have heq : (1 + u) / (1 + lam * u) - 1 = ((1 - lam) * u) / (1 + lam * u) := by
    rw [div_sub_one h1lu_pos.ne']; ring
  rw [heq]
  have hle : ((1 - lam) * u) / (1 + lam * u) ≤ (1 - lam) * u :=
    div_le_self (mul_nonneg (sub_nonneg.mpr hlam.2) hu) h1lu
  linarith

/-- Evaluation of `renyiModeTY` at $\lambda = 0$ recovers `renyiModeTX`. -/
theorem renyiModeTY_zero (q u : ℝ) : renyiModeTY q u 0 = renyiModeTX q u := by
  simp [renyiModeTY_def, renyiModeTX_def]

/-- Evaluation of `renyiModeTY` at $\lambda = 1$ vanishes for $u \ge 0$. -/
theorem renyiModeTY_one (q : ℝ) {u : ℝ} (hu : 0 ≤ u) : renyiModeTY q u 1 = 0 := by
  have h1u : 0 < 1 + u := by linarith
  rw [renyiModeTY_def]
  simp only [one_mul, sub_self, mul_zero, sub_zero]
  rw [← Real.rpow_add h1u, sub_add_cancel, Real.rpow_one, div_self h1u.ne', Real.log_one, mul_zero]

/-- **Convexity of single-mode Rényi relevant information in $\lambda \in [0, 1]$**:
for $q \in (0, 1) \cup (1, 2]$ and $u \ge 0$, $\lambda \mapsto I_q^{(i)}(u, \lambda)$ is convex
on $[0, 1]$. -/
theorem convexOn_renyiModeTY {q u : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) 2)
    (hu : 0 ≤ u) : ConvexOn ℝ (Set.Icc 0 1) (renyiModeTY q u) := by
  set qbar := 1 - q
  have hqb : qbar ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases hq with ⟨h0, h1⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hqb_ne : qbar ≠ 0 := by
    rcases hq with ⟨_, h1⟩ | ⟨h1, _⟩ <;> linarith
  have hqb2 : qbar ^ 2 ≤ 1 := by nlinarith [hqb.1, hqb.2]
  have h1u : 0 < 1 + u := by linarith
  have hpos_a : ∀ l ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + l * u := fun l hl ↦ by nlinarith [hl.1]
  have hpos_b : ∀ l ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + (1 - qbar ^ 2 * (1 - l)) * u := fun l hl ↦ by
    have h1l : 0 ≤ 1 - l := sub_nonneg.mpr hl.2
    have hge : l ≤ 1 - qbar ^ 2 * (1 - l) := by nlinarith [hl.1]
    nlinarith [hl.1]
  let f' : ℝ → ℝ := fun l ↦
    -(u / 2) * ((1 + l * u)⁻¹ - qbar * (1 + (1 - qbar ^ 2 * (1 - l)) * u)⁻¹)
  let f'' : ℝ → ℝ := fun l ↦
    (u ^ 2 / 2) * (((1 + l * u) ^ 2)⁻¹ -
      qbar ^ 3 * ((1 + (1 - qbar ^ 2 * (1 - l)) * u) ^ 2)⁻¹)
  have hderiv1 : ∀ l ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (renyiModeTY q u) (f' l) l := by
    intro l hl
    have ha : 0 < 1 + l * u := hpos_a l hl
    have hb : 0 < 1 + (1 - qbar ^ 2 * (1 - l)) * u := hpos_b l hl
    have hev : renyiModeTY q u =ᶠ[𝓝 l] fun x : ℝ ↦
        (-1 / (2 * qbar)) * (qbar * Real.log (1 + x * u) + q * Real.log (1 + u) -
          Real.log (1 + (1 - qbar ^ 2 * (1 - x)) * u)) := by
      have ha_ev : ∀ᶠ x : ℝ in 𝓝 l, 0 < 1 + x * u :=
        (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
          (Ioi_mem_nhds ha)
      have hb_ev : ∀ᶠ x : ℝ in 𝓝 l, 0 < 1 + (1 - qbar ^ 2 * (1 - x)) * u :=
        (continuous_const.add ((continuous_const.sub
          (continuous_const.mul (continuous_const.sub continuous_id))).mul
          continuous_const)).continuousAt.eventually (Ioi_mem_nhds hb)
      filter_upwards [ha_ev, hb_ev] with x hax hbx
      rw [renyiModeTY_def]
      rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos hax _) (Real.rpow_pos_of_pos h1u _)).ne'
          hbx.ne',
        Real.log_mul (Real.rpow_pos_of_pos hax _).ne' (Real.rpow_pos_of_pos h1u _).ne',
        Real.log_rpow hax, Real.log_rpow h1u]
    have hd_a : HasDerivAt (fun x : ℝ ↦ 1 + x * u) u l :=
      (((hasDerivAt_id l).mul_const u).const_add 1).congr_deriv (one_mul u)
    have hd_log_a : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x * u)) (u / (1 + l * u)) l :=
      hd_a.log ha.ne'
    have hd_b : HasDerivAt (fun x : ℝ ↦ 1 + (1 - qbar ^ 2 * (1 - x)) * u) (qbar ^ 2 * u) l := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) l :=
        ((hasDerivAt_id l).const_sub 1).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - qbar ^ 2 * (1 - x)) (qbar ^ 2) l :=
        ((h1.const_mul (qbar ^ 2)).const_sub 1).congr_deriv (by ring)
      exact ((h2.mul_const u).const_add 1)
    have hd_log_b : HasDerivAt (fun x : ℝ ↦ Real.log (1 + (1 - qbar ^ 2 * (1 - x)) * u))
        ((qbar ^ 2 * u) / (1 + (1 - qbar ^ 2 * (1 - l)) * u)) l := hd_b.log hb.ne'
    have hd_comb :=
      (((hd_log_a.const_mul qbar).add (hasDerivAt_const l (q * Real.log (1 + u)))).sub
        hd_log_b).const_mul (-1 / (2 * qbar))
    refine (hd_comb.congr_deriv ?_).congr_of_eventuallyEq hev
    dsimp only [f']
    field_simp [hqb_ne, ha.ne', hb.ne']
    ring
  have hderiv2 : ∀ l ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' l) l := by
    intro l hl
    have ha : 0 < 1 + l * u := hpos_a l hl
    have hb : 0 < 1 + (1 - qbar ^ 2 * (1 - l)) * u := hpos_b l hl
    have hd_a : HasDerivAt (fun x : ℝ ↦ 1 + x * u) u l :=
      (((hasDerivAt_id l).mul_const u).const_add 1).congr_deriv (one_mul u)
    have hd_inv_a : HasDerivAt (fun x : ℝ ↦ (1 + x * u)⁻¹) (-u / (1 + l * u) ^ 2) l :=
      hd_a.inv ha.ne'
    have hd_b : HasDerivAt (fun x : ℝ ↦ 1 + (1 - qbar ^ 2 * (1 - x)) * u) (qbar ^ 2 * u) l := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) l :=
        ((hasDerivAt_id l).const_sub 1).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - qbar ^ 2 * (1 - x)) (qbar ^ 2) l :=
        ((h1.const_mul (qbar ^ 2)).const_sub 1).congr_deriv (by ring)
      exact ((h2.mul_const u).const_add 1)
    have hd_inv_b : HasDerivAt (fun x : ℝ ↦ (1 + (1 - qbar ^ 2 * (1 - x)) * u)⁻¹)
        (-(qbar ^ 2 * u) / (1 + (1 - qbar ^ 2 * (1 - l)) * u) ^ 2) l := hd_b.inv hb.ne'
    have hd_comb := (hd_inv_a.sub (hd_inv_b.const_mul qbar)).const_mul (-(u / 2))
    refine hd_comb.congr_deriv ?_
    dsimp only [f'']
    field_simp [ha.ne', hb.ne']
    ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (fun l hl ↦ (hderiv1 l hl).continuousAt.continuousWithinAt)
    (fun l hl ↦ (hderiv1 l (interior_subset hl)).hasDerivWithinAt)
    (fun l hl ↦ (hderiv2 l (interior_subset hl)).hasDerivWithinAt) ?_
  intro l hl
  have hl' := interior_subset hl
  have ha : 0 < 1 + l * u := hpos_a l hl'
  have hb : 0 < 1 + (1 - qbar ^ 2 * (1 - l)) * u := hpos_b l hl'
  have h1l : 0 ≤ 1 - l := sub_nonneg.mpr hl'.2
  have ha_le_b : 1 + l * u ≤ 1 + (1 - qbar ^ 2 * (1 - l)) * u := by
    have hge : l ≤ 1 - qbar ^ 2 * (1 - l) := by nlinarith
    nlinarith
  have hsq_le : (1 + l * u) ^ 2 ≤ (1 + (1 - qbar ^ 2 * (1 - l)) * u) ^ 2 := by nlinarith
  have hinv_le : ((1 + (1 - qbar ^ 2 * (1 - l)) * u) ^ 2)⁻¹ ≤ ((1 + l * u) ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos ha) hsq_le
  have hqb3_le : qbar ^ 3 ≤ 1 := by nlinarith [hqb.1, hqb.2, hqb2]
  have hterm : qbar ^ 3 * ((1 + (1 - qbar ^ 2 * (1 - l)) * u) ^ 2)⁻¹ ≤ ((1 + l * u) ^ 2)⁻¹ := by
    calc qbar ^ 3 * ((1 + (1 - qbar ^ 2 * (1 - l)) * u) ^ 2)⁻¹
        ≤ 1 * ((1 + (1 - qbar ^ 2 * (1 - l)) * u) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hqb3_le (inv_nonneg.mpr (sq_nonneg _))
      _ ≤ ((1 + l * u) ^ 2)⁻¹ := by simpa using hinv_le
  dsimp only [f'']
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hterm)

/-- **Mode-wise Rényi Gaussian strong data processing inequality** (Figure 1a):
for $q \in (0, 1) \cup (1, 2]$, $u \ge 0$, and $\lambda \in [0, 1]$,
$I_q(T_i; Y_i) \le (1 - \lambda_i) I_q(T_i; X_i)$. -/
theorem renyi_sdpi_mode {q u lam : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) 2)
    (hu : 0 ≤ u) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    renyiModeTY q u lam ≤ (1 - lam) * renyiModeTX q u := by
  have hconv := convexOn_renyiModeTY hq hu
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hineq := hconv.2 h0 h1 (sub_nonneg.mpr hlam.2) hlam.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, renyiModeTY_zero, renyiModeTY_one q hu]
    at hineq
  linarith

/-- Nonnegativity of single-mode Rényi extracted information for $q \in (0, 1) \cup (1, 2]$ and
$u \ge 0$. -/
theorem renyiModeTX_nonneg {q u : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) 2)
    (hu : 0 ≤ u) : 0 ≤ renyiModeTX q u := by
  set qbar := 1 - q
  have hqb : qbar ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases hq with ⟨h0, h1⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hqb2 : qbar ^ 2 ≤ 1 := by nlinarith [hqb.1, hqb.2]
  have h1u : 0 < 1 + u := by linarith
  have hden : 0 < 1 + (1 - qbar ^ 2) * u := by nlinarith
  rw [renyiModeTX_def]
  rcases hq with ⟨hq0, hq1⟩ | ⟨hq1, hq2⟩
  · have hqb_pos : 0 < 1 - q := by linarith
    have hcoeff : -1 / (2 * (1 - q)) ≤ 0 := by
      have : 0 < 2 * (1 - q) := by linarith
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le
    have hratio : (1 + u) ^ q ≤ 1 + (1 - (1 - q) ^ 2) * u := by
      have h1 : (1 + u) ^ q ≤ 1 + q * u := by
        have ham := Real.geom_mean_le_arith_mean2_weighted hq0.le hqb_pos.le h1u.le
          zero_le_one (by ring)
        simpa [Real.one_rpow, mul_one] using ham.trans_eq (by ring)
      have h2 : q ≤ 1 - (1 - q) ^ 2 := by nlinarith
      nlinarith
    have hlog : Real.log (((1 + u) ^ q) / (1 + (1 - (1 - q) ^ 2) * u)) ≤ 0 :=
      Real.log_nonpos (div_nonneg (Real.rpow_nonneg h1u.le _) hden.le)
        ((div_le_one hden).mpr hratio)
    exact mul_nonneg_of_nonpos_of_nonpos hcoeff hlog
  · have hqb_neg : 1 - q < 0 := by linarith
    have hcoeff : 0 ≤ -1 / (2 * (1 - q)) :=
      div_nonneg_of_nonpos (by norm_num) (by linarith)
    have hratio : 1 + (1 - (1 - q) ^ 2) * u ≤ (1 + u) ^ q := by
      have hpow : (1 + u) ^ (1 : ℝ) ≤ (1 + u) ^ q :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hq1.le
      rw [Real.rpow_one] at hpow
      have hcoeff_le : 1 - (1 - q) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hlog : 0 ≤ Real.log (((1 + u) ^ q) / (1 + (1 - (1 - q) ^ 2) * u)) :=
      Real.log_nonneg ((one_le_div hden).mpr hratio)
    exact mul_nonneg hcoeff hlog

/-- **Multi-mode Shannon Gaussian SDPI & DPI** (Figure 1a):
$I(T; Y) \le (1 - \lambda_{\min}) I(T; X) \le I(T; X)$. -/
theorem shannon_frontier_sdpi {ιX : Type*} [Fintype ιX]
    {lam u : ιX → ℝ} {lam_min : ℝ} (hmin_nonneg : 0 ≤ lam_min)
    (hlam : ∀ i, lam i ∈ Set.Icc lam_min 1) (hu : ∀ i, 0 ≤ u i) :
    shannonFrontierTY lam u ≤ (1 - lam_min) * shannonFrontierTX u ∧
      (1 - lam_min) * shannonFrontierTX u ≤ shannonFrontierTX u := by
  have h1 : shannonFrontierTY lam u ≤ (1 - lam_min) * shannonFrontierTX u := by
    rw [shannonFrontierTY_def, shannonFrontierTX_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : lam i ∈ Set.Icc (0 : ℝ) 1 := ⟨hmin_nonneg.trans (hlam i).1, (hlam i).2⟩
    exact (shannon_sdpi_mode (hu i) hi).trans
      (mul_le_mul_of_nonneg_right (by linarith [(hlam i).1]) (shannonModeTX_nonneg (hu i)))
  have hTX_nonneg : 0 ≤ shannonFrontierTX u :=
    Finset.sum_nonneg fun i _ ↦ shannonModeTX_nonneg (hu i)
  exact ⟨h1, by nlinarith⟩

/-- **Multi-mode Jeffreys Gaussian SDPI & DPI** (Figure 1a):
$J(T; Y) \le (1 - \lambda_{\min}) J(T; X) \le J(T; X)$. -/
theorem jeffreys_frontier_sdpi {ιX : Type*} [Fintype ιX]
    {lam u : ιX → ℝ} {lam_min : ℝ} (hmin_nonneg : 0 ≤ lam_min)
    (hlam : ∀ i, lam i ∈ Set.Icc lam_min 1) (hu : ∀ i, 0 ≤ u i) :
    (∑ i : ιX, jeffreysModeTY (u i) (lam i)) ≤
        (1 - lam_min) * (∑ i : ιX, jeffreysModeTX (u i)) ∧
      (1 - lam_min) * (∑ i : ιX, jeffreysModeTX (u i)) ≤
        ∑ i : ιX, jeffreysModeTX (u i) := by
  have h1 : (∑ i : ιX, jeffreysModeTY (u i) (lam i)) ≤
      (1 - lam_min) * (∑ i : ιX, jeffreysModeTX (u i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : lam i ∈ Set.Icc (0 : ℝ) 1 := ⟨hmin_nonneg.trans (hlam i).1, (hlam i).2⟩
    have htx : 0 ≤ jeffreysModeTX (u i) := by rw [jeffreysModeTX_def]; linarith [hu i]
    exact (jeffreys_sdpi_mode (hu i) hi).trans
      (mul_le_mul_of_nonneg_right (by linarith [(hlam i).1]) htx)
  have hTX_nonneg : 0 ≤ ∑ i : ιX, jeffreysModeTX (u i) :=
    Finset.sum_nonneg fun i _ ↦ by rw [jeffreysModeTX_def]; linarith [hu i]
  exact ⟨h1, by nlinarith⟩

/-- **Multi-mode Rényi Gaussian SDPI & DPI** (Figure 1a):
for $q \in (0, 1) \cup (1, 2]$, $I_q(T; Y) \le (1 - \lambda_{\min}) I_q(T; X) \le I_q(T; X)$. -/
theorem renyi_frontier_sdpi {ιX : Type*} [Fintype ιX]
    {q lam_min : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) 2)
    {lam u : ιX → ℝ} (hmin_nonneg : 0 ≤ lam_min)
    (hlam : ∀ i, lam i ∈ Set.Icc lam_min 1) (hu : ∀ i, 0 ≤ u i) (beta : ℝ) :
    renyiFrontierTY q beta lam u ≤ (1 - lam_min) * renyiFrontierTX q beta lam u ∧
      (1 - lam_min) * renyiFrontierTX q beta lam u ≤ renyiFrontierTX q beta lam u := by
  have hTX_eq : renyiFrontierTX q beta lam u =
      ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
        renyiModeTX q (u i) := by
    rw [renyiFrontierTX_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (renyiModeTX_def q (u i)).symm
  have hTY_eq : renyiFrontierTY q beta lam u =
      ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
        renyiModeTY q (u i) (lam i) := by
    rw [renyiFrontierTY_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (renyiModeTY_def q (u i) (lam i)).symm
  rw [hTX_eq, hTY_eq]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
        renyiModeTY q (u i) (lam i)) ≤
      (1 - lam_min) *
        ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
          renyiModeTX q (u i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : lam i ∈ Set.Icc (0 : ℝ) 1 := ⟨hmin_nonneg.trans (hlam i).1, (hlam i).2⟩
    exact (renyi_sdpi_mode hq (hu i) hi).trans
      (mul_le_mul_of_nonneg_right (by linarith [(hlam i).1]) (renyiModeTX_nonneg hq (hu i)))
  have hTX_nonneg :
      0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ lam i < 1 ∧ criticalBeta (lam i) < beta),
        renyiModeTX q (u i) :=
    Finset.sum_nonneg fun i _ ↦ renyiModeTX_nonneg hq (hu i)
  exact ⟨h1, by nlinarith⟩

/-- Monotonicity of `jeffreysOptWeight` in $\beta \ge 0$ for $\lambda \in (0, 1)$ (Figure 1b–c). -/
theorem monotoneOn_jeffreysOptWeight {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    MonotoneOn (fun beta ↦ jeffreysOptWeight beta lam) (Set.Ici 0) := by
  intro b₁ _ b₂ _ hb
  dsimp only
  rw [jeffreysOptWeight_def, jeffreysOptWeight_def]
  refine div_le_div_of_nonneg_right (sub_le_sub_right (Real.sqrt_le_sqrt ?_) 1) hlam.1.le
  exact mul_le_mul_of_nonneg_right hb (by linarith [hlam.2])

/-- Vanishing of the Rényi IB frontier below the first critical threshold
$\beta \le \beta_c(\lambda_{\min}) = (1 - \lambda_{\min})^{-1}$ (Figure 1b–c), including
uncorrelated modes $\lambda_i = 1$. -/
theorem renyiFrontier_eq_zero_of_le_criticalBeta {ιX : Type*} [Fintype ιX]
    {q beta lam_min : ℝ} {lam u : ιX → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Icc lam_min 1) (hbeta : beta ≤ criticalBeta lam_min) :
    renyiFrontierTX q beta lam u = 0 ∧ renyiFrontierTY q beta lam u = 0 := by
  have hempty :
      Finset.univ.filter (fun i : ιX ↦ lam i < 1 ∧ criticalBeta (lam i) < beta) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hact
    rw [criticalBeta_def] at hbeta
    have hact_beta := hact.2
    rw [criticalBeta_def] at hact_beta
    have h1l : 0 < 1 - lam i := sub_pos.mpr hact.1
    have hle : (1 - lam_min)⁻¹ ≤ (1 - lam i)⁻¹ :=
      inv_anti₀ h1l (by linarith [(hlam i).1])
    linarith
  rw [renyiFrontierTX_def, renyiFrontierTY_def, hempty]
  simp

end ModeFunctionsAndSDPI

/-! ### 2. Distinctness of optimal encoders at identical critical thresholds -/

section EncoderDistinctness

/-- **Jeffreys vs. Shannon optimal weights**: on every active mode ($\lambda \in (0, 1)$,
$\beta > \beta_c(\lambda)$), the Jeffreys optimal mode weight is strictly smaller than the
Shannon optimal mode weight $u^{(q=1)} = (\beta(1 - \lambda) - 1)/\lambda$. -/
theorem jeffreysOptWeight_lt_shannon {beta lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hbeta : criticalBeta lam < beta) :
    jeffreysOptWeight beta lam < (beta * (1 - lam) - 1) / lam := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hprod : 1 < beta * (1 - lam) := by
    rw [criticalBeta_def, inv_lt_iff_one_lt_mul₀ h1lam] at hbeta; exact hbeta
  have hsqrt_lt : Real.sqrt (beta * (1 - lam)) < beta * (1 - lam) := by
    have hs : 1 < Real.sqrt (beta * (1 - lam)) := by
      rw [Real.lt_sqrt zero_le_one, one_pow]; exact hprod
    nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ beta * (1 - lam))]
  rw [jeffreysOptWeight_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hsqrt_lt 1) hlam.1

/-- At Rényi order $q = 2$, $g_2(u, \lambda) = g_1(u, \lambda)$ (reflecting
$I_2(X; Y) = 2 I(X; Y)$ for Gaussian variables), so order-$2$ Rényi IB shares the exact Shannon
Gaussian IB encoder weights. -/
theorem renyiModeGain_two (u lam : ℝ) :
    renyiModeGain 2 u lam = renyiModeGain 1 u lam := by
  rw [renyiModeGain_def, renyiModeGain_one]
  have h1 : (1 - (2 : ℝ)) * (1 + (1 - (2 : ℝ))) = 0 := by ring
  simp [h1]

private lemma renyiModeGain_sub_one_sign {q u lam : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 2) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hu : 0 < u) :
    let qbar := 1 - q
    renyiModeGain q u lam - renyiModeGain 1 u lam =
      (-lam * qbar * (1 + qbar) * u * (1 + u) * (1 - lam)) /
        ((1 + lam * u) * (1 + (1 - qbar ^ 2 * (1 - lam)) * u) * (1 + (1 + qbar) * u)) := by
  dsimp only
  have hqb : 1 - q ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hqb2 : (1 - q) ^ 2 ≤ 1 := by nlinarith [hqb.1, hqb.2]
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hd1 : 0 < 1 + (1 - (1 - q) ^ 2) * u := by nlinarith
  have hd2 : 0 < 1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u := by
    have : 0 ≤ 1 - (1 - q) ^ 2 * (1 - lam) := by nlinarith [hlam.1]
    nlinarith
  have hd3 : 0 < 1 + (1 + (1 - q)) * u := by nlinarith [hqb.1]
  have hd4 : 0 < 1 + lam * u := by nlinarith [hlam.1]
  rw [renyiModeGain_def, renyiModeGain_one]
  dsimp only
  rw [show 1 + (1 - q) * (1 + (1 - q)) * (1 - lam) * u /
        (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) =
      (1 + (1 + (1 - q) * (1 - lam)) * u) / (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) by
        rw [eq_div_iff hd2.ne', add_mul, div_mul_cancel₀ _ hd2.ne']; ring,
    show 1 + (1 - q) * (1 + (1 - q)) * u / (1 + (1 - (1 - q) ^ 2) * u) =
      (1 + (1 + (1 - q)) * u) / (1 + (1 - (1 - q) ^ 2) * u) by
        rw [eq_div_iff hd1.ne', add_mul, div_mul_cancel₀ _ hd1.ne']; ring]
  have hlu : 1 + u * lam = 1 + lam * u := by ring
  rw [hlu, div_div_eq_mul_div, div_mul_eq_mul_div]
  have hD : (1 + lam * u) * (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) *
      (1 + (1 + (1 - q)) * u) ≠ 0 := by positivity
  rw [eq_div_iff hD, sub_mul,
    show (1 - lam) * ((1 + (1 + (1 - q) * (1 - lam)) * u) /
          (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) * (1 + (1 - (1 - q) ^ 2) * u) /
          (1 + (1 + (1 - q)) * u)) / (1 + lam * u) *
        ((1 + lam * u) * (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) * (1 + (1 + (1 - q)) * u)) =
      (1 - lam) * (1 + (1 + (1 - q) * (1 - lam)) * u) * (1 + (1 - (1 - q) ^ 2) * u) by
        field_simp [hd2.ne', hd3.ne', hd4.ne']
        rw [div_eq_iff (mul_ne_zero (by linarith) (by linarith))]
        ring,
    show (1 - lam) / (1 + lam * u) *
        ((1 + lam * u) * (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) * (1 + (1 + (1 - q)) * u)) =
      (1 - lam) * (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) * (1 + (1 + (1 - q)) * u) by
        field_simp [hd4.ne']]
  ring

/-- For $q \in (0, 1)$, the active Rényi optimal mode weight is strictly smaller than the Shannon
optimal mode weight at the same tradeoff parameter $\beta > \beta_c(\lambda)$. -/
theorem renyiOptWeight_lt_shannon_of_lt_one {q beta lam u : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hbeta : criticalBeta lam < beta) (hu_pos : 0 < u)
    (hu_eq : beta⁻¹ = renyiModeGain q u lam) :
    u < (beta * (1 - lam) - 1) / lam := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hq_icc : q ∈ Set.Icc (0 : ℝ) 2 := ⟨hq.1.le, by linarith [hq.2]⟩
  have hqb : 0 < 1 - q := sub_pos.mpr hq.2
  have hqb2 : (1 - q) ^ 2 ≤ 1 := by nlinarith [hq.1, hq.2]
  have hden : 0 < (1 + lam * u) * (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) *
      (1 + (1 + (1 - q)) * u) := by
    have d1 : 0 < 1 + lam * u := by nlinarith [hlam.1]
    have d2 : 0 < 1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u := by
      have : 0 ≤ 1 - (1 - q) ^ 2 * (1 - lam) := by nlinarith [hlam.1]
      nlinarith
    have d3 : 0 < 1 + (1 + (1 - q)) * u := by nlinarith
    positivity
  have hdiff := renyiModeGain_sub_one_sign hq_icc hlam hu_pos
  have hlt : renyiModeGain q u lam < renyiModeGain 1 u lam := by
    have hnum_neg : -lam * (1 - q) * (1 + (1 - q)) * u * (1 + u) * (1 - lam) < 0 := by
      have hlam0 : 0 < lam := hlam.1
      have h1qb : 0 < 1 + (1 - q) := by linarith
      have hpos : 0 < lam * (1 - q) * (1 + (1 - q)) * u * (1 + u) * (1 - lam) := by positivity
      linarith
    have hneg : renyiModeGain q u lam - renyiModeGain 1 u lam < 0 := by
      rw [hdiff]; exact div_neg_of_neg_of_pos hnum_neg hden
    linarith
  have hbeta_pos : 0 < beta := lt_trans (inv_pos.mpr h1lam) (by rwa [criticalBeta_def] at hbeta)
  rw [← hu_eq, renyiModeGain_one] at hlt
  have h1lu : 0 < 1 + u * lam := by nlinarith [hlam.1]
  rw [inv_eq_one_div, div_lt_div_iff₀ hbeta_pos h1lu] at hlt
  rw [lt_div_iff₀ hlam.1]
  linarith

/-- For $q \in (1, 2)$, the active Rényi optimal mode weight is strictly larger than the Shannon
optimal mode weight at the same tradeoff parameter $\beta > \beta_c(\lambda)$. -/
theorem shannon_lt_renyiOptWeight_of_gt_one {q beta lam u : ℝ}
    (hq : q ∈ Set.Ioo (1 : ℝ) 2) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hbeta : criticalBeta lam < beta) (hu_pos : 0 < u)
    (hu_eq : beta⁻¹ = renyiModeGain q u lam) :
    (beta * (1 - lam) - 1) / lam < u := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hq_icc : q ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hq.1], hq.2.le⟩
  have hqb_neg : 1 - q < 0 := sub_neg.mpr hq.1
  have h1qb_pos : 0 < 1 + (1 - q) := by linarith [hq.2]
  have hqb2 : (1 - q) ^ 2 ≤ 1 := by nlinarith [hq.1, hq.2]
  have hden : 0 < (1 + lam * u) * (1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u) *
      (1 + (1 + (1 - q)) * u) := by
    have d1 : 0 < 1 + lam * u := by nlinarith [hlam.1]
    have d2 : 0 < 1 + (1 - (1 - q) ^ 2 * (1 - lam)) * u := by
      have : 0 ≤ 1 - (1 - q) ^ 2 * (1 - lam) := by nlinarith [hlam.1]
      nlinarith
    have d3 : 0 < 1 + (1 + (1 - q)) * u := by nlinarith
    positivity
  have hdiff := renyiModeGain_sub_one_sign hq_icc hlam hu_pos
  have hgt : renyiModeGain 1 u lam < renyiModeGain q u lam := by
    have hnum_pos : 0 < -lam * (1 - q) * (1 + (1 - q)) * u * (1 + u) * (1 - lam) := by
      have hpos : 0 < lam * (q - 1) * (1 + (1 - q)) * u * (1 + u) * (1 - lam) := by
        have hlam0 : 0 < lam := hlam.1
        have : 0 < q - 1 := sub_pos.mpr hq.1
        positivity
      linarith
    have hpos : 0 < renyiModeGain q u lam - renyiModeGain 1 u lam := by
      rw [hdiff]; exact div_pos hnum_pos hden
    linarith
  have hbeta_pos : 0 < beta := lt_trans (inv_pos.mpr h1lam) (by rwa [criticalBeta_def] at hbeta)
  rw [← hu_eq, renyiModeGain_one] at hgt
  have h1lu : 0 < 1 + u * lam := by nlinarith [hlam.1]
  rw [inv_eq_one_div, div_lt_div_iff₀ h1lu hbeta_pos] at hgt
  rw [div_lt_iff₀ hlam.1]
  linarith

end EncoderDistinctness

/-! ### 3. Shannon information plane gap asymptotics (Figure 2 & Section 6) -/

section ShannonGapAsymptotics

/-- Every diagonal linear Gaussian encoder has Shannon relevant information bounded above by the
total Shannon mutual information $I(X; Y) = -\tfrac{1}{2}\sum_i \ln \lambda_i$. -/
theorem shannonFrontierTY_le_totalInfo {ιX : Type*} [Fintype ιX]
    {lam u : ιX → ℝ} (hlam : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1) (hu : ∀ i, 0 ≤ u i) :
    shannonFrontierTY lam u ≤ ∑ i : ιX, (-2⁻¹ * Real.log (lam i)) := by
  rw [shannonFrontierTY_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1u : 0 < 1 + u i := by linarith [hu i]
  have h1lu : 0 < 1 + lam i * u i := by nlinarith [(hlam i).1, hu i]
  have hle : (1 + u i) / (1 + lam i * u i) ≤ (lam i)⁻¹ := by
    rw [div_le_iff₀ h1lu, inv_mul_eq_div, le_div_iff₀ (hlam i).1]
    nlinarith [(hlam i).2]
  rw [shannonModeTY_def]
  have hlog : Real.log ((1 + u i) / (1 + lam i * u i)) ≤ -Real.log (lam i) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (div_pos h1u h1lu) hle
  linarith

/-- **Low-information vanishing of the Jeffreys IB Shannon coordinates** (Figure 2 inset):
as $\beta \to \beta_c(\lambda_{\min})^+$, both extracted and relevant Shannon informations
$I(T; X)$ and $I(T; Y)$ of the Jeffreys optimal encoder vanish, forcing the Shannon gap
$I^{\max}(T; Y) - I(T; Y) \le (1 - \lambda_{\min}) I(T; X) - I(T; Y)$ to vanish. -/
theorem tendsto_shannonFrontier_jeffreys_low {ιX : Type*} [Fintype ιX]
    {lam : ιX → ℝ} {lam_min : ℝ} (hmin : lam_min ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : ∀ i, lam i ∈ Set.Icc lam_min 1) :
    let uJ : ℝ → ιX → ℝ := fun beta i ↦
      if lam i < 1 ∧ criticalBeta (lam i) < beta then jeffreysOptWeight beta (lam i) else 0
    Tendsto (fun beta ↦ shannonFrontierTX (uJ beta))
        (nhdsWithin (criticalBeta lam_min) (Set.Ioi (criticalBeta lam_min))) (nhds 0) ∧
      Tendsto (fun beta ↦ shannonFrontierTY lam (uJ beta))
        (nhdsWithin (criticalBeta lam_min) (Set.Ioi (criticalBeta lam_min))) (nhds 0) := by
  intro uJ
  have hmode : ∀ i : ιX, Tendsto (fun beta ↦ uJ beta i)
      (nhdsWithin (criticalBeta lam_min) (Set.Ioi (criticalBeta lam_min))) (nhds 0) := by
    intro i
    by_cases hlt1 : lam i < 1
    · have hli : lam i ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hmin.1 (hlam i).1, hlt1⟩
      rcases eq_or_lt_of_le (hlam i).1 with hmin_eq | hmin_lt
      · have heq : ∀ᶠ beta in nhdsWithin (criticalBeta lam_min) (Set.Ioi (criticalBeta lam_min)),
            uJ beta i = jeffreysOptWeight beta (lam i) := by
          filter_upwards [self_mem_nhdsWithin] with beta hb
          dsimp [uJ]; simp only [← hmin_eq, hmin.2, Set.mem_Ioi.mp hb, and_self, ↓reduceIte]
        have hcont : ContinuousAt (fun beta ↦ jeffreysOptWeight beta (lam i))
            (criticalBeta lam_min) := by
          simp_rw [jeffreysOptWeight_def]
          fun_prop
        have hval : jeffreysOptWeight (criticalBeta lam_min) (lam i) = 0 := by
          rw [jeffreysOptWeight_def, criticalBeta_def, ← hmin_eq,
            inv_mul_cancel₀ (sub_pos.mpr hmin.2).ne', Real.sqrt_one, sub_self, zero_div]
        exact ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Filter.EventuallyEq.symm heq)).trans (by rw [hval])
      · have hcrit_lt : criticalBeta lam_min < criticalBeta (lam i) := by
          rw [criticalBeta_def, criticalBeta_def]
          exact inv_strictAnti₀ (sub_pos.mpr hli.2) (by linarith)
        have heq : ∀ᶠ beta in nhdsWithin (criticalBeta lam_min) (Set.Ioi (criticalBeta lam_min)),
            uJ beta i = 0 := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hcrit_lt)] with beta hb
          dsimp [uJ]; simp only [not_lt_of_ge hb.le, and_false, ↓reduceIte]
        exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm heq)
    · have heq : ∀ beta, uJ beta i = 0 := fun beta ↦ by
        dsimp [uJ]; simp only [hlt1, false_and, ↓reduceIte]
      simp_rw [heq]
      exact tendsto_const_nhds
  have hTX : Tendsto (fun beta ↦ shannonFrontierTX (uJ beta))
      (nhdsWithin (criticalBeta lam_min) (Set.Ioi (criticalBeta lam_min))) (nhds 0) := by
    have hsum : Tendsto (fun beta ↦ ∑ i : ιX, shannonModeTX (uJ beta i))
        (nhdsWithin (criticalBeta lam_min) (Set.Ioi (criticalBeta lam_min)))
        (nhds (∑ _i : ιX, (0 : ℝ))) := by
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      have hc : ContinuousAt (fun x ↦ shannonModeTX x) 0 := by
        simp_rw [shannonModeTX_def]
        exact continuousAt_const.mul ((continuous_const.add continuous_id).continuousAt.log
          (by norm_num))
      have h0 : shannonModeTX 0 = 0 := by simp [shannonModeTX_def]
      exact (hc.tendsto.comp (hmode i)).trans (by rw [h0])
    simpa [shannonFrontierTX_def] using hsum
  have hTY : Tendsto (fun beta ↦ shannonFrontierTY lam (uJ beta))
      (nhdsWithin (criticalBeta lam_min) (Set.Ioi (criticalBeta lam_min))) (nhds 0) := by
    have hsum : Tendsto (fun beta ↦ ∑ i : ιX, shannonModeTY (uJ beta i) (lam i))
        (nhdsWithin (criticalBeta lam_min) (Set.Ioi (criticalBeta lam_min)))
        (nhds (∑ _i : ιX, (0 : ℝ))) := by
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      have hc : ContinuousAt (fun x ↦ shannonModeTY x (lam i)) 0 := by
        simp_rw [shannonModeTY_def]
        exact continuousAt_const.mul
          (((continuous_const.add continuous_id).continuousAt.div
            (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
            (by norm_num)).log (by norm_num))
      have h0 : shannonModeTY 0 (lam i) = 0 := by simp [shannonModeTY_def]
      exact (hc.tendsto.comp (hmode i)).trans (by rw [h0])
    simpa [shannonFrontierTY_def] using hsum
  exact ⟨hTX, hTY⟩

private lemma tendsto_shannonModeTY_atTop {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun u : ℝ ↦ shannonModeTY u lam) atTop (nhds (-2⁻¹ * Real.log lam)) := by
  have hratio : Tendsto (fun u : ℝ ↦ (1 + u) / (1 + lam * u)) atTop (nhds lam⁻¹) := by
    have hev : ∀ᶠ u : ℝ in atTop,
        (1 + u) / (1 + lam * u) = (u⁻¹ + 1) / (u⁻¹ + lam) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hlam0 : 0 < lam := hlam.1
      have hden : u⁻¹ + lam ≠ 0 := by positivity
      have h1lu : 1 + lam * u ≠ 0 := by nlinarith [hlam.1]
      field_simp [hu.ne', hden, h1lu]
    have hlim : Tendsto (fun u : ℝ ↦ (u⁻¹ + 1) / (u⁻¹ + lam)) atTop (nhds ((0 + 1) / (0 + lam))) :=
      (tendsto_inv_atTop_zero.add tendsto_const_nhds).div
        (tendsto_inv_atTop_zero.add tendsto_const_nhds) (by linarith [hlam.1])
    simpa [one_div] using hlim.congr' (Filter.EventuallyEq.symm hev)
  have hlog : Tendsto (fun u : ℝ ↦ 2⁻¹ * Real.log ((1 + u) / (1 + lam * u)))
      atTop (nhds (2⁻¹ * Real.log lam⁻¹)) :=
    tendsto_const_nhds.mul ((Real.continuousAt_log (inv_ne_zero hlam.1.ne')).tendsto.comp hratio)
  simpa [shannonModeTY_def, Real.log_inv] using hlog

/-- **High-information vanishing of the Jeffreys IB Shannon gap** (Figure 2 inset):
as $\beta \to \infty$, the Jeffreys optimal encoder's relevant Shannon information converges to
$I(X; Y) = -\tfrac{1}{2}\sum_i \ln \lambda_i$, so the Shannon gap
$I^{\max}(T; Y) - I(T; Y) \le I(X; Y) - I(T; Y)$ vanishes; on any nonempty spectrum,
$I(T; X) \to \infty$. -/
theorem tendsto_shannonFrontierTY_jeffreys_high {ιX : Type*} [Fintype ιX] [Nonempty ιX]
    {lam : ιX → ℝ} (hlam : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1) :
    let uJ : ℝ → ιX → ℝ := fun beta i ↦
      if criticalBeta (lam i) < beta then jeffreysOptWeight beta (lam i) else 0
    Tendsto (fun beta ↦ shannonFrontierTX (uJ beta)) atTop atTop ∧
      Tendsto (fun beta ↦ (∑ i : ιX, (-2⁻¹ * Real.log (lam i))) -
          shannonFrontierTY lam (uJ beta)) atTop (nhds 0) := by
  intro uJ
  have hu_top : ∀ i : ιX, Tendsto (fun beta ↦ uJ beta i) atTop atTop := by
    intro i
    have h1l : 0 < 1 - lam i := sub_pos.mpr (hlam i).2
    have hev : ∀ᶠ beta : ℝ in atTop, uJ beta i = jeffreysOptWeight beta (lam i) := by
      filter_upwards [eventually_gt_atTop (criticalBeta (lam i))] with beta hb
      dsimp [uJ]; simp only [hb, ↓reduceIte]
    have hsqrt : Tendsto (fun beta : ℝ ↦ Real.sqrt (beta * (1 - lam i))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_const h1l)
    have hopt : Tendsto (fun beta : ℝ ↦ jeffreysOptWeight beta (lam i)) atTop atTop := by
      simp_rw [jeffreysOptWeight_def]
      exact (hsqrt.atTop_add tendsto_const_nhds).atTop_div_const (hlam i).1
    exact hopt.congr' (Filter.EventuallyEq.symm hev)
  have hTX_top : Tendsto (fun beta ↦ shannonFrontierTX (uJ beta)) atTop atTop := by
    rcases ‹Nonempty ιX› with ⟨i₀⟩
    have hle : ∀ᶠ beta : ℝ in atTop,
        shannonModeTX (uJ beta i₀) ≤ shannonFrontierTX (uJ beta) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with beta _
      rw [shannonFrontierTX_def]
      refine Finset.single_le_sum (fun j _ ↦ shannonModeTX_nonneg ?_) (Finset.mem_univ i₀)
      dsimp [uJ]; split_ifs with hact
      · exact ((jeffreysOptWeight_pos_iff (hlam j)).mpr hact).le
      · exact le_rfl
    have hmode0 : Tendsto (fun beta ↦ shannonModeTX (uJ beta i₀)) atTop atTop := by
      simp_rw [shannonModeTX_def]
      exact Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop (hu_top i₀)))
    exact tendsto_atTop_mono' atTop hle hmode0
  have hTY : Tendsto (fun beta ↦ shannonFrontierTY lam (uJ beta))
      atTop (nhds (∑ i : ιX, (-2⁻¹ * Real.log (lam i)))) := by
    simp_rw [shannonFrontierTY_def]
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_shannonModeTY_atTop (hlam i)).comp (hu_top i)
  have hgap : Tendsto (fun beta ↦ (∑ i : ιX, (-2⁻¹ * Real.log (lam i))) -
      shannonFrontierTY lam (uJ beta)) atTop (nhds 0) := by
    rw [← sub_self (∑ i : ιX, (-2⁻¹ * Real.log (lam i)))]
    exact tendsto_const_nhds.sub hTY
  exact ⟨hTX_top, hgap⟩

/-- **High-information vanishing of the Rényi IB Shannon gap** (Figure 2 inset):
for any Rényi order $q \in [0, 2]$ and any family of optimal Rényi mode weights $u(\beta)$
solving $\beta^{-1} = g_q(u_i(\beta), \lambda_i)$ on active modes, as $\beta \to \infty$,
$I(T; X) \to \infty$ and $I(X; Y) - I(T; Y) \to 0$. -/
theorem tendsto_shannonFrontierTY_renyi_high {ιX : Type*} [Fintype ιX] [Nonempty ιX]
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 2) {lam : ιX → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Ioo (0 : ℝ) 1)
    (u : ℝ → ιX → ℝ)
    (hu_nonneg : ∀ beta i, 0 ≤ u beta i)
    (hu_eq : ∀ beta i, criticalBeta (lam i) < beta →
      0 < u beta i ∧ beta⁻¹ = renyiModeGain q (u beta i) (lam i)) :
    Tendsto (fun beta ↦ shannonFrontierTX (u beta)) atTop atTop ∧
      Tendsto (fun beta ↦ (∑ i : ιX, (-2⁻¹ * Real.log (lam i))) -
          shannonFrontierTY lam (u beta)) atTop (nhds 0) := by
  have hu_top : ∀ i : ιX, Tendsto (fun beta ↦ u beta i) atTop atTop := by
    intro i
    rw [tendsto_atTop_atTop]
    intro M
    let M' : ℝ := max M 0
    have hM'_nonneg : 0 ≤ M' := le_max_right M 0
    have hg_pos : 0 < renyiModeGain q M' (lam i) := renyiModeGain_pos hq (hlam i) hM'_nonneg
    refine ⟨max (criticalBeta (lam i) + 1) ((renyiModeGain q M' (lam i))⁻¹ + 1), fun beta hb ↦ ?_⟩
    have hmax1 := le_max_left (criticalBeta (lam i) + 1) ((renyiModeGain q M' (lam i))⁻¹ + 1)
    have hmax2 := le_max_right (criticalBeta (lam i) + 1) ((renyiModeGain q M' (lam i))⁻¹ + 1)
    have hcrit : criticalBeta (lam i) < beta := by linarith
    have hbeta_gt : (renyiModeGain q M' (lam i))⁻¹ < beta := by linarith
    have hbeta_pos : 0 < beta := (inv_pos.mpr hg_pos).trans hbeta_gt
    have hspec := hu_eq beta i hcrit
    have hinv_lt : beta⁻¹ < renyiModeGain q M' (lam i) := by
      rwa [inv_lt_comm₀ hbeta_pos hg_pos]
    rw [hspec.2] at hinv_lt
    have hanti := strictAntiOn_renyiModeGain hq (hlam i)
    have hM'_lt : M' < u beta i := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hinv_lt; exact lt_irrefl _ hinv_lt
      · exact (lt_asymm hinv_lt (hanti hspec.1.le hM'_nonneg hlt)).elim
    exact (le_max_left M 0).trans hM'_lt.le
  have hTX_top : Tendsto (fun beta ↦ shannonFrontierTX (u beta)) atTop atTop := by
    rcases ‹Nonempty ιX› with ⟨i₀⟩
    have hle : ∀ beta : ℝ, shannonModeTX (u beta i₀) ≤ shannonFrontierTX (u beta) := fun beta ↦ by
      rw [shannonFrontierTX_def]
      exact Finset.single_le_sum (fun j _ ↦ shannonModeTX_nonneg (hu_nonneg beta j))
        (Finset.mem_univ i₀)
    have hmode0 : Tendsto (fun beta ↦ shannonModeTX (u beta i₀)) atTop atTop := by
      simp_rw [shannonModeTX_def]
      exact Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop (hu_top i₀)))
    exact tendsto_atTop_mono hle hmode0
  have hTY : Tendsto (fun beta ↦ shannonFrontierTY lam (u beta))
      atTop (nhds (∑ i : ιX, (-2⁻¹ * Real.log (lam i)))) := by
    simp_rw [shannonFrontierTY_def]
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_shannonModeTY_atTop (hlam i)).comp (hu_top i)
  have hgap : Tendsto (fun beta ↦ (∑ i : ιX, (-2⁻¹ * Real.log (lam i))) -
      shannonFrontierTY lam (u beta)) atTop (nhds 0) := by
    rw [← sub_self (∑ i : ιX, (-2⁻¹ * Real.log (lam i)))]
    exact tendsto_const_nhds.sub hTY
  exact ⟨hTX_top, hgap⟩

end ShannonGapAsymptotics

/-! ### 4. Markov chain rule: holds for Shannon, fails for Jeffreys and Rényi (Section 6) -/

section MarkovChainRule

/-- **Shannon Markov chain rule for linear Gaussian encoders** (Section 6): for any noisy linear
Gaussian encoder $T = A X + \xi$ ($\Sigma_\xi \succ 0$) applied to jointly Gaussian $(X, Y)$
($\Sigma \succ 0$), the conditional mutual information $I(T; X \mid Y)$ equals
$I(T; X) - I(T; Y)$. -/
theorem shannon_markov_chain_rule {ιX ιY ιT : Type*}
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY] [Fintype ιT] [DecidableEq ιT]
    (μ_TX_given_Y μ_TX : EuclideanSpace ℝ (ιT ⊕ ιX)) (μ_TY : EuclideanSpace ℝ (ιT ⊕ ιY))
    (A : Matrix ιT ιX ℝ) {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef)
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    (mutualInfo (jointGaussianMeasure μ_TX_given_Y (encoderTXCov A Sξ (condCov S)))).toReal =
      (mutualInfo (jointGaussianMeasure μ_TX (encoderTXCov A Sξ S.toBlocks₁₁))).toReal -
        (mutualInfo (jointGaussianMeasure μ_TY (encoderTYCov A Sξ S))).toReal := by
  have hX := posDef_toBlocks₁₁ hS
  have hXY := posDef_condCov hS
  set Rξ := CFC.sqrt Sξ
  have hRR : Rξ * Rξᵀ = Sξ := hξ.posSemidef.sqrt_mul_transpose_sqrt
  have hdetR : Rξ.det ≠ 0 := fun h0 ↦
    hξ.det_pos.ne' (by rw [← hRR, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hR_inv : Rξ * Rξ⁻¹ = 1 := Matrix.mul_nonsing_inv Rξ (isUnit_iff_ne_zero.mpr hdetR)
  have hdet_conj : ∀ K : Matrix ιT ιT ℝ, (Rξ * K * Rξ⁻¹).det = K.det := fun K ↦ by
    have h1 : (Rξ * Rξ⁻¹).det = 1 := by rw [hR_inv, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm K.det, ← mul_assoc,
      ← Matrix.det_mul, h1, one_mul]
  have hdT : 0 < (encoderOutputCov (Rξ⁻¹ * A) S.toBlocks₁₁).det :=
    (posDef_encoderOutputCov (Rξ⁻¹ * A) hX.posSemidef).det_pos
  have hdTY : 0 < (encoderCondCov (Rξ⁻¹ * A) (condCov S)).det :=
    (posDef_encoderCondCov (Rξ⁻¹ * A) hXY.posSemidef).det_pos
  rw [mutualInfo_def, mutualInfo_def, mutualInfo_def,
    toReal_klDiv_gaussian_joint_indep μ_TX_given_Y (posDef_encoderTXCov A hξ hXY),
    toReal_klDiv_gaussian_joint_indep μ_TX (posDef_encoderTXCov A hξ hX),
    toReal_klDiv_gaussian_joint_indep μ_TY (posDef_encoderTYCov A hξ hS),
    normRegMatrix_encoderTXCov_eq A hξ hXY, normRegMatrix_encoderTXCov_eq A hξ hX,
    normRegMatrix_encoderTYCov_eq A hξ hS,
    hdet_conj, hdet_conj, hdet_conj,
    Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, Ring.inverse_eq_inv,
    show encoderOutputCov (Rξ⁻¹ * A) (condCov S) = encoderCondCov (Rξ⁻¹ * A) (condCov S) by
      rw [encoderOutputCov_def, encoderCondCov_def],
    Real.log_inv, Real.log_inv, Real.log_mul hdTY.ne' (inv_ne_zero hdT.ne'), Real.log_inv]
  ring

private noncomputable def chainCov : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 1 (Matrix.diagonal ![1 / 2]) (Matrix.diagonal ![1 / 2]) 1

private lemma posDef_chainCov : chainCov.PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [chainCov]
  · rw [Finsupp.sum_of_support_subset x (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
    have hinner : ∀ i : Fin 1 ⊕ Fin 1,
        (x.sum fun j xj ↦ star (x i) * chainCov i j * xj) =
          ∑ j : Fin 1 ⊕ Fin 1, star (x i) * chainCov i j * x j := fun i ↦
      Finsupp.sum_of_support_subset x (Finset.subset_univ _) _ (fun _ _ ↦ by simp)
    simp_rw [hinner]
    simp only [star_trivial, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.isValue, chainCov,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, mul_one]
    have hid : x (Sum.inl 0) * x (Sum.inl 0) + x (Sum.inl 0) * (1 / 2) * x (Sum.inr 0) +
        (x (Sum.inr 0) * (1 / 2) * x (Sum.inl 0) + x (Sum.inr 0) * x (Sum.inr 0)) =
        (x (Sum.inl 0) + (1 / 2) * x (Sum.inr 0)) ^ 2 + (3 / 4) * x (Sum.inr 0) ^ 2 := by ring
    rw [hid]
    by_contra hle; push Not at hle
    have hsq1 := sq_nonneg (x (Sum.inl 0) + (1 / 2) * x (Sum.inr 0))
    have hsq2 := sq_nonneg (x (Sum.inr 0))
    have hr0 : x (Sum.inr 0) = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hl0 : x (Sum.inl 0) = 0 := by
      have hsq : (x (Sum.inl 0) + (1 / 2) * x (Sum.inr 0)) ^ 2 = 0 := by nlinarith
      have hlin := sq_eq_zero_iff.mp hsq; rw [hr0] at hlin; linarith
    apply hx; ext (i | i) <;> fin_cases i <;> assumption

private lemma condCov_chainCov : condCov chainCov = Matrix.diagonal ![3 / 4] := by
  dsimp only [chainCov]; rw [condCov_fromBlocks]
  ext i j; fin_cases i; fin_cases j; simp; norm_num

private lemma cfc_sqrt_one_fin1 : CFC.sqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
  CFC.sqrt_one (A := Matrix (Fin 1) (Fin 1) ℝ)

private lemma matrix_inv_one {n : Type*} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.one_mul 1)

/-- **Failure of the Markov chain rule for Jeffreys information** (Section 6): on the correlated
bivariate Gaussian $\Sigma$ with correlation $\rho = 1/2$ and noisy linear encoder $T = X + \xi$
($\xi \sim \mathcal{N}(0, 1)$), $J(T; X \mid Y) = 3/8 \ne 3/7 = J(T; X) - J(T; Y)$. -/
theorem jeffreys_chain_rule_fails :
    ∃ (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ),
      S.PosDef ∧
      toRealJeffreysInfo (jointGaussianMeasure 0 (encoderTXCov A 1 (condCov S))) ≠
        toRealJeffreysInfo (jointGaussianMeasure 0 (encoderTXCov A 1 S.toBlocks₁₁)) -
          toRealJeffreysInfo (jointGaussianMeasure 0 (encoderTYCov A 1 S)) := by
  refine ⟨chainCov, 1, posDef_chainCov, ?_⟩
  have h1pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  rw [toRealJeffreysInfo_encoderTX_eq 0 1 h1pd (posDef_condCov posDef_chainCov),
    toRealJeffreysInfo_encoderTX_eq 0 1 h1pd (posDef_toBlocks₁₁ posDef_chainCov),
    toRealJeffreysInfo_encoderTY_eq 0 1 h1pd posDef_chainCov,
    cfc_sqrt_one_fin1, matrix_inv_one, Matrix.one_mul,
    gaussianEncoderJeffreysTX_def, gaussianEncoderJeffreysTX_def, gaussianEncoderJeffreysTY_def]
  simp_rw [encoderOutputCov_def, encoderCondCov_def]
  rw [condCov_chainCov]
  have hS11 : chainCov.toBlocks₁₁ = 1 := rfl
  rw [hS11]
  have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * Matrix.diagonal ![3 / 4] * 1ᵀ - 1).trace =
      3 / 4 := by simp [Matrix.trace]
  have h2 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * 1 * 1ᵀ - 1).trace = 1 := by
    simp [Matrix.trace]
  have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * Matrix.diagonal ![3 / 4] * 1ᵀ)⁻¹ =
      Matrix.diagonal ![4 / 7] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have h3 : (((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * 1 * 1ᵀ) *
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * Matrix.diagonal ![3 / 4] * 1ᵀ)⁻¹ - 1).trace =
      1 / 7 := by
    rw [hinv]; simp [Matrix.trace]; norm_num
  rw [h1, h2, h3]
  norm_num

/-- **Failure of the Markov chain rule for Rényi $1/2$-information** (Section 6): on the same
correlated bivariate Gaussian ($\rho = 1/2$) and linear encoder $T = X + \xi$,
$I_{1/2}(T; X \mid Y) \ne I_{1/2}(T; X) - I_{1/2}(T; Y)$. -/
theorem renyi_half_chain_rule_fails :
    ∃ (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ),
      S.PosDef ∧
      toRealRenyiInfo (1 / 2) (jointGaussianMeasure 0 (encoderTXCov A 1 (condCov S))) ≠
        toRealRenyiInfo (1 / 2) (jointGaussianMeasure 0 (encoderTXCov A 1 S.toBlocks₁₁)) -
          toRealRenyiInfo (1 / 2) (jointGaussianMeasure 0 (encoderTYCov A 1 S)) := by
  refine ⟨chainCov, 1, posDef_chainCov, ?_⟩
  have h1pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hq : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc 1 2 := Or.inl (by norm_num)
  rw [toRealRenyiInfo_encoderTX_eq 0 1 h1pd (posDef_condCov posDef_chainCov) hq,
    toRealRenyiInfo_encoderTX_eq 0 1 h1pd (posDef_toBlocks₁₁ posDef_chainCov) hq,
    toRealRenyiInfo_encoderTY_eq 0 1 h1pd posDef_chainCov hq,
    cfc_sqrt_one_fin1, matrix_inv_one, Matrix.one_mul,
    gaussianEncoderRenyiTX_def, gaussianEncoderRenyiTX_def, gaussianEncoderRenyiTY_def]
  dsimp only
  simp_rw [encoderOutputCov_def, encoderCondCov_def]
  have hS11 : chainCov.toBlocks₁₁ = 1 := rfl
  have hNR : normRegMatrix chainCov = Matrix.diagonal ![3 / 4] := by
    rw [normRegMatrix_def, condCov_chainCov, hS11, matrix_inv_one, Matrix.mul_one]
  rw [condCov_chainCov, hS11, hNR]
  have hd1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * Matrix.diagonal ![3 / 4] * 1ᵀ).det = 7 / 4 := by
    simp; norm_num
  have hd2 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 - (1 - (1 / 2 : ℝ)) ^ 2) •
      (1 * Matrix.diagonal ![3 / 4] * 1ᵀ)).det = 25 / 16 := by simp; norm_num
  have hd3 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 * 1 * 1ᵀ).det = 2 := by simp; norm_num
  have hd4 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 - (1 - (1 / 2 : ℝ)) ^ 2) •
      (1 * 1 * 1ᵀ)).det = 7 / 4 := by simp; norm_num
  have hd5 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) +
      1 * (1 - (1 - (1 / 2 : ℝ)) ^ 2 • (1 - Matrix.diagonal ![3 / 4])) * 1 * 1ᵀ).det =
      31 / 16 := by simp; norm_num
  rw [hd1, hd2, hd3, hd4, hd5]
  have hcoeff : (-1 : ℝ) / (2 * (1 - 1 / 2)) = -1 := by norm_num
  rw [hcoeff]
  intro heq
  have hlog_eq : Real.log (((7 / 4 : ℝ) ^ (1 / 2 : ℝ)) / (25 / 16)) =
      Real.log ((((2 : ℝ) ^ (1 / 2 : ℝ)) / (7 / 4)) /
        ((((7 / 4 : ℝ) ^ (1 - 1 / 2 : ℝ)) * ((2 : ℝ) ^ (1 / 2 : ℝ))) / (31 / 16))) := by
    have hdiv := Real.log_div
      (x := ((2 : ℝ) ^ (1 / 2 : ℝ)) / (7 / 4))
      (y := (((7 / 4 : ℝ) ^ (1 - 1 / 2 : ℝ)) * ((2 : ℝ) ^ (1 / 2 : ℝ))) / (31 / 16))
      (by positivity) (by positivity)
    linarith
  have harg := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) hlog_eq
  have hpow_eq : (7 / 4 : ℝ) ^ (1 - 1 / 2 : ℝ) = (7 / 4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
  rw [hpow_eq] at harg
  have hsq : ((7 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 7 / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h2ne : ((2 : ℝ) ^ (1 / 2 : ℝ)) ≠ 0 := by positivity
  have h7ne : ((7 / 4 : ℝ) ^ (1 / 2 : ℝ)) ≠ 0 := by positivity
  have hcross : ((7 / 4 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 * (7 / 4 * 16) = 25 / 16 * (31 / 16 * 16) := by
    field_simp [h2ne, h7ne] at harg
    linarith
  rw [hsq] at hcross
  norm_num at hcross

end MarkovChainRule

/-! ### 5. Non-degenerate 2-mode concrete witness -/

section ConcreteWitness

private noncomputable def twoModeCov : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 1 (Matrix.diagonal ![4 / 5, 3 / 5]) (Matrix.diagonal ![4 / 5, 3 / 5]) 1

private lemma posDef_twoModeCov : twoModeCov.PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [twoModeCov]
  · rw [Finsupp.sum_of_support_subset x (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
    have hinner : ∀ i : Fin 2 ⊕ Fin 2,
        (x.sum fun j xj ↦ star (x i) * twoModeCov i j * xj) =
          ∑ j : Fin 2 ⊕ Fin 2, star (x i) * twoModeCov i j * x j := fun i ↦
      Finsupp.sum_of_support_subset x (Finset.subset_univ _) _ (fun _ _ ↦ by simp)
    simp_rw [hinner]
    simp only [star_trivial, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, twoModeCov,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.diagonal_apply, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul,
      add_zero, zero_add]
    have hid : x (Sum.inl 0) * x (Sum.inl 0) + x (Sum.inl 0) * (4 / 5) * x (Sum.inr 0) +
        (x (Sum.inl 1) * x (Sum.inl 1) + x (Sum.inl 1) * (3 / 5) * x (Sum.inr 1)) +
        (x (Sum.inr 0) * (4 / 5) * x (Sum.inl 0) + x (Sum.inr 0) * x (Sum.inr 0) +
          (x (Sum.inr 1) * (3 / 5) * x (Sum.inl 1) + x (Sum.inr 1) * x (Sum.inr 1))) =
        (x (Sum.inl 0) + (4 / 5) * x (Sum.inr 0)) ^ 2 + (9 / 25) * x (Sum.inr 0) ^ 2 +
        (x (Sum.inl 1) + (3 / 5) * x (Sum.inr 1)) ^ 2 + (16 / 25) * x (Sum.inr 1) ^ 2 := by ring
    rw [hid]
    by_contra hle; push Not at hle
    have hsq1 := sq_nonneg (x (Sum.inl 0) + (4 / 5) * x (Sum.inr 0))
    have hsq2 := sq_nonneg (x (Sum.inr 0))
    have hsq3 := sq_nonneg (x (Sum.inl 1) + (3 / 5) * x (Sum.inr 1))
    have hsq4 := sq_nonneg (x (Sum.inr 1))
    have hr0 : x (Sum.inr 0) = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hr1 : x (Sum.inr 1) = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hl0 : x (Sum.inl 0) = 0 := by
      have h0 : (x (Sum.inl 0) + (4 / 5) * x (Sum.inr 0)) ^ 2 = 0 := by nlinarith
      have hlin := sq_eq_zero_iff.mp h0; rw [hr0] at hlin; linarith
    have hl1 : x (Sum.inl 1) = 0 := by
      have h1 : (x (Sum.inl 1) + (3 / 5) * x (Sum.inr 1)) ^ 2 = 0 := by nlinarith
      have hlin := sq_eq_zero_iff.mp h1; rw [hr1] at hlin; linarith
    apply hx; ext (i | i) <;> fin_cases i <;> assumption

/-- **Concrete non-degenerate 2-mode witness**: instantiates a positive-definite 2-mode joint
Gaussian covariance $\Sigma$ with fixed distinct eigenvalues $\lambda = (9/25, 16/25)$,
demonstrates the structural phase transition between $\beta = 2$ (1 active mode:
$\beta_c^{(0)} = 25/16 < 2 < 25/9 = \beta_c^{(1)}$) and $\beta = 4$ (2 active modes), and
explicitly constructs non-degenerate optimal Rényi ($q = 1/2$) and Jeffreys linear Gaussian
encoders with strictly positive mode weights $u_i > 0$ solving the exact stationarity and frontier
equations on $\lambda = (9/25, 16/25)$. -/
theorem gaussianIB_twoMode_witness :
    let lam : Fin 2 → ℝ := ![9 / 25, 16 / 25]
    ∃ (S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ),
      S.PosDef ∧
      normRegMatrix S = Matrix.diagonal lam ∧
      criticalBeta (lam 0) < 2 ∧ 2 < criticalBeta (lam 1) ∧
      (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ),
        (∀ i, 0 < u i ∧ (4 : ℝ)⁻¹ = renyiModeGain (1 / 2) (u i) (lam i)) ∧
        gaussianEncoderRenyiTX (1 / 2) A S.toBlocks₁₁ = renyiFrontierTX (1 / 2) 4 lam u ∧
        gaussianEncoderRenyiTY (1 / 2) A S = renyiFrontierTY (1 / 2) 4 lam u) ∧
      (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ),
        (∀ i, 0 < u i ∧ u i = jeffreysOptWeight 4 (lam i)) ∧
        gaussianEncoderJeffreysTX A S.toBlocks₁₁ =
          2⁻¹ * ∑ i : Fin 2, (Real.sqrt (4 * (1 - lam i)) - 1) / lam i ∧
        gaussianEncoderJeffreysTY A S.toBlocks₁₁ (condCov S) =
          2⁻¹ * ∑ i : Fin 2, ((1 - lam i) / lam i) *
            ((Real.sqrt (4 * (1 - lam i)) - 1) / Real.sqrt (4 * (1 - lam i)))) := by
  intro lam
  have hS := posDef_twoModeCov
  have h11 : twoModeCov.toBlocks₁₁ = 1 := rfl
  have hNR : normRegMatrix twoModeCov = Matrix.diagonal lam := by
    rw [normRegMatrix_def, h11, matrix_inv_one, Matrix.mul_one]
    dsimp only [twoModeCov, lam]
    rw [condCov_fromBlocks]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hlam_ioo : ∀ i : Fin 2, lam i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> dsimp [lam] <;> constructor <;> norm_num
  have hlam_ioc : ∀ i : Fin 2, lam i ∈ Set.Ioc (0 : ℝ) 1 := fun i ↦
    ⟨(hlam_ioo i).1, (hlam_ioo i).2.le⟩
  have hcrit4 : ∀ i : Fin 2, criticalBeta (lam i) < 4 := fun i ↦ by
    fin_cases i <;> dsimp [lam] <;> rw [criticalBeta_def] <;> norm_num
  have hact4 : ∀ i : Fin 2, lam i < 1 ∧ criticalBeta (lam i) < 4 := fun i ↦
    ⟨(hlam_ioo i).2, hcrit4 i⟩
  have hV_eig : (1 : Matrix (Fin 2) (Fin 2) ℝ) * normRegMatrix twoModeCov =
      Matrix.diagonal lam * 1 := by rw [Matrix.one_mul, Matrix.mul_one, hNR]
  have hV_cov : (1 : Matrix (Fin 2) (Fin 2) ℝ) * twoModeCov.toBlocks₁₁ *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    rw [h11, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.diagonal_one]
  have hq_icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h4pos : (0 : ℝ) < 4 := by norm_num
  let uR : Fin 2 → ℝ := fun i ↦
    Classical.choose ((existsUnique_renyiOptWeight hq_icc (hlam_ioo i) h4pos).mpr (hcrit4 i))
  have huR_spec : ∀ i : Fin 2, 0 < uR i ∧ (4 : ℝ)⁻¹ = renyiModeGain (1 / 2) (uR i) (lam i) :=
    fun i ↦ (Classical.choose_spec
      ((existsUnique_renyiOptWeight hq_icc (hlam_ioo i) h4pos).mpr (hcrit4 i))).1
  let wR : Fin 2 → ℝ := fun i ↦ Real.sqrt (uR i)
  have hwR : ∀ i : Fin 2, (1 : ℝ) * wR i ^ 2 = uR i := fun i ↦ by
    rw [one_mul, Real.sq_sqrt (huR_spec i).1.le]
  have hR_front := renyiFrontier_diag_eq_sum hq_icc hS hV_eig hV_cov hlam_ioc
    (fun i ↦ (huR_spec i).1.le) (fun i hnot ↦ False.elim (hnot (hact4 i))) hwR
  let uJ : Fin 2 → ℝ := fun i ↦ jeffreysOptWeight 4 (lam i)
  have huJ_pos : ∀ i : Fin 2, 0 < uJ i := fun i ↦
    (jeffreysOptWeight_pos_iff (hlam_ioo i)).mpr (hcrit4 i)
  let wJ : Fin 2 → ℝ := fun i ↦ Real.sqrt (uJ i)
  have hwJ : ∀ i : Fin 2, (1 : ℝ) * wJ i ^ 2 =
      if lam i < 1 ∧ criticalBeta (lam i) < 4 then jeffreysOptWeight 4 (lam i) else 0 := fun i ↦ by
    rw [one_mul, Real.sq_sqrt (huJ_pos i).le]
    simp only [hact4 i, and_self, ↓reduceIte, uJ]
  have hJ_front := gaussianEncoderJeffreys_frontier_eq_sum hS (by norm_num : (0 : ℝ) < 4)
    hV_eig hV_cov hlam_ioc hwJ
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ lam i < 1 ∧ criticalBeta (lam i) < 4) =
      Finset.univ := Finset.filter_true_of_mem fun i _ ↦ hact4 i
  rw [hfilt] at hJ_front
  refine ⟨twoModeCov, hS, hNR, ?_, ?_,
    ⟨Matrix.diagonal wR * 1, uR, huR_spec, hR_front.1, hR_front.2⟩,
    ⟨Matrix.diagonal wJ * 1, uJ, fun i ↦ ⟨huJ_pos i, rfl⟩, hJ_front.1, hJ_front.2⟩⟩
  · dsimp [lam]; rw [criticalBeta_def]; norm_num
  · dsimp [lam]; rw [criticalBeta_def]; norm_num

end ConcreteWitness

end Papers.arxiv_2303_17762
