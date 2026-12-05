module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Tomer Galanti, Shai Dekel,
   "Exploring the Approximation Capabilities of Multiplicative Neural Networks for Smooth
   Functions", arXiv:2301.04605 (v1), https://arxiv.org/abs/2301.04605v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.BernsteinAnalytic
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2301_04605.Architectures
public import Papers.arxiv_2301_04605.Defs

import PaperLib.Analysis.Approximation.BarronRidge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Approximation of Analytic and Generalized Bandlimited Functions by Multiplicative Networks

This module formalizes the Chebyshev polynomial approximation bound on scaled Bernstein ellipses,
deep multiplicative network approximation of real-analytic functions on bounded intervals,
Maurey's convex-hull approximation lemma in real inner product spaces, and deep multiplicative
network approximation of generalized bandlimited functions on `[0, 1]^d` (together with its
exponential Fourier kernel specialization) for `arXiv:2301.04605v1` under standard Lean axioms.

## Main declarations

* Bernstein ellipse bridge & Chebyshev polynomial approximation:
  `Papers.arxiv_2301_04605.openBernsteinEllipse_eq_scaledBernsteinEllipse`,
  `Papers.arxiv_2301_04605.chebyshev_poly_approx_bernsteinEllipse`,
  `Papers.arxiv_2301_04605.chebyshev_poly_approx_bernsteinEllipse_of_two_lt`.
* Deep multiplicative approximation of real-analytic functions:
  `Papers.arxiv_2301_04605.analyticMultiplicativeNet`,
  `Papers.arxiv_2301_04605.multiplicative_approx_analytic_of_pos`,
  `Papers.arxiv_2301_04605.multiplicative_approx_analytic`,
  `Papers.arxiv_2301_04605.multiplicative_approx_analytic_isBigO`.
* Maurey's convex-hull approximation theorem:
  `Papers.arxiv_2301_04605.maurey_convexHull_approx`,
  `Papers.arxiv_2301_04605.maurey_convexHull_approx_exists`,
  `Papers.arxiv_2301_04605.maurey_closure_convexHull_approx`.
* Deep multiplicative approximation of generalized bandlimited functions:
  `Papers.arxiv_2301_04605.multiplicative_approx_bandlimited`,
  `Papers.arxiv_2301_04605.multiplicative_approx_bandlimited_isBigO`,
  `Papers.arxiv_2301_04605.norm_exp_mul_I_le_of_mem_openBernsteinEllipse`,
  `Papers.arxiv_2301_04605.multiplicative_approx_exp_bandlimited`,
  `Papers.arxiv_2301_04605.multiplicative_approx_exp_bandlimited_isBigO`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2301.04605v1`):
  * Section 3 (, lines 421–435):
    `openBernsteinEllipse_eq_scaledBernsteinEllipse`, `chebyshev_poly_approx_bernsteinEllipse`,
    `chebyshev_poly_approx_bernsteinEllipse_of_two_lt`.
  * Section 3 & Appendix (, lines 441–446, 820–841):
    `analyticMultiplicativeNet`, `multiplicative_approx_analytic_of_pos`,
    `multiplicative_approx_analytic`, `multiplicative_approx_analytic_isBigO`.
  * Appendix (, lines 847–849): `maurey_convexHull_approx`,
    `maurey_convexHull_approx_exists`, `maurey_closure_convexHull_approx`.
  * Section 3 & Appendix (, lines 467–469, 852–925):
    `multiplicative_approx_bandlimited`, `multiplicative_approx_bandlimited_isBigO`,
    `norm_exp_mul_I_le_of_mem_openBernsteinEllipse`, `multiplicative_approx_exp_bandlimited`,
    `multiplicative_approx_exp_bandlimited_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04605

open MeasureTheory Real Set Filter Complex Asymptotics NeuralNetwork
open scoped BigOperators ENNReal InnerProductSpace Topology

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕃𝔽[" d ", " M "]" => Lp ℂ 2 (volume.restrict (freqCube d M))

/-! ### 1. Bernstein Ellipse Bridge and Chebyshev Polynomial Approximation -/

/-- Bridge identifying `openBernsteinEllipse M s` with `Complex.scaledBernsteinEllipse M s` for
`0 < M` and `1 < s`. -/
theorem openBernsteinEllipse_eq_scaledBernsteinEllipse {M s : ℝ} (hM : 0 < M) (hs : 1 < s) :
    openBernsteinEllipse M s = Complex.scaledBernsteinEllipse M s :=
  (openBernsteinEllipse_eq_image_bernsteinEllipse hM hs).trans
    (Complex.scaledBernsteinEllipse_def M s).symm

/-- Chebyshev polynomial approximation on `openBernsteinEllipse M s` (`0 < M`, `1 < s`): if
`K : ℝ → ℝ` extends holomorphically to `F` on `openBernsteinEllipse M s` with `‖F z‖ ≤ C_K`, then
for every `n : ℕ` there exists a real polynomial `h_n` of degree at most `n` with uniform error
`|h_n.eval x - K x| ≤ 2 * C_K * s ^ (-(n : ℤ)) / (s - 1)` on `[-M, M]`. -/
theorem chebyshev_poly_approx_bernsteinEllipse {M s C_K : ℝ} (hM : 0 < M) (hs : 1 < s)
    {K : ℝ → ℝ} {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (openBernsteinEllipse M s))
    (hF_ext : ∀ x ∈ Set.Icc (-M) M, F (x : ℂ) = (K x : ℂ))
    (hF_bound : ∀ z ∈ openBernsteinEllipse M s, ‖F z‖ ≤ C_K) (n : ℕ) :
    ∃ h_n : Polynomial ℝ, h_n.natDegree ≤ n ∧
      ∀ x ∈ Set.Icc (-M) M, |h_n.eval x - K x| ≤ 2 * C_K * s ^ (-(n : ℤ)) / (s - 1) := by
  have heq := openBernsteinEllipse_eq_scaledBernsteinEllipse hM hs
  rw [heq] at hF_diff hF_bound
  obtain ⟨h_n, _, hdeg, -, -, -, herr⟩ :=
    Polynomial.Chebyshev.exists_chebyshev_poly_approx_scaledBernsteinEllipse
      hM hs hF_diff hF_ext hF_bound n
  exact ⟨h_n, hdeg, herr⟩

/-- Specialization of `chebyshev_poly_approx_bernsteinEllipse` under `2 < s` and `0 < C_K`. -/
theorem chebyshev_poly_approx_bernsteinEllipse_of_two_lt {M s C_K : ℝ} (hM : 0 < M) (hs : 2 < s)
    (_hCK : 0 < C_K) {K : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (openBernsteinEllipse M s))
    (hF_ext : ∀ x ∈ Set.Icc (-M) M, F (x : ℂ) = (K x : ℂ))
    (hF_bound : ∀ z ∈ openBernsteinEllipse M s, ‖F z‖ ≤ C_K) (n : ℕ) :
    ∃ h_n : Polynomial ℝ, h_n.natDegree ≤ n ∧
      ∀ x ∈ Set.Icc (-M) M, |h_n.eval x - K x| ≤ 2 * C_K * s ^ (-(n : ℤ)) / (s - 1) :=
  chebyshev_poly_approx_bernsteinEllipse hM (by linarith) hF_diff hF_ext hF_bound n

/-! ### 2. Deep Multiplicative Approximation of Real-Analytic Functions -/

private noncomputable def analyticApproxDegree (s C_K ε : ℝ) : ℕ :=
  ⌈Real.logb 2 (2 * C_K / (ε * (s - 1))) / Real.logb 2 s⌉₊

private noncomputable def analyticApproxPoly (M s C_K ε : ℝ) (K : ℝ → ℝ) (F : ℂ → ℂ) :
    Polynomial ℝ :=
  let n := analyticApproxDegree s C_K ε
  @dite _ (0 < M ∧ 1 < s ∧ DifferentiableOn ℂ F (openBernsteinEllipse M s) ∧
      (∀ x ∈ Set.Icc (-M) M, F (x : ℂ) = (K x : ℂ)) ∧
      ∀ z ∈ openBernsteinEllipse M s, ‖F z‖ ≤ C_K)
    (Classical.propDecidable _)
    (fun h ↦ (chebyshev_poly_approx_bernsteinEllipse
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 n).choose)
    (fun _ ↦ 0)

/-- Explicit diagonal-input multiplicative neural network `MA : ℝ^3 → ℝ^1` realizing the
Chebyshev polynomial approximant of `K` on `[-M, M]` at degree
`⌈log₂ (2 C_K / (ε (s - 1))) / log₂ s⌉₊`. -/
noncomputable def analyticMultiplicativeNet (M s C_K ε : ℝ) (K : ℝ → ℝ) (F : ℂ → ℂ) :
    MultiplicativeNet :=
  polyMultiplicativeNetDiag (analyticApproxDegree s C_K ε) (analyticApproxPoly M s C_K ε K F)

@[simp, grind =]
theorem inDim_analyticMultiplicativeNet (M s C_K ε : ℝ) (K : ℝ → ℝ) (F : ℂ → ℂ) :
    (analyticMultiplicativeNet M s C_K ε K F).inDim = 3 :=
  inDim_polyMultiplicativeNetDiag _ _

@[simp, grind =]
theorem outDim_analyticMultiplicativeNet (M s C_K ε : ℝ) (K : ℝ → ℝ) (F : ℂ → ℂ) :
    (analyticMultiplicativeNet M s C_K ε K F).outDim = 1 :=
  outDim_polyMultiplicativeNetDiag _ _

private lemma one_lt_logb_two_of_two_lt {s : ℝ} (hs : 2 < s) : 1 < Real.logb 2 s := by
  have h2 : (1 : ℝ) < 2 := one_lt_two
  rw [← Real.logb_self_eq_one h2]
  exact Real.logb_lt_logb h2 (by norm_num) hs

private lemma analyticApproxDegree_error_le {s C_K ε : ℝ} (hs : 2 < s) (hCK : 0 < C_K)
    (hε : 0 < ε) :
    2 * C_K * s ^ (-(analyticApproxDegree s C_K ε : ℤ)) / (s - 1) ≤ ε := by
  set n := analyticApproxDegree s C_K ε
  have hs1 : 0 < s - 1 := by linarith
  have hs_pos : 0 < s := by linarith
  have hlogs : 0 < Real.logb 2 s := zero_lt_one.trans (one_lt_logb_two_of_two_lt hs)
  have hratio_pos : 0 < 2 * C_K / (ε * (s - 1)) := by positivity
  have hle_n : Real.logb 2 (2 * C_K / (ε * (s - 1))) ≤ (n : ℝ) * Real.logb 2 s :=
    (div_le_iff₀ hlogs).mp (Nat.le_ceil _)
  have hrpow : 2 * C_K / (ε * (s - 1)) ≤ s ^ n := by
    calc 2 * C_K / (ε * (s - 1))
        = (2 : ℝ) ^ Real.logb 2 (2 * C_K / (ε * (s - 1))) :=
          (Real.rpow_logb zero_lt_two (by norm_num) hratio_pos).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 s) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hle_n
      _ = ((2 : ℝ) ^ Real.logb 2 s) ^ (n : ℝ) := by
          rw [mul_comm, Real.rpow_mul zero_lt_two.le]
      _ = s ^ n := by
          rw [Real.rpow_logb zero_lt_two (by norm_num) hs_pos, Real.rpow_natCast]
  have hsn_pos : 0 < s ^ n := pow_pos hs_pos n
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_div, div_le_iff₀ (mul_pos hsn_pos hs1)]
  have hmul := (div_le_iff₀ (mul_pos hε hs1)).mp hrpow
  linarith

private lemma analyticApproxDegree_le_two_add {s C_K ε : ℝ} (hs : 2 < s) (hCK : 0 < C_K)
    (hε : 0 < ε) :
    (analyticApproxDegree s C_K ε : ℝ) ≤
      2 + max 0 (Real.logb 2 (C_K / ε) / Real.logb 2 s) := by
  set x := Real.logb 2 (2 * C_K / (ε * (s - 1))) / Real.logb 2 s
  change (⌈x⌉₊ : ℝ) ≤ _
  by_cases hx : x ≤ 0
  · rw [Nat.ceil_eq_zero.mpr hx]
    have : 0 ≤ max 0 (Real.logb 2 (C_K / ε) / Real.logb 2 s) := le_max_left _ _
    push_cast; linarith
  · push Not at hx
    have hceil : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx.le).le
    have hs1 : 1 < s - 1 := by linarith
    have hlogs : 1 < Real.logb 2 s := one_lt_logb_two_of_two_lt hs
    have hlogs_pos : 0 < Real.logb 2 s := zero_lt_one.trans hlogs
    have hdiv_le : 2 * C_K / (ε * (s - 1)) ≤ 2 * (C_K / ε) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_left (by positivity) hε (by nlinarith)
    have hlog_le : Real.logb 2 (2 * C_K / (ε * (s - 1))) ≤ 1 + Real.logb 2 (C_K / ε) := by
      calc Real.logb 2 (2 * C_K / (ε * (s - 1)))
          ≤ Real.logb 2 (2 * (C_K / ε)) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hdiv_le
        _ = Real.logb 2 2 + Real.logb 2 (C_K / ε) :=
            Real.logb_mul two_ne_zero (div_pos hCK hε).ne'
        _ = 1 + Real.logb 2 (C_K / ε) := by rw [Real.logb_self_eq_one one_lt_two]
    have hx_le : x ≤ 1 + Real.logb 2 (C_K / ε) / Real.logb 2 s := by
      calc x ≤ (1 + Real.logb 2 (C_K / ε)) / Real.logb 2 s :=
            div_le_div_of_nonneg_right hlog_le hlogs_pos.le
        _ = 1 / Real.logb 2 s + Real.logb 2 (C_K / ε) / Real.logb 2 s := add_div _ _ _
        _ ≤ 1 + Real.logb 2 (C_K / ε) / Real.logb 2 s := by
            linarith [(div_le_one hlogs_pos).mpr hlogs.le]
    linarith [le_max_right 0 (Real.logb 2 (C_K / ε) / Real.logb 2 s)]

private theorem analyticMultiplicativeNet_spec {M s C_K ε : ℝ} (hM : 0 < M) (hs : 2 < s)
    (hCK : 0 < C_K) (hε : 0 < ε) {K : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (openBernsteinEllipse M s))
    (hF_ext : ∀ x ∈ Set.Icc (-M) M, F (x : ℂ) = (K x : ℂ))
    (hF_bound : ∀ z ∈ openBernsteinEllipse M s, ‖F z‖ ≤ C_K) :
    let Φ := analyticMultiplicativeNet M s C_K ε K F
    let hin := inDim_analyticMultiplicativeNet M s C_K ε K F
    let hout := outDim_analyticMultiplicativeNet M s C_K ε K F
    (∀ x ∈ Set.Icc (-M) M, |Φ.realizeScalar hin hout ![x, x, x] - K x| ≤ ε) ∧
    (Φ.length : ℝ) ≤ 2 + max 0 (Real.logb 2 (C_K / ε) / Real.logb 2 s) ∧
    (Φ.neuronCount : ℝ) ≤ 3 * (2 + max 0 (Real.logb 2 (C_K / ε) / Real.logb 2 s)) := by
  have hcond : 0 < M ∧ 1 < s ∧ DifferentiableOn ℂ F (openBernsteinEllipse M s) ∧
      (∀ x ∈ Set.Icc (-M) M, F (x : ℂ) = (K x : ℂ)) ∧
      ∀ z ∈ openBernsteinEllipse M s, ‖F z‖ ≤ C_K :=
    ⟨hM, by linarith, hF_diff, hF_ext, hF_bound⟩
  set n := analyticApproxDegree s C_K ε
  have hp : analyticApproxPoly M s C_K ε K F =
      (chebyshev_poly_approx_bernsteinEllipse
        hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2 n).choose := by
    dsimp only [analyticApproxPoly]
    split_ifs
    rfl
  obtain ⟨hdeg, herr⟩ := (chebyshev_poly_approx_bernsteinEllipse
    hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2 n).choose_spec
  have hp_deg : (analyticApproxPoly M s C_K ε K F).natDegree ≤ n := hp ▸ hdeg
  have hn_bd := analyticApproxDegree_le_two_add hs hCK hε
  have hmax0 : 0 ≤ max 0 (Real.logb 2 (C_K / ε) / Real.logb 2 s) := le_max_left _ _
  refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
  · dsimp only [analyticMultiplicativeNet]
    change |((polyMultiplicativeNetDiag n (analyticApproxPoly M s C_K ε K F)).realizeScalar
      (inDim_polyMultiplicativeNetDiag _ _) (outDim_polyMultiplicativeNetDiag _ _)
      ![x, x, x]) - K x| ≤ ε
    rw [realizeScalar_polyMultiplicativeNetDiag hp_deg x x, hp]
    exact (herr x hx).trans (analyticApproxDegree_error_le hs hCK hε)
  · dsimp only [analyticMultiplicativeNet]
    rw [length_polyMultiplicativeNetDiag, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) hn_bd
  · dsimp only [analyticMultiplicativeNet]
    have hnc : ((polyMultiplicativeNetDiag n (analyticApproxPoly M s C_K ε K F)).neuronCount : ℝ)
        ≤ 3 * (n : ℝ) := by
      exact_mod_cast neuronCount_polyMultiplicativeNetDiag_le n _
    linarith

/-- Deep multiplicative approximation of a real-analytic function `K` on `[-M, M]` for arbitrary
`0 < M`, `2 < s`, `0 < C_K`, and `0 < ε`. -/
theorem multiplicative_approx_analytic_of_pos {M s C_K ε : ℝ} (hM : 0 < M) (hs : 2 < s)
    (hCK : 0 < C_K) (hε : 0 < ε) {K : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (openBernsteinEllipse M s))
    (hF_ext : ∀ x ∈ Set.Icc (-M) M, F (x : ℂ) = (K x : ℂ))
    (hF_bound : ∀ z ∈ openBernsteinEllipse M s, ‖F z‖ ≤ C_K) :
    ∃ (Φ : MultiplicativeNet) (hin : Φ.inDim = 3) (hout : Φ.outDim = 1),
      (∀ x ∈ Set.Icc (-M) M, |Φ.realizeScalar hin hout ![x, x, x] - K x| ≤ ε) ∧
      (Φ.length : ℝ) ≤ 3 * max 1 (Real.logb 2 (C_K / ε) / Real.logb 2 s) ∧
      (Φ.neuronCount : ℝ) ≤ 9 * max 1 (Real.logb 2 (C_K / ε) / Real.logb 2 s) := by
  obtain ⟨herr, hlen, hnc⟩ :=
    analyticMultiplicativeNet_spec hM hs hCK hε hF_diff hF_ext hF_bound
  have h1 : 1 ≤ max 1 (Real.logb 2 (C_K / ε) / Real.logb 2 s) := le_max_left _ _
  have h2 : max 0 (Real.logb 2 (C_K / ε) / Real.logb 2 s) ≤
      max 1 (Real.logb 2 (C_K / ε) / Real.logb 2 s) :=
    max_le (zero_le_one.trans h1) (le_max_right _ _)
  exact ⟨analyticMultiplicativeNet M s C_K ε K F,
    inDim_analyticMultiplicativeNet M s C_K ε K F,
    outDim_analyticMultiplicativeNet M s C_K ε K F,
    herr, by linarith, by linarith⟩

/-- Deep multiplicative approximation of real-analytic functions on `[-M, M]` (`1 ≤ M`, `2 < s`,
`0 < C_K`, `ε ∈ (0, 1)`), achieving uniform error `≤ ε` along `(x, x, x)` with depth
`≤ 3 * max 1 (log₂(C_K / ε) / log₂ s)` and at most `9 * max 1 (log₂(C_K / ε) / log₂ s)` hidden
neurons. -/
theorem multiplicative_approx_analytic {M s C_K ε : ℝ} (hM : 1 ≤ M) (hs : 2 < s)
    (hCK : 0 < C_K) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {K : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (openBernsteinEllipse M s))
    (hF_ext : ∀ x ∈ Set.Icc (-M) M, F (x : ℂ) = (K x : ℂ))
    (hF_bound : ∀ z ∈ openBernsteinEllipse M s, ‖F z‖ ≤ C_K) :
    ∃ (Φ : MultiplicativeNet) (hin : Φ.inDim = 3) (hout : Φ.outDim = 1),
      (∀ x ∈ Set.Icc (-M) M, |Φ.realizeScalar hin hout ![x, x, x] - K x| ≤ ε) ∧
      (Φ.length : ℝ) ≤ 3 * max 1 (Real.logb 2 (C_K / ε) / Real.logb 2 s) ∧
      (Φ.neuronCount : ℝ) ≤ 9 * max 1 (Real.logb 2 (C_K / ε) / Real.logb 2 s) :=
  multiplicative_approx_analytic_of_pos (zero_lt_one.trans_le hM) hs hCK hε.1
    hF_diff hF_ext hF_bound

/-- Asymptotic `O((1 / log₂ s) log₂ (C_K / ε))` depth and hidden-neuron complexity of
`analyticMultiplicativeNet` as `ε → 0⁺`. -/
theorem multiplicative_approx_analytic_isBigO {M s C_K : ℝ} (hM : 1 ≤ M) (hs : 2 < s)
    (hCK : 0 < C_K) {K : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (openBernsteinEllipse M s))
    (hF_ext : ∀ x ∈ Set.Icc (-M) M, F (x : ℂ) = (K x : ℂ))
    (hF_bound : ∀ z ∈ openBernsteinEllipse M s, ‖F z‖ ≤ C_K) :
    ∃ (Φ : ℝ → MultiplicativeNet) (hin : ∀ ε, (Φ ε).inDim = 3) (hout : ∀ ε, (Φ ε).outDim = 1),
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Icc (-M) M,
        |(Φ ε).realizeScalar (hin ε) (hout ε) ![x, x, x] - K x| ≤ ε) ∧
      (fun ε ↦ ((Φ ε).length : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε ↦ Real.logb 2 (C_K / ε) / Real.logb 2 s) ∧
      (fun ε ↦ ((Φ ε).neuronCount : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε ↦ Real.logb 2 (C_K / ε) / Real.logb 2 s) := by
  refine ⟨fun ε ↦ analyticMultiplicativeNet M s C_K ε K F,
    fun ε ↦ inDim_analyticMultiplicativeNet M s C_K ε K F,
    fun ε ↦ outDim_analyticMultiplicativeNet M s C_K ε K F, ?_, ?_, ?_⟩
  · intro ε hε
    exact (analyticMultiplicativeNet_spec (zero_lt_one.trans_le hM) hs hCK hε.1
      hF_diff hF_ext hF_bound).1
  · have hs_pos : 0 < s := by linarith
    have hlogs : 0 < Real.logb 2 s := zero_lt_one.trans (one_lt_logb_two_of_two_lt hs)
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) (C_K / s) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds (div_pos hCK hs_pos))
    refine IsBigO.of_bound 3 (hev.mono fun ε hε ↦ ?_)
    obtain ⟨-, hlen, -⟩ := analyticMultiplicativeNet_spec (zero_lt_one.trans_le hM) hs hCK hε.1
      hF_diff hF_ext hF_bound
    have hs_le : s ≤ C_K / ε := (le_div_iff₀ hε.1).mpr (by linarith [(lt_div_iff₀ hs_pos).mp hε.2])
    have h1 : 1 ≤ Real.logb 2 (C_K / ε) / Real.logb 2 s := by
      rw [le_div_iff₀ hlogs, one_mul]
      exact Real.logb_le_logb_of_le one_lt_two hs_pos hs_le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (zero_le_one.trans h1)]
    have h2 : max 0 (Real.logb 2 (C_K / ε) / Real.logb 2 s) =
        Real.logb 2 (C_K / ε) / Real.logb 2 s := max_eq_right (zero_le_one.trans h1)
    linarith
  · have hs_pos : 0 < s := by linarith
    have hlogs : 0 < Real.logb 2 s := zero_lt_one.trans (one_lt_logb_two_of_two_lt hs)
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) (C_K / s) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds (div_pos hCK hs_pos))
    refine IsBigO.of_bound 9 (hev.mono fun ε hε ↦ ?_)
    obtain ⟨-, -, hnc⟩ := analyticMultiplicativeNet_spec (zero_lt_one.trans_le hM) hs hCK hε.1
      hF_diff hF_ext hF_bound
    have hs_le : s ≤ C_K / ε := (le_div_iff₀ hε.1).mpr (by linarith [(lt_div_iff₀ hs_pos).mp hε.2])
    have h1 : 1 ≤ Real.logb 2 (C_K / ε) / Real.logb 2 s := by
      rw [le_div_iff₀ hlogs, one_mul]
      exact Real.logb_le_logb_of_le one_lt_two hs_pos hs_le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (zero_le_one.trans h1)]
    have h2 : max 0 (Real.logb 2 (C_K / ε) / Real.logb 2 s) =
        Real.logb 2 (C_K / ε) / Real.logb 2 s := max_eq_right (zero_le_one.trans h1)
    linarith

/-! ### 3. Maurey's Convex-Hull Approximation Lemma -/

private lemma avg_mem_convexHull_range {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (hn : 1 ≤ n) (pts : Fin n → V) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, pts i ∈ convexHull ℝ (Set.range pts) := by
  have hcm : (Finset.univ : Finset (Fin n)).centerMass (fun _ ↦ (1 : ℝ)) pts =
      (n : ℝ)⁻¹ • ∑ i : Fin n, pts i := by
    simp [Finset.centerMass]
  rw [← hcm]
  exact (convex_convexHull ℝ (Set.range pts)).centerMass_mem
    (fun _ _ ↦ zero_le_one)
    (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact Nat.cast_pos.mpr hn)
    (fun i _ ↦ subset_convexHull ℝ (Set.range pts) ⟨i, rfl⟩)

/-- Maurey's theorem on `convexHull ℝ Q`: for every real inner product space `V`, subset
`Q ⊆ V` bounded in norm by `b > 0`, `f ∈ convexHull ℝ Q`, `n ≥ 1`, and `c > b^2 - ‖f‖^2`,
there exist `n` points `pts : Fin n → V` in `Q` and `f_n ∈ convexHull ℝ (Set.range pts)` with
`‖f_n - f‖^2 ≤ c / n`. -/
theorem maurey_convexHull_approx {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : Set V} {b : ℝ} (_hb : 0 < b) (hq : ∀ q ∈ Q, ‖q‖ ≤ b) {f : V}
    (hf : f ∈ convexHull ℝ Q) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : b ^ 2 - ‖f‖ ^ 2 < c) :
    ∃ (pts : Fin n → V) (f_n : V),
      (∀ i, pts i ∈ Q) ∧ f_n ∈ convexHull ℝ (Set.range pts) ∧ ‖f_n - f‖ ^ 2 ≤ c / (n : ℝ) := by
  obtain ⟨pts, hpts, hsq⟩ :=
    InnerProductSpace.exists_avg_dist_sq_le_of_mem_convexHull hq hf hn
  refine ⟨pts, (n : ℝ)⁻¹ • ∑ i : Fin n, pts i, hpts, avg_mem_convexHull_range hn pts, ?_⟩
  rw [norm_sub_rev]
  exact hsq.trans (div_le_div_of_nonneg_right hc.le (Nat.cast_nonneg n))

/-- Existential-constant form of Maurey's convex-hull approximation theorem. -/
theorem maurey_convexHull_approx_exists {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : Set V} {b : ℝ} (hb : 0 < b) (hq : ∀ q ∈ Q, ‖q‖ ≤ b) {f : V}
    (hf : f ∈ convexHull ℝ Q) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (pts : Fin n → V) (f_n : V) (c : ℝ),
      (∀ i, pts i ∈ Q) ∧ f_n ∈ convexHull ℝ (Set.range pts) ∧
      b ^ 2 - ‖f‖ ^ 2 < c ∧ ‖f_n - f‖ ^ 2 ≤ c / (n : ℝ) := by
  have hc : b ^ 2 - ‖f‖ ^ 2 < b ^ 2 - ‖f‖ ^ 2 + b ^ 2 := by nlinarith
  obtain ⟨pts, f_n, hpts, hconv, hbd⟩ := maurey_convexHull_approx hb hq hf hn hc
  exact ⟨pts, f_n, b ^ 2 - ‖f‖ ^ 2 + b ^ 2, hpts, hconv, hc, hbd⟩

/-- Maurey's theorem extended to `closure (convexHull ℝ Q)`: for every `c > b^2 - ‖f‖^2` and
`n ≥ 1`, there exist `n` points `pts : Fin n → V` in `Q` and `f_n ∈ convexHull ℝ (Set.range pts)`
satisfying `‖f_n - f‖^2 ≤ c / n`. -/
theorem maurey_closure_convexHull_approx {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {Q : Set V} {b : ℝ} (_hb : 0 < b) (hq : ∀ q ∈ Q, ‖q‖ ≤ b) {f : V}
    (hf : f ∈ closure (convexHull ℝ Q)) {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : b ^ 2 - ‖f‖ ^ 2 < c) :
    ∃ (pts : Fin n → V) (f_n : V),
      (∀ i, pts i ∈ Q) ∧ f_n ∈ convexHull ℝ (Set.range pts) ∧ ‖f_n - f‖ ^ 2 ≤ c / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hε : 0 < (c - (b ^ 2 - ‖f‖ ^ 2)) / (n : ℝ) := div_pos (sub_pos.mpr hc) hn_pos
  obtain ⟨pts, hpts, hsq⟩ :=
    InnerProductSpace.exists_avg_dist_sq_le_add_of_mem_closure_convexHull hq hf hn hε
  refine ⟨pts, (n : ℝ)⁻¹ • ∑ i : Fin n, pts i, hpts, avg_mem_convexHull_range hn pts, ?_⟩
  rw [norm_sub_rev]
  calc ‖f - (n : ℝ)⁻¹ • ∑ i : Fin n, pts i‖ ^ 2
      ≤ (b ^ 2 - ‖f‖ ^ 2) / (n : ℝ) + (c - (b ^ 2 - ‖f‖ ^ 2)) / (n : ℝ) := hsq
    _ = c / (n : ℝ) := by rw [← add_div]; ring_nf

/-! ### 4. Deep Multiplicative Approximation of Generalized Bandlimited Functions -/

private lemma mem_convexHull_range_exists_weights {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (pts : Fin n → V) {v : V} (hv : v ∈ convexHull ℝ (Set.range pts)) :
    ∃ w : Fin n → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ ∑ j, w j • pts j = v := by
  classical
  obtain ⟨ι, _, c, z, hc0, hc1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hv
  let idx : ι → Fin n := fun k ↦ (hz k).choose
  have hidx : ∀ k, pts (idx k) = z k := fun k ↦ (hz k).choose_spec
  let w : Fin n → ℝ := fun j ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ idx k = j), c k
  refine ⟨w, fun j ↦ Finset.sum_nonneg fun k _ ↦ hc0 k, ?_, ?_⟩
  · exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) c).trans hc1
  · calc ∑ j : Fin n, w j • pts j
        = ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ idx k = j), c k • z k :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [(Finset.mem_filter.mp hk).2.symm, hidx]
      _ = ∑ k : ι, c k • z k :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun k ↦ c k • z k)
      _ = v := hsum

private def clampSymm (R t : ℝ) : ℝ := max (-R) (min R t)

private lemma clampSymm_mem_Icc {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    clampSymm R t ∈ Set.Icc (-R) R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampSymm_eq_self {R t : ℝ} (ht : t ∈ Set.Icc (-R) R) : clampSymm R t = t := by
  rw [clampSymm, min_eq_right ht.2, max_eq_right ht.1]

private lemma continuous_clampSymm (R : ℝ) : Continuous (clampSymm R) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma cos_mul_re_sub_sin_mul_im (β : ℝ) (z : ℂ) :
    Real.cos β * z.re - Real.sin β * z.im = (Complex.exp ((β : ℂ) * Complex.I) * z).re := by
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add]

private lemma abs_cos_mul_re_sub_sin_mul_im_le (β : ℝ) (z : ℂ) :
    |Real.cos β * z.re - Real.sin β * z.im| ≤ ‖z‖ := by
  rw [cos_mul_re_sub_sin_mul_im]
  calc |(Complex.exp ((β : ℂ) * Complex.I) * z).re|
      ≤ ‖Complex.exp ((β : ℂ) * Complex.I) * z‖ := Complex.abs_re_le_norm _
    _ = ‖Complex.exp ((β : ℂ) * Complex.I)‖ * ‖z‖ := norm_mul _ _
    _ = ‖z‖ := by rw [Complex.norm_exp_ofReal_mul_I, one_mul]

private noncomputable def kernelRidgeAtom {d : ℕ} (K_c : ℝ → ℂ) (γ β : ℝ) (ω x : 𝔼[d]) : ℝ :=
  γ * (Real.cos β * (K_c ⟪ω, x⟫_ℝ).re - Real.sin β * (K_c ⟪ω, x⟫_ℝ).im)

private lemma continuous_kernelRidgeAtom {d : ℕ} {K_c : ℝ → ℂ} (hK_c : Continuous K_c)
    (γ β : ℝ) (ω : 𝔼[d]) : Continuous (kernelRidgeAtom K_c γ β ω) := by
  have hinner : Continuous (fun x : 𝔼[d] ↦ K_c ⟪ω, x⟫_ℝ) :=
    hK_c.comp (continuous_const.inner continuous_id)
  exact continuous_const.mul
    ((continuous_const.mul (Complex.continuous_re.comp hinner)).sub
      (continuous_const.mul (Complex.continuous_im.comp hinner)))

private lemma abs_kernelRidgeAtom_le {d : ℕ} {K_c : ℝ → ℂ} {D_K : ℝ}
    (hK_bd : ∀ t, ‖K_c t‖ ≤ D_K) (γ β : ℝ) (ω x : 𝔼[d]) :
    |kernelRidgeAtom K_c γ β ω x| ≤ |γ| * D_K := by
  rw [kernelRidgeAtom, abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((abs_cos_mul_re_sub_sin_mul_im_le β _).trans (hK_bd _)) (abs_nonneg γ)

private lemma bandlimited_continuousOn_and_bound {d : ℕ} {M D_K : ℝ} {K K_c : ℝ → ℂ}
    (hK_c_cont : Continuous K_c)
    (hK_c_eq : ∀ t ∈ Set.Icc (-(d * M)) (d * M), K_c t = K t)
    (hK_c_bd : ∀ t, ‖K_c t‖ ≤ D_K)
    {f : 𝔼[d] → ℝ} {F : 𝕃𝔽[d, M]} (hF : F ∈ spectralRetrievalSet d K M f) :
    ContinuousOn f (unitCube d) ∧
      ∀ x ∈ unitCube d, |f x| ≤ (∫ ω in freqCube d M, ‖F ω‖) * D_K := by
  let μ_Ω := volume.restrict (freqCube d M)
  have : IsFiniteMeasure μ_Ω := isFiniteMeasure_restrict.mpr (volume_freqCube_lt_top d M).ne
  have hF_int : Integrable F μ_Ω := (Lp.memLp F).integrable one_le_two
  have hmeas : ∀ x : 𝔼[d], AEStronglyMeasurable (fun ω ↦ F ω * K_c ⟪ω, x⟫_ℝ) μ_Ω := fun x ↦
    hF_int.aestronglyMeasurable.mul
      (hK_c_cont.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
  have hdom : ∀ x : 𝔼[d], ∀ᵐ ω ∂μ_Ω, ‖F ω * K_c ⟪ω, x⟫_ℝ‖ ≤ ‖F ω‖ * D_K := fun x ↦
    Filter.Eventually.of_forall fun ω ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK_c_bd _) (norm_nonneg _)
  have hbound_int : Integrable (fun ω ↦ ‖F ω‖ * D_K) μ_Ω := hF_int.norm.mul_const D_K
  have hfeq : ∀ x ∈ unitCube d, (f x : ℂ) = ∫ ω, F ω * K_c ⟪ω, x⟫_ℝ ∂μ_Ω := fun x hx ↦ by
    rw [mem_spectralRetrievalSet_iff.mp hF x hx]
    refine integral_congr_ae ((ae_restrict_mem (measurableSet_freqCube d M)).mono fun ω hω ↦ ?_)
    dsimp only
    rw [hK_c_eq _ (inner_mem_Icc_of_mem_freqCube_unitCube hω hx)]
  have hcontC : ContinuousOn (fun x ↦ ∫ ω, F ω * K_c ⟪ω, x⟫_ℝ ∂μ_Ω) (unitCube d) :=
    MeasureTheory.continuousOn_of_dominated (fun x _ ↦ hmeas x) (fun x _ ↦ hdom x) hbound_int
      (Filter.Eventually.of_forall fun ω ↦ continuousOn_const.mul
        (hK_c_cont.comp (continuous_const.inner continuous_id)).continuousOn)
  refine ⟨(Complex.continuous_re.comp_continuousOn hcontC).congr fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (Complex.ofReal_re (f x)).symm.trans (congrArg Complex.re (hfeq x hx))
  · calc |f x| = ‖(f x : ℂ)‖ := (Complex.norm_real (f x)).symm
      _ = ‖∫ ω, F ω * K_c ⟪ω, x⟫_ℝ ∂μ_Ω‖ := by rw [hfeq x hx]
      _ ≤ ∫ ω, ‖F ω * K_c ⟪ω, x⟫_ℝ‖ ∂μ_Ω := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖F ω‖ * D_K ∂μ_Ω :=
          integral_mono_ae (hF_int.norm.mul_const D_K |>.mono' (hmeas x).norm
            ((hdom x).mono fun ω hω ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hω))
            hbound_int (hdom x)
      _ = (∫ ω in freqCube d M, ‖F ω‖) * D_K := integral_mul_const D_K _

private lemma toLp_mem_closure_convexHull_ridge {d : ℕ} {M D_K : ℝ} (hM : 0 < M)
    (_hDK0 : 0 < D_K) {K K_c : ℝ → ℂ} (hK_c_cont : Continuous K_c)
    (hK_c_eq : ∀ t ∈ Set.Icc (-(d * M)) (d * M), K_c t = K t)
    (hK_c_bd : ∀ t, ‖K_c t‖ ≤ D_K) {f : 𝔼[d] → ℝ}
    (hf_lp : MemLp f 2 (volume.restrict (unitCube d)))
    {F : 𝕃𝔽[d, M]} (hF : F ∈ spectralRetrievalSet d K M f)
    (hCF_pos : 0 < ∫ ω in freqCube d M, ‖F ω‖) :
    let μ_B := volume.restrict (unitCube d)
    let C_F := ∫ ω in freqCube d M, ‖F ω‖
    let Q : Set (Lp ℝ 2 μ_B) := {q | ∃ (γ β : ℝ) (ω : 𝔼[d]), ω ∈ freqCube d M ∧ |γ| ≤ C_F ∧
      ∃ hq : MemLp (kernelRidgeAtom K_c γ β ω) 2 μ_B, q = hq.toLp (kernelRidgeAtom K_c γ β ω)}
    hf_lp.toLp f ∈ closure (convexHull ℝ Q) := by
  let μ_B := volume.restrict (unitCube d)
  let μ_Ω := volume.restrict (freqCube d M)
  let C_F : ℝ := ∫ ω in freqCube d M, ‖F ω‖
  let Q : Set (Lp ℝ 2 μ_B) := {q | ∃ (γ β : ℝ) (ω : 𝔼[d]), ω ∈ freqCube d M ∧ |γ| ≤ C_F ∧
    ∃ hq : MemLp (kernelRidgeAtom K_c γ β ω) 2 μ_B, q = hq.toLp (kernelRidgeAtom K_c γ β ω)}
  have : IsFiniteMeasure μ_B :=
    isFiniteMeasure_restrict.mpr (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
  have : IsFiniteMeasure μ_Ω := isFiniteMeasure_restrict.mpr (volume_freqCube_lt_top d M).ne
  have h0_freq : (0 : 𝔼[d]) ∈ freqCube d M :=
    mem_freqCube_iff.mpr fun _ ↦ ⟨by simp; linarith, by simp; linarith⟩
  have hq_memLp : ∀ γ β : ℝ, ∀ ω : 𝔼[d], MemLp (kernelRidgeAtom K_c γ β ω) 2 μ_B :=
    fun γ β ω ↦ memLp_unitCube_of_forall_abs_le
      (fun x _ ↦ abs_kernelRidgeAtom_le hK_c_bd γ β ω x)
      (continuous_kernelRidgeAtom hK_c_cont γ β ω).aestronglyMeasurable
  have h0_Q : (0 : Lp ℝ 2 μ_B) ∈ Q := by
    refine ⟨0, 0, 0, h0_freq, by simpa using hCF_pos.le, hq_memLp 0 0 0, ?_⟩
    apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_zero ℝ 2 μ_B, (hq_memLp 0 0 0).coeFn_toLp] with x hx0 hx1
    have hx0' : ((0 : Lp ℝ 2 μ_B) : 𝔼[d] → ℝ) x = 0 := hx0
    rw [hx0', hx1, kernelRidgeAtom, zero_mul]
  let C := closure (convexHull ℝ Q)
  have hC_conv : Convex ℝ C := (convex_convexHull ℝ Q).closure
  have hC_comp : IsComplete C := isClosed_closure.isComplete
  have hC_ne : C.Nonempty := ⟨0, subset_closure (subset_convexHull ℝ Q h0_Q)⟩
  let u := hf_lp.toLp f
  obtain ⟨p, hpC, hp_iInf⟩ := exists_norm_eq_iInf_of_complete_convex hC_ne hC_comp hC_conv u
  have hproj : ∀ q ∈ C, ⟪u - p, q - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hC_conv hpC).mp hp_iInf
  let v := u - p
  have hv_le_S : ∀ q ∈ Q, ⟪v, q⟫_ℝ ≤ ⟪v, p⟫_ℝ := fun q hqQ ↦ by
    have h1 := hproj q (subset_closure (subset_convexHull ℝ Q hqQ))
    rwa [inner_sub_right, sub_nonpos] at h1
  have hv_int : Integrable v μ_B := (Lp.memLp v).integrable one_le_two
  have hF_int : Integrable F μ_Ω := (Lp.memLp F).integrable one_le_two
  let G : 𝔼[d] → 𝔼[d] → ℝ := fun x ω ↦ v x * (F ω * K_c ⟪ω, x⟫_ℝ).re
  have hG_int : Integrable (Function.uncurry G) (μ_B.prod μ_Ω) := by
    have hmeas_v : AEStronglyMeasurable (fun z : 𝔼[d] × 𝔼[d] ↦ v z.1) (μ_B.prod μ_Ω) :=
      (Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hmeas_F : AEStronglyMeasurable (fun z : 𝔼[d] × 𝔼[d] ↦ F z.2) (μ_B.prod μ_Ω) :=
      (Lp.aestronglyMeasurable F).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hmeas_K : AEStronglyMeasurable (fun z : 𝔼[d] × 𝔼[d] ↦ K_c ⟪z.2, z.1⟫_ℝ)
        (μ_B.prod μ_Ω) :=
      (hK_c_cont.comp (continuous_snd.inner continuous_fst)).aestronglyMeasurable
    have hmeas_G : AEStronglyMeasurable (Function.uncurry G) (μ_B.prod μ_Ω) :=
      hmeas_v.mul (Complex.continuous_re.comp_aestronglyMeasurable (hmeas_F.mul hmeas_K))
    have hmaj : Integrable (fun z : 𝔼[d] × 𝔼[d] ↦ ‖v z.1‖ * (‖F z.2‖ * D_K)) (μ_B.prod μ_Ω) :=
      hv_int.norm.mul_prod (hF_int.norm.mul_const D_K)
    refine hmaj.mono' hmeas_G (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.uncurry, G]
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc |(F z.2 * K_c ⟪z.2, z.1⟫_ℝ).re|
        ≤ ‖F z.2 * K_c ⟪z.2, z.1⟫_ℝ‖ := Complex.abs_re_le_norm _
      _ = ‖F z.2‖ * ‖K_c ⟪z.2, z.1⟫_ℝ‖ := norm_mul _ _
      _ ≤ ‖F z.2‖ * D_K := mul_le_mul_of_nonneg_left (hK_c_bd _) (norm_nonneg _)
  have hvu_eq : ⟪v, u⟫_ℝ = ∫ x, ∫ ω, G x ω ∂μ_Ω ∂μ_B := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_lp.coeFn_toLp, ae_restrict_mem (measurableSet_unitCube d)] with x hux hx
    have hFK_int : Integrable (fun ω ↦ F ω * K_c ⟪ω, x⟫_ℝ) μ_Ω :=
      (hF_int.norm.mul_const D_K).mono'
        (hF_int.aestronglyMeasurable.mul
          (hK_c_cont.comp (continuous_id.inner continuous_const)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hK_c_bd _) (norm_nonneg _))
    have hfx : f x = ∫ ω, (F ω * K_c ⟪ω, x⟫_ℝ).re ∂μ_Ω := by
      have h1 : (f x : ℂ) = ∫ ω, F ω * K_c ⟪ω, x⟫_ℝ ∂μ_Ω := by
        rw [mem_spectralRetrievalSet_iff.mp hF x hx]
        refine integral_congr_ae
          ((ae_restrict_mem (measurableSet_freqCube d M)).mono fun ω hω ↦ ?_)
        dsimp only
        rw [hK_c_eq _ (inner_mem_Icc_of_mem_freqCube_unitCube hω hx)]
      have hre := congrArg Complex.re h1
      rw [Complex.ofReal_re] at hre
      exact hre.trans (Complex.reCLM.integral_comp_comm hFK_int).symm
    have hux' : u x = f x := hux
    rw [RCLike.inner_apply, conj_trivial, hux', mul_comm (f x) (v x), hfx,
      ← integral_const_mul]
  have hswap : ⟪v, u⟫_ℝ = ∫ ω, ∫ x, G x ω ∂μ_B ∂μ_Ω :=
    hvu_eq.trans (MeasureTheory.integral_integral_swap hG_int)
  have hinner_le : ∀ᵐ ω ∂μ_Ω, ∫ x, G x ω ∂μ_B ≤ (‖F ω‖ / C_F) * ⟪v, p⟫_ℝ := by
    filter_upwards [ae_restrict_mem (measurableSet_freqCube d M)] with ω hω
    let β := Complex.arg (F ω)
    let q_ω := (hq_memLp C_F β ω).toLp (kernelRidgeAtom K_c C_F β ω)
    have hq_mem : q_ω ∈ Q :=
      ⟨C_F, β, ω, hω, by rw [abs_of_pos hCF_pos], hq_memLp C_F β ω, rfl⟩
    have hpt : ∀ x : 𝔼[d], G x ω = (‖F ω‖ / C_F) * (v x * kernelRidgeAtom K_c C_F β ω x) :=
      fun x ↦ by
        dsimp only [G, kernelRidgeAtom]
        have hpolar : F ω = (‖F ω‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I (F ω)).symm
        conv_lhs => rw [hpolar, mul_assoc, Complex.re_ofReal_mul, ← cos_mul_re_sub_sin_mul_im]
        have hCF_ne : C_F ≠ 0 := hCF_pos.ne'
        field_simp
    have hint_eq : ∫ x, G x ω ∂μ_B = (‖F ω‖ / C_F) * ⟪v, q_ω⟫_ℝ := by
      simp_rw [hpt, integral_const_mul]
      congr 1
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hq_memLp C_F β ω).coeFn_toLp] with x hqx
      have hqx' : q_ω x = kernelRidgeAtom K_c C_F β ω x := hqx
      rw [RCLike.inner_apply, conj_trivial, hqx', mul_comm]
    rw [hint_eq]
    exact mul_le_mul_of_nonneg_left (hv_le_S q_ω hq_mem) (div_nonneg (norm_nonneg _) hCF_pos.le)
  have hvu_le : ⟪v, u⟫_ℝ ≤ ⟪v, p⟫_ℝ := by
    rw [hswap]
    have h_int_lhs : Integrable (fun ω ↦ ∫ x, G x ω ∂μ_B) μ_Ω := hG_int.integral_prod_right
    have h_int_rhs : Integrable (fun ω ↦ (‖F ω‖ / C_F) * ⟪v, p⟫_ℝ) μ_Ω :=
      (hF_int.norm.div_const C_F).mul_const _
    calc ∫ ω, ∫ x, G x ω ∂μ_B ∂μ_Ω
        ≤ ∫ ω, (‖F ω‖ / C_F) * ⟪v, p⟫_ℝ ∂μ_Ω := integral_mono_ae h_int_lhs h_int_rhs hinner_le
      _ = ((∫ ω in freqCube d M, ‖F ω‖) / C_F) * ⟪v, p⟫_ℝ := by
          rw [integral_mul_const, integral_div]
      _ = ⟪v, p⟫_ℝ := by
          change (C_F / C_F) * ⟪v, p⟫_ℝ = ⟪v, p⟫_ℝ
          rw [div_self hCF_pos.ne', one_mul]
  have hv_sq : ‖u - p‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪v, u - p⟫_ℝ ≤ 0
    rw [inner_sub_right]
    linarith
  have hv0 : u - p = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv_sq (sq_nonneg _)))
  have hup : u = p := sub_eq_zero.mp hv0
  change u ∈ C
  rwa [hup]

/-- Deep multiplicative approximation of generalized bandlimited functions on `B = [0, 1]^d`
(`2 ≤ d`, `1 < M`, `2 < s`, `0 < C_K`, `D_K ∈ (0, 1]`, `ε ∈ (0, 1)`): for every
`f ∈ H_{K, M}(B)` with spectral representative `F ∈ S_{f, K}` and `C_F = ∫_{[-M, M]^d} ‖F ω‖`,
there exists a multiplicative network `MBL : ℝ^d → ℝ^1` satisfying `‖MBL - f‖_{L^2(B)} ≤ ε`,
depth `≤ 9 * max 1 (log₂(C_F C_K / ε) / log₂ s)`, and hidden-neuron count
`≤ 1122 * (C_F^2 / ε^2) * max 1 (log₂(C_F C_K / ε) / log₂ s)`. -/
theorem multiplicative_approx_bandlimited {d : ℕ} {M s C_K D_K ε : ℝ} (hd : 2 ≤ d)
    (hM : 1 < M) (hs : 2 < s) (hCK : 0 < C_K) (hDK : D_K ∈ Set.Ioc (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {K : ℝ → ℂ} {F_ext : ℂ → ℂ}
    (hK_diff : DifferentiableOn ℂ F_ext (openBernsteinEllipse (d * M) s))
    (hK_ext : ∀ t ∈ Set.Icc (-(d * M)) (d * M), F_ext (t : ℂ) = K t)
    (hK_bound : ∀ z ∈ openBernsteinEllipse (d * M) s, ‖F_ext z‖ ≤ C_K)
    (hK_real : ∀ t ∈ Set.Icc (-(d * M)) (d * M), ‖K t‖ ≤ D_K)
    {f : 𝔼[d] → ℝ} (_hf : MemGenBandlimited d K M f)
    {F : 𝕃𝔽[d, M]} (hF : F ∈ spectralRetrievalSet d K M f) :
    let C_F := ∫ ω in freqCube d M, ‖F ω‖
    ∃ (Φ : MultiplicativeNet) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      l2CubeNorm (fun x ↦ Φ.realizeEuclid hin hout x - f x) ≤ ε ∧
      (Φ.length : ℝ) ≤ 9 * max 1 (Real.logb 2 (C_F * C_K / ε) / Real.logb 2 s) ∧
      (Φ.neuronCount : ℝ) ≤
        1122 * (C_F ^ 2 / ε ^ 2) * max 1 (Real.logb 2 (C_F * C_K / ε) / Real.logb 2 s) := by
  set C_F := ∫ ω in freqCube d M, ‖F ω‖
  set M_log := max 1 (Real.logb 2 (C_F * C_K / ε) / Real.logb 2 s)
  have h1_Mlog : 1 ≤ M_log := le_max_left _ _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M := zero_lt_one.trans hM
  have hdM_pos : 0 < (d : ℝ) * M := mul_pos hd_pos hM_pos
  have hs1 : 1 < s := by linarith
  have heq_ell := openBernsteinEllipse_eq_scaledBernsteinEllipse hdM_pos hs1
  have hsub_Icc : Complex.ofReal '' Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M) ⊆
      openBernsteinEllipse ((d : ℝ) * M) s :=
    heq_ell.symm ▸ Complex.ofReal_Icc_subset_scaledBernsteinEllipse hdM_pos hs1
  let K_c : ℝ → ℂ := fun t ↦ F_ext ((clampSymm ((d : ℝ) * M) t : ℝ) : ℂ)
  have hK_c_eq_clamp : ∀ t : ℝ, K_c t = K (clampSymm ((d : ℝ) * M) t) := fun t ↦
    hK_ext _ (clampSymm_mem_Icc hdM_pos.le t)
  have hK_c_eq : ∀ t ∈ Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M), K_c t = K t := fun t ht ↦ by
    rw [hK_c_eq_clamp, clampSymm_eq_self ht]
  have hK_c_cont : Continuous K_c :=
    hK_diff.continuousOn.comp_continuous
      (Complex.continuous_ofReal.comp (continuous_clampSymm _))
      (fun t ↦ hsub_Icc ⟨_, clampSymm_mem_Icc hdM_pos.le t, rfl⟩)
  have hK_c_bd : ∀ t : ℝ, ‖K_c t‖ ≤ D_K := fun t ↦ by
    rw [hK_c_eq_clamp]; exact hK_real _ (clampSymm_mem_Icc hdM_pos.le t)
  obtain ⟨hf_cont, hf_bd⟩ :=
    bandlimited_continuousOn_and_bound hK_c_cont hK_c_eq hK_c_bd hF
  have hCF_nonneg : 0 ≤ C_F := integral_nonneg fun ω ↦ norm_nonneg (F ω)
  by_cases hCF_le : C_F ≤ ε
  · let L₀ : MultiplicativeLayer d 1 := ⟨0, 0, fun _ ↦ none, 0⟩
    let Φ₀ : MultiplicativeNet := ⟨d, 1, .single L₀⟩
    have hin₀ : Φ₀.inDim = d := rfl
    have hout₀ : Φ₀.outDim = 1 := rfl
    refine ⟨Φ₀, hin₀, hout₀, ?_, ?_, ?_⟩
    · have hzero : ∀ x : 𝔼[d], Φ₀.realizeEuclid hin₀ hout₀ x = 0 := fun x ↦ by
        rw [MultiplicativeNet.realizeEuclid_def, MultiplicativeNet.realizeScalar_def,
          MultiplicativeNet.realizeAt_rfl, MultiplicativeNet.realize_mk,
          MultiplicativeChain.realize_single, MultiplicativeLayer.eval_apply,
          MultiplicativeLayer.quadTerm_def]
        simp [L₀]
      refine l2CubeNorm_le_of_forall_abs_le (fun x hx ↦ ?_)
        ((Φ₀.continuous_realizeEuclid hin₀ hout₀).continuousOn.sub hf_cont
          |>.aestronglyMeasurable (measurableSet_unitCube d)) hε.1.le
      rw [hzero x, zero_sub, abs_neg]
      exact (hf_bd x hx).trans ((mul_le_of_le_one_right hCF_nonneg hDK.2).trans hCF_le)
    · simp only [Φ₀, MultiplicativeNet.length_mk, MultiplicativeChain.length_single, Nat.cast_one]
      linarith
    · simp only [Φ₀, MultiplicativeNet.neuronCount_mk, MultiplicativeChain.hiddenDim_single,
        List.sum_nil, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num)
        (div_nonneg (sq_nonneg C_F) (sq_pos_of_pos hε.1).le)) (zero_le_one.trans h1_Mlog)
  · push Not at hCF_le
    have hCF_pos : 0 < C_F := hε.1.trans hCF_le
    set μ_B := volume.restrict (unitCube d)
    have : IsFiniteMeasure μ_B :=
      isFiniteMeasure_restrict.mpr (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
    have hf_lp : MemLp f 2 μ_B := memLp_unitCube_of_forall_abs_le hf_bd
      (hf_cont.aestronglyMeasurable (measurableSet_unitCube d))
    set Q : Set (Lp ℝ 2 μ_B) := {q | ∃ (γ β : ℝ) (ω : 𝔼[d]), ω ∈ freqCube d M ∧ |γ| ≤ C_F ∧
      ∃ hq : MemLp (kernelRidgeAtom K_c γ β ω) 2 μ_B, q = hq.toLp (kernelRidgeAtom K_c γ β ω)}
    have hQ_bd : ∀ q ∈ Q, ‖q‖ ≤ C_F := by
      rintro _ ⟨γ, β, ω, -, hγ, hq, rfl⟩
      rw [← l2CubeNorm_eq_norm_toLp hq]
      refine l2CubeNorm_le_of_forall_abs_le (fun x _ ↦ ?_)
        (continuous_kernelRidgeAtom hK_c_cont γ β ω).aestronglyMeasurable hCF_pos.le
      exact (abs_kernelRidgeAtom_le hK_c_bd γ β ω x).trans
        (by nlinarith [abs_nonneg γ, hDK.1, hDK.2])
    have hu_mem : hf_lp.toLp f ∈ closure (convexHull ℝ Q) :=
      toLp_mem_closure_convexHull_ridge hM_pos hDK.1 hK_c_cont hK_c_eq hK_c_bd hf_lp hF hCF_pos
    set ε₀ := ε / (4 * C_F)
    have hε₀_pos : 0 < ε₀ := div_pos hε.1 (by positivity)
    set N := ⌈1 / ε₀ ^ 2⌉₊
    have h1_div_ε₀ : 1 < 1 / ε₀ ^ 2 := by
      have hε₀_lt : ε₀ < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      rw [one_lt_div (sq_pos_of_pos hε₀_pos)]
      nlinarith
    have hN1 : 1 ≤ N := Nat.ceil_pos.mpr (zero_lt_one.trans h1_div_ε₀)
    have hc_gt : C_F ^ 2 - ‖hf_lp.toLp f‖ ^ 2 < (2 * C_F) ^ 2 := by
      nlinarith [sq_nonneg ‖hf_lp.toLp f‖, sq_pos_of_pos hCF_pos]
    obtain ⟨pts, f_N, hptsQ, hf_N_conv, hf_N_err⟩ :=
      maurey_closure_convexHull_approx hCF_pos hQ_bd hu_mem hN1 hc_gt
    obtain ⟨w, hw0, hw1, hw_sum⟩ := mem_convexHull_range_exists_weights pts hf_N_conv
    choose γ_v β_v ω_v hω_v hγ_v hq_v hpts_eq using hptsQ
    let b_v : Fin N → ℝ := fun j ↦ w j * γ_v j
    have hb_sum : ∑ j : Fin N, |b_v j| ≤ C_F := by
      calc ∑ j : Fin N, |w j * γ_v j|
          = ∑ j : Fin N, w j * |γ_v j| :=
            Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hw0 j)]
        _ ≤ ∑ j : Fin N, w j * C_F :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hγ_v j) (hw0 j)
        _ = C_F := by rw [← Finset.sum_mul, hw1, one_mul]
    let f_eps0 : 𝔼[d] → ℝ := fun x ↦
      ∑ j : Fin N, b_v j *
        (Real.cos (β_v j) * (K_c ⟪ω_v j, x⟫_ℝ).re - Real.sin (β_v j) * (K_c ⟪ω_v j, x⟫_ℝ).im)
    have hf_eps0_eq :
        f_eps0 = fun x ↦ ∑ j : Fin N, w j * kernelRidgeAtom K_c (γ_v j) (β_v j) (ω_v j) x := by
      ext x; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [b_v, kernelRidgeAtom]; ring
    have hf_eps0_cont : Continuous f_eps0 := by
      rw [hf_eps0_eq]
      exact continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (continuous_kernelRidgeAtom hK_c_cont _ _ _)
    have hf_eps0_lp : MemLp f_eps0 2 μ_B :=
      memLp_unitCube_of_forall_abs_le (C := ∑ j : Fin N, |w j| * (|γ_v j| * D_K))
        (fun x _ ↦ by
          rw [hf_eps0_eq]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_kernelRidgeAtom_le hK_c_bd _ _ _ x) (abs_nonneg _))
        hf_eps0_cont.aestronglyMeasurable
    have htoLp_eps0 : hf_eps0_lp.toLp f_eps0 = f_N := by
      rw [← hw_sum]
      apply Lp.ext_iff.mpr
      have hcoe_sum : ∀ s : Finset (Fin N),
          (∑ j ∈ s, w j • pts j : Lp ℝ 2 μ_B) =ᵐ[μ_B]
            fun x ↦ ∑ j ∈ s, w j * kernelRidgeAtom K_c (γ_v j) (β_v j) (ω_v j) x := by
        intro s; classical
        refine Finset.induction_on s ?_ fun j t hjt ih ↦ ?_
        · filter_upwards [Lp.coeFn_zero ℝ 2 μ_B] with x hx
          simpa only [Finset.sum_empty, Pi.zero_apply] using hx
        · rw [Finset.sum_insert hjt]
          filter_upwards [Lp.coeFn_add (w j • pts j) (∑ k ∈ t, w k • pts k),
            Lp.coeFn_smul (w j) (pts j), (hq_v j).coeFn_toLp, ih] with x hx1 hx2 hx3 hx4
          have hpt_x : (pts j) x = (hq_v j).toLp _ x := by rw [hpts_eq j]
          rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hpt_x, hx3, hx4,
            Finset.sum_insert hjt]
      filter_upwards [hf_eps0_lp.coeFn_toLp, hcoe_sum Finset.univ] with x hx1 hx2
      rw [hx1, hx2, hf_eps0_eq]
    have hl2_eps0_f : l2CubeNorm (f_eps0 - f) ≤ ε / 2 := by
      rw [l2CubeNorm_eq_norm_toLp (hf_eps0_lp.sub hf_lp), MemLp.toLp_sub hf_eps0_lp hf_lp,
        htoLp_eps0]
      have hsq : ‖f_N - hf_lp.toLp f‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        have hN_ge : 1 / ε₀ ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
        calc ‖f_N - hf_lp.toLp f‖ ^ 2
            ≤ (2 * C_F) ^ 2 / (N : ℝ) := hf_N_err
          _ ≤ (2 * C_F) ^ 2 / (1 / ε₀ ^ 2) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hN_ge
          _ = (2 * C_F * ε₀) ^ 2 := by field_simp [hε₀_pos.ne']
          _ = (ε / 2) ^ 2 := by dsimp [ε₀]; field_simp [hCF_pos.ne']; ring
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (div_nonneg hε.1.le two_pos.le)))
    have hF_diff_sc : DifferentiableOn ℂ F_ext (Complex.scaledBernsteinEllipse ((d : ℝ) * M) s) :=
      heq_ell ▸ hK_diff
    have hF_bd_sc : ∀ z ∈ Complex.scaledBernsteinEllipse ((d : ℝ) * M) s, ‖F_ext z‖ ≤ C_K :=
      heq_ell ▸ hK_bound
    have hRe_diff : DifferentiableOn ℂ (Complex.schwarzRePart F_ext)
        (openBernsteinEllipse ((d : ℝ) * M) s) :=
      heq_ell.symm ▸ Complex.differentiableOn_schwarzRePart_scaledBernsteinEllipse hF_diff_sc
    have hIm_diff : DifferentiableOn ℂ (Complex.schwarzImPart F_ext)
        (openBernsteinEllipse ((d : ℝ) * M) s) :=
      heq_ell.symm ▸ Complex.differentiableOn_schwarzImPart_scaledBernsteinEllipse hF_diff_sc
    have hRe_bd : ∀ z ∈ openBernsteinEllipse ((d : ℝ) * M) s,
        ‖Complex.schwarzRePart F_ext z‖ ≤ C_K :=
      fun z hz ↦ Complex.norm_schwarzRePart_le_of_scaledBernsteinEllipse hF_bd_sc (heq_ell ▸ hz)
    have hIm_bd : ∀ z ∈ openBernsteinEllipse ((d : ℝ) * M) s,
        ‖Complex.schwarzImPart F_ext z‖ ≤ C_K :=
      fun z hz ↦ Complex.norm_schwarzImPart_le_of_scaledBernsteinEllipse hF_bd_sc (heq_ell ▸ hz)
    have hRe_ext : ∀ t ∈ Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M),
        Complex.schwarzRePart F_ext (t : ℂ) = ((K t).re : ℂ) := fun t ht ↦ by
      rw [Complex.schwarzRePart_ofReal, hK_ext t ht]
    have hIm_ext : ∀ t ∈ Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M),
        Complex.schwarzImPart F_ext (t : ℂ) = ((K t).im : ℂ) := fun t ht ↦ by
      rw [Complex.schwarzImPart_ofReal, hK_ext t ht]
    let Φ_R := analyticMultiplicativeNet ((d : ℝ) * M) s C_K ε₀
      (fun t ↦ (K t).re) (Complex.schwarzRePart F_ext)
    let Φ_I := analyticMultiplicativeNet ((d : ℝ) * M) s C_K ε₀
      (fun t ↦ (K t).im) (Complex.schwarzImPart F_ext)
    have hin_R : Φ_R.inDim = 3 := inDim_analyticMultiplicativeNet _ _ _ _ _ _
    have hout_R : Φ_R.outDim = 1 := outDim_analyticMultiplicativeNet _ _ _ _ _ _
    have hin_I : Φ_I.inDim = 3 := inDim_analyticMultiplicativeNet _ _ _ _ _ _
    have hout_I : Φ_I.outDim = 1 := outDim_analyticMultiplicativeNet _ _ _ _ _ _
    obtain ⟨hΦR_err, hΦR_len, hΦR_nc⟩ :=
      analyticMultiplicativeNet_spec hdM_pos hs hCK hε₀_pos hRe_diff hRe_ext hRe_bd
    obtain ⟨hΦI_err, hΦI_len, hΦI_nc⟩ :=
      analyticMultiplicativeNet_spec hdM_pos hs hCK hε₀_pos hIm_diff hIm_ext hIm_bd
    let branch : Fin (N + N) → MultiplicativeNet :=
      Fin.addCases
        (fun j ↦ Φ_R.prependAffine (diagDotAffineLayer (ω_v j)) hin_R)
        (fun j ↦ Φ_I.prependAffine (diagDotAffineLayer (ω_v j)) hin_I)
    let coeff : Fin (N + N) → ℝ :=
      Fin.addCases
        (fun j ↦ b_v j * Real.cos (β_v j))
        (fun j ↦ -(b_v j * Real.sin (β_v j)))
    let L_max : ℕ := max (Φ_R.length + 1) (Φ_I.length + 1)
    have hL_pos : 1 ≤ L_max := by omega
    have hin_br : ∀ idx, (branch idx).inDim = d := fun idx ↦ by
      refine Fin.addCases (m := N) (n := N) (motive := fun i ↦ (branch i).inDim = d)
        (fun j ↦ ?_) (fun j ↦ ?_) idx
      · dsimp only [branch]; simp only [Fin.addCases_left, MultiplicativeNet.inDim_prependAffine]
      · dsimp only [branch]; simp only [Fin.addCases_right, MultiplicativeNet.inDim_prependAffine]
    have hout_br : ∀ idx, (branch idx).outDim = 1 := fun idx ↦ by
      refine Fin.addCases (m := N) (n := N) (motive := fun i ↦ (branch i).outDim = 1)
        (fun j ↦ ?_) (fun j ↦ ?_) idx
      · dsimp only [branch]; simp only [Fin.addCases_left, MultiplicativeNet.outDim_prependAffine]
        exact hout_R
      · dsimp only [branch]; simp only [Fin.addCases_right, MultiplicativeNet.outDim_prependAffine]
        exact hout_I
    have hlen_br : ∀ idx, (branch idx).length ≤ L_max := fun idx ↦ by
      refine Fin.addCases (m := N) (n := N) (motive := fun i ↦ (branch i).length ≤ L_max)
        (fun j ↦ ?_) (fun j ↦ ?_) idx
      · dsimp only [branch]; simp only [Fin.addCases_left, MultiplicativeNet.length_prependAffine]
        exact le_max_left _ _
      · dsimp only [branch]; simp only [Fin.addCases_right, MultiplicativeNet.length_prependAffine]
        exact le_max_right _ _
    let Φ := MultiplicativeNet.linearCombBoundedLength L_max d coeff branch hL_pos hin_br
    have hinΦ : Φ.inDim = d :=
      MultiplicativeNet.inDim_linearCombBoundedLength L_max d coeff branch hL_pos hin_br
    have houtΦ : Φ.outDim = 1 :=
      MultiplicativeNet.outDim_linearCombBoundedLength L_max d coeff branch hL_pos hin_br
    have hlog_ε₀ : 2 + max 0 (Real.logb 2 (C_K / ε₀) / Real.logb 2 s) ≤ 5 * M_log := by
      have hlogs : 1 < Real.logb 2 s := one_lt_logb_two_of_two_lt hs
      have hlogs_pos : 0 < Real.logb 2 s := zero_lt_one.trans hlogs
      have hratio_eq : C_K / ε₀ = 4 * (C_F * C_K / ε) := by
        dsimp [ε₀]; field_simp [hε.1.ne', hCF_pos.ne']
      have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two]
        norm_num
      have h1 : Real.logb 2 (C_K / ε₀) / Real.logb 2 s ≤ 2 + M_log := by
        rw [hratio_eq, Real.logb_mul (by norm_num) (div_pos (mul_pos hCF_pos hCK) hε.1).ne',
          hlog4, add_div]
        have h2s : 2 / Real.logb 2 s ≤ 2 := by
          rw [div_le_iff₀ hlogs_pos]; linarith
        linarith [le_max_right 1 (Real.logb 2 (C_F * C_K / ε) / Real.logb 2 s)]
      have hmax : max 0 (Real.logb 2 (C_K / ε₀) / Real.logb 2 s) ≤ 2 + M_log :=
        max_le (by linarith) h1
      linarith
    refine ⟨Φ, hinΦ, houtΦ, ?_, ?_, ?_⟩
    · have hl2_Φ_eps0 : l2CubeNorm (Φ.realizeEuclid hinΦ houtΦ - f_eps0) ≤ ε / 2 := by
        refine l2CubeNorm_le_of_forall_abs_le (fun x hx ↦ ?_)
          (((Φ.continuous_realizeEuclid hinΦ houtΦ).sub hf_eps0_cont).aestronglyMeasurable)
          (div_nonneg hε.1.le two_pos.le)
        change |Φ.realizeEuclid hinΦ houtΦ x - f_eps0 x| ≤ ε / 2
        rw [MultiplicativeNet.realizeEuclid_linearCombBoundedLength
          L_max d coeff branch hL_pos hlen_br hin_br hout_br x, Fin.sum_univ_add]
        have hsum_eq :
            (∑ j : Fin N, coeff (Fin.castAdd N j) *
                (branch (Fin.castAdd N j)).realizeEuclid
                  (hin_br (Fin.castAdd N j)) (hout_br (Fin.castAdd N j)) x +
              ∑ j : Fin N, coeff (Fin.natAdd N j) *
                (branch (Fin.natAdd N j)).realizeEuclid
                  (hin_br (Fin.natAdd N j)) (hout_br (Fin.natAdd N j)) x) - f_eps0 x =
            ∑ j : Fin N, b_v j * (Real.cos (β_v j) *
                (Φ_R.realizeScalar hin_R hout_R
                  ![⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ] - (K ⟪ω_v j, x⟫_ℝ).re) -
              Real.sin (β_v j) *
                (Φ_I.realizeScalar hin_I hout_I
                  ![⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ] - (K ⟪ω_v j, x⟫_ℝ).im)) := by
          dsimp only [f_eps0]
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have ht_mem := inner_mem_Icc_of_mem_freqCube_unitCube (hω_v j) hx
          have hL_j : (branch (Fin.castAdd N j)).realizeEuclid
              (hin_br (Fin.castAdd N j)) (hout_br (Fin.castAdd N j)) x =
              Φ_R.realizeScalar hin_R hout_R ![⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ] := by
            dsimp only [branch]; simp only [Fin.addCases_left]
            exact realizeEuclid_prependAffine_diagDot Φ_R (ω_v j) hin_R hout_R x
          have hR_j : (branch (Fin.natAdd N j)).realizeEuclid
              (hin_br (Fin.natAdd N j)) (hout_br (Fin.natAdd N j)) x =
              Φ_I.realizeScalar hin_I hout_I ![⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ] := by
            dsimp only [branch]; simp only [Fin.addCases_right]
            exact realizeEuclid_prependAffine_diagDot Φ_I (ω_v j) hin_I hout_I x
          rw [hL_j, hR_j, hK_c_eq _ ht_mem]
          dsimp only [coeff]; simp only [Fin.addCases_left, Fin.addCases_right]; ring
        rw [hsum_eq]
        calc |∑ j : Fin N, b_v j * (Real.cos (β_v j) *
              (Φ_R.realizeScalar hin_R hout_R
                ![⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ] - (K ⟪ω_v j, x⟫_ℝ).re) -
            Real.sin (β_v j) *
              (Φ_I.realizeScalar hin_I hout_I
                ![⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ] - (K ⟪ω_v j, x⟫_ℝ).im))|
            ≤ ∑ j : Fin N, |b_v j| * (2 * ε₀) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have ht_mem := inner_mem_Icc_of_mem_freqCube_unitCube (hω_v j) hx
              have hR_e := hΦR_err _ ht_mem
              have hI_e := hΦI_err _ ht_mem
              have hc_le := mul_le_mul (Real.abs_cos_le_one (β_v j)) hR_e
                (abs_nonneg _) zero_le_one
              have hs_le := mul_le_mul (Real.abs_sin_le_one (β_v j)) hI_e
                (abs_nonneg _) zero_le_one
              have htri := abs_sub
                (Real.cos (β_v j) * (Φ_R.realizeScalar hin_R hout_R
                  ![⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ] - (K ⟪ω_v j, x⟫_ℝ).re))
                (Real.sin (β_v j) * (Φ_I.realizeScalar hin_I hout_I
                  ![⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ, ⟪ω_v j, x⟫_ℝ] - (K ⟪ω_v j, x⟫_ℝ).im))
              rw [abs_mul, abs_mul] at htri
              linarith
          _ = (∑ j : Fin N, |b_v j|) * (2 * ε₀) := (Finset.sum_mul _ _ _).symm
          _ ≤ C_F * (2 * ε₀) := mul_le_mul_of_nonneg_right hb_sum (by positivity)
          _ = ε / 2 := by dsimp [ε₀]; field_simp [hCF_pos.ne']; ring
      have hΦ_lp : MemLp (Φ.realizeEuclid hinΦ houtΦ) 2 μ_B := by
        obtain ⟨B, hB⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn
          (Φ.continuous_realizeEuclid hinΦ houtΦ).continuousOn
        exact memLp_unitCube_of_forall_abs_le
          (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hB x hx)
          (Φ.continuous_realizeEuclid hinΦ houtΦ).aestronglyMeasurable
      have htri := l2CubeNorm_sub_le (hΦ_lp.sub hf_eps0_lp) (hf_eps0_lp.sub hf_lp)
      change l2CubeNorm (Φ.realizeEuclid hinΦ houtΦ - f) ≤ ε
      linarith
    · have hLmax_le : (L_max : ℝ) ≤ 6 * M_log := by
        dsimp only [L_max]
        rw [Nat.cast_max, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact max_le (by linarith) (by linarith)
      have hlen_eq : Φ.length = L_max + 1 :=
        MultiplicativeNet.length_linearCombBoundedLength L_max d coeff branch hL_pos hin_br
      rw [hlen_eq, Nat.cast_add, Nat.cast_one]
      linarith
    · have hLmax_le : (L_max : ℝ) ≤ 6 * M_log := by
        dsimp only [L_max]
        rw [Nat.cast_max, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact max_le (by linarith) (by linarith)
      have hnc_le := MultiplicativeNet.neuronCount_linearCombBoundedLength_le
        L_max d coeff branch hL_pos hlen_br hin_br hout_br
      have hbr_nc : ∀ idx : Fin (N + N),
          (((branch idx).neuronCount + L_max : ℕ) : ℝ) ≤ 24 * M_log := fun idx ↦ by
        refine Fin.addCases (m := N) (n := N)
          (motive := fun i ↦ (((branch i).neuronCount + L_max : ℕ) : ℝ) ≤ 24 * M_log)
          (fun j ↦ ?_) (fun j ↦ ?_) idx
        · dsimp only [branch]; simp only [Fin.addCases_left,
            MultiplicativeNet.neuronCount_prependAffine, Nat.cast_add, Nat.cast_ofNat]
          linarith
        · dsimp only [branch]; simp only [Fin.addCases_right,
            MultiplicativeNet.neuronCount_prependAffine, Nat.cast_add, Nat.cast_ofNat]
          linarith
      have hsum_le : (Φ.neuronCount : ℝ) ≤ 50 * (N : ℝ) * M_log := by
        have hcast : (Φ.neuronCount : ℝ) ≤
            (∑ idx : Fin (N + N), (((branch idx).neuronCount + L_max : ℕ) : ℝ)) +
              ((N + N : ℕ) : ℝ) := by exact_mod_cast hnc_le
        have hsum2 : (∑ idx : Fin (N + N), (((branch idx).neuronCount + L_max : ℕ) : ℝ)) ≤
            ∑ _idx : Fin (N + N), (24 * M_log) := Finset.sum_le_sum fun idx _ ↦ hbr_nc idx
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add] at hsum2 hcast
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hN_le : (N : ℝ) ≤ 17 * (C_F ^ 2 / ε ^ 2) := by
        have hceil : (N : ℝ) ≤ 1 / ε₀ ^ 2 + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have h1_eq : 1 / ε₀ ^ 2 = 16 * (C_F ^ 2 / ε ^ 2) := by
          dsimp [ε₀]; field_simp [hε.1.ne', hCF_pos.ne']; ring
        have h1_ratio : 1 ≤ C_F ^ 2 / ε ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hε.1)]
          exact sq_le_sq' (by linarith [hε.1, hCF_pos]) hCF_le.le
        linarith
      have hprod_nonneg : 0 ≤ (C_F ^ 2 / ε ^ 2) * M_log :=
        mul_nonneg (div_nonneg (sq_nonneg C_F) (sq_pos_of_pos hε.1).le) (zero_le_one.trans h1_Mlog)
      nlinarith

/-- Asymptotic `O((1 / log₂ s) log₂ (C_F C_K / ε))` depth and
`O((C_F^2 / (ε^2 log₂ s)) log₂ (C_F C_K / ε))` hidden-neuron complexity for generalized
bandlimited approximation as `ε → 0⁺` (`0 < C_F`). -/
theorem multiplicative_approx_bandlimited_isBigO {d : ℕ} {M s C_K D_K : ℝ} (hd : 2 ≤ d)
    (hM : 1 < M) (hs : 2 < s) (hCK : 0 < C_K) (hDK : D_K ∈ Set.Ioc (0 : ℝ) 1)
    {K : ℝ → ℂ} {F_ext : ℂ → ℂ}
    (hK_diff : DifferentiableOn ℂ F_ext (openBernsteinEllipse (d * M) s))
    (hK_ext : ∀ t ∈ Set.Icc (-(d * M)) (d * M), F_ext (t : ℂ) = K t)
    (hK_bound : ∀ z ∈ openBernsteinEllipse (d * M) s, ‖F_ext z‖ ≤ C_K)
    (hK_real : ∀ t ∈ Set.Icc (-(d * M)) (d * M), ‖K t‖ ≤ D_K)
    {f : 𝔼[d] → ℝ} (hf : MemGenBandlimited d K M f)
    {F : 𝕃𝔽[d, M]} (hF : F ∈ spectralRetrievalSet d K M f)
    (hCF : 0 < ∫ ω in freqCube d M, ‖F ω‖) :
    let C_F := ∫ ω in freqCube d M, ‖F ω‖
    ∃ (Φ : ℝ → MultiplicativeNet) (hin : ∀ ε, (Φ ε).inDim = d) (hout : ∀ ε, (Φ ε).outDim = 1),
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        l2CubeNorm (fun x ↦ (Φ ε).realizeEuclid (hin ε) (hout ε) x - f x) ≤ ε) ∧
      (fun ε ↦ ((Φ ε).length : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε ↦ Real.logb 2 (C_F * C_K / ε) / Real.logb 2 s) ∧
      (fun ε ↦ ((Φ ε).neuronCount : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε ↦ (C_F ^ 2 / (ε ^ 2 * Real.logb 2 s)) * Real.logb 2 (C_F * C_K / ε)) := by
  set C_F := ∫ ω in freqCube d M, ‖F ω‖
  let defaultNet : MultiplicativeNet :=
    MultiplicativeNet.single (⟨0, 0, fun _ ↦ none, 0⟩ : MultiplicativeLayer d 1)
  let hex := fun (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) ↦
    multiplicative_approx_bandlimited hd hM hs hCK hDK hε hK_diff hK_ext hK_bound hK_real hf hF
  let Φ : ℝ → MultiplicativeNet := fun ε ↦
    @dite _ (ε ∈ Set.Ioo (0 : ℝ) 1) (Classical.propDecidable _)
      (fun hε ↦ (hex ε hε).choose) (fun _ ↦ defaultNet)
  have hin_def : defaultNet.inDim = d := MultiplicativeNet.inDim_single _
  have hout_def : defaultNet.outDim = 1 := MultiplicativeNet.outDim_single _
  have hin : ∀ ε, (Φ ε).inDim = d := fun ε ↦ by
    dsimp only [Φ]; split_ifs with hε
    · exact (hex ε hε).choose_spec.choose
    · exact hin_def
  have hout : ∀ ε, (Φ ε).outDim = 1 := fun ε ↦ by
    dsimp only [Φ]; split_ifs with hε
    · exact (hex ε hε).choose_spec.choose_spec.choose
    · exact hout_def
  have hspec : ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1),
      l2CubeNorm (fun x ↦ (Φ ε).realizeEuclid (hin ε) (hout ε) x - f x) ≤ ε ∧
      ((Φ ε).length : ℝ) ≤ 9 * max 1 (Real.logb 2 (C_F * C_K / ε) / Real.logb 2 s) ∧
      ((Φ ε).neuronCount : ℝ) ≤
        1122 * (C_F ^ 2 / ε ^ 2) * max 1 (Real.logb 2 (C_F * C_K / ε) / Real.logb 2 s) := by
    intro ε hε
    have hΦ : Φ ε = (hex ε hε).choose := by dsimp only [Φ]; split_ifs; rfl
    obtain ⟨herr, hlen, hnc⟩ := (hex ε hε).choose_spec.choose_spec.choose_spec
    refine ⟨?_, hΦ ▸ hlen, hΦ ▸ hnc⟩
    convert herr using 2
    ext x
    have hin₁ : (Φ ε).inDim = d := hin ε
    have hout₁ : (Φ ε).outDim = 1 := hout ε
    have hin₂ : (hex ε hε).choose.inDim = d := (hex ε hε).choose_spec.choose
    have hout₂ : (hex ε hε).choose.outDim = 1 := (hex ε hε).choose_spec.choose_spec.choose
    have hsub : ∀ {Φ₁ Φ₂ : MultiplicativeNet} (hEq : Φ₁ = Φ₂)
        (hi₁ : Φ₁.inDim = d) (ho₁ : Φ₁.outDim = 1)
        (hi₂ : Φ₂.inDim = d) (ho₂ : Φ₂.outDim = 1),
        Φ₁.realizeEuclid hi₁ ho₁ x = Φ₂.realizeEuclid hi₂ ho₂ x := by
      rintro Φ₁ _ rfl hi₁ ho₁ hi₂ ho₂; rfl
    exact congrArg (· - f x) (hsub hΦ hin₁ hout₁ hin₂ hout₂)
  have hs_pos : 0 < s := by linarith
  have hlogs : 0 < Real.logb 2 s := zero_lt_one.trans (one_lt_logb_two_of_two_lt hs)
  let δ := min (1 / 2 : ℝ) (C_F * C_K / s)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (mul_pos hCF hCK) hs_pos)
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) δ :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds hδ_pos)
  refine ⟨Φ, hin, hout, fun ε hε ↦ (hspec ε hε).1, ?_, ?_⟩
  · refine IsBigO.of_bound 9 (hev.mono fun ε hε ↦ ?_)
    have hε01 : ε ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (by norm_num))⟩
    obtain ⟨-, hlen, -⟩ := hspec ε hε01
    have hs_le : s ≤ C_F * C_K / ε := by
      have hlt : ε < C_F * C_K / s := hε.2.trans_le (min_le_right _ _)
      exact (le_div_iff₀ hε.1).mpr (by linarith [(lt_div_iff₀ hs_pos).mp hlt])
    have h1 : 1 ≤ Real.logb 2 (C_F * C_K / ε) / Real.logb 2 s := by
      rw [le_div_iff₀ hlogs, one_mul]
      exact Real.logb_le_logb_of_le one_lt_two hs_pos hs_le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (zero_le_one.trans h1)]
    have hmax1 : max 1 (Real.logb 2 (C_F * C_K / ε) / Real.logb 2 s) =
        Real.logb 2 (C_F * C_K / ε) / Real.logb 2 s := max_eq_right h1
    exact hmax1 ▸ hlen
  · refine IsBigO.of_bound 1122 (hev.mono fun ε hε ↦ ?_)
    have hε01 : ε ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (by norm_num))⟩
    obtain ⟨-, -, hnc⟩ := hspec ε hε01
    have hs_le : s ≤ C_F * C_K / ε := by
      have hlt : ε < C_F * C_K / s := hε.2.trans_le (min_le_right _ _)
      exact (le_div_iff₀ hε.1).mpr (by linarith [(lt_div_iff₀ hs_pos).mp hlt])
    have h1 : 1 ≤ Real.logb 2 (C_F * C_K / ε) / Real.logb 2 s := by
      rw [le_div_iff₀ hlogs, one_mul]
      exact Real.logb_le_logb_of_le one_lt_two hs_pos hs_le
    have hrhs_pos : 0 ≤ (C_F ^ 2 / (ε ^ 2 * Real.logb 2 s)) * Real.logb 2 (C_F * C_K / ε) := by
      have hlog_pos : 0 ≤ Real.logb 2 (C_F * C_K / ε) :=
        mul_nonneg (zero_le_one.trans h1) hlogs.le |> fun h ↦ by
          rwa [div_mul_cancel₀ _ hlogs.ne'] at h
      exact mul_nonneg (div_nonneg (sq_nonneg C_F) (mul_pos (sq_pos_of_pos hε.1) hlogs).le)
        hlog_pos
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_pos]
    rw [max_eq_right h1] at hnc
    refine hnc.trans_eq ?_
    field_simp [hε.1.ne', hlogs.ne']

/-- Maximal modulus bound `‖exp(i z)‖ ≤ exp(M (s + s⁻¹) / 2)` for the Fourier exponential kernel
on `openBernsteinEllipse M s` (`0 < M`, `1 < s`). -/
theorem norm_exp_mul_I_le_of_mem_openBernsteinEllipse {M s : ℝ} (hM : 0 < M) (hs : 1 < s)
    {z : ℂ} (hz : z ∈ openBernsteinEllipse M s) :
    ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp (bernsteinSemiMajorScaled M s) := by
  have hz' : z ∈ Complex.scaledBernsteinEllipse M s :=
    openBernsteinEllipse_eq_scaledBernsteinEllipse hM hs ▸ hz
  have h1 := Complex.norm_exp_mul_I_le_of_mem_scaledBernsteinEllipse hM hs hz'
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  rw [bernsteinSemiMajorScaled_def, Complex.bernsteinSemiMinor_def]
  have hs_inv : 0 < s⁻¹ := inv_pos.mpr (zero_lt_one.trans hs)
  nlinarith

/-- Exponential Fourier kernel `K(t) = exp(i t)` specialization of
`multiplicative_approx_bandlimited` on `B = [0, 1]^d`, yielding explicit universal constants
`18` and `2244` with complexity linear in `d * M * ((s + s⁻¹) / 2)`. -/
theorem multiplicative_approx_exp_bandlimited {d : ℕ} {M s ε : ℝ} (hd : 2 ≤ d) (hM : 1 < M)
    (hs : 2 < s) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {f : 𝔼[d] → ℝ}
    (hf : MemGenBandlimited d (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) M f)
    {F : 𝕃𝔽[d, M]}
    (hF : F ∈ spectralRetrievalSet d (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) M f) :
    let C_F := ∫ ω in freqCube d M, ‖F ω‖
    ∃ (Φ : MultiplicativeNet) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      l2CubeNorm (fun x ↦ Φ.realizeEuclid hin hout x - f x) ≤ ε ∧
      (Φ.length : ℝ) ≤
        18 * (((d : ℝ) * M * ((s + s⁻¹) / 2) + max 0 (Real.logb 2 (C_F / ε))) / Real.logb 2 s) ∧
      (Φ.neuronCount : ℝ) ≤
        2244 * (C_F ^ 2 / (ε ^ 2 * Real.logb 2 s)) *
          ((d : ℝ) * M * ((s + s⁻¹) / 2) + max 0 (Real.logb 2 (C_F / ε))) := by
  set C_F := ∫ ω in freqCube d M, ‖F ω‖
  set A := (d : ℝ) * M * ((s + s⁻¹) / 2)
  set C_K := Real.exp A
  have hd_two : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs_pos : 0 < s := by linarith
  have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs_pos
  have hA_gt_s : s < A := by
    have h2M : 2 < (d : ℝ) * M := by nlinarith
    have hss : s < 2 * ((s + s⁻¹) / 2) := by linarith
    calc s < 2 * ((s + s⁻¹) / 2) := hss
      _ < ((d : ℝ) * M) * ((s + s⁻¹) / 2) :=
          mul_lt_mul_of_pos_right h2M (by positivity)
  have hA_pos : 0 < A := hs_pos.trans hA_gt_s
  have hCK_pos : 0 < C_K := Real.exp_pos A
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (z * Complex.I))
      (openBernsteinEllipse ((d : ℝ) * M) s) :=
    (Complex.differentiable_exp.comp (differentiable_id.mul_const Complex.I)).differentiableOn
  have hdM_pos : 0 < (d : ℝ) * M := by positivity
  have hbd : ∀ z ∈ openBernsteinEllipse ((d : ℝ) * M) s,
      ‖Complex.exp (z * Complex.I)‖ ≤ C_K := fun z hz ↦ by
    simpa only [C_K, A, bernsteinSemiMajorScaled_def] using
      norm_exp_mul_I_le_of_mem_openBernsteinEllipse hdM_pos (by linarith) hz
  have hreal : ∀ t ∈ Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M),
      ‖Complex.exp ((t : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := fun t _ ↦ by
    rw [Complex.norm_exp_ofReal_mul_I]
  obtain ⟨Φ, hin, hout, herr, hlen, hnc⟩ := multiplicative_approx_bandlimited hd hM hs hCK_pos
    ⟨zero_lt_one, le_rfl⟩ hε hdiff (fun _ _ ↦ rfl) hbd hreal hf hF
  have hlog2_half : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by positivity
  have hlogs : 0 < Real.logb 2 s := zero_lt_one.trans (one_lt_logb_two_of_two_lt hs)
  have hmax_le : max 1 (Real.logb 2 (C_F * C_K / ε) / Real.logb 2 s) ≤
      2 * ((A + max 0 (Real.logb 2 (C_F / ε))) / Real.logb 2 s) := by
    have hlogs_le_2A : Real.logb 2 s ≤ 2 * A := by
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
      nlinarith
    have h1_le : 1 ≤ 2 * ((A + max 0 (Real.logb 2 (C_F / ε))) / Real.logb 2 s) := by
      rw [← mul_div_assoc, le_div_iff₀ hlogs, one_mul]
      linarith [le_max_left 0 (Real.logb 2 (C_F / ε))]
    refine max_le h1_le ?_
    have hCF_nonneg : 0 ≤ C_F := integral_nonneg fun ω ↦ norm_nonneg (F ω)
    rcases eq_or_lt_of_le hCF_nonneg with hCF0 | hCF_pos
    · rw [← hCF0, zero_mul, zero_div, Real.logb_zero, zero_div]
      positivity
    · have hprod : C_F * C_K / ε = Real.exp A * (C_F / ε) := by dsimp [C_K]; ring
      have hlog_exp : Real.logb 2 (Real.exp A) ≤ 2 * A := by
        rw [Real.logb, Real.log_exp, div_le_iff₀ hlog2_pos]
        nlinarith
      have hnum : Real.logb 2 (C_F * C_K / ε) ≤ 2 * (A + max 0 (Real.logb 2 (C_F / ε))) := by
        rw [hprod, Real.logb_mul (Real.exp_ne_zero A) (div_pos hCF_pos hε.1).ne']
        linarith [le_max_right 0 (Real.logb 2 (C_F / ε)), le_max_left 0 (Real.logb 2 (C_F / ε))]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum hlogs.le
  refine ⟨Φ, hin, hout, herr, by linarith, ?_⟩
  have hfac : 0 ≤ C_F ^ 2 / ε ^ 2 := div_nonneg (sq_nonneg C_F) (sq_pos_of_pos hε.1).le
  have hstep := mul_le_mul_of_nonneg_left hmax_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1122) hfac)
  refine (hnc.trans hstep).trans_eq ?_
  field_simp [hε.1.ne', hlogs.ne']; ring

/-- Asymptotic complexity corollary of `multiplicative_approx_exp_bandlimited` as `ε → 0⁺` when
`0 < C_F`. -/
theorem multiplicative_approx_exp_bandlimited_isBigO {d : ℕ} {M s : ℝ} (hd : 2 ≤ d) (hM : 1 < M)
    (hs : 2 < s) {f : 𝔼[d] → ℝ}
    (hf : MemGenBandlimited d (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) M f)
    {F : 𝕃𝔽[d, M]}
    (hF : F ∈ spectralRetrievalSet d (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) M f)
    (hCF : 0 < ∫ ω in freqCube d M, ‖F ω‖) :
    let C_F := ∫ ω in freqCube d M, ‖F ω‖
    ∃ (Φ : ℝ → MultiplicativeNet) (hin : ∀ ε, (Φ ε).inDim = d) (hout : ∀ ε, (Φ ε).outDim = 1),
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        l2CubeNorm (fun x ↦ (Φ ε).realizeEuclid (hin ε) (hout ε) x - f x) ≤ ε) ∧
      (fun ε ↦ ((Φ ε).length : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε ↦ (1 / Real.logb 2 s) * ((d : ℝ) * M * ((s + s⁻¹) / 2) + Real.logb 2 (C_F / ε))) ∧
      (fun ε ↦ ((Φ ε).neuronCount : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε ↦ (C_F ^ 2 / (ε ^ 2 * Real.logb 2 s)) *
          ((d : ℝ) * M * ((s + s⁻¹) / 2) + Real.logb 2 (C_F / ε))) := by
  set C_F := ∫ ω in freqCube d M, ‖F ω‖
  set A := (d : ℝ) * M * ((s + s⁻¹) / 2)
  let defaultNet : MultiplicativeNet :=
    MultiplicativeNet.single (⟨0, 0, fun _ ↦ none, 0⟩ : MultiplicativeLayer d 1)
  let hex := fun (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) ↦
    multiplicative_approx_exp_bandlimited hd hM hs hε hf hF
  let Φ : ℝ → MultiplicativeNet := fun ε ↦
    @dite _ (ε ∈ Set.Ioo (0 : ℝ) 1) (Classical.propDecidable _)
      (fun hε ↦ (hex ε hε).choose) (fun _ ↦ defaultNet)
  have hin_def : defaultNet.inDim = d := MultiplicativeNet.inDim_single _
  have hout_def : defaultNet.outDim = 1 := MultiplicativeNet.outDim_single _
  have hin : ∀ ε, (Φ ε).inDim = d := fun ε ↦ by
    dsimp only [Φ]; split_ifs with hε
    · exact (hex ε hε).choose_spec.choose
    · exact hin_def
  have hout : ∀ ε, (Φ ε).outDim = 1 := fun ε ↦ by
    dsimp only [Φ]; split_ifs with hε
    · exact (hex ε hε).choose_spec.choose_spec.choose
    · exact hout_def
  have hspec : ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1),
      l2CubeNorm (fun x ↦ (Φ ε).realizeEuclid (hin ε) (hout ε) x - f x) ≤ ε ∧
      ((Φ ε).length : ℝ) ≤ 18 * ((A + max 0 (Real.logb 2 (C_F / ε))) / Real.logb 2 s) ∧
      ((Φ ε).neuronCount : ℝ) ≤
        2244 * (C_F ^ 2 / (ε ^ 2 * Real.logb 2 s)) * (A + max 0 (Real.logb 2 (C_F / ε))) := by
    intro ε hε
    have hΦ : Φ ε = (hex ε hε).choose := by dsimp only [Φ]; split_ifs; rfl
    obtain ⟨herr, hlen, hnc⟩ := (hex ε hε).choose_spec.choose_spec.choose_spec
    refine ⟨?_, hΦ ▸ hlen, hΦ ▸ hnc⟩
    convert herr using 2
    ext x
    have hin₁ : (Φ ε).inDim = d := hin ε
    have hout₁ : (Φ ε).outDim = 1 := hout ε
    have hin₂ : (hex ε hε).choose.inDim = d := (hex ε hε).choose_spec.choose
    have hout₂ : (hex ε hε).choose.outDim = 1 := (hex ε hε).choose_spec.choose_spec.choose
    have hsub : ∀ {Φ₁ Φ₂ : MultiplicativeNet} (hEq : Φ₁ = Φ₂)
        (hi₁ : Φ₁.inDim = d) (ho₁ : Φ₁.outDim = 1)
        (hi₂ : Φ₂.inDim = d) (ho₂ : Φ₂.outDim = 1),
        Φ₁.realizeEuclid hi₁ ho₁ x = Φ₂.realizeEuclid hi₂ ho₂ x := by
      rintro Φ₁ _ rfl hi₁ ho₁ hi₂ ho₂; rfl
    exact congrArg (· - f x) (hsub hΦ hin₁ hout₁ hin₂ hout₂)
  have hA_pos : 0 < A := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 < s := by linarith
    have : 0 < s⁻¹ := inv_pos.mpr ‹0 < s›
    dsimp [A]; positivity
  have hlogs : 0 < Real.logb 2 s := zero_lt_one.trans (one_lt_logb_two_of_two_lt hs)
  let δ := min (1 / 2 : ℝ) C_F
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) δ :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_min (by norm_num) hCF))
  refine ⟨Φ, hin, hout, fun ε hε ↦ (hspec ε hε).1, ?_, ?_⟩
  · refine IsBigO.of_bound 18 (hev.mono fun ε hε ↦ ?_)
    have hε01 : ε ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (by norm_num))⟩
    obtain ⟨-, hlen, -⟩ := hspec ε hε01
    have hlog_nonneg : 0 ≤ Real.logb 2 (C_F / ε) :=
      Real.logb_nonneg one_lt_two
        ((one_le_div hε.1).mpr (hε.2.le.trans (min_le_right _ _)))
    have hrhs_nonneg : 0 ≤ (1 / Real.logb 2 s) * (A + Real.logb 2 (C_F / ε)) := by positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
    rw [max_eq_right hlog_nonneg] at hlen
    exact hlen.trans_eq (by ring)
  · refine IsBigO.of_bound 2244 (hev.mono fun ε hε ↦ ?_)
    have hε01 : ε ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (by norm_num))⟩
    obtain ⟨-, -, hnc⟩ := hspec ε hε01
    have hlog_nonneg : 0 ≤ Real.logb 2 (C_F / ε) :=
      Real.logb_nonneg one_lt_two
        ((one_le_div hε.1).mpr (hε.2.le.trans (min_le_right _ _)))
    have hrhs_nonneg : 0 ≤ (C_F ^ 2 / (ε ^ 2 * Real.logb 2 s)) *
        (A + Real.logb 2 (C_F / ε)) :=
      mul_nonneg (div_nonneg (sq_nonneg C_F) (mul_pos (sq_pos_of_pos hε.1) hlogs).le)
        (by linarith)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
    rw [max_eq_right hlog_nonneg] at hnc
    exact hnc.trans_eq (by ring)

end Papers.arxiv_2301_04605
