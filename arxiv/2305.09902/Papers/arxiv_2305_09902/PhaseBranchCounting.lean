module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Budd, Rachel Kuske, "Dynamic tipping
   and cyclic folds, in a one-dimensional non-smooth dynamical system linked to climate models",
   arXiv:2305.09902, https://arxiv.org/abs/2305.09902v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09902.PhaseEnvelope

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Branch Counting `Q(n; ω)`, `n_max` Analysis, Figure 5(b) Bounds, and Smooth `f_SNB`

Branch-counting formulas `(4.11)`, `(4.13)`, `(4.14)`, Figure 5(b) `n_max` verifications
(`ε = 0.05` and `ε = 0.02`), and smooth SNB reparameterization `f_SNB` from Section 4.4 of
Budd and Kuske (`arXiv:2305.09902v1`).

## Main declarations

* `Papers.arxiv_2305_09902.ceqmur_pos_branch_iff`,
  `Papers.arxiv_2305_09902.ceqmur_neg_branch_iff`,
  `Papers.arxiv_2305_09902.gNS_eq_zero_of_ceqmur_pos`,
  `Papers.arxiv_2305_09902.gNS_eq_zero_and_sin_neg_of_ceqmur_neg`: branch formulas.
* `Papers.arxiv_2305_09902.arccos_one_add_div_bounds`,
  `Papers.arxiv_2305_09902.arccos_one_sub_le`: `O(√|μ_ε|)` and small-`u` `arccos(1 - u)` bounds.
* `Papers.arxiv_2305_09902.QBranch`, `Papers.arxiv_2305_09902.QBranchNeg`,
  `Papers.arxiv_2305_09902.QLiteral`, `Papers.arxiv_2305_09902.QLiteral_independent_of_n`,
  `Papers.arxiv_2305_09902.murneg_literal_counterexample`,
  `Papers.arxiv_2305_09902.tendsto_QBranch_atBot_and_no_unconstrained_min`,
  `Papers.arxiv_2305_09902.existsUnique_pos_min_QBranch`,
  `Papers.arxiv_2305_09902.existsUnique_pos_min_QBranchNeg`: branch-counting definitions,
  `\label{murneg}`/`\label{nmax}` discrepancies, and unique positive minimizer `n_max`.
* `Papers.arxiv_2305_09902.nmax_fig5b_eq_three`,
  `Papers.arxiv_2305_09902.nmax_fig5b_eps002_eq_six`: Figure 5(b) checks for `ε = 0.05`
  (`n_max = 3`) and `ε = 0.02` (`n_max = 6 ≠ 8`, refuting `forcing+phase.tex:154`).
* `Papers.arxiv_2305_09902.fSNB`, `Papers.arxiv_2305_09902.hasDerivAt_snbSol_mu`,
  `Papers.arxiv_2305_09902.neg_mul_deriv_snbSol_mu`: smooth SNB forcing.

## Source correspondence & formalization notes

* `forcing+phase.tex`, Section 4.4 (lines 128–193), and `\label{fsnb_def}`.
* Source discrepancies (`\label{murneg}` line 138; `\label{nmax}` lines 142–155): (i) `QLiteral`
  drops `2 n π` and is `n`-independent (`QLiteral_independent_of_n`); (ii) `μ_ε < 0` so `√(μ_ε)`
  requires `√(-μ_ε)` and `\label{murneg}` omits `ε` (`murneg_literal_counterexample`);
  (iii) unconstrained `arg min Q(n; ω)` diverges to `-∞`
  (`tendsto_QBranch_atBot_and_no_unconstrained_min`); (iv) for `ε = 0.02, ω = 1, μ₀ = 2 μ_G`,
  line 154 gives `n_max = 8`, whereas both `QBranchNeg` and `QBranch` vanish before `n = 7` with
  unique positive minimizer `n_max = 6` (`nmax_fig5b_eps002_eq_six`).
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology

/-! ### 1. Equations `(4.11)`, `(4.13)`, `(4.14)`: Branch Formulas and Discrepancies -/

/-- Exact branch equivalence for `(4.11)` (`forcing+phase.tex`) on the positive
`arccos` branch (`sin ≥ 0`). -/
theorem ceqmur_pos_branch_iff {μ₀ A Ω μ_r : ℝ} {n : ℕ}
    (hΩ : Ω ≠ 0) (hden : μ₀ - μ_r - 2 * (n : ℝ) * Real.pi / Ω ≠ 0) :
    Ω = Real.arccos (μ_r / A) / (μ₀ - μ_r - 2 * (n : ℝ) * Real.pi / Ω) ↔
      Ω * (μ₀ - μ_r) = 2 * (n : ℝ) * Real.pi + Real.arccos (μ_r / A) := by
  rw [eq_div_iff hden]
  have hmul : Ω * (μ₀ - μ_r - 2 * (n : ℝ) * Real.pi / Ω) =
      Ω * (μ₀ - μ_r) - 2 * (n : ℝ) * Real.pi := by field_simp [hΩ]
  rw [hmul]
  constructor <;> intro h <;> linarith

/-- Every point satisfying the `+ arccos` branch of `\label{ceqmur}` with `μ_r / A ∈ [-1, 1]`
is a root of `gNS μ₀ A Ω`. -/
theorem gNS_eq_zero_of_ceqmur_pos {μ₀ A Ω μ_r : ℝ} {n : ℕ}
    (hA : A ≠ 0) (hmem : μ_r / A ∈ Icc (-1 : ℝ) 1)
    (h : Ω * (μ₀ - μ_r) = 2 * (n : ℝ) * Real.pi + Real.arccos (μ_r / A)) :
    gNS μ₀ A Ω μ_r = 0 := by
  rw [gNS_eq_zero_div_iff hA, h, add_comm,
    show 2 * (n : ℝ) * Real.pi = (n : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi, Real.cos_arccos hmem.1 hmem.2]

/-- Exact branch equivalence for `(4.11)` (`forcing+phase.tex`) on the negative
`arccos` branch (`sin ≤ 0`, corresponding to the rising `∂μ_r/∂Ω > 0` branches). -/
theorem ceqmur_neg_branch_iff {μ₀ A Ω μ_r : ℝ} {n : ℕ}
    (hΩ : Ω ≠ 0) (hden : μ₀ - μ_r - 2 * (n : ℝ) * Real.pi / Ω ≠ 0) :
    Ω = -Real.arccos (μ_r / A) / (μ₀ - μ_r - 2 * (n : ℝ) * Real.pi / Ω) ↔
      Ω * (μ₀ - μ_r) = 2 * (n : ℝ) * Real.pi - Real.arccos (μ_r / A) := by
  rw [eq_div_iff hden]
  have hmul : Ω * (μ₀ - μ_r - 2 * (n : ℝ) * Real.pi / Ω) =
      Ω * (μ₀ - μ_r) - 2 * (n : ℝ) * Real.pi := by field_simp [hΩ]
  rw [hmul]
  constructor <;> intro h <;> linarith

/-- Every point satisfying the `- arccos` branch of `\label{ceqmur}` with `μ_r / A ∈ [-1, 1]`
is a root of `gNS μ₀ A Ω`, and has `sin(Ω(μ₀ - μ_r)) < 0` whenever `μ_r / A ∈ (-1, 1)`. -/
theorem gNS_eq_zero_and_sin_neg_of_ceqmur_neg {μ₀ A Ω μ_r : ℝ} {n : ℕ}
    (hA : A ≠ 0) (hmem : μ_r / A ∈ Icc (-1 : ℝ) 1)
    (h : Ω * (μ₀ - μ_r) = 2 * (n : ℝ) * Real.pi - Real.arccos (μ_r / A)) :
    gNS μ₀ A Ω μ_r = 0 ∧
      (μ_r / A ∈ Ioo (-1 : ℝ) 1 → Real.sin (Ω * (μ₀ - μ_r)) < 0) := by
  have hshift : Ω * (μ₀ - μ_r) = -Real.arccos (μ_r / A) + (n : ℕ) * (2 * Real.pi) := by
    rw [h]; ring
  constructor
  · rw [gNS_eq_zero_div_iff hA, hshift, Real.cos_add_nat_mul_two_pi, Real.cos_neg,
      Real.cos_arccos hmem.1 hmem.2]
  · intro hopen
    rw [hshift, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_arccos]
    have hpos : 0 < 1 - (μ_r / A) ^ 2 := by nlinarith [hopen.1, hopen.2]
    exact neg_neg_of_pos (Real.sqrt_pos.mpr hpos)

/-- Sharp two-sided square-root estimate for `arccos(1 + μ_ε / A)` when `-A ≤ μ_ε ≤ 0` and
`0 < A`: `√(2 (-μ_ε) / A) ≤ arccos(1 + μ_ε / A) ≤ (π / √2) * √((-μ_ε) / A)`. -/
theorem arccos_one_add_div_bounds {A μ_ε : ℝ} (hA : 0 < A) (hlo : -A ≤ μ_ε) (hhi : μ_ε ≤ 0) :
    Real.sqrt (2 * (-μ_ε) / A) ≤ Real.arccos (1 + μ_ε / A) ∧
      Real.arccos (1 + μ_ε / A) ≤ (Real.pi / Real.sqrt 2) * Real.sqrt ((-μ_ε) / A) := by
  set u : ℝ := -μ_ε / A
  have hu_nn : 0 ≤ u := div_nonneg (by linarith) hA.le
  have hu_le1 : u ≤ 1 := (div_le_one hA).mpr (by linarith)
  set θ : ℝ := Real.arccos (1 + μ_ε / A)
  have harg_eq : 1 + μ_ε / A = 1 - u := by dsimp only [u]; ring
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_le_pi2 : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    rw [harg_eq, ← Real.arccos_zero]
    exact Real.arccos_le_arccos (by linarith)
  have hcos_θ : Real.cos θ = 1 - u := by
    dsimp only [θ]
    rw [harg_eq, Real.cos_arccos (by linarith) (by linarith)]
  have hhalf_sin : 2 * Real.sin (θ / 2) ^ 2 = u := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcos_θ] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  constructor
  · have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
    have hsq : 2 * u ≤ θ ^ 2 := by
      have h1 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by nlinarith
      linarith
    have h2u : 2 * (-μ_ε) / A = 2 * u := by dsimp only [u]; ring
    rw [h2u, ← Real.sqrt_sq hθ_nn]
    exact Real.sqrt_le_sqrt hsq
  · have hjordan : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have hsq : (2 / Real.pi ^ 2) * θ ^ 2 ≤ u := by
      have hnn : 0 ≤ (2 / Real.pi) * (θ / 2) := by positivity
      have h1 : ((2 / Real.pi) * (θ / 2)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by nlinarith
      have hsimp : 2 * ((2 / Real.pi) * (θ / 2)) ^ 2 = (2 / Real.pi ^ 2) * θ ^ 2 := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hθ_sq : θ ^ 2 ≤ (Real.pi ^ 2 / 2) * u := by
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Real.pi ^ 2 / 2)
      have hcancel : (Real.pi ^ 2 / 2) * ((2 / Real.pi ^ 2) * θ ^ 2) = θ ^ 2 := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hrt := Real.sqrt_le_sqrt hθ_sq
    rw [Real.sqrt_sq hθ_nn, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_sq Real.pi_pos.le] at hrt
    exact hrt

/-- Tighter square-root upper bound for `arccos(1 - u)` on `0 ≤ u ≤ 1 / 4`:
`Real.arccos (1 - u) ≤ (24 / 23) * Real.sqrt (2 * u)`, derived from `x - x ^ 3 / 6 < sin x`
for `0 < x ≤ 1 / 2` since `cos(π / 4) = √2 / 2 < 3 / 4 ≤ 1 - u`. -/
theorem arccos_one_sub_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    Real.arccos (1 - u) ≤ (24 / 23) * Real.sqrt (2 * u) := by
  rcases eq_or_lt_of_le h0 with rfl | hu_pos
  · simp
  · set θ : ℝ := Real.arccos (1 - u)
    have hθ_pos : 0 < θ := by
      dsimp only [θ]; rw [← Real.arccos_one]
      exact Real.arccos_lt_arccos (by linarith) (by linarith) le_rfl
    have hcos_pi4 : Real.cos (Real.pi / 4) < 1 - u := by
      rw [Real.cos_pi_div_four]
      have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hθ_le_pi4 : θ ≤ Real.pi / 4 := by
      dsimp only [θ]
      calc Real.arccos (1 - u) ≤ Real.arccos (Real.cos (Real.pi / 4)) :=
            Real.arccos_le_arccos hcos_pi4.le
        _ = Real.pi / 4 := Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
    have hθ_le1 : θ ≤ 1 := hθ_le_pi4.trans (by linarith [Real.pi_lt_d4])
    have hsin_cub := Real.sin_gt_sub_cube (by linarith : 0 < θ / 2)
    have hsin_lb : (23 / 48) * θ ≤ Real.sin (θ / 2) := by
      have hsq : (θ / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      have hsub : 0 ≤ (θ / 2) * (1 / 24 - (θ / 2) ^ 2 / 6) :=
        mul_nonneg (by linarith) (by linarith)
      have hid : θ / 2 - (θ / 2) ^ 3 / 6 - (23 / 48) * θ =
          (θ / 2) * (1 / 24 - (θ / 2) ^ 2 / 6) := by ring
      linarith
    have hhalf_sin : 2 * Real.sin (θ / 2) ^ 2 = u := by
      have hcos_θ : Real.cos θ = 1 - u := Real.cos_arccos (by linarith) (by linarith)
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, hcos_θ] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsq_le : ((23 / 24 : ℝ) * θ) ^ 2 ≤ 2 * u := by
      have hsin_sq : ((23 / 48 : ℝ) * θ) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by nlinarith
      have hid : ((23 / 24 : ℝ) * θ) ^ 2 = 4 * ((23 / 48 : ℝ) * θ) ^ 2 := by ring
      linarith
    have hrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (by positivity)] at hrt
    linarith

/-- Repaired branch-counting function (`+ arccos` branch) from `\label{nmax}`:
`QBranch n ω ε A μ_ε μ₀ = ω - ε * (2 n π + arccos(1 + μ_ε / A)) / (μ₀ - A - μ_ε)`. -/
noncomputable def QBranch (n : ℕ) (ω ε A μ_ε μ₀ : ℝ) : ℝ :=
  ω - ε * (2 * (n : ℝ) * Real.pi + Real.arccos (1 + μ_ε / A)) / (μ₀ - A - μ_ε)

theorem QBranch_def (n : ℕ) (ω ε A μ_ε μ₀ : ℝ) :
    QBranch n ω ε A μ_ε μ₀ =
      ω - ε * (2 * (n : ℝ) * Real.pi + Real.arccos (1 + μ_ε / A)) / (μ₀ - A - μ_ε) := by rfl

@[simp, grind =]
theorem QBranch_apply (n : ℕ) (ω ε A μ_ε μ₀ : ℝ) :
    QBranch n ω ε A μ_ε μ₀ =
      ω - ε * (2 * (n : ℝ) * Real.pi + Real.arccos (1 + μ_ε / A)) / (μ₀ - A - μ_ε) := by rfl

/-- Repaired branch-counting function (`- arccos` branch, corresponding to the rising
`sin < 0` / `∂μ_r/∂Ω > 0` branches):
`QBranchNeg n ω ε A μ_ε μ₀ = ω - ε * (2 n π - arccos(1 + μ_ε / A)) / (μ₀ - A - μ_ε)`. -/
noncomputable def QBranchNeg (n : ℕ) (ω ε A μ_ε μ₀ : ℝ) : ℝ :=
  ω - ε * (2 * (n : ℝ) * Real.pi - Real.arccos (1 + μ_ε / A)) / (μ₀ - A - μ_ε)

theorem QBranchNeg_def (n : ℕ) (ω ε A μ_ε μ₀ : ℝ) :
    QBranchNeg n ω ε A μ_ε μ₀ =
      ω - ε * (2 * (n : ℝ) * Real.pi - Real.arccos (1 + μ_ε / A)) / (μ₀ - A - μ_ε) := by rfl

@[simp, grind =]
theorem QBranchNeg_apply (n : ℕ) (ω ε A μ_ε μ₀ : ℝ) :
    QBranchNeg n ω ε A μ_ε μ₀ =
      ω - ε * (2 * (n : ℝ) * Real.pi - Real.arccos (1 + μ_ε / A)) / (μ₀ - A - μ_ε) := by rfl

/-- Literal first expression for `Q(n; ω)` in `\label{nmax}` (`forcing+phase.tex:143-145`), which
omits the `2 n π` branch term. -/
noncomputable def QLiteral (_n : ℕ) (ω ε A μ_ε μ₀ : ℝ) : ℝ :=
  ω - ε * Real.arccos (1 + μ_ε / A) / (μ₀ - A - μ_ε)

theorem QLiteral_def (n : ℕ) (ω ε A μ_ε μ₀ : ℝ) :
    QLiteral n ω ε A μ_ε μ₀ =
      ω - ε * Real.arccos (1 + μ_ε / A) / (μ₀ - A - μ_ε) := by rfl

@[simp, grind =]
theorem QLiteral_apply (n : ℕ) (ω ε A μ_ε μ₀ : ℝ) :
    QLiteral n ω ε A μ_ε μ₀ =
      ω - ε * Real.arccos (1 + μ_ε / A) / (μ₀ - A - μ_ε) := by rfl

/-- Discrepancy counterexample (i) for `\label{nmax}` (`forcing+phase.tex:143-145`): the literal
formula `QLiteral` is independent of `n` (so every `n : ℕ` minimizes it equally), and differs from
`QBranch` at every `n ≥ 1` (in particular `n = 1`) whenever `ε ≠ 0` and `μ₀ - A - μ_ε ≠ 0`. -/
theorem QLiteral_independent_of_n (ω ε A μ_ε μ₀ : ℝ) :
    (∀ n : ℕ, QLiteral n ω ε A μ_ε μ₀ = QLiteral 0 ω ε A μ_ε μ₀) ∧
    (∀ n m : ℕ, QLiteral n ω ε A μ_ε μ₀ ≤ QLiteral m ω ε A μ_ε μ₀) ∧
    (ε ≠ 0 → μ₀ - A - μ_ε ≠ 0 → QLiteral 1 ω ε A μ_ε μ₀ ≠ QBranch 1 ω ε A μ_ε μ₀) := by
  refine ⟨fun _ ↦ rfl, fun _ _ ↦ le_rfl, fun hε hden heq ↦ ?_⟩
  rw [QLiteral_apply, QBranch_apply] at heq
  have hdiff : ε * (2 * Real.pi) / (μ₀ - A - μ_ε) = 0 := by
    have h1 : ε * (2 * (1 : ℝ) * Real.pi + Real.arccos (1 + μ_ε / A)) / (μ₀ - A - μ_ε) -
        ε * Real.arccos (1 + μ_ε / A) / (μ₀ - A - μ_ε) =
        ε * (2 * Real.pi) / (μ₀ - A - μ_ε) := by ring
    linarith
  exact div_ne_zero (mul_ne_zero hε (mul_ne_zero two_ne_zero Real.pi_ne_zero)) hden hdiff

/-- Discrepancy counterexample (ii) for `\label{murneg}` (`forcing+phase.tex:138`): for
`0 < μ₀ - A`, `0 < ε`, `x₀ ≤ 0`, and `0 < K`, the zero-frequency shift
`μ_ε = nonSmoothTippingMu (μ₀ - A) ...` is strictly negative (so `√(-μ_ε) > 0` rather than a real
`√μ_ε`), and the RHS of `\label{murneg}` omits the factor `ε`, differing from the scaled expression
whenever `ε ≠ 1` and `n ≥ 1`. -/
theorem murneg_literal_counterexample {μ₀ A ε x₀ K : ℝ}
    (hμ₀ : A < μ₀) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) (hK : 0 < K) :
    let μ_ε := nonSmoothTippingMu (μ₀ - A) ε 0 0 x₀ K
    μ_ε < 0 ∧
      0 < Real.sqrt (-μ_ε) ∧
      (∀ n : ℕ, 0 < n → ε ≠ 1 →
        ε * (2 * (n : ℝ) * Real.pi) / (μ₀ - A - μ_ε) ≠
          (2 * (n : ℝ) * Real.pi) / (μ₀ - A - μ_ε)) := by
  intro μ_ε
  have hneg : μ_ε < 0 := nonSmoothTippingMu_unforced_neg (sub_pos.mpr hμ₀) hε hx₀ hK
  have hden_pos : 0 < μ₀ - A - μ_ε := by linarith
  refine ⟨hneg, Real.sqrt_pos.mpr (neg_pos.mpr hneg), ?_⟩
  intro n hn hε1 heq
  have hnum_pos : 0 < 2 * (n : ℝ) * Real.pi := by positivity
  have hmul : ε * (2 * (n : ℝ) * Real.pi) = 2 * (n : ℝ) * Real.pi := by
    have h := congrArg (· * (μ₀ - A - μ_ε)) heq
    rwa [div_mul_cancel₀ _ hden_pos.ne', div_mul_cancel₀ _ hden_pos.ne'] at h
  have : (ε - 1) * (2 * (n : ℝ) * Real.pi) = 0 := by linarith
  exact (mul_ne_zero (sub_ne_zero.mpr hε1) hnum_pos.ne') this

private lemma strictAnti_linear_branch {ω ε d b : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    StrictAnti (fun n : ℕ ↦ ω - ε * (2 * (n : ℝ) * Real.pi + b) / d) := by
  intro m n hmn
  have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  have hstep : 0 < ε * (2 * ((n : ℝ) - (m : ℝ)) * Real.pi) / d :=
    div_pos (mul_pos hε (mul_pos (mul_pos two_pos (sub_pos.mpr hlt)) Real.pi_pos)) hd
  have hdiff : (ω - ε * (2 * (m : ℝ) * Real.pi + b) / d) -
      (ω - ε * (2 * (n : ℝ) * Real.pi + b) / d) =
      ε * (2 * ((n : ℝ) - (m : ℝ)) * Real.pi) / d := by ring
  linarith

/-- Strict decrease of `QBranch n` in `n : ℕ` when `0 < ε` and `0 < μ₀ - A - μ_ε`. -/
theorem strictAnti_QBranch {ω ε A μ_ε μ₀ : ℝ} (hε : 0 < ε) (hden : 0 < μ₀ - A - μ_ε) :
    StrictAnti (fun n : ℕ ↦ QBranch n ω ε A μ_ε μ₀) := by
  simpa only [QBranch_def] using strictAnti_linear_branch hε hden

/-- Strict decrease of `QBranchNeg n` in `n : ℕ` when `0 < ε` and `0 < μ₀ - A - μ_ε`. -/
theorem strictAnti_QBranchNeg {ω ε A μ_ε μ₀ : ℝ} (hε : 0 < ε) (hden : 0 < μ₀ - A - μ_ε) :
    StrictAnti (fun n : ℕ ↦ QBranchNeg n ω ε A μ_ε μ₀) := by
  have hfn : (fun n : ℕ ↦ QBranchNeg n ω ε A μ_ε μ₀) =
      fun n : ℕ ↦
        ω - ε * (2 * (n : ℝ) * Real.pi + -Real.arccos (1 + μ_ε / A)) / (μ₀ - A - μ_ε) := by
    ext n; rw [QBranchNeg_apply]; ring
  rw [hfn]
  exact strictAnti_linear_branch hε hden

private lemma tendsto_linear_branch_atBot {ω ε d b : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ ω - ε * (2 * (n : ℝ) * Real.pi + b) / d) atTop atBot := by
  have hc : 0 < 2 * Real.pi * ε / d := div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hε) hd
  have hmul := tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hshift := tendsto_atBot_add_const_right atTop
    (ω - ε * b / d) (tendsto_neg_atBot_iff.mpr hmul)
  refine hshift.congr fun n ↦ by ring

/-- Divergence `QBranch n → -∞` as `n → ∞`, so unconstrained `arg min_n QBranch n` does not exist
(discrepancy counterexample (iii) for `\label{nmax}`). -/
theorem tendsto_QBranch_atBot_and_no_unconstrained_min {ω ε A μ_ε μ₀ : ℝ}
    (hε : 0 < ε) (hden : 0 < μ₀ - A - μ_ε) :
    Tendsto (fun n : ℕ ↦ QBranch n ω ε A μ_ε μ₀) atTop atBot ∧
      ¬ ∃ n₀ : ℕ, ∀ n : ℕ, QBranch n₀ ω ε A μ_ε μ₀ ≤ QBranch n ω ε A μ_ε μ₀ := by
  refine ⟨by simpa only [QBranch_def] using tendsto_linear_branch_atBot hε hden, ?_⟩
  rintro ⟨n₀, hmin⟩
  exact (strictAnti_QBranch hε hden (Nat.lt_succ_self n₀)).not_ge (hmin (n₀ + 1))

/-- Divergence `QBranchNeg n → -∞` as `n → ∞`, so unconstrained `arg min_n QBranchNeg n` does not
exist. -/
theorem tendsto_QBranchNeg_atBot_and_no_unconstrained_min {ω ε A μ_ε μ₀ : ℝ}
    (hε : 0 < ε) (hden : 0 < μ₀ - A - μ_ε) :
    Tendsto (fun n : ℕ ↦ QBranchNeg n ω ε A μ_ε μ₀) atTop atBot ∧
      ¬ ∃ n₀ : ℕ, ∀ n : ℕ, QBranchNeg n₀ ω ε A μ_ε μ₀ ≤ QBranchNeg n ω ε A μ_ε μ₀ := by
  have hfn : (fun n : ℕ ↦ QBranchNeg n ω ε A μ_ε μ₀) =
      fun n : ℕ ↦
        ω - ε * (2 * (n : ℝ) * Real.pi + -Real.arccos (1 + μ_ε / A)) / (μ₀ - A - μ_ε) := by
    ext n; rw [QBranchNeg_apply]; ring
  refine ⟨by rw [hfn]; exact tendsto_linear_branch_atBot hε hden, ?_⟩
  rintro ⟨n₀, hmin⟩
  exact (strictAnti_QBranchNeg hε hden (Nat.lt_succ_self n₀)).not_ge (hmin (n₀ + 1))

private lemma existsUnique_pos_min_of_linear_threshold {f : ℕ → ℝ} {X : ℝ}
    (hanti : StrictAnti f) (hX : 0 < X) (hpos : ∀ n : ℕ, 0 < f n ↔ (n : ℝ) < X) :
    ∃! n_max : ℕ, 0 < f n_max ∧ ∀ n : ℕ, 0 < f n → f n_max ≤ f n := by
  set m : ℕ := ⌈X⌉₊ - 1
  have hceil_pos : 0 < ⌈X⌉₊ := Nat.ceil_pos.mpr hX
  have hm_iff : ∀ n : ℕ, 0 < f n ↔ n ≤ m := by
    intro n
    rw [hpos n]
    have hlt_ceil : n < ⌈X⌉₊ ↔ (n : ℝ) < X := by
      constructor
      · intro h; by_contra! hge; exact h.not_ge (Nat.ceil_le.mpr hge)
      · intro h; by_contra! hge
        have hXle : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr hge)
        linarith
    rw [← hlt_ceil]
    omega
  refine ⟨m, ⟨(hm_iff m).mpr le_rfl, fun n hn ↦ hanti.antitone ((hm_iff n).mp hn)⟩, ?_⟩
  intro k ⟨hk_pos, hk_min⟩
  have hkm : k ≤ m := (hm_iff k).mp hk_pos
  have hmk : f k ≤ f m := hk_min m ((hm_iff m).mpr le_rfl)
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · rfl
  · exact absurd hmk (hanti hlt).not_ge

/-- Repaired unique positive minimizer theorem for `QBranch`: under `0 < ε`, `0 < μ₀ - A - μ_ε`,
and `0 < QBranch 0 ω ε A μ_ε μ₀`, there is a unique `n_max : ℕ` minimizing `QBranch n` subject to
`0 < QBranch n`. Moreover, when the cutoff `X = (ω (μ₀ - A - μ_ε) / ε - arccos(1 + μ_ε/A)) / (2π)`
is non-integer (`⌊X⌋₊ < X`), `n_max = ⌊X⌋₊`. -/
theorem existsUnique_pos_min_QBranch {ω ε A μ_ε μ₀ : ℝ}
    (hε : 0 < ε) (hden : 0 < μ₀ - A - μ_ε) (h0 : 0 < QBranch 0 ω ε A μ_ε μ₀) :
    let X : ℝ := (ω * (μ₀ - A - μ_ε) / ε - Real.arccos (1 + μ_ε / A)) / (2 * Real.pi)
    (∃! n_max : ℕ, 0 < QBranch n_max ω ε A μ_ε μ₀ ∧
      ∀ n : ℕ, 0 < QBranch n ω ε A μ_ε μ₀ →
        QBranch n_max ω ε A μ_ε μ₀ ≤ QBranch n ω ε A μ_ε μ₀) ∧
    ((⌊X⌋₊ : ℝ) < X →
      0 < QBranch ⌊X⌋₊ ω ε A μ_ε μ₀ ∧
      ∀ n : ℕ, 0 < QBranch n ω ε A μ_ε μ₀ →
        QBranch ⌊X⌋₊ ω ε A μ_ε μ₀ ≤ QBranch n ω ε A μ_ε μ₀) := by
  intro X
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hpos_iff : ∀ n : ℕ, 0 < QBranch n ω ε A μ_ε μ₀ ↔ (n : ℝ) < X := by
    intro n
    rw [QBranch_apply, sub_pos, div_lt_iff₀ hden]
    dsimp only [X]
    rw [lt_div_iff₀ h2pi, lt_sub_iff_add_lt, lt_div_iff₀ hε]
    constructor <;> intro h <;> nlinarith
  have hX_pos : 0 < X := by simpa using (hpos_iff 0).mp h0
  refine ⟨existsUnique_pos_min_of_linear_threshold (strictAnti_QBranch hε hden) hX_pos hpos_iff,
    fun hfrac ↦ ?_⟩
  refine ⟨(hpos_iff ⌊X⌋₊).mpr hfrac, fun n hn ↦ ?_⟩
  exact (strictAnti_QBranch hε hden).antitone (Nat.le_floor ((hpos_iff n).mp hn).le)

/-- Repaired unique positive minimizer theorem for `QBranchNeg` (the `sin < 0` / `∂μ_r/∂Ω > 0`
branches): under `0 < ε`, `0 < μ₀ - A - μ_ε`, and `0 < QBranchNeg 0 ω ε A μ_ε μ₀`, there is a
unique `n_max : ℕ` minimizing `QBranchNeg n` subject to `0 < QBranchNeg n`, equal to `⌊X⌋₊`
whenever `⌊X⌋₊ < X` for `X = (ω (μ₀ - A - μ_ε) / ε + arccos(1 + μ_ε/A)) / (2π)`. -/
theorem existsUnique_pos_min_QBranchNeg {ω ε A μ_ε μ₀ : ℝ}
    (hε : 0 < ε) (hden : 0 < μ₀ - A - μ_ε) (h0 : 0 < QBranchNeg 0 ω ε A μ_ε μ₀) :
    let X : ℝ := (ω * (μ₀ - A - μ_ε) / ε + Real.arccos (1 + μ_ε / A)) / (2 * Real.pi)
    (∃! n_max : ℕ, 0 < QBranchNeg n_max ω ε A μ_ε μ₀ ∧
      ∀ n : ℕ, 0 < QBranchNeg n ω ε A μ_ε μ₀ →
        QBranchNeg n_max ω ε A μ_ε μ₀ ≤ QBranchNeg n ω ε A μ_ε μ₀) ∧
    ((⌊X⌋₊ : ℝ) < X →
      0 < QBranchNeg ⌊X⌋₊ ω ε A μ_ε μ₀ ∧
      ∀ n : ℕ, 0 < QBranchNeg n ω ε A μ_ε μ₀ →
        QBranchNeg ⌊X⌋₊ ω ε A μ_ε μ₀ ≤ QBranchNeg n ω ε A μ_ε μ₀) := by
  intro X
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hpos_iff : ∀ n : ℕ, 0 < QBranchNeg n ω ε A μ_ε μ₀ ↔ (n : ℝ) < X := by
    intro n
    rw [QBranchNeg_apply, sub_pos, div_lt_iff₀ hden]
    dsimp only [X]
    rw [lt_div_iff₀ h2pi]
    constructor
    · intro h
      have h1 : 2 * (n : ℝ) * Real.pi - Real.arccos (1 + μ_ε / A) < ω * (μ₀ - A - μ_ε) / ε := by
        rw [lt_div_iff₀ hε]; nlinarith
      linarith
    · intro h
      have h1 : 2 * (n : ℝ) * Real.pi - Real.arccos (1 + μ_ε / A) < ω * (μ₀ - A - μ_ε) / ε := by
        linarith
      have h2 := (lt_div_iff₀ hε).mp h1
      nlinarith
  have hX_pos : 0 < X := by simpa using (hpos_iff 0).mp h0
  refine ⟨existsUnique_pos_min_of_linear_threshold (strictAnti_QBranchNeg hε hden)
    hX_pos hpos_iff, fun hfrac ↦ ?_⟩
  refine ⟨(hpos_iff ⌊X⌋₊).mpr hfrac, fun n hn ↦ ?_⟩
  exact (strictAnti_QBranchNeg hε hden).antitone (Nat.le_floor ((hpos_iff n).mp hn).le)

/-! ### 2. Figure 5(b) Exact `n_max` Verifications (`ε = 0.05` and `ε = 0.02`) -/

private lemma fig5b_mu0_bounds :
    let μ₀ : ℝ := 2 * grazingMu 1 1
    (17881 / 10000 : ℝ) < μ₀ ∧ μ₀ < 17890 / 10000 := by
  intro μ₀
  have hsqrt5_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt5_hi : Real.sqrt 5 < (2237 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hμ₀_eq : μ₀ = 4 / Real.sqrt 5 := by
    dsimp only [μ₀]; rw [grazingMu_eq_two_mul_div_sqrt]; norm_num; ring
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨by rw [hμ₀_eq, lt_div_iff₀ hpos]; linarith,
    by rw [hμ₀_eq, div_lt_iff₀ hpos]; linarith⟩

private lemma slowDriftTippingTime_gt_add {μ ε x₀ K s : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) (hK : 0 < K) (hs : 0 ≤ s)
    (hR : (x₀ + μ / 2 + ε / 4) * Real.exp (-2 * slowDriftCrossTime μ ε x₀) < 0)
    (hexp : (ε / 2 - (x₀ + μ / 2 + ε / 4) * Real.exp (-2 * slowDriftCrossTime μ ε x₀)) *
      Real.exp (2 * s) ≤ K) :
    slowDriftCrossTime μ ε x₀ + s < nonSmoothTippingTime μ ε 0 0 x₀ K := by
  set t_c := slowDriftCrossTime μ ε x₀
  set R := (x₀ + μ / 2 + ε / 4) * Real.exp (-2 * t_c)
  have htc_pos : 0 < t_c := slowDriftCrossTime_pos hμ hε hx₀
  have hcross := driftParam_slowDriftCrossTime hμ hε hx₀
  rw [driftParam_apply] at hcross
  have hcross' : μ - ε * t_c = -ε / 2 + 2 * R := by
    dsimp only [t_c, R] at hcross ⊢; linarith
  have hspec := nonSmoothSol_slowDriftCrossTime_spec (ω := 0) hμ hε hx₀
  rw [nonSmoothTippingTime_def]
  refine lt_tippingTime_of_forall_lt le_rfl hε (by linarith) fun t ht ↦ ?_
  rw [smoothedSol_zero_alpha]
  rcases le_or_gt t t_c with hle | hgt
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [nonSmoothSol_zero_time]; linarith
    · rcases eq_or_lt_of_le hle with rfl | htc
      · rw [hspec.2.1]; exact hK
      · exact (hspec.2.2.1 t ⟨ht0, htc⟩).trans hK
  · rw [nonSmoothSol_eq_posSlowDriftSol_on hμ hε hx₀ hgt.le, posSlowDriftSol_apply]
    have hC_pos : 0 < ε / 2 - R := by linarith
    have hexp_le : Real.exp (2 * (t - t_c)) ≤ Real.exp (2 * s) :=
      Real.exp_le_exp.mpr (by linarith [ht.2])
    have hmul_le : (ε / 2 - R) * Real.exp (2 * (t - t_c)) ≤ K :=
      (mul_le_mul_of_nonneg_left hexp_le hC_pos.le).trans hexp
    have hlin_neg : (μ - ε * t) / 2 - ε / 4 < 0 := by
      have h1 : μ - ε * t < μ - ε * t_c := by linarith [mul_lt_mul_of_pos_left hgt hε]
      linarith
    change (ε / 2 - R) * Real.exp (2 * (t - t_c)) + (μ - ε * t) / 2 - ε / 4 < K
    linarith

private lemma slowDriftTippingTime_le_add {μ ε x₀ K s : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) (hs : 0 ≤ s)
    (hge : K ≤ (ε / 2 - (x₀ + μ / 2 + ε / 4) * Real.exp (-2 * slowDriftCrossTime μ ε x₀)) *
        Real.exp (2 * s) + (μ - ε * (slowDriftCrossTime μ ε x₀ + s)) / 2 - ε / 4) :
    nonSmoothTippingTime μ ε 0 0 x₀ K ≤ slowDriftCrossTime μ ε x₀ + s := by
  set t_c := slowDriftCrossTime μ ε x₀
  have htc_pos : 0 < t_c := slowDriftCrossTime_pos hμ hε hx₀
  rw [nonSmoothTippingTime_def]
  refine tippingTime_le_of_ge (by linarith) ?_
  rw [smoothedSol_zero_alpha, nonSmoothSol_eq_posSlowDriftSol_on hμ hε hx₀ (by linarith),
    posSlowDriftSol_apply, show 2 * (t_c + s - t_c) = 2 * s by ring]
  exact hge

private lemma exp_nat_lt {n : ℕ} {a b : ℝ} (hn : n ≠ 0) (h1 : Real.exp 1 < a)
    (h2 : a ^ n ≤ b) : Real.exp (n : ℝ) < b := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact (pow_lt_pow_left₀ h1 (Real.exp_pos _).le hn).trans_le h2

private lemma lt_exp_nat {n : ℕ} {a b : ℝ} (hn : n ≠ 0) (h0 : 0 ≤ a)
    (h1 : a < Real.exp 1) (h2 : b ≤ a ^ n) : b < Real.exp (n : ℝ) := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact h2.trans_lt (pow_lt_pow_left₀ h1 h0 hn)

private lemma fig5b_cross_remainder {ε b : ℝ} {k : ℕ} (hε : 0 < ε) (hε1 : ε < 1)
    (hk : k ≠ 0) (hb0 : 0 < b) (hb : b ≤ (2 : ℝ) ^ k)
    (htc_lo : (k : ℝ) < 2 * ((2 * grazingMu 1 1 - 1) / ε)) :
    let μ₀ : ℝ := 2 * grazingMu 1 1
    let x₀ : ℝ := -μ₀ / 2
    let t_c : ℝ := slowDriftCrossTime (μ₀ - 1) ε x₀
    let R : ℝ := (x₀ + (μ₀ - 1) / 2 + ε / 4) * Real.exp (-2 * t_c)
    R < 0 ∧ -(1 / (2 * b)) < R ∧ (μ₀ - 1) - ε * t_c = -ε / 2 + 2 * R := by
  intro μ₀ x₀ t_c R
  obtain ⟨hμ₀_lo, _⟩ := fig5b_mu0_bounds
  have hshift : 0 < μ₀ - 1 := by dsimp only [μ₀]; linarith
  have hx₀ : x₀ ≤ 0 := by dsimp only [x₀, μ₀]; linarith
  have htc_gt : (k : ℝ) < 2 * t_c :=
    htc_lo.trans (by linarith [div_lt_slowDriftCrossTime hshift hε hx₀])
  have hexp_lt : Real.exp (-2 * t_c) < 1 / b := by
    have h1 : b < Real.exp (k : ℝ) :=
      lt_exp_nat hk (by norm_num) (by linarith [Real.exp_one_gt_d9]) hb
    have h2 : Real.exp (k : ℝ) < Real.exp (2 * t_c) := Real.exp_lt_exp.mpr htc_gt
    rw [show (-2 * t_c : ℝ) = -(2 * t_c) by ring, Real.exp_neg, one_div,
      inv_lt_inv₀ (Real.exp_pos _) hb0]
    linarith
  have hcoeff : x₀ + (μ₀ - 1) / 2 + ε / 4 = -1 / 2 + ε / 4 := by dsimp only [x₀]; ring
  have hR_neg : R < 0 := by
    dsimp only [R]; rw [hcoeff]; exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  have hR_lo : -(1 / (2 * b)) < R := by
    have h1 : (1 / 2 : ℝ) * Real.exp (-2 * t_c) < 1 / (2 * b) := by
      rw [show (1 / (2 * b) : ℝ) = (1 / 2) * (1 / b) by ring]; gcongr
    have h2 : (0 : ℝ) < (ε / 4) * Real.exp (-2 * t_c) := by positivity
    dsimp only [R]; rw [hcoeff]; linarith
  have hcross := driftParam_slowDriftCrossTime hshift hε hx₀
  rw [driftParam_apply] at hcross
  exact ⟨hR_neg, hR_lo, by dsimp only [t_c, R] at hcross ⊢; linarith⟩

private lemma strictAnti_pos_min_eq {f : ℕ → ℝ} (hanti : StrictAnti f) {m : ℕ}
    (hpos : 0 < f m) (hneg : f (m + 1) < 0) :
    (∀ n : ℕ, 0 < f n → f m ≤ f n) ∧
      (∀ k : ℕ, (0 < f k ∧ ∀ n : ℕ, 0 < f n → f k ≤ f n) → k = m) := by
  have hmin : ∀ n : ℕ, 0 < f n → f m ≤ f n := fun n hn ↦ by
    have hle : n ≤ m := by by_contra! hgt; linarith [hanti.antitone (Nat.succ_le_of_lt hgt)]
    exact hanti.antitone hle
  refine ⟨hmin, fun k ⟨hk_pos, hk_min⟩ ↦ ?_⟩
  have hle : k ≤ m := by by_contra! hgt; linarith [hanti.antitone (Nat.succ_le_of_lt hgt)]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exact absurd (hk_min m hpos) (hanti hlt).not_ge

/-- Concrete Figure 5(b) verification (`A = 1, ω = 1, ε = 0.05, K = 10, μ₀ = 2 * grazingMu 1 1,
x₀ = -μ₀ / 2`): proves rigorous two-sided bounds `-0.235 ≤ μ_ε < -0.15` on the exact ODE tipping
parameter `μ_ε = nonSmoothTippingMu (μ₀ - 1) (1 / 20) 0 0 x₀ 10`, and deduces that
`n_max = 3` is the unique minimizer of `QBranchNeg n` subject to `0 < QBranchNeg n` (matching
the value `n_max = 3` reported in `forcing+phase.tex:154`). -/
theorem nmax_fig5b_eq_three :
    let A : ℝ := 1
    let ω : ℝ := 1
    let ε : ℝ := 1 / 20
    let K : ℝ := 10
    let μ₀ : ℝ := 2 * grazingMu A ω
    let x₀ : ℝ := -μ₀ / 2
    let μ_ε : ℝ := nonSmoothTippingMu (μ₀ - A) ε 0 0 x₀ K
    (-235 / 1000 ≤ μ_ε ∧ μ_ε < -15 / 100) ∧
    (0 < QBranchNeg 3 ω ε A μ_ε μ₀ ∧
      (∀ n : ℕ, 0 < QBranchNeg n ω ε A μ_ε μ₀ →
        QBranchNeg 3 ω ε A μ_ε μ₀ ≤ QBranchNeg n ω ε A μ_ε μ₀) ∧
      (∀ m : ℕ, (0 < QBranchNeg m ω ε A μ_ε μ₀ ∧
        ∀ n : ℕ, 0 < QBranchNeg n ω ε A μ_ε μ₀ →
          QBranchNeg m ω ε A μ_ε μ₀ ≤ QBranchNeg n ω ε A μ_ε μ₀) → m = 3)) := by
  intro A ω ε K μ₀ x₀ μ_ε
  obtain ⟨hμ₀_lo, hμ₀_hi⟩ := fig5b_mu0_bounds
  have hμ₀_lo' : (17881 / 10000 : ℝ) < μ₀ := hμ₀_lo
  have hμ₀_hi' : μ₀ < 17890 / 10000 := hμ₀_hi
  have hshift_pos : 0 < μ₀ - A := by dsimp only [A]; linarith
  have hε_pos : 0 < ε := by norm_num
  have hx₀_le : x₀ ≤ 0 := by dsimp only [x₀]; linarith
  have hK_pos : 0 < K := by norm_num
  set t_c := slowDriftCrossTime (μ₀ - A) ε x₀
  set R := (x₀ + (μ₀ - A) / 2 + ε / 4) * Real.exp (-2 * t_c)
  obtain ⟨hR_neg, hR_lo, hμtc_eq⟩ := fig5b_cross_remainder (ε := ε) (b := 100) (k := 7)
    hε_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have hlo : (17881 / 10000 : ℝ) < 2 * grazingMu 1 1 := hμ₀_lo
      have hcast : ((7 : ℕ) : ℝ) = 7 := by norm_num
      rw [hcast]; dsimp only [ε]; linarith)
  have hR_neg' : R < 0 := hR_neg
  have hR_lo' : -(1 / 200 : ℝ) < R := by
    simpa only [show (-(1 / (2 * (100 : ℝ))) : ℝ) = -(1 / 200) by norm_num] using hR_lo
  have hμtc_eq' : (μ₀ - A) - ε * t_c = -1 / 40 + 2 * R := by
    dsimp only [t_c, R, μ₀, x₀, ε, A] at hμtc_eq ⊢; linarith
  have htTP_gt : t_c + 5 / 2 < nonSmoothTippingTime (μ₀ - A) ε 0 0 x₀ K := by
    refine slowDriftTippingTime_gt_add hshift_pos hε_pos hx₀_le hK_pos (by norm_num) hR_neg' ?_
    change (ε / 2 - R) * Real.exp (2 * (5 / 2)) ≤ K
    rw [show (2 * (5 / 2) : ℝ) = 5 by ring]
    have hexp5 : Real.exp 5 < 243 := by
      simpa using exp_nat_lt (n := 5) (by norm_num)
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3) (by norm_num)
    have hmul := mul_lt_mul'' (by dsimp only [ε]; linarith : ε / 2 - R < 3 / 100) hexp5
      (by dsimp only [ε]; linarith) (Real.exp_pos _).le
    dsimp only [K]; linarith
  have hμ_ε_hi : μ_ε < -15 / 100 := by
    dsimp only [μ_ε]; rw [nonSmoothTippingMu_def]
    have hmul := mul_lt_mul_of_pos_left htTP_gt hε_pos
    dsimp only [ε] at hmul hμtc_eq' ⊢; linarith
  have htTP_le : nonSmoothTippingTime (μ₀ - A) ε 0 0 x₀ K ≤ t_c + 4 := by
    refine slowDriftTippingTime_le_add hshift_pos hε_pos hx₀_le (by norm_num) ?_
    change K ≤ (ε / 2 - R) * Real.exp (2 * 4) + ((μ₀ - A) - ε * (t_c + 4)) / 2 - ε / 4
    rw [show (2 * 4 : ℝ) = 8 by norm_num]
    have hexp8 : (2800 : ℝ) < Real.exp 8 := by
      simpa using lt_exp_nat (n := 8) (by norm_num) (by norm_num)
        (by linarith [Real.exp_one_gt_d9] : (27 / 10 : ℝ) < Real.exp 1) (by norm_num)
    have hmul_gt : (70 : ℝ) < (ε / 2 - R) * Real.exp 8 := by
      have h1 := (mul_lt_mul_of_pos_left hexp8 (by norm_num : (0 : ℝ) < 1 / 40)).trans_le
        (mul_le_mul_of_nonneg_right (by dsimp only [ε]; linarith : (1 / 40 : ℝ) ≤ ε / 2 - R)
          (Real.exp_pos _).le)
      linarith
    have hlin_ge : -(1 / 2 : ℝ) < ((μ₀ - A) - ε * (t_c + 4)) / 2 - ε / 4 := by
      rw [show (μ₀ - A) - ε * (t_c + 4) = ((μ₀ - A) - ε * t_c) - 4 * ε by ring, hμtc_eq']
      dsimp only [ε]; linarith
    dsimp only [K]; linarith
  have hμ_ε_lo : -235 / 1000 ≤ μ_ε := by
    dsimp only [μ_ε]; rw [nonSmoothTippingMu_def]
    have hmul := mul_le_mul_of_nonneg_left htTP_le hε_pos.le
    dsimp only [ε] at hmul hμtc_eq' ⊢; linarith
  have hden_pos : 0 < μ₀ - A - μ_ε := by dsimp only [A]; linarith
  have harc_bounds := arccos_one_add_div_bounds (A := A) (μ_ε := μ_ε) one_pos
    (by dsimp only [A]; linarith) (by linarith)
  have harc_lo : (54 / 100 : ℝ) < Real.arccos (1 + μ_ε / A) := by
    have h1 : (54 / 100 : ℝ) < Real.sqrt (2 * (-μ_ε) / A) := by
      rw [Real.lt_sqrt (by norm_num)]; dsimp only [A]; linarith
    exact h1.trans_le harc_bounds.1
  have harc_hi : Real.arccos (1 + μ_ε / A) ≤ Real.pi := Real.arccos_le_pi _
  dsimp only [A] at harc_lo harc_hi; rw [div_one] at harc_lo harc_hi
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hQ3_pos : 0 < QBranchNeg 3 ω ε A μ_ε μ₀ := by
    rw [QBranchNeg_apply, sub_pos, div_lt_iff₀ hden_pos]; dsimp only [ω, ε, A]; norm_num; linarith
  have hQ4_neg : QBranchNeg 4 ω ε A μ_ε μ₀ < 0 := by
    rw [QBranchNeg_apply, sub_neg, lt_div_iff₀ hden_pos]; dsimp only [ω, ε, A]; norm_num; linarith
  obtain ⟨hmin3, huniq3⟩ := strictAnti_pos_min_eq
    (strictAnti_QBranchNeg (ω := ω) (A := A) (μ_ε := μ_ε) (μ₀ := μ₀) hε_pos hden_pos)
    hQ3_pos hQ4_neg
  exact ⟨⟨hμ_ε_lo, hμ_ε_hi⟩, hQ3_pos, hmin3, huniq3⟩

/-- Concrete Figure 5(b) refutation (`A = 1, ω = 1, ε = 0.02, K = 10, μ₀ = 2 * grazingMu 1 1,
x₀ = -μ₀ / 2`): proves `-0.0802 ≤ μ_ε < -0.07` via `t_c + 3 < t_TP ≤ t_c + 7 / 2` and deduces
`0 < QBranchNeg 6`, `QBranchNeg 7 < 0`, `QBranchNeg 8 < 0`, `QBranch 8 < 0`, and that `n_max = 6`
(rather than `n_max = 8` printed at `forcing+phase.tex:154`) is the unique positive minimizer of
both `QBranchNeg` and `QBranch`. -/
theorem nmax_fig5b_eps002_eq_six :
    let A : ℝ := 1
    let ω : ℝ := 1
    let ε : ℝ := 1 / 50
    let K : ℝ := 10
    let μ₀ : ℝ := 2 * grazingMu A ω
    let x₀ : ℝ := -μ₀ / 2
    let μ_ε : ℝ := nonSmoothTippingMu (μ₀ - A) ε 0 0 x₀ K
    (-802 / 10000 ≤ μ_ε ∧ μ_ε < -7 / 100) ∧
    (0 < QBranchNeg 6 ω ε A μ_ε μ₀ ∧
      QBranchNeg 7 ω ε A μ_ε μ₀ < 0 ∧
      QBranchNeg 8 ω ε A μ_ε μ₀ < 0 ∧
      QBranch 8 ω ε A μ_ε μ₀ < 0) ∧
    ((∀ n : ℕ, 0 < QBranchNeg n ω ε A μ_ε μ₀ →
        QBranchNeg 6 ω ε A μ_ε μ₀ ≤ QBranchNeg n ω ε A μ_ε μ₀) ∧
      (∀ m : ℕ, (0 < QBranchNeg m ω ε A μ_ε μ₀ ∧
        ∀ n : ℕ, 0 < QBranchNeg n ω ε A μ_ε μ₀ →
          QBranchNeg m ω ε A μ_ε μ₀ ≤ QBranchNeg n ω ε A μ_ε μ₀) → m = 6)) ∧
    (0 < QBranch 6 ω ε A μ_ε μ₀ ∧
      (∀ n : ℕ, 0 < QBranch n ω ε A μ_ε μ₀ →
        QBranch 6 ω ε A μ_ε μ₀ ≤ QBranch n ω ε A μ_ε μ₀) ∧
      (∀ m : ℕ, (0 < QBranch m ω ε A μ_ε μ₀ ∧
        ∀ n : ℕ, 0 < QBranch n ω ε A μ_ε μ₀ →
          QBranch m ω ε A μ_ε μ₀ ≤ QBranch n ω ε A μ_ε μ₀) → m = 6)) := by
  intro A ω ε K μ₀ x₀ μ_ε
  obtain ⟨hμ₀_lo, hμ₀_hi⟩ := fig5b_mu0_bounds
  have hμ₀_lo' : (17881 / 10000 : ℝ) < μ₀ := hμ₀_lo
  have hμ₀_hi' : μ₀ < 17890 / 10000 := hμ₀_hi
  have hshift_pos : 0 < μ₀ - A := by dsimp only [A]; linarith
  have hε_pos : 0 < ε := by norm_num
  have hx₀_le : x₀ ≤ 0 := by dsimp only [x₀]; linarith
  have hK_pos : 0 < K := by norm_num
  set t_c := slowDriftCrossTime (μ₀ - A) ε x₀
  set R := (x₀ + (μ₀ - A) / 2 + ε / 4) * Real.exp (-2 * t_c)
  obtain ⟨hR_neg, hR_lo, hμtc_eq⟩ := fig5b_cross_remainder (ε := ε) (b := 10000) (k := 14)
    hε_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      have hlo : (17881 / 10000 : ℝ) < 2 * grazingMu 1 1 := hμ₀_lo
      have hcast : ((14 : ℕ) : ℝ) = 14 := by norm_num
      rw [hcast]; dsimp only [ε]; linarith)
  have hR_neg' : R < 0 := hR_neg
  have hR_lo' : -(1 / 20000 : ℝ) < R := by
    simpa only [show (-(1 / (2 * (10000 : ℝ))) : ℝ) = -(1 / 20000) by norm_num] using hR_lo
  have hμtc_eq' : (μ₀ - A) - ε * t_c = -1 / 100 + 2 * R := by
    dsimp only [t_c, R, μ₀, x₀, ε, A] at hμtc_eq ⊢; linarith
  have htTP_gt : t_c + 3 < nonSmoothTippingTime (μ₀ - A) ε 0 0 x₀ K := by
    refine slowDriftTippingTime_gt_add hshift_pos hε_pos hx₀_le hK_pos (by norm_num) hR_neg' ?_
    change (ε / 2 - R) * Real.exp (2 * 3) ≤ K
    rw [show (2 * 3 : ℝ) = 6 by norm_num]
    have hexp6 : Real.exp 6 < 405 := by
      simpa using exp_nat_lt (n := 6) (by norm_num)
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 27183 / 10000) (by norm_num)
    have hmul := mul_lt_mul'' (by dsimp only [ε]; linarith : ε / 2 - R < 201 / 20000) hexp6
      (by dsimp only [ε]; linarith) (Real.exp_pos _).le
    dsimp only [K]; linarith
  have hμ_ε_hi : μ_ε < -7 / 100 := by
    dsimp only [μ_ε]; rw [nonSmoothTippingMu_def]
    have hmul := mul_lt_mul_of_pos_left htTP_gt hε_pos
    dsimp only [ε] at hmul hμtc_eq' ⊢; linarith
  have htTP_le : nonSmoothTippingTime (μ₀ - A) ε 0 0 x₀ K ≤ t_c + 7 / 2 := by
    refine slowDriftTippingTime_le_add hshift_pos hε_pos hx₀_le (by norm_num) ?_
    change K ≤ (ε / 2 - R) * Real.exp (2 * (7 / 2)) + ((μ₀ - A) - ε * (t_c + 7 / 2)) / 2 - ε / 4
    rw [show (2 * (7 / 2) : ℝ) = 7 by ring]
    have hexp7 : (1074 : ℝ) < Real.exp 7 := by
      simpa using lt_exp_nat (n := 7) (by norm_num) (by norm_num)
        (by linarith [Real.exp_one_gt_d9] : (2718 / 1000 : ℝ) < Real.exp 1) (by norm_num)
    have hmul_gt : (1074 / 100 : ℝ) < (ε / 2 - R) * Real.exp 7 := by
      have h1 := (mul_lt_mul_of_pos_left hexp7 (by norm_num : (0 : ℝ) < 1 / 100)).trans_le
        (mul_le_mul_of_nonneg_right (by dsimp only [ε]; linarith : (1 / 100 : ℝ) ≤ ε / 2 - R)
          (Real.exp_pos _).le)
      linarith
    have hlin_ge : -(1 / 10 : ℝ) < ((μ₀ - A) - ε * (t_c + 7 / 2)) / 2 - ε / 4 := by
      rw [show (μ₀ - A) - ε * (t_c + 7 / 2) = ((μ₀ - A) - ε * t_c) - (7 / 2) * ε by ring,
        hμtc_eq']
      dsimp only [ε]; linarith
    dsimp only [K]; linarith
  have hμ_ε_lo : -802 / 10000 ≤ μ_ε := by
    dsimp only [μ_ε]; rw [nonSmoothTippingMu_def]
    have hmul := mul_le_mul_of_nonneg_left htTP_le hε_pos.le
    dsimp only [ε] at hmul hμtc_eq' ⊢; linarith
  have hden_pos : 0 < μ₀ - A - μ_ε := by dsimp only [A]; linarith
  have harc_nn : 0 ≤ Real.arccos (1 + μ_ε / A) := Real.arccos_nonneg _
  have harc_hi : Real.arccos (1 + μ_ε / A) < 419 / 1000 := by
    have hsub : 1 + μ_ε / A = 1 - (-μ_ε) := by dsimp only [A]; ring
    have hsharp := arccos_one_sub_le (u := -μ_ε) (by linarith) (by linarith)
    have hsqrt : Real.sqrt (2 * (-μ_ε)) < 401 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    rw [hsub]; linarith
  dsimp only [A] at harc_nn harc_hi; rw [div_one] at harc_nn harc_hi
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hQ6_pos : 0 < QBranch 6 ω ε A μ_ε μ₀ := by
    rw [QBranch_apply, sub_pos, div_lt_iff₀ hden_pos]; dsimp only [ω, ε, A]; norm_num; linarith
  have hQ6n_pos : 0 < QBranchNeg 6 ω ε A μ_ε μ₀ := by
    rw [QBranchNeg_apply, sub_pos, div_lt_iff₀ hden_pos]; dsimp only [ω, ε, A]; norm_num; linarith
  have hQ7n_neg : QBranchNeg 7 ω ε A μ_ε μ₀ < 0 := by
    rw [QBranchNeg_apply, sub_neg, lt_div_iff₀ hden_pos]; dsimp only [ω, ε, A]; norm_num; linarith
  have hQ7_neg : QBranch 7 ω ε A μ_ε μ₀ < 0 := by
    rw [QBranch_apply, sub_neg, lt_div_iff₀ hden_pos]; dsimp only [ω, ε, A]; norm_num; linarith
  have hanti_n := strictAnti_QBranchNeg (ω := ω) (A := A) (μ_ε := μ_ε) (μ₀ := μ₀) hε_pos hden_pos
  have hanti_p := strictAnti_QBranch (ω := ω) (A := A) (μ_ε := μ_ε) (μ₀ := μ₀) hε_pos hden_pos
  have hQ8n_neg : QBranchNeg 8 ω ε A μ_ε μ₀ < 0 := (hanti_n (by norm_num : 7 < 8)).trans hQ7n_neg
  have hQ8_neg : QBranch 8 ω ε A μ_ε μ₀ < 0 := (hanti_p (by norm_num : 7 < 8)).trans hQ7_neg
  obtain ⟨hmin_n, huniq_n⟩ := strictAnti_pos_min_eq hanti_n hQ6n_pos hQ7n_neg
  obtain ⟨hmin_p, huniq_p⟩ := strictAnti_pos_min_eq hanti_p hQ6_pos hQ7_neg
  exact ⟨⟨hμ_ε_lo, hμ_ε_hi⟩, ⟨hQ6n_pos, hQ7n_neg, hQ8n_neg, hQ8_neg⟩,
    ⟨hmin_n, huniq_n⟩, ⟨hQ6_pos, hmin_p, huniq_p⟩⟩

/-! ### 3. Smooth Saddle-Node Bifurcation `fSNB` -/

/-- Non-autonomous forcing for the canonical smooth saddle-node bifurcation expressed in terms of
`μ`: `f_SNB(μ) = -μ + A * cos(Ω * (μ₀ - μ))` (`forcing+phase.tex`). -/
noncomputable def fSNB (μ₀ A Ω μ : ℝ) : ℝ :=
  -μ + A * Real.cos (Ω * (μ₀ - μ))

theorem fSNB_def (μ₀ A Ω : ℝ) :
    fSNB μ₀ A Ω = fun μ ↦ -μ + A * Real.cos (Ω * (μ₀ - μ)) := by rfl

@[simp, grind =]
theorem fSNB_apply (μ₀ A Ω μ : ℝ) :
    fSNB μ₀ A Ω μ = -μ + A * Real.cos (Ω * (μ₀ - μ)) := by rfl

/-- Exact identity `fSNB μ₀ A Ω μ = gNS μ₀ A Ω μ` (`forcing+phase.tex`). -/
theorem fSNB_eq_gNS (μ₀ A Ω μ : ℝ) : fSNB μ₀ A Ω μ = gNS μ₀ A Ω μ := by
  rw [fSNB_apply, gNS_apply]

/-- Exact derivative `f_SNB'(μ) = -1 + Ω * A * sin(Ω * (μ₀ - μ))`. -/
theorem hasDerivAt_fSNB (μ₀ A Ω μ : ℝ) :
    HasDerivAt (fSNB μ₀ A Ω) (-1 + Ω * A * Real.sin (Ω * (μ₀ - μ))) μ := by
  have hfn : gNS μ₀ A Ω = fSNB μ₀ A Ω := by ext r; rw [gNS_apply, fSNB_apply]
  simpa only [hfn] using hasDerivAt_gNS μ₀ A Ω μ

/-- Pointwise `deriv` formula for `fSNB`. -/
theorem deriv_fSNB (μ₀ A Ω μ : ℝ) :
    deriv (fSNB μ₀ A Ω) μ = -1 + Ω * A * Real.sin (Ω * (μ₀ - μ)) :=
  (hasDerivAt_fSNB μ₀ A Ω μ).deriv

/-- Correspondence between `fSNB` and the time-domain smooth SNB forcing `-μ(t) + f(t)`. -/
theorem fSNB_driftParam_eq {ε : ℝ} (hε : ε ≠ 0) (μ₀ A ω t : ℝ) :
    fSNB μ₀ A (ω / ε) (driftParam μ₀ ε t) = -(driftParam μ₀ ε t) + oscForcing A ω t := by
  rw [fSNB_eq_gNS]
  exact gNS_driftParam_eq hε μ₀ A ω t

/-- `μ`-reparameterized smooth SNB ODE (`forcing+phase.tex`): for `ε ≠ 0` and
any local differentiable solution `x` to `dx/dt = x² - μ(t) + A cos(ω t)` at `t = (μ₀ - μ) / ε`,
the reparameterized curve `y(μ) = x((μ₀ - μ) / ε)` satisfies
`y'(μ) = -(f_SNB(μ) + y(μ)²) / ε`. -/
theorem hasDerivAt_snbSol_mu {ε : ℝ} (hε : ε ≠ 0) {μ₀ A ω μ : ℝ} {x : ℝ → ℝ}
    (hx : HasDerivAt x
      ((x ((μ₀ - μ) / ε)) ^ 2 - driftParam μ₀ ε ((μ₀ - μ) / ε) +
        oscForcing A ω ((μ₀ - μ) / ε)) ((μ₀ - μ) / ε)) :
    HasDerivAt (fun r : ℝ ↦ x ((μ₀ - r) / ε))
      (-(fSNB μ₀ A (ω / ε) μ + (x ((μ₀ - μ) / ε)) ^ 2) / ε) μ := by
  have ht : HasDerivAt (fun r : ℝ ↦ (μ₀ - r) / ε) (-1 / ε) μ :=
    ((hasDerivAt_id μ).const_sub μ₀).div_const ε
  have hcomp := hx.comp μ ht
  refine hcomp.congr_deriv ?_
  rw [driftParam_apply, oscForcing_apply, fSNB_apply]
  have h1 : μ₀ - ε * ((μ₀ - μ) / ε) = μ := by field_simp [hε]; ring
  have h2 : ω * ((μ₀ - μ) / ε) = ω / ε * (μ₀ - μ) := by ring
  rw [h1, h2]
  ring

/-- Rearranged `μ`-parameterized smooth SNB ODE `-ε * y'(μ) = f_SNB(μ) + y(μ)²` (`ε ≠ 0`). -/
theorem neg_mul_deriv_snbSol_mu {ε : ℝ} (hε : ε ≠ 0) {μ₀ A ω μ : ℝ} {x : ℝ → ℝ}
    (hx : HasDerivAt x
      ((x ((μ₀ - μ) / ε)) ^ 2 - driftParam μ₀ ε ((μ₀ - μ) / ε) +
        oscForcing A ω ((μ₀ - μ) / ε)) ((μ₀ - μ) / ε)) :
    -ε * deriv (fun r : ℝ ↦ x ((μ₀ - r) / ε)) μ =
      fSNB μ₀ A (ω / ε) μ + (x ((μ₀ - μ) / ε)) ^ 2 := by
  rw [(hasDerivAt_snbSol_mu hε hx).deriv]
  field_simp [hε]

end Papers.arxiv_2305_09902
