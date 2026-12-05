module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Loredana Camelia Culda, Eva Kaslik, and Mihaela Neamțu, "Dynamics of a discrete-time mixed
oligopoly Cournot-type model with three time delays", arXiv:2307.02895,
https://arxiv.org/abs/2307.02895. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_02895/README.md. -/

public import Papers.arxiv_2307_02895.CharPoly
public import Papers.arxiv_2307_02895.Linearization
public import Papers.arxiv_2307_02895.Model
public import Papers.arxiv_2307_02895.Stability

/-!
# Bifurcation Specializations, Section 4 Benchmark, and Errata Counterexamples

This module completes the formalization of `main.tex`
(`arXiv:2307.02895`) by establishing:

1. **Flip bifurcation parity cases (Remark 3)**:
   `Papers.arxiv_2307_02895.reducedCharVal_neg_one_even_even_iff` (Case `(i)`),
   `Papers.arxiv_2307_02895.reducedCharVal_neg_one_odd_odd_iff` (Case `(ii)`),
   `Papers.arxiv_2307_02895.reducedCharVal_neg_one_even_odd_iff` (Case `(iii)`), and
   `Papers.arxiv_2307_02895.reducedCharVal_neg_one_odd_even_iff` (Case `(iv)` with exact
   non-vanishing denominator guard `1 - ε₂ - ε₀ ≠ 0`).
2. **Neimark-Sacker delay specializations (Remark 4)**:
   `Papers.arxiv_2307_02895.neimarkSacker_re_eq_tau2_eq`,
   `Papers.arxiv_2307_02895.neimarkSacker_denom_eq_tau2_eq` (`τ₂ = τ`), and
   `Papers.arxiv_2307_02895.neimarkSacker_re_eq_tau2_zero`,
   `Papers.arxiv_2307_02895.neimarkSacker_denom_eq_tau2_zero` (`τ₂ = 0`).
3. **Section 4 numerical benchmark and intended-domain joint non-vacuity**:
   `Papers.arxiv_2307_02895.bench_EPlusVec_eq`,
   `Papers.arxiv_2307_02895.bench_condA1_and_condA2`,
   `Papers.arxiv_2307_02895.bench_delayFreeDomain_iff`, and
   `Papers.arxiv_2307_02895.bench_joint_nonvacuity_and_stability` verifying that for
   `n = 4, a₀ = 2, a₁ = 2.5, b = 1, δ = 0.4, α = 1`, all hypotheses of Theorems 1–4 hold
   simultaneously on a non-degenerate Cournot oligopoly.
4. **Source discrepancy counterexamples**:
   `Papers.arxiv_2307_02895.erratum_B2_sign_mismatch`,
   `Papers.arxiv_2307_02895.erratum_lambda1_missing_alpha`, and
   `Papers.arxiv_2307_02895.erratum_flip_case_iv_vanishing_denom`.

## Main declarations

- `Papers.arxiv_2307_02895.reducedCharVal_neg_one_even_even_iff`,
  `Papers.arxiv_2307_02895.reducedCharVal_neg_one_odd_odd_iff`,
  `Papers.arxiv_2307_02895.reducedCharVal_neg_one_even_odd_iff`,
  `Papers.arxiv_2307_02895.reducedCharVal_neg_one_odd_even_iff`.
- `Papers.arxiv_2307_02895.neimarkSacker_re_eq_tau2_eq`,
  `Papers.arxiv_2307_02895.neimarkSacker_denom_eq_tau2_eq`,
  `Papers.arxiv_2307_02895.neimarkSacker_re_eq_tau2_zero`,
  `Papers.arxiv_2307_02895.neimarkSacker_denom_eq_tau2_zero`.
- `Papers.arxiv_2307_02895.benchN`, `Papers.arxiv_2307_02895.benchA0`,
  `Papers.arxiv_2307_02895.benchA1`, `Papers.arxiv_2307_02895.benchB`,
  `Papers.arxiv_2307_02895.benchDelta`, `Papers.arxiv_2307_02895.benchAlphaCrit`,
  `Papers.arxiv_2307_02895.bench_EPlusVec_eq`,
  `Papers.arxiv_2307_02895.bench_condA1_and_condA2`,
  `Papers.arxiv_2307_02895.bench_delayFreeDomain_iff`,
  `Papers.arxiv_2307_02895.bench_joint_nonvacuity_and_stability`.
- `Papers.arxiv_2307_02895.erratum_B2_sign_mismatch`,
  `Papers.arxiv_2307_02895.erratum_lambda1_missing_alpha`,
  `Papers.arxiv_2307_02895.erratum_flip_case_iv_vanishing_denom`.
-/

@[expose] public section

namespace Papers.arxiv_2307_02895

open Dynamics
open scoped Matrix

/-! ### 1. Remark 3: Four parity cases for flip bifurcation -/

section Remark3Cases

/-- **Remark 3(i)**: when `τ₀ + τ₁` and `τ₂` are both even, under `0 < ε₀` and `ε₂ < 1 + ε₀`,
`reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ (-1) = 0` iff `ε₁ = (1 - ε₂ - ε₀) / (1 - ε₂ + ε₀)`. -/
theorem reducedCharVal_neg_one_even_even_iff {ε₀ ε₁ ε₂ : ℝ}
    (hε₀ : 0 < ε₀) (hden : 0 < 1 - ε₂ + ε₀) {τ₀ τ₁ τ₂ : ℕ}
    (h1 : Even (τ₀ + τ₁)) (h2 : Even τ₂) :
    reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ (-1) = 0 ↔
      ε₁ = (1 - ε₂ - ε₀) / (1 - ε₂ + ε₀) := by
  rw [reducedCharVal_neg_one_eq_zero_iff hε₀ τ₀ τ₁ τ₂, h1.neg_one_pow, h2.neg_one_pow]
  simp only [mul_one]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hden.ne', h⟩⟩

/-- **Remark 3(ii)**: when `τ₀ + τ₁` and `τ₂` are both odd, under `0 < ε₀` and `ε₀ < 1 + ε₂`,
`reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ (-1) = 0` iff `ε₁ = (1 + ε₂ + ε₀) / (1 + ε₂ - ε₀)`. -/
theorem reducedCharVal_neg_one_odd_odd_iff {ε₀ ε₁ ε₂ : ℝ}
    (hε₀ : 0 < ε₀) (hden : 0 < 1 + ε₂ - ε₀) {τ₀ τ₁ τ₂ : ℕ}
    (h1 : Odd (τ₀ + τ₁)) (h2 : Odd τ₂) :
    reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ (-1) = 0 ↔
      ε₁ = (1 + ε₂ + ε₀) / (1 + ε₂ - ε₀) := by
  rw [reducedCharVal_neg_one_eq_zero_iff hε₀ τ₀ τ₁ τ₂, h1.neg_one_pow, h2.neg_one_pow]
  have h1' : 1 - ε₂ * (-1 : ℝ) + ε₀ * (-1 : ℝ) = 1 + ε₂ - ε₀ := by ring
  have h2' : 1 - ε₂ * (-1 : ℝ) - ε₀ * (-1 : ℝ) = 1 + ε₂ + ε₀ := by ring
  rw [h1', h2']
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hden.ne', h⟩⟩

/-- **Remark 3(iii)**: when `τ₀ + τ₁` is even and `τ₂` is odd, under `0 < ε₀` and `0 ≤ ε₂`,
`reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ (-1) = 0` iff `ε₁ = (1 + ε₂ - ε₀) / (1 + ε₂ + ε₀)`. -/
theorem reducedCharVal_neg_one_even_odd_iff {ε₀ ε₁ ε₂ : ℝ}
    (hε₀ : 0 < ε₀) (hε₂ : 0 ≤ ε₂) {τ₀ τ₁ τ₂ : ℕ}
    (h1 : Even (τ₀ + τ₁)) (h2 : Odd τ₂) :
    reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ (-1) = 0 ↔
      ε₁ = (1 + ε₂ - ε₀) / (1 + ε₂ + ε₀) := by
  rw [reducedCharVal_neg_one_eq_zero_iff hε₀ τ₀ τ₁ τ₂, h1.neg_one_pow, h2.neg_one_pow]
  have h1' : 1 - ε₂ * (-1 : ℝ) + ε₀ * (1 : ℝ) = 1 + ε₂ + ε₀ := by ring
  have h2' : 1 - ε₂ * (-1 : ℝ) - ε₀ * (1 : ℝ) = 1 + ε₂ - ε₀ := by ring
  rw [h1', h2']
  have hden : (1 + ε₂ + ε₀) ≠ 0 := by linarith
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hden, h⟩⟩

/-- **Remark 3(iv)**: when `τ₀ + τ₁` is odd and `τ₂` is even, under `0 < ε₀`,
`reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ (-1) = 0` iff `1 - ε₂ - ε₀ ≠ 0` and
`ε₁ = (1 - ε₂ + ε₀) / (1 - ε₂ - ε₀)`. -/
theorem reducedCharVal_neg_one_odd_even_iff {ε₀ ε₁ ε₂ : ℝ}
    (hε₀ : 0 < ε₀) {τ₀ τ₁ τ₂ : ℕ}
    (h1 : Odd (τ₀ + τ₁)) (h2 : Even τ₂) :
    reducedCharVal ε₀ ε₁ ε₂ τ₀ τ₁ τ₂ (-1) = 0 ↔
      1 - ε₂ - ε₀ ≠ 0 ∧ ε₁ = (1 - ε₂ + ε₀) / (1 - ε₂ - ε₀) := by
  rw [reducedCharVal_neg_one_eq_zero_iff hε₀ τ₀ τ₁ τ₂, h1.neg_one_pow, h2.neg_one_pow]
  have h1' : 1 - ε₂ * (1 : ℝ) + ε₀ * (-1 : ℝ) = 1 - ε₂ - ε₀ := by ring
  have h2' : 1 - ε₂ * (1 : ℝ) - ε₀ * (-1 : ℝ) = 1 - ε₂ + ε₀ := by ring
  rw [h1', h2']

end Remark3Cases

/-! ### 2. Remark 4: Specializations `τ₂ = τ` and `τ₂ = 0` for Neimark-Sacker curves -/

section Remark4Specializations

/-- **Remark 4 (`τ₂ = τ` real numerator)**: specialization of `neimarkSacker_re_eq` at `τ₂ = τ`. -/
theorem neimarkSacker_re_eq_tau2_eq (ε₀ ε₂ : ℝ) (τ : ℕ) (θ : ℝ) :
    let lam : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let H : ℂ := Complex.exp (((τ : ℝ) : ℂ) * θ * Complex.I) *
      (lam + (ε₂ : ℂ) * Complex.exp (-((τ : ℝ) : ℂ) * θ * Complex.I))
    ((lam * H - (ε₀ : ℂ)) * star ((ε₀ : ℂ) - H)).re =
      2 * Real.cos (θ / 2) *
        (ε₀ * Real.cos (((τ : ℝ) + 3 / 2) * θ) + ε₀ * ε₂ * Real.cos (θ / 2)) -
        Real.cos θ * (1 + ε₂ ^ 2 + 2 * ε₂ * Real.cos (((τ : ℝ) + 1) * θ)) - ε₀ ^ 2 := by
  intro lam H
  have h := neimarkSacker_re_eq ε₀ ε₂ τ τ θ
  dsimp only at h
  rw [h]
  have harg : (((τ : ℝ) - (τ : ℝ) + 1 / 2) * θ) = θ / 2 := by ring
  rw [harg]

/-- **Remark 4 (`τ₂ = τ` denominator)**: specialization of `neimarkSacker_denom_eq` at `τ₂ = τ`. -/
theorem neimarkSacker_denom_eq_tau2_eq (ε₀ ε₂ : ℝ) (τ : ℕ) (θ : ℝ) :
    let lam : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let H : ℂ := Complex.exp (((τ : ℝ) : ℂ) * θ * Complex.I) *
      (lam + (ε₂ : ℂ) * Complex.exp (-((τ : ℝ) : ℂ) * θ * Complex.I))
    Complex.normSq ((ε₀ : ℂ) - H) =
      ε₀ ^ 2 + ε₂ ^ 2 + 2 * ε₂ * Real.cos (((τ : ℝ) + 1) * θ) -
        2 * ε₀ * Real.cos (((τ : ℝ) + 1) * θ) - 2 * ε₀ * ε₂ + 1 := by
  intro lam H
  have h := neimarkSacker_denom_eq ε₀ ε₂ τ τ θ
  dsimp only at h
  rw [h]
  have harg : (((τ : ℝ) - (τ : ℝ)) * θ) = 0 := by ring
  rw [harg, Real.cos_zero, mul_one]

/-- **Remark 4 (`τ₂ = 0` real numerator)**: specialization of `neimarkSacker_re_eq` at `τ₂ = 0`. -/
theorem neimarkSacker_re_eq_tau2_zero (ε₀ ε₂ : ℝ) (τ : ℕ) (θ : ℝ) :
    let lam : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let H : ℂ := Complex.exp (((τ : ℝ) : ℂ) * θ * Complex.I) *
      (lam + (ε₂ : ℂ) * Complex.exp (-((0 : ℕ) : ℝ) * θ * Complex.I))
    ((lam * H - (ε₀ : ℂ)) * star ((ε₀ : ℂ) - H)).re =
      2 * Real.cos (θ / 2) *
        (ε₀ * Real.cos (((τ : ℝ) + 3 / 2) * θ) +
          ε₀ * ε₂ * Real.cos (((τ : ℝ) + 1 / 2) * θ)) -
        Real.cos θ * (1 + ε₂ ^ 2 + 2 * ε₂ * Real.cos θ) - ε₀ ^ 2 := by
  intro lam H
  have h := neimarkSacker_re_eq ε₀ ε₂ τ 0 θ
  dsimp only at h
  rw [h]
  have h1 : (((τ : ℝ) - ((0 : ℕ) : ℝ) + 1 / 2) * θ) = ((τ : ℝ) + 1 / 2) * θ := by simp
  have h2 : ((((0 : ℕ) : ℝ) + 1) * θ) = θ := by simp
  rw [h1, h2]

/-- **Remark 4 (`τ₂ = 0` denominator)**: specialization of `neimarkSacker_denom_eq` at `τ₂ = 0`. -/
theorem neimarkSacker_denom_eq_tau2_zero (ε₀ ε₂ : ℝ) (τ : ℕ) (θ : ℝ) :
    let lam : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let H : ℂ := Complex.exp (((τ : ℝ) : ℂ) * θ * Complex.I) *
      (lam + (ε₂ : ℂ) * Complex.exp (-((0 : ℕ) : ℝ) * θ * Complex.I))
    Complex.normSq ((ε₀ : ℂ) - H) =
      ε₀ ^ 2 + ε₂ ^ 2 + 2 * ε₂ * Real.cos θ -
        2 * ε₀ * Real.cos (((τ : ℝ) + 1) * θ) - 2 * ε₀ * ε₂ * Real.cos ((τ : ℝ) * θ) + 1 := by
  intro lam H
  have h := neimarkSacker_denom_eq ε₀ ε₂ τ 0 θ
  dsimp only at h
  rw [h]
  have h1 : ((((0 : ℕ) : ℝ) + 1) * θ) = θ := by simp
  have h2 : (((τ : ℝ) - ((0 : ℕ) : ℝ)) * θ) = (τ : ℝ) * θ := by simp
  rw [h1, h2]

end Remark4Specializations

/-! ### 3. Section 4 benchmark & intended-domain joint non-vacuity -/

section Section4Benchmark

/-- Number of private firms `n = 4` in Section 4. -/
def benchN : ℕ := 4

/-- Net public-firm demand intercept `a₀ = 2` in Section 4. -/
noncomputable def benchA0 : ℝ := 2

/-- Net private-firm demand intercept `a₁ = 2.5` in Section 4. -/
noncomputable def benchA1 : ℝ := 5 / 2

/-- Price slope `b = 1` in Section 4. -/
noncomputable def benchB : ℝ := 1

/-- Product differentiation parameter `δ = 0.4` in Section 4. -/
noncomputable def benchDelta : ℝ := 2 / 5

/-- Exact critical adjustment parameter `α^\star = 32 / 27 ≈ 1.185` in Section 4. -/
noncomputable def benchAlphaCrit : ℝ := 32 / 27

/-- **Section 4 positive equilibrium coordinates**: for `n = 4, a₀ = 2, a₁ = 2.5, b = 1, δ = 0.4`,
`E_+ = (15 / 16, 85 / 128, ..., 85 / 128) = (0.9375, 0.6640625, ..., 0.6640625)`. -/
theorem bench_EPlusVec_eq :
    EPlusVec benchN benchA0 benchA1 benchB benchDelta =
      symmVec 4 (15 / 16) (85 / 128) := by
  rw [EPlusVec_def, q0Star_def, q1Star_def, cournotDenom_def]
  dsimp only [benchN, benchA0, benchA1, benchB, benchDelta]
  congr 1 <;> norm_num

/-- **Section 4 equilibrium positivity**: `(A.1)` and `(A.2)` both hold at the Section 4 benchmark
parameters. -/
theorem bench_condA1_and_condA2 :
    CondA1 benchN benchA0 benchA1 benchDelta ∧ CondA2 benchA0 benchA1 benchDelta := by
  rw [condA1_iff, condA2_iff]
  dsimp only [benchN, benchA0, benchA1, benchDelta]
  norm_num

/-- **Section 4 exact delay-free stability threshold**: at
`n = 4, a₀ = 2, a₁ = 2.5, b = 1, δ = 0.4`, `DelayFreeDomain` holds iff `α < 32 / 27` (`≈ 1.185`). -/
theorem bench_delayFreeDomain_iff (α : ℝ) :
    DelayFreeDomain
        (eps0 benchN benchDelta)
        (eps1 benchN benchA0 benchA1 benchDelta α)
        (eps2 benchN benchDelta) ↔
      α < benchAlphaCrit := by
  rw [delayFreeDomain_iff, eps0_def, eps1_def, eps2_def, cournotDenom_def]
  dsimp only [benchN, benchA0, benchA1, benchDelta, benchAlphaCrit]
  norm_num
  constructor <;> intro h <;> linarith

/-- **Joint intended-domain non-vacuity and stability for Theorems 1–4**:
at the Section 4 benchmark `n = 4, a₀ = 2, a₁ = 2.5, b = 1, δ = 0.4, α = 1`:
1. All standing assumptions, `(A.1)`, `(A.2)`, `DelayFreeDomain`, and `ε₂ + ε₀ ≤ 1` hold jointly.
2. Boundary equilibrium `E₀` is spectrally a saddle and nonlinearly unstable (Theorem 1).
3. Positive equilibrium `E_+` is locally asymptotically stable without delays (Theorem 2),
   for `τ₂ = 0` and all `τ₀, τ₁` (Theorem 3), for all `τ₀ + τ₁ = τ₂` (Theorem 4), and for
   arbitrary delays `(τ₀, τ₁, τ₂)`. -/
theorem bench_joint_nonvacuity_and_stability :
    1 ≤ benchN ∧ 0 < benchB ∧ 0 < benchDelta ∧ benchDelta < 1 ∧ (0 : ℝ) < 1 ∧
      CondA1 benchN benchA0 benchA1 benchDelta ∧
      CondA2 benchA0 benchA1 benchDelta ∧
      DelayFreeDomain
        (eps0 benchN benchDelta)
        (eps1 benchN benchA0 benchA1 benchDelta 1)
        (eps2 benchN benchDelta) ∧
      eps2 benchN benchDelta + eps0 benchN benchDelta ≤ 1 ∧
      (∀ τ₀ τ₁ τ₂ : ℕ,
        ¬ IsDiscreteLyapunovStable (cournotMap benchN benchA0 benchA1 benchB benchDelta 1 τ₀ τ₁ τ₂)
          (E0State benchN benchA1 benchB benchDelta τ₀ τ₁ τ₂)) ∧
      IsDiscreteLocallyAsymptoticallyStable
        (cournotMap benchN benchA0 benchA1 benchB benchDelta 1 0 0 0)
        (EPlusState benchN benchA0 benchA1 benchB benchDelta 0 0 0) ∧
      (∀ τ₀ τ₁ : ℕ,
        IsDiscreteLocallyAsymptoticallyStable
          (cournotMap benchN benchA0 benchA1 benchB benchDelta 1 τ₀ τ₁ 0)
          (EPlusState benchN benchA0 benchA1 benchB benchDelta τ₀ τ₁ 0)) ∧
      (∀ τ₀ τ₁ τ₂ : ℕ, τ₀ + τ₁ = τ₂ →
        IsDiscreteLocallyAsymptoticallyStable
          (cournotMap benchN benchA0 benchA1 benchB benchDelta 1 τ₀ τ₁ τ₂)
          (EPlusState benchN benchA0 benchA1 benchB benchDelta τ₀ τ₁ τ₂)) ∧
      (∀ τ₀ τ₁ τ₂ : ℕ,
        IsDiscreteLocallyAsymptoticallyStable
          (cournotMap benchN benchA0 benchA1 benchB benchDelta 1 τ₀ τ₁ τ₂)
          (EPlusState benchN benchA0 benchA1 benchB benchDelta τ₀ τ₁ τ₂)) := by
  have hn : 1 ≤ benchN := by decide
  have hb : 0 < benchB := by dsimp [benchB]; norm_num
  have hδ0 : 0 < benchDelta := by dsimp [benchDelta]; norm_num
  have hδ1 : benchDelta < 1 := by dsimp [benchDelta]; norm_num
  have hα : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨hA1, hA2⟩ := bench_condA1_and_condA2
  have hdom := (bench_delayFreeDomain_iff 1).mpr (by dsimp [benchAlphaCrit]; norm_num)
  have hadd : eps2 benchN benchDelta + eps0 benchN benchDelta ≤ 1 := by
    rw [eps2_def, eps0_def]
    dsimp [benchN, benchDelta]
    norm_num
  exact ⟨hn, hb, hδ0, hδ1, hα, hA1, hA2, hdom, hadd,
    fun τ₀ τ₁ τ₂ ↦ not_isDiscreteLyapunovStable_cournotMap_E0State hn hb hδ0.le hα hA1 τ₀ τ₁ τ₂,
    thm_stab_no_delays_if hn hb hδ0 hδ1 hα hA1 hA2 hdom,
    fun τ₀ τ₁ ↦ thm_stab_delays_tau2_zero hn hb hδ0 hδ1 hα hA1 hA2 hdom τ₀ τ₁,
    fun τ₀ τ₁ τ₂ htau ↦ thm_stab_equal_delays hn hb hδ0 hδ1 hα hA1 hA2 hdom htau,
    fun τ₀ τ₁ τ₂ ↦
      isDiscreteLocallyAsymptoticallyStable_EPlus_of_add_le_one hn hb hδ0 hδ1 hα hA1 hadd hdom
        τ₀ τ₁ τ₂⟩

end Section4Benchmark

/-! ### 4. Compiling counterexamples for `README.md#formalization-notes` on genuine model
carriers -/

section ErrataCounterexamples

/-- **Erratum 1 counterexample (`B₂` sign & row/column 0)**: on the genuine Section 4 carrier
`n = 4, δ = 0.4`, the paper's displayed `B₂` (with `-δ / 2` in row `0`, column `0`, and off-diagonal
entries) has private block `privatePencilMatrix 4 (-(δ / 2)) lam` whose determinant factor
`(lam + 1 / 5) ^ 3` disagrees with `\eqref{ec.char.general}`'s `(lam - 1 / 5) ^ 3` at `lam = 1`. -/
theorem erratum_B2_sign_mismatch :
    (privatePencilMatrix 4 (-((2 / 5 : ℂ) / 2)) 1).det ≠
      (-1 : ℂ) ^ 4 * (1 - ((2 / 5 : ℂ) / 2)) ^ 3 * (1 + 3 * ((2 / 5 : ℂ) / 2)) := by
  rw [det_privatePencilMatrix (by decide : 1 ≤ 4)]
  norm_num

/-- **Erratum 2 counterexample (missing `α` in `λ₁` in Theorem 1 proof)**: on the genuine
parameter tuple `n = 4, a₀ = 2, a₁ = 2.5, b = 1, δ = 0.4, α = 1 / 2`, the true unstable root of
`\eqref{ec.char.gen.}` is `11 / 8`, whereas the formula omitting `α` yields `7 / 4 ≠ 11 / 8`. -/
theorem erratum_lambda1_missing_alpha :
    boundaryUnstableEig 4 2 (5 / 2) (2 / 5) (1 / 2) = 11 / 8 ∧
      1 + ((2 + ((4 : ℝ) - 1) * (2 / 5)) * 2 - 4 * (2 / 5) * (5 / 2)) /
        (2 + ((4 : ℝ) - 1) * (2 / 5)) = 7 / 4 ∧
      boundaryUnstableEig 4 2 (5 / 2) (2 / 5) (1 / 2) ≠
        1 + ((2 + ((4 : ℝ) - 1) * (2 / 5)) * 2 - 4 * (2 / 5) * (5 / 2)) /
          (2 + ((4 : ℝ) - 1) * (2 / 5)) := by
  rw [boundaryUnstableEig_def]
  norm_num

/-- **Erratum 3 counterexample (vanishing denominator in Proposition 1 / Remark 3(iv))**:
for `n = 2` private firms and `δ = (√17 - 1) / 4 ∈ (0, 1)` with delays `τ₀ = 1, τ₁ = 0, τ₂ = 0`
(`τ₀ + τ₁` odd, `τ₂` even), the denominator `1 - ε₂ - ε₀` vanishes and `reducedCharVal` at `λ = -1`
equals `-(9 - √17) / 4 ≠ 0` for every `ε₁ : ℝ`. -/
theorem erratum_flip_case_iv_vanishing_denom (ε₁ : ℝ) :
    let δ : ℝ := (Real.sqrt 17 - 1) / 4
    0 < δ ∧ δ < 1 ∧ 1 - eps2 2 δ - eps0 2 δ = 0 ∧
      reducedCharVal (eps0 2 δ) ε₁ (eps2 2 δ) 1 0 0 (-1) ≠ 0 := by
  intro δ
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hgt4 : (4 : ℝ) < Real.sqrt 17 := by nlinarith [Real.sqrt_nonneg 17]
  have hlt5 : Real.sqrt 17 < 5 := by nlinarith [Real.sqrt_nonneg 17]
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hsum : 1 - eps2 2 δ - eps0 2 δ = 0 := by
    rw [eps2_def, eps0_def]
    dsimp [δ]
    nlinarith
  refine ⟨hδ0, hδ1, hsum, ?_⟩
  rw [reducedCharVal_def]
  simp only [Nat.add_zero, Nat.cast_one, Int.reduceNeg, zpow_neg, zpow_one, inv_neg, inv_one,
    Nat.cast_zero, neg_zero, zpow_zero, mul_one]
  intro h0
  have hre : eps0 2 δ * (ε₁ + 1) * -1 - (-1 + ε₁) * (-1 + eps2 2 δ) = 0 := by exact_mod_cast h0
  have he0 : 0 < eps0 2 δ := eps0_pos (by decide : 1 ≤ 2) hδ0
  have halg :
      eps0 2 δ * (ε₁ + 1) * -1 - ((-1 + ε₁) * (-1 + eps2 2 δ)) =
        -(2 * eps0 2 δ) - (1 - ε₁) * (1 - eps2 2 δ - eps0 2 δ) := by ring
  rw [halg, hsum, mul_zero, sub_zero] at hre
  linarith

end ErrataCounterexamples

end Papers.arxiv_2307_02895
