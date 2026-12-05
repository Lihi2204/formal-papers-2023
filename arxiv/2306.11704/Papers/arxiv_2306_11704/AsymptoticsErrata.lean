module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García-Meixide, Marcos Matabuena,
   "Causal survival embeddings: non-parametric counterfactual inference under censoring",
   arXiv:2306.11704, https://arxiv.org/abs/2306.11704, DOI:
   https://doi.org/10.1177/09622802241311455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11704.Embeddings
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Topology.Order.Cadlag

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Counterexamples for Asymptotic Source Discrepancies in `arXiv:2306.11704v1`

This module formalizes constructive counterexamples on canonical Mathlib carriers for
the asymptotic discrepancies (Errata 6 and 7) identified in `Chapter1.tex` of *Causal survival
embeddings: non-parametric counterfactual inference under censoring* (`arXiv:2306.11704v1`) under
standard Lean axioms:

1. **Erratum 6 (`Chapter1.tex` lines 604, 619, and 705):** The uncentered Hilbert--Schmidt
   covariance norm `‖𝒞̂*_{TX} - 𝒞_{TX}‖_{HS}` disagrees with the centered right-hand sides in
   lines 604 and 619, and under uncensored data (`W_i = 1`), `n⁻¹ ∑ W_i = 1` violates
   `n⁻¹ ∑ W_i = o_p(1)`.
2. **Erratum 7 (`Chapter1.tex` lines 667--669, Lemma 6):** Hadamard differentiability of the
   bilinear Stieltjes functional `(A, B) ↦ ∫ k(·, x) A(x) dB(x)` at `(1, 0)` fails for bounded
   continuous kernels `k(x, y) = φ(x) φ(y)` whose feature `φ` has infinite variation on `[0, 1]`.

## Main declarations

- `Papers.arxiv_2306_11704.erratum6a_uncentered_hs_norm_counterexample`
- `Papers.arxiv_2306_11704.erratum6b_uncensored_weights_not_little_o_p_one`
- `Papers.arxiv_2306_11704.erratum7_unbounded_variation_kernel_not_hadamard_diff`

## Source correspondence

- `Chapter1.tex` lines 604, 619, 705: `erratum6a_uncentered_hs_norm_counterexample`,
  `erratum6b_uncensored_weights_not_little_o_p_one`
- `Chapter1.tex` lines 667--669 (Lemma 6): `erratum7_unbounded_variation_kernel_not_hadamard_diff`

## Formalization Notes

See `README.md#formalization-notes` for full documentation of Errata 6--7 (and
`Papers/arxiv_2306_11704/Errata.lean` for Errata 1--5).
-/

namespace Papers.arxiv_2306_11704

public section

open MeasureTheory ProbabilityTheory Filter Matrix ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory

/-! ### Erratum 6: Uncentered HS Covariance Identities (`Chapter1.tex` L604, L619, L705) -/

section Erratum6

/-- **Erratum 6a (`Chapter1.tex` lines 604 and 619, uncentered vs centered HS covariance):**
Even for uncensored data (`W₁ = 1`, `n = 1`) with scalar linear kernels `k(x, y) = x * y`,
`l(t, s) = t * s` on `ℝ` (`H = G = ℝ`), when `E[X⁰] = E[T⁰] = 3/2 ≠ 0`
(`X⁰ = T⁰ ~ (1/2) δ₁ + (1/2) δ₂`) and sample `(X₁, T*₁, W₁) = (2, 2, 1)`, the uncentered
difference `|𝒞̂*_{TX} - 𝒞_{TX}| = 3/2` disagrees with the centered right-hand side of line 604
(`(1/4)² = 1/16 ≠ 9/4`) and violates the claimed upper bound in line 619 (`1/4 < 3/2`). -/
theorem erratum6a_uncentered_hs_norm_counterexample :
    let P0 : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2
    let x1 : ℝ := 2
    let t1 : ℝ := 2
    let w1 : ℝ := 1
    let cHat : ℝ := w1 * t1 * x1
    let cPop : ℝ := ∫ x, x * x ∂P0
    let muX0 : ℝ := ∫ x, x ∂P0
    let muT0 : ℝ := ∫ t, t ∂P0
    let K1 : ℝ := x1 - muX0
    let L1 : ℝ := t1 - muT0
    let popCovK0L0 : ℝ := ∫ x, (x - muX0) * (x - muT0) ∂P0
    |cHat - cPop| ^ 2 ≠
        |w1 * (K1 - w1 * K1) * (L1 - w1 * L1) - popCovK0L0| ^ 2 ∧
      |w1 * K1 * L1 - popCovK0L0| + |2 - w1| * |w1 * K1| * |w1 * L1| < |cHat - cPop| := by
  dsimp only
  have hhalf : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by norm_num
  have hP0_1 : ∫ x : ℝ, x ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2) =
      3 / 2 := by
    have hi1 : Integrable (fun x : ℝ ↦ x) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (eNorm_lt_top)).smul_measure hhalf
    have hi2 : Integrable (fun x : ℝ ↦ x) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℝ)) :=
      (integrable_dirac (eNorm_lt_top)).smul_measure hhalf
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  have hP0_2 : ∫ x : ℝ, x * x ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2) =
      5 / 2 := by
    have hi1 : Integrable (fun x : ℝ ↦ x * x) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (eNorm_lt_top)).smul_measure hhalf
    have hi2 : Integrable (fun x : ℝ ↦ x * x) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℝ)) :=
      (integrable_dirac (eNorm_lt_top)).smul_measure hhalf
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  have hP0_var :
      ∫ x : ℝ, (x - 3 / 2) * (x - 3 / 2) ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2) = 1 / 4 := by
    have hi1 : Integrable (fun x : ℝ ↦ (x - 3 / 2) * (x - 3 / 2))
        ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (eNorm_lt_top)).smul_measure hhalf
    have hi2 : Integrable (fun x : ℝ ↦ (x - 3 / 2) * (x - 3 / 2))
        ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℝ)) :=
      (integrable_dirac (eNorm_lt_top)).smul_measure hhalf
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  rw [hP0_1, hP0_2, hP0_var]
  norm_num

/-- **Erratum 6b (`Chapter1.tex` line 705, `(1/n) ∑ W_i` limit in probability):**
For uncensored observations (`C > T` a.s., `Δ_i = 1`, `W_i = 1`), the sample average of IPCW
weights is identically `n⁻¹ ∑_{i=1}^n W_i = 1`, so `n⁻¹ ∑ W_i` converges in probability to `1`
rather than `0`, refuting `n⁻¹ ∑ W_i = o_p(1)`. -/
theorem erratum6b_uncensored_weights_not_little_o_p_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : NullSingletonClass P) (n : ℕ → ℕ) (W : ∀ k, Fin (n k) → Ω → ℝ),
      StrictMono n ∧ (∀ k, 0 < n k) ∧ (∀ k i ω, W k i ω = 1) ∧
      (∀ ε > (0 : ℝ),
        Tendsto (fun k ↦ P.real {ω | ε < |(n k : ℝ)⁻¹ * (∑ i : Fin (n k), W k i ω) - 1|})
          atTop (𝓝 0)) ∧
      ¬ (∀ ε > (0 : ℝ),
        Tendsto (fun k ↦ P.real {ω | ε < |(n k : ℝ)⁻¹ * (∑ i : Fin (n k), W k i ω)|})
          atTop (𝓝 0)) := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num⟩
  let n : ℕ → ℕ := fun k ↦ k + 1
  let W : ∀ k, Fin (n k) → ℝ → ℝ := fun _ _ _ ↦ 1
  have havg : ∀ k (ω : ℝ), (n k : ℝ)⁻¹ * (∑ i : Fin (n k), W k i ω) = 1 := fun k _ ↦ by
    simp only [W, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hpos : (n k : ℝ) ≠ 0 := by positivity
    exact inv_mul_cancel₀ hpos
  refine ⟨ℝ, inferInstance, P, hP, inferInstance, n, W,
    fun a b hab ↦ Nat.succ_lt_succ hab, fun k ↦ Nat.succ_pos k, fun _ _ _ ↦ rfl, ?_, ?_⟩
  · intro ε hε
    have hzero : ∀ k : ℕ,
        P.real {ω | ε < |(n k : ℝ)⁻¹ * (∑ i : Fin (n k), W k i ω) - 1|} = 0 := fun k ↦ by
      simp [havg, hε.not_gt]
    simp [hzero]
  · intro h
    have hhalf := h (1 / 2) (by norm_num)
    have hone : ∀ k : ℕ,
        P.real {ω | (1 / 2 : ℝ) < |(n k : ℝ)⁻¹ * (∑ i : Fin (n k), W k i ω)|} = 1 := fun k ↦ by
      have hset : {ω : ℝ | (1 / 2 : ℝ) < |(n k : ℝ)⁻¹ * (∑ i : Fin (n k), W k i ω)|} =
          Set.univ := by
        ext ω
        simp [havg]
        norm_num
      rw [hset, probReal_univ]
    have hconst : Tendsto
        (fun k ↦ P.real {ω | (1 / 2 : ℝ) < |(n k : ℝ)⁻¹ * (∑ i : Fin (n k), W k i ω)|})
        atTop (𝓝 1) :=
      (tendsto_const_nhds (x := (1 : ℝ))).congr (fun k ↦ (hone k).symm)
    exact one_ne_zero (tendsto_nhds_unique hconst hhalf)

end Erratum6

/-! ### Erratum 7: Hadamard Differentiability Without Kernel BV (`Chapter1.tex` L667--669) -/

section Erratum7

private noncomputable def oscFeatAux (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else x * Real.sin (1 / x)

private lemma continuous_oscFeatAux : Continuous oscFeatAux := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : oscFeatAux =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [oscFeatAux, hy.le]
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr heq.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
    have h0 : oscFeatAux 0 = 0 := by simp [oscFeatAux]
    rw [Real.dist_eq, sub_zero] at hy
    rw [Real.dist_eq, h0, sub_zero, oscFeatAux]
    split_ifs with hy0
    · simpa using hε
    · calc |y * Real.sin (1 / y)| = |y| * |Real.sin (1 / y)| := abs_mul _ _
        _ ≤ |y| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg y)
        _ = |y| := mul_one _
        _ < ε := hy
  · have hcont_prod : ContinuousAt (fun y : ℝ ↦ y * Real.sin (1 / y)) x :=
      continuousAt_id.mul (Real.continuous_sin.continuousAt.comp
        (continuousAt_const.div continuousAt_id hx.ne'))
    have heq : oscFeatAux =ᶠ[𝓝 x] fun y : ℝ ↦ y * Real.sin (1 / y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [oscFeatAux, hy.not_ge]
    exact hcont_prod.congr heq.symm

private noncomputable def oscFeatReal (x : ℝ) : ℝ :=
  if 1 ≤ x then Real.sin 1 else oscFeatAux x

private lemma continuous_oscFeatReal : Continuous oscFeatReal := by
  refine Continuous.if (fun a ha ↦ ?_) continuous_const continuous_oscFeatAux
  rw [show {x : ℝ | 1 ≤ x} = Set.Ici (1 : ℝ) by rfl, frontier_Ici] at ha
  have ha1 : a = 1 := ha
  subst ha1
  have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
  simp [oscFeatAux, h1]

private lemma abs_oscFeatReal_le_one (x : ℝ) : |oscFeatReal x| ≤ 1 := by
  dsimp [oscFeatReal, oscFeatAux]
  by_cases h1 : 1 ≤ x
  · simp [h1, Real.abs_sin_le_one 1]
  · by_cases h0 : x ≤ 0
    · simp [h1, h0]
    · have hxpos : 0 < x := lt_of_not_ge h0
      have hxlt : x < 1 := lt_of_not_ge h1
      simp only [h1, ↓reduceIte, h0]
      calc |x * Real.sin (1 / x)| = x * |Real.sin (1 / x)| := by
            rw [abs_mul, abs_of_pos hxpos]
        _ ≤ x * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hxpos.le
        _ ≤ 1 := by linarith

private noncomputable def oscMaxPt (j : ℕ) : ℝ :=
  (2 * Real.pi * (j + 1) + Real.pi / 2)⁻¹

private noncomputable def oscMinPt (j : ℕ) : ℝ :=
  (2 * Real.pi * (j + 1) + 3 * Real.pi / 2)⁻¹

private lemma oscMaxPt_pos (j : ℕ) : 0 < oscMaxPt j := by
  have hpi : 0 < Real.pi := Real.pi_pos
  dsimp [oscMaxPt]
  positivity

private lemma oscMinPt_pos (j : ℕ) : 0 < oscMinPt j := by
  have hpi : 0 < Real.pi := Real.pi_pos
  dsimp [oscMinPt]
  positivity

private lemma oscMinPt_lt_oscMaxPt (j : ℕ) : oscMinPt j < oscMaxPt j := by
  have hpi : 0 < Real.pi := Real.pi_pos
  dsimp [oscMinPt, oscMaxPt]
  rw [inv_lt_inv₀ (by positivity) (by positivity)]
  linarith

private lemma oscMaxPt_lt_one (j : ℕ) : oscMaxPt j < 1 := by
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  dsimp [oscMaxPt]
  rw [inv_lt_one_iff₀]
  right
  nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]

private lemma oscMaxPt_succ_lt_oscMinPt (j : ℕ) : oscMaxPt (j + 1) < oscMinPt j := by
  have hpi : 0 < Real.pi := Real.pi_pos
  dsimp [oscMaxPt, oscMinPt]
  rw [inv_lt_inv₀ (by positivity) (by positivity)]
  push_cast
  linarith

private lemma oscFeatReal_oscMaxPt (j : ℕ) : oscFeatReal (oscMaxPt j) = oscMaxPt j := by
  have hpos := oscMaxPt_pos j
  have hlt := oscMaxPt_lt_one j
  have h0 : ¬ oscMaxPt j ≤ 0 := hpos.not_ge
  have h1 : ¬ 1 ≤ oscMaxPt j := hlt.not_ge
  have hsin : Real.sin (1 / oscMaxPt j) = 1 := by
    rw [oscMaxPt, one_div, inv_inv, add_comm]
    rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
      show 2 * Real.pi * ((j + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  rw [one_div] at hsin
  simp [oscFeatReal, oscFeatAux, h0, h1, hsin]

private lemma oscFeatReal_oscMinPt (j : ℕ) : oscFeatReal (oscMinPt j) = -oscMinPt j := by
  have hpos := oscMinPt_pos j
  have hlt := (oscMinPt_lt_oscMaxPt j).trans (oscMaxPt_lt_one j)
  have h0 : ¬ oscMinPt j ≤ 0 := hpos.not_ge
  have h1 : ¬ 1 ≤ oscMinPt j := hlt.not_ge
  have hsin : Real.sin (1 / oscMinPt j) = -1 := by
    rw [oscMinPt, one_div, inv_inv]
    have hsplit : 2 * Real.pi * ((j : ℝ) + 1) + 3 * Real.pi / 2 =
        (Real.pi / 2 + Real.pi) + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hsplit, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [one_div] at hsin
  simp [oscFeatReal, oscFeatAux, h0, h1, hsin]

private lemma oscMaxPt_add_oscMinPt_lower (j : ℕ) :
    (1 / (4 * Real.pi)) * (j + 1 : ℝ)⁻¹ ≤ oscMaxPt j + oscMinPt j := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj : (1 : ℝ) ≤ (j + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
  have h1 : (4 * Real.pi * (j + 1 : ℝ))⁻¹ ≤ oscMaxPt j := by
    dsimp [oscMaxPt]
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith
  have hpos2 : 0 ≤ oscMinPt j := (oscMinPt_pos j).le
  calc (1 / (4 * Real.pi)) * (j + 1 : ℝ)⁻¹
      = (4 * Real.pi * (j + 1 : ℝ))⁻¹ := by
          rw [one_div, ← mul_inv]
    _ ≤ oscMaxPt j := h1
    _ ≤ oscMaxPt j + oscMinPt j := le_add_of_nonneg_right hpos2

private lemma dyadic_harmonic_lower (k : ℕ) :
    1 + (k : ℝ) / 2 ≤ ∑ j ∈ Finset.range (2 ^ k), (j + 1 : ℝ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.range (2 ^ (k + 1)) = Finset.range (2 ^ k + 2 ^ k) := by
      rw [pow_succ, mul_two]
    rw [hsplit, Finset.sum_range_add]
    have htail : (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range (2 ^ k), ((2 ^ k + i : ℕ) + 1 : ℝ)⁻¹ := by
      have hterm : ∀ i ∈ Finset.range (2 ^ k),
          ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ≤ ((2 ^ k + i : ℕ) + 1 : ℝ)⁻¹ := fun i hi ↦ by
        have hilt : i < 2 ^ k := Finset.mem_range.mp hi
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        have hnat : 2 ^ k + i + 1 ≤ 2 ^ (k + 1) := by
          rw [pow_succ, mul_two]
          omega
        exact_mod_cast hnat
      calc (1 / 2 : ℝ)
          = ∑ _i ∈ Finset.range (2 ^ k), ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ]
              push_cast
              have hne : (2 ^ k : ℝ) ≠ 0 := by positivity
              field_simp [hne]
        _ ≤ ∑ i ∈ Finset.range (2 ^ k), ((2 ^ k + i : ℕ) + 1 : ℝ)⁻¹ :=
              Finset.sum_le_sum hterm
    have hcast : ∀ i : ℕ, ((2 ^ k + i : ℕ) + 1 : ℝ)⁻¹ = (2 ^ k + (i : ℝ) + 1)⁻¹ := fun i ↦ by
      push_cast; ring_nf
    simp_rw [hcast] at htail
    push_cast
    linarith

private structure OscRKHS where
  val : ℝ

private noncomputable def oscRKHSEquiv : OscRKHS ≃ ℝ where
  toFun x := x.val
  invFun r := ⟨r⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance : AddCommGroup OscRKHS :=
  oscRKHSEquiv.addCommGroup

private noncomputable instance : Module ℝ OscRKHS :=
  let _ := oscRKHSEquiv.addCommGroup
  let e : OscRKHS ≃+ ℝ := oscRKHSEquiv.addEquiv
  e.module ℝ

private lemma oscRKHS_add (x y : OscRKHS) : (x + y).val = x.val + y.val := rfl

private lemma oscRKHS_sub (x y : OscRKHS) : (x - y).val = x.val - y.val := rfl

private lemma oscRKHS_smul (c : ℝ) (x : OscRKHS) : (c • x).val = c * x.val := rfl

@[instance_reducible]
private noncomputable def oscRKHSPreCore : PreInnerProductSpace.Core ℝ OscRKHS where
  inner x y := x.val * y.val
  conj_inner_symm x y := by simp only [starRingEnd_apply, star_trivial]; ring
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real]
    exact mul_self_nonneg x.val
  add_left x y z := by simp only [oscRKHS_add]; ring
  smul_left x y r := by simp only [oscRKHS_smul, RCLike.conj_to_real]; ring

@[instance_reducible]
private noncomputable def oscRKHSCore : InnerProductSpace.Core ℝ OscRKHS where
  toCore := oscRKHSPreCore
  definite x hx := by
    have hmul : x.val * x.val = 0 := hx
    have hx0 : x.val = 0 := mul_self_eq_zero.mp hmul
    cases x; congr

private noncomputable instance : InnerProductSpace.Core ℝ OscRKHS :=
  oscRKHSCore

private noncomputable instance : NormedAddCommGroup OscRKHS :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

private noncomputable instance : InnerProductSpace ℝ OscRKHS :=
  InnerProductSpace.ofCore oscRKHSCore.toCore

private lemma oscRKHS_inner (x y : OscRKHS) : ⟪x, y⟫_ℝ = x.val * y.val := rfl

private lemma oscRKHS_norm (x : OscRKHS) : ‖x‖ = |x.val| := by
  have hsq : ‖x‖ ^ 2 = |x.val| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, oscRKHS_inner, sq_abs, sq]
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  have ha : 0 ≤ |x.val| := abs_nonneg x.val
  nlinarith

private noncomputable instance : CompleteSpace OscRKHS := by
  let e : OscRKHS ≃ᵢ ℝ :=
    { toFun := fun x ↦ x.val
      invFun := fun r ↦ ⟨r⟩
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := by
        rw [isometry_iff_dist_eq]
        intro x y
        change dist x.val y.val = dist x y
        rw [Real.dist_eq, dist_eq_norm, oscRKHS_norm, oscRKHS_sub] }
  exact e.completeSpace

private noncomputable def oscRKHSCoeLM : OscRKHS →ₗ[ℝ] ℝ → ℝ where
  toFun f x := f.val * oscFeatReal x
  map_add' f g := by ext x; simp [oscRKHS_add, add_mul]
  map_smul' c f := by ext x; simp [oscRKHS_smul, mul_assoc]

private noncomputable instance : RKHS ℝ OscRKHS ℝ ℝ where
  coeCLM :=
    { toLinearMap := oscRKHSCoeLM
      cont := by
        refine continuous_pi fun x ↦ ?_
        have hlip : LipschitzWith 1 (fun f : OscRKHS ↦ f.val) :=
          LipschitzWith.of_dist_le_mul fun f g ↦ by
            simp [dist_eq_norm, oscRKHS_norm, oscRKHS_sub]
        have hcont : Continuous (fun f : OscRKHS ↦ f.val * oscFeatReal x) :=
          hlip.continuous.mul continuous_const
        simpa [oscRKHSCoeLM] using hcont }
  coeCLM_injective f g h := by
    have hpt : f.val * oscFeatReal (oscMaxPt 0) = g.val * oscFeatReal (oscMaxPt 0) :=
      congr_fun h (oscMaxPt 0)
    rw [oscFeatReal_oscMaxPt 0] at hpt
    have hval : f.val = g.val := mul_right_cancel₀ (oscMaxPt_pos 0).ne' hpt
    cases f; cases g; congr

private lemma oscRKHS_coe (g : OscRKHS) (x : ℝ) : g x = g.val * oscFeatReal x := by
  change (RKHS.coeCLM ℝ g) x = g.val * oscFeatReal x
  rfl

private lemma oscRKHS_kerFun_one (x : ℝ) :
    RKHS.kerFun OscRKHS x 1 = ⟨oscFeatReal x⟩ := by
  apply ext_inner_right ℝ fun g ↦ ?_
  rw [RKHS.kerFun_inner, oscRKHS_coe g x, oscRKHS_inner]
  simp only [RCLike.inner_apply, conj_trivial, mul_one]
  ring

private lemma oscRKHS_kernel_apply (x y : ℝ) :
    RKHS.kernel OscRKHS x y 1 = oscFeatReal x * oscFeatReal y := by
  have h1 := RKHS.kerFun_apply OscRKHS y 1 x
  have h2 : (RKHS.kerFun OscRKHS y 1) x = oscFeatReal x * oscFeatReal y := by
    rw [oscRKHS_kerFun_one y, oscRKHS_coe]
    ring
  exact h1.symm.trans h2

private lemma osc_ico_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Set.Ico (oscMinPt i) (oscMaxPt i)) (Set.Ico (oscMinPt j) (oscMaxPt j)) := by
  have hmono : ∀ m n : ℕ, m ≤ n → oscMaxPt n ≤ oscMaxPt m := fun m n hmn ↦ by
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp [oscMaxPt]
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    nlinarith
  rw [Set.disjoint_left]
  intro z hzi hzj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle_max := hmono (i + 1) j hlt
    linarith [hzi.1, hzj.2, oscMaxPt_succ_lt_oscMinPt i, hle_max]
  · have hle_max := hmono (j + 1) i hgt
    linarith [hzj.1, hzi.2, oscMaxPt_succ_lt_oscMinPt j, hle_max]

private lemma eVariationOn_indicator_Ico_le (a b : ℝ) (hab : a ≤ b) :
    eVariationOn ((Set.Ico a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) Set.univ ≤ 2 := by
  let f1 : ℝ → ℝ := fun z ↦ if a ≤ z then 1 else 0
  let f2 : ℝ → ℝ := fun z ↦ if b ≤ z then 1 else 0
  have heq : ((Set.Ico a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) = f1 - f2 := by
    ext z
    dsimp [f1, f2, Set.indicator, Set.Ico]
    by_cases ha : a ≤ z <;> by_cases hb : z < b
    · have hnb : ¬ b ≤ z := not_le.mpr hb
      simp [ha, hb, hnb]
    · have hb' : b ≤ z := not_lt.mp hb
      simp [ha, hb, hb']
    · have hnb : ¬ b ≤ z := not_le.mpr hb
      simp [ha, hb, hnb]
    · exact absurd (hab.trans (not_lt.mp hb)) ha
  have hf1_mono : Monotone f1 := fun x y hxy ↦ by
    dsimp [f1]; split_ifs <;> linarith
  have hf2_mono : Monotone f2 := fun x y hxy ↦ by
    dsimp [f2]; split_ifs <;> linarith
  have hvar_step_le_one : ∀ (g : ℝ → ℝ), Monotone g → (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
      eVariationOn g Set.univ ≤ 1 := fun g hg hbd ↦ by
    refine iSup_le fun ⟨n, u, hum, _⟩ ↦ ?_
    have hmono_g : ∀ i, g (u i) ≤ g (u (i + 1)) := fun i ↦ hg (hum (Nat.le_succ i))
    calc ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
        = ∑ i ∈ Finset.range n, ENNReal.ofReal (g (u (i + 1)) - g (u i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono_g i))]
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (g (u (i + 1)) - g (u i))) := by
            symm
            exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hmono_g i)
      _ = ENNReal.ofReal (g (u n) - g (u 0)) := by
            rw [Finset.sum_range_sub (fun i ↦ g (u i))]
      _ ≤ ENNReal.ofReal 1 := by
            exact ENNReal.ofReal_le_ofReal (by linarith [(hbd (u n)).2, (hbd (u 0)).1])
      _ = 1 := ENNReal.ofReal_one
  have hv1 : eVariationOn f1 Set.univ ≤ 1 := hvar_step_le_one f1 hf1_mono fun z ↦ by
    dsimp [f1]; split_ifs <;> norm_num
  have hv2 : eVariationOn f2 Set.univ ≤ 1 := hvar_step_le_one f2 hf2_mono fun z ↦ by
    dsimp [f2]; split_ifs <;> norm_num
  rw [heq]
  exact (eVariationOn.sub_le.trans (add_le_add hv1 hv2)).trans_eq one_add_one_eq_two

private lemma isCadlag_indicator_Ico (a b : ℝ) (hab : a ≤ b) :
    IsCadlag ((Set.Ico a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) := by
  let f1 : ℝ → ℝ := fun z ↦ if a ≤ z then 1 else 0
  let f2 : ℝ → ℝ := fun z ↦ if b ≤ z then 1 else 0
  have heq : ((Set.Ico a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) = f1 - f2 := by
    ext z
    dsimp [f1, f2, Set.indicator, Set.Ico]
    by_cases ha : a ≤ z <;> by_cases hb : z < b
    · have hnb : ¬ b ≤ z := not_le.mpr hb
      simp [ha, hb, hnb]
    · have hb' : b ≤ z := not_lt.mp hb
      simp [ha, hb, hb']
    · have hnb : ¬ b ≤ z := not_le.mpr hb
      simp [ha, hb, hnb]
    · exact absurd (hab.trans (not_lt.mp hb)) ha
  have hstep : ∀ c : ℝ, IsCadlag (fun z : ℝ ↦ if c ≤ z then (1 : ℝ) else 0) := fun c ↦ by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · by_cases hcx : c ≤ x
      · have hev : (fun z : ℝ ↦ if c ≤ z then (1 : ℝ) else 0) =ᶠ[𝓝[>] x] fun _ ↦ (1 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hcz : c ≤ z := hcx.trans (le_of_lt hz)
          simp [hcz]
        simpa [hcx] using (continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [hcx]))
      · have hxc : x < c := lt_of_not_ge hcx
        have hIio : Set.Iio c ∈ 𝓝 x := Iio_mem_nhds hxc
        have hev : (fun z : ℝ ↦ if c ≤ z then (1 : ℝ) else 0) =ᶠ[𝓝[>] x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [nhdsWithin_le_nhds hIio] with z hz
          have hnz : ¬ c ≤ z := not_le.mpr hz
          simp [hnz]
        simpa [hcx] using (continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [hcx]))
    · by_cases hxc : x ≤ c
      · refine ⟨0, ?_⟩
        have hev : (fun z : ℝ ↦ if c ≤ z then (1 : ℝ) else 0) =ᶠ[𝓝[<] x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hnz : ¬ c ≤ z := not_le.mpr (lt_of_lt_of_le hz hxc)
          simp [hnz]
        exact tendsto_const_nhds.congr' hev.symm
      · refine ⟨1, ?_⟩
        have hcx : c < x := lt_of_not_ge hxc
        have hIoi : Set.Ioi c ∈ 𝓝 x := Ioi_mem_nhds hcx
        have hev : (fun z : ℝ ↦ if c ≤ z then (1 : ℝ) else 0) =ᶠ[𝓝[<] x] fun _ ↦ (1 : ℝ) := by
          filter_upwards [nhdsWithin_le_nhds hIoi] with z hz
          simp [le_of_lt hz]
        exact tendsto_const_nhds.congr' hev.symm
  rw [heq]
  exact (hstep a).sub (hstep b)

/-- **Erratum 7 (`Chapter1.tex` lines 667--669, Lemma 6 — Hadamard differentiability fails without
kernel bounded variation):**
There exist a genuine real RKHS `H` on `ℝ` with bounded jointly continuous reproducing kernel
`k(x, y) = oscFeatReal x * oscFeatReal y` (`|k(x, y)| ≤ 1`), step sizes `t_m → 0⁺`, and signed
measures `μ_m` on `ℝ` whose cumulative functions `B_m(z) = μ_m ((-∞, z])` are càdlàg of total
variation `≤ 1` and satisfy `(t_m)⁻¹ B_m → 0` uniformly on `ℝ` (`|(t_m)⁻¹ B_m z| ≤ (m + 1)⁻¹`),
such that the Stieltjes RKHS difference quotients `(t_m)⁻¹ ∫ᵛ x, k(·, x) dμ_m(x)` fail to converge
to any vector `v ∈ H` (in particular not to `0`, refuting Hadamard differentiability at
`(A, B) = (1, 0)` in `BV₁ × BV₁`). -/
theorem erratum7_unbounded_variation_kernel_not_hadamard_diff :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ℝ ℝ) (t : ℕ → ℝ) (μ : ℕ → SignedMeasure ℝ),
      Continuous (fun p : ℝ × ℝ ↦ RKHS.kernel H p.1 p.2 1) ∧
      (∀ x y : ℝ, |RKHS.kernel H x y 1| ≤ 1) ∧
      (∀ m, 0 < t m) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ m, IsCadlag (fun z ↦ μ m (Set.Iic z))) ∧
      (∀ m, eVariationOn (fun z ↦ μ m (Set.Iic z)) Set.univ ≤ 1) ∧
      (∀ m, (μ m).totalVariation Set.univ ≤ 1) ∧
      (∀ m z, |(t m)⁻¹ * μ m (Set.Iic z)| ≤ (m + 1 : ℝ)⁻¹) ∧
      (∀ v : H, ¬ Tendsto (fun m ↦ (t m)⁻¹ • ∫ᵛ x, RKHS.kerFun H x 1 ∂<•(μ m))
        atTop (𝓝 v)) := by
  let N : ℕ → ℕ := fun m ↦ 2 ^ (m ^ 2)
  let t : ℕ → ℝ := fun m ↦ (2 * (N m : ℝ))⁻¹
  let w : ℕ → ℝ := fun m ↦ (m + 1 : ℝ)⁻¹ * t m
  let μ : ℕ → SignedMeasure ℝ := fun m ↦
    ∑ j ∈ Finset.range (N m),
      w m • (VectorMeasure.dirac (oscMinPt j) (1 : ℝ) - VectorMeasure.dirac (oscMaxPt j) (1 : ℝ))
  have ht_pos : ∀ m, 0 < t m := fun m ↦ by dsimp [t, N]; positivity
  have hw_nonneg : ∀ m, 0 ≤ w m := fun m ↦ by dsimp [w]; positivity
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos m)]
    have hpow : (K + 1 : ℝ) ≤ 2 * (N m : ℝ) := by
      have hm1 : K + 1 ≤ 2 * (N m) := by
        calc K + 1 ≤ m + 1 := Nat.add_le_add_right hm 1
          _ ≤ m ^ 2 + 1 := by
                nlinarith [show m ≤ m ^ 2 from Nat.le_self_pow (by decide) m]
          _ ≤ 2 ^ (m ^ 2) + 1 := Nat.add_le_add_right Nat.lt_two_pow_self.le 1
          _ ≤ 2 ^ (m ^ 2) + 2 ^ (m ^ 2) := Nat.add_le_add_left (Nat.one_le_two_pow) _
          _ = 2 * (N m) := (two_mul _).symm
      have hpow' : (K + 1 : ℝ) ≤ ((2 * N m : ℕ) : ℝ) := by exact_mod_cast hm1
      simpa [Nat.cast_mul] using hpow'
    calc t m = (2 * (N m : ℝ))⁻¹ := rfl
      _ ≤ (K + 1 : ℝ)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr hpow
      _ = 1 / ((K : ℝ) + 1) := by rw [one_div]
      _ < ε := hK
  have hB_eq : ∀ m z, μ m (Set.Iic z) =
      w m * ∑ j ∈ Finset.range (N m),
        (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z := fun m z ↦ by
    have hsum : (∑ j ∈ Finset.range (N m), w m •
        (VectorMeasure.dirac (oscMinPt j) (1 : ℝ) -
          VectorMeasure.dirac (oscMaxPt j) (1 : ℝ))) (Set.Iic z) =
        ∑ j ∈ Finset.range (N m), w m *
          ((VectorMeasure.dirac (oscMinPt j) (1 : ℝ)) (Set.Iic z) -
            (VectorMeasure.dirac (oscMaxPt j) (1 : ℝ)) (Set.Iic z)) := by
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, sub_apply, smul_eq_mul]
    rw [show μ m (Set.Iic z) = _ from hsum, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hmin : oscMinPt j ≤ z <;> by_cases hmax : oscMaxPt j ≤ z
    · have hnotin : z ∉ Set.Ico (oscMinPt j) (oscMaxPt j) := fun hmem ↦ hmem.2.not_ge hmax
      rw [VectorMeasure.dirac_apply_of_mem measurableSet_Iic hmin,
        VectorMeasure.dirac_apply_of_mem measurableSet_Iic hmax,
        Set.indicator_of_notMem hnotin, sub_self]
    · have hmem : z ∈ Set.Ico (oscMinPt j) (oscMaxPt j) := ⟨hmin, lt_of_not_ge hmax⟩
      rw [VectorMeasure.dirac_apply_of_mem measurableSet_Iic hmin,
        VectorMeasure.dirac_apply_of_notMem hmax,
        Set.indicator_of_mem hmem, sub_zero]
    · have hnotmax : ¬ oscMaxPt j ≤ z := fun h ↦ hmin ((oscMinPt_lt_oscMaxPt j).le.trans h)
      have hnotin : z ∉ Set.Ico (oscMinPt j) (oscMaxPt j) := fun hmem ↦ hmin hmem.1
      rw [VectorMeasure.dirac_apply_of_notMem hmin, VectorMeasure.dirac_apply_of_notMem hnotmax,
        Set.indicator_of_notMem hnotin, sub_self]
    · have hnotin : z ∉ Set.Ico (oscMinPt j) (oscMaxPt j) := fun hmem ↦ hmin hmem.1
      rw [VectorMeasure.dirac_apply_of_notMem hmin, VectorMeasure.dirac_apply_of_notMem hmax,
        Set.indicator_of_notMem hnotin, sub_self]
  have hcadlag : ∀ m, IsCadlag (fun z ↦ μ m (Set.Iic z)) := fun m ↦ by
    have hsum_cad : IsCadlag (fun z ↦ ∑ j ∈ Finset.range (N m),
        (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z) := by
      induction Finset.range (N m) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hadd_fn : (fun z ↦ ∑ j ∈ insert a s,
            (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z) =
            (Set.Ico (oscMinPt a) (oscMaxPt a)).indicator (fun _ ↦ (1 : ℝ)) +
            (fun z ↦ ∑ j ∈ s,
              (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z) := by
          ext z; simp [Finset.sum_insert ha]
        rw [hadd_fn]
        exact (isCadlag_indicator_Ico (oscMinPt a) (oscMaxPt a)
          (oscMinPt_lt_oscMaxPt a).le).add ih
    have hfun : (fun z ↦ μ m (Set.Iic z)) = fun z ↦ w m • ∑ j ∈ Finset.range (N m),
        (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z := by
      ext z; exact hB_eq m z
    rw [hfun]
    exact hsum_cad.const_smul (w m)
  have hBV : ∀ m, eVariationOn (fun z ↦ μ m (Set.Iic z)) Set.univ ≤ 1 := fun m ↦ by
    have hfun : (fun z ↦ μ m (Set.Iic z)) = fun z ↦ w m • ∑ j ∈ Finset.range (N m),
        (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z := by
      ext z; exact hB_eq m z
    rw [hfun]
    have hsum_var : eVariationOn (fun z ↦ ∑ j ∈ Finset.range (N m),
        (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z) Set.univ ≤
        2 * (N m : ℝ≥0∞) := by
      have hgen : ∀ s : Finset ℕ, eVariationOn (fun z ↦ ∑ j ∈ s,
          (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z) Set.univ ≤
          2 * (s.card : ℝ≥0∞) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty =>
          simpa using le_of_eq
            (eVariationOn.constant_on (s := Set.univ) (f := fun _ : ℝ ↦ (0 : ℝ)) (by simp))
        | insert a s ha ih =>
          have hadd := eVariationOn.add_le
            (f := (Set.Ico (oscMinPt a) (oscMaxPt a)).indicator (fun _ : ℝ ↦ (1 : ℝ)))
            (g := fun z ↦ ∑ j ∈ s,
              (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z)
            (s := Set.univ)
          have hadd_eq : (fun z ↦ ∑ j ∈ insert a s,
              (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z) =
              (Set.Ico (oscMinPt a) (oscMaxPt a)).indicator (fun _ : ℝ ↦ (1 : ℝ)) +
              (fun z ↦ ∑ j ∈ s,
                (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z) := by
            ext z; simp [Finset.sum_insert ha]
          rw [hadd_eq]
          calc eVariationOn _ Set.univ
              ≤ eVariationOn _ Set.univ + eVariationOn _ Set.univ := hadd
            _ ≤ 2 + 2 * (s.card : ℝ≥0∞) :=
                add_le_add (eVariationOn_indicator_Ico_le _ _ (oscMinPt_lt_oscMaxPt a).le) ih
            _ = 2 * ((insert a s).card : ℝ≥0∞) := by
                rw [Finset.card_insert_of_notMem ha]
                push_cast
                ring
      simpa using hgen (Finset.range (N m))
    have hsmul := eVariationOn_smul_le (f := fun _ : ℝ ↦ w m)
      (g := fun z ↦ ∑ j ∈ Finset.range (N m),
        (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z)
      (C := ENNReal.ofReal (w m)) (D := ⊤) (s := Set.univ)
      (fun _ _ ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hw_nonneg m)])
      (fun _ _ ↦ le_top)
    have hconst0 : eVariationOn (fun _ : ℝ ↦ w m) Set.univ = 0 :=
      eVariationOn.constant_on (by simp)
    have hsmul_eq : ((fun _ : ℝ ↦ w m) • fun z ↦ ∑ j ∈ Finset.range (N m),
        (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z) =
        (fun z ↦ w m • ∑ j ∈ Finset.range (N m),
          (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z) := rfl
    have hsmul' : eVariationOn (fun z ↦ w m • ∑ j ∈ Finset.range (N m),
        (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z) Set.univ ≤
        ENNReal.ofReal (w m) * eVariationOn (fun z ↦ ∑ j ∈ Finset.range (N m),
          (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z) Set.univ := by
      rw [← hsmul_eq]
      simpa [hconst0] using hsmul
    calc eVariationOn _ Set.univ
        ≤ ENNReal.ofReal (w m) * (2 * (N m : ℝ≥0∞)) :=
            hsmul'.trans (mul_le_mul_right hsum_var _)
      _ = ENNReal.ofReal (w m * (2 * (N m : ℝ))) := by
            rw [← ENNReal.ofReal_natCast (N m), ← ENNReal.ofReal_ofNat 2,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (hw_nonneg m)]
      _ ≤ ENNReal.ofReal 1 := by
            apply ENNReal.ofReal_le_ofReal
            have htw : w m * (2 * (N m : ℝ)) = (m + 1 : ℝ)⁻¹ := by
              dsimp [w, t, N]
              have hne : (2 * ((2 ^ (m ^ 2) : ℕ) : ℝ)) ≠ 0 := by positivity
              field_simp [hne]
            rw [htw]
            exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
      _ = 1 := ENNReal.ofReal_one
  have hTV : ∀ m, (μ m).totalVariation Set.univ ≤ 1 := fun m ↦ by
    rw [SignedMeasure.totalVariation_eq_variation]
    have hle1 : (μ m).variation ≤
        ∑ j ∈ Finset.range (N m),
          (w m • (VectorMeasure.dirac (oscMinPt j) (1 : ℝ) -
            VectorMeasure.dirac (oscMaxPt j) (1 : ℝ))).variation :=
      VectorMeasure.variation_finsetSum_le _ _
    have hterm : ∀ j ∈ Finset.range (N m),
        (w m • (VectorMeasure.dirac (oscMinPt j) (1 : ℝ) -
          VectorMeasure.dirac (oscMaxPt j) (1 : ℝ))).variation Set.univ ≤
          ENNReal.ofReal (w m) * 2 := fun j _ ↦ by
      rw [VectorMeasure.variation_smul]
      change (‖w m‖₊ : ℝ≥0∞) *
          (VectorMeasure.dirac (oscMinPt j) (1 : ℝ) -
            VectorMeasure.dirac (oscMaxPt j) (1 : ℝ)).variation Set.univ ≤
          ENNReal.ofReal (w m) * 2
      have hsub := VectorMeasure.variation_sub_le
        (μ := VectorMeasure.dirac (oscMinPt j) (1 : ℝ))
        (ν := VectorMeasure.dirac (oscMaxPt j) (1 : ℝ)) Set.univ
      rw [VectorMeasure.variation_dirac, VectorMeasure.variation_dirac,
        add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, Measure.dirac_apply, Measure.dirac_apply] at hsub
      simp only [Set.indicator_univ, Pi.one_apply, eNorm_one, one_mul, one_add_one_eq_two] at hsub
      have hnn : (‖w m‖₊ : ℝ≥0∞) = ENNReal.ofReal (w m) := by
        rw [ENNReal.ofReal_eq_coe_nnreal (hw_nonneg m)]
        congr 1
        ext
        exact Real.norm_of_nonneg (hw_nonneg m)
      rw [hnn]
      exact mul_le_mul_right hsub _
    have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → Measure ℝ),
        (∑ j ∈ s, f j) Set.univ = ∑ j ∈ s, f j Set.univ := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    calc (μ m).variation Set.univ
        ≤ (∑ j ∈ Finset.range (N m),
            (w m • (VectorMeasure.dirac (oscMinPt j) (1 : ℝ) -
              VectorMeasure.dirac (oscMaxPt j) (1 : ℝ))).variation) Set.univ := hle1 Set.univ
      _ = ∑ j ∈ Finset.range (N m),
            (w m • (VectorMeasure.dirac (oscMinPt j) (1 : ℝ) -
              VectorMeasure.dirac (oscMaxPt j) (1 : ℝ))).variation Set.univ := hsum_apply _ _
      _ ≤ ∑ _j ∈ Finset.range (N m), (ENNReal.ofReal (w m) * 2) := Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (w m * (2 * (N m : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast (N m), ← ENNReal.ofReal_ofNat 2,
              ← ENNReal.ofReal_mul (hw_nonneg m), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
      _ ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            have htw : w m * (2 * (N m : ℝ)) = (m + 1 : ℝ)⁻¹ := by
              dsimp [w, t, N]
              have hne : (2 * ((2 ^ (m ^ 2) : ℕ) : ℝ)) ≠ 0 := by positivity
              field_simp [hne]
            rw [htw]
            exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
  have hunif : ∀ m z, |(t m)⁻¹ * μ m (Set.Iic z)| ≤ (m + 1 : ℝ)⁻¹ := fun m z ↦ by
    rw [hB_eq m z]
    have hmul : (t m)⁻¹ * (w m * ∑ j ∈ Finset.range (N m),
        (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z) =
        (m + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (N m),
          (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z := by
      dsimp [w]
      have hne : t m ≠ 0 := (ht_pos m).ne'
      field_simp [hne]
    rw [hmul, abs_mul, abs_of_nonneg (by positivity)]
    have hsum_le1 : |∑ j ∈ Finset.range (N m),
        (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z| ≤ 1 := by
      have hnonneg : 0 ≤ ∑ j ∈ Finset.range (N m),
          (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z :=
        Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) _
      rw [abs_of_nonneg hnonneg]
      by_cases hex : ∃ j0 ∈ Finset.range (N m), z ∈ Set.Ico (oscMinPt j0) (oscMaxPt j0)
      · rcases hex with ⟨j0, hj0, hmem0⟩
        have hsum_single : ∑ j ∈ Finset.range (N m),
            (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z = 1 := by
          rw [Finset.sum_eq_single j0]
          · exact Set.indicator_of_mem hmem0 _
          · intro j _ hne
            have hdisj := Set.disjoint_left.mp (osc_ico_disjoint hne.symm) hmem0
            exact Set.indicator_of_notMem hdisj _
          · intro hnot; exact (hnot hj0).elim
        linarith
      · push Not at hex
        have hzero : ∑ j ∈ Finset.range (N m),
            (Set.Ico (oscMinPt j) (oscMaxPt j)).indicator (fun _ ↦ (1 : ℝ)) z = 0 :=
          Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _
        linarith
    exact mul_le_of_le_one_right (by positivity) hsum_le1
  have hnorm_ge : ∀ m : ℕ, (1 / (4 * Real.pi)) * ((m : ℝ) ^ 2 / 2 + 1) / ((m : ℝ) + 1) ≤
      ‖(t m)⁻¹ • ∫ᵛ x, RKHS.kerFun OscRKHS x 1 ∂<•(μ m)‖ := fun m ↦ by
    let φ : ℝ → OscRKHS := fun x ↦ RKHS.kerFun OscRKHS x 1
    have hdirac_int : ∀ x : ℝ, (VectorMeasure.dirac x (1 : ℝ)).Integrable φ := fun x ↦ by
      rw [VectorMeasure.Integrable, VectorMeasure.variation_dirac, eNorm_one, one_smul]
      exact integrable_dirac eNorm_lt_top
    have hterm_int : ∀ j ∈ Finset.range (N m),
        (w m • (VectorMeasure.dirac (oscMinPt j) (1 : ℝ) -
          VectorMeasure.dirac (oscMaxPt j) (1 : ℝ))).Integrable φ := fun j _ ↦
      ((hdirac_int _).sub_vectorMeasure (hdirac_int _)).smul_vectorMeasure (w m)
    have hsum_int : ∫ᵛ x, φ x ∂<•(μ m) = ∑ j ∈ Finset.range (N m),
        w m • (φ (oscMinPt j) - φ (oscMaxPt j)) := by
      dsimp [μ]
      rw [VectorMeasure.integral_finsetSum_vectorMeasure hterm_int]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [VectorMeasure.integral_smul_vectorMeasure,
        VectorMeasure.integral_sub_vectorMeasure (hdirac_int _) (hdirac_int _),
        VectorMeasure.integral_dirac, VectorMeasure.integral_dirac]
      simp
    have hval_diff : ∀ j, (φ (oscMinPt j) - φ (oscMaxPt j)).val =
        -(oscMaxPt j + oscMinPt j) := fun j ↦ by
      dsimp [φ]
      rw [oscRKHS_sub, oscRKHS_kerFun_one, oscRKHS_kerFun_one,
        oscFeatReal_oscMinPt j, oscFeatReal_oscMaxPt j]
      ring
    have hval_total :
        ((t m)⁻¹ • ∫ᵛ x, RKHS.kerFun OscRKHS x 1 ∂<•(μ m)).val =
          -((m + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (N m), (oscMaxPt j + oscMinPt j)) := by
      rw [oscRKHS_smul, show ∫ᵛ x, RKHS.kerFun OscRKHS x 1 ∂<•(μ m) = _ from hsum_int]
      have hsum_val : ∀ s : Finset ℕ, (∑ j ∈ s, w m • (φ (oscMinPt j) - φ (oscMaxPt j))).val =
          ∑ j ∈ s, w m * (φ (oscMinPt j) - φ (oscMaxPt j)).val := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, oscRKHS_add, oscRKHS_smul, ih, Finset.sum_insert ha]
      rw [hsum_val, ← Finset.mul_sum]
      simp_rw [hval_diff, Finset.sum_neg_distrib]
      dsimp [w]
      have hne : t m ≠ 0 := (ht_pos m).ne'
      field_simp [hne]
    have hnorm_eq : ‖(t m)⁻¹ • ∫ᵛ x, RKHS.kerFun OscRKHS x 1 ∂<•(μ m)‖ =
        (m + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (N m), (oscMaxPt j + oscMinPt j) := by
      rw [oscRKHS_norm, hval_total, abs_neg, abs_of_nonneg (by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
        linarith [oscMaxPt_pos j, oscMinPt_pos j])]
    have hsum_harm : (1 / (4 * Real.pi)) * (1 + ((m ^ 2 : ℕ) : ℝ) / 2) ≤
        ∑ j ∈ Finset.range (N m), (oscMaxPt j + oscMinPt j) := by
      have h1 : (1 / (4 * Real.pi)) * (1 + ((m ^ 2 : ℕ) : ℝ) / 2) ≤
          (1 / (4 * Real.pi)) * ∑ j ∈ Finset.range (N m), (j + 1 : ℝ)⁻¹ := by
        have hpi : 0 < Real.pi := Real.pi_pos
        exact mul_le_mul_of_nonneg_left (dyadic_harmonic_lower (m ^ 2)) (by positivity)
      have h2 : (1 / (4 * Real.pi)) * ∑ j ∈ Finset.range (N m), (j + 1 : ℝ)⁻¹ ≤
          ∑ j ∈ Finset.range (N m), (oscMaxPt j + oscMinPt j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ oscMaxPt_add_oscMinPt_lower j
      exact h1.trans h2
    rw [hnorm_eq]
    have hlow : (1 / (4 * Real.pi)) * ((m : ℝ) ^ 2 / 2 + 1) / ((m : ℝ) + 1) =
        (m + 1 : ℝ)⁻¹ * ((1 / (4 * Real.pi)) * (1 + ((m ^ 2 : ℕ) : ℝ) / 2)) := by
      push_cast; ring
    rw [hlow]
    exact mul_le_mul_of_nonneg_left hsum_harm (by positivity)
  have hker_cont : Continuous (fun p : ℝ × ℝ ↦ RKHS.kernel OscRKHS p.1 p.2 1) := by
    have hfun : (fun p : ℝ × ℝ ↦ RKHS.kernel OscRKHS p.1 p.2 1) =
        fun p : ℝ × ℝ ↦ oscFeatReal p.1 * oscFeatReal p.2 := by
      ext p; exact oscRKHS_kernel_apply p.1 p.2
    rw [hfun]
    exact (continuous_oscFeatReal.comp continuous_fst).mul
      (continuous_oscFeatReal.comp continuous_snd)
  have hker_bd : ∀ x y : ℝ, |RKHS.kernel OscRKHS x y 1| ≤ 1 := fun x y ↦ by
    rw [oscRKHS_kernel_apply, abs_mul]
    calc |oscFeatReal x| * |oscFeatReal y| ≤ 1 * 1 :=
          mul_le_mul (abs_oscFeatReal_le_one x) (abs_oscFeatReal_le_one y)
            (abs_nonneg _) (by norm_num)
      _ = 1 := mul_one 1
  refine ⟨OscRKHS, inferInstance, inferInstance, inferInstance, inferInstance, t, μ,
    hker_cont, hker_bd, ht_pos, ht_lim, hcadlag, hBV, hTV, hunif, fun v hv ↦ ?_⟩
  have hnorm_lim : Tendsto (fun m ↦ ‖(t m)⁻¹ • ∫ᵛ x, RKHS.kerFun OscRKHS x 1 ∂<•(μ m)‖)
      atTop (𝓝 ‖v‖) := hv.norm
  rw [Metric.tendsto_atTop] at hnorm_lim
  obtain ⟨M, hM⟩ := hnorm_lim 1 one_pos
  obtain ⟨K, hK⟩ := exists_nat_gt (16 * Real.pi * (‖v‖ + 1))
  let m : ℕ := max M (max K 2)
  have hmM : M ≤ m := le_max_left _ _
  have hmK : K ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm2 : 2 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hclose := hM m hmM
  rw [Real.dist_eq, abs_lt] at hclose
  have hupper : ‖(t m)⁻¹ • ∫ᵛ x, RKHS.kerFun OscRKHS x 1 ∂<•(μ m)‖ < ‖v‖ + 1 := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hlower_step : (m : ℝ) / (16 * Real.pi) ≤
      (1 / (4 * Real.pi)) * ((m : ℝ) ^ 2 / 2 + 1) / ((m : ℝ) + 1) := by
    have hnum : (m : ℝ) * ((m : ℝ) + 1) / 4 ≤ (m : ℝ) ^ 2 / 2 + 1 := by
      nlinarith
    have hmul : (m : ℝ) / (16 * Real.pi) =
        (1 / (4 * Real.pi)) * ((m : ℝ) * ((m : ℝ) + 1) / 4) / ((m : ℝ) + 1) := by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
      have hpi0 : Real.pi ≠ 0 := hpi.ne'
      field_simp [hm1, hpi0]
      ring
    rw [hmul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)
  have hstrict : ‖v‖ + 1 < (m : ℝ) / (16 * Real.pi) := by
    have hKm : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmK
    have hK' : 16 * Real.pi * (‖v‖ + 1) < (m : ℝ) := hK.trans_le hKm
    rwa [lt_div_iff₀ (by positivity), mul_comm (‖v‖ + 1)]
  linarith [hnorm_ge m]

end Erratum7

end

end Papers.arxiv_2306_11704
