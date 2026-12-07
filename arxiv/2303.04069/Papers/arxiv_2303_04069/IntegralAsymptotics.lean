module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Bonnet, Hélène Leman, "Site
   frequency spectrum of a rescued population under rare resistant mutations", arXiv:2303.04069,
   https://arxiv.org/abs/2303.04069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Integral Asymptotics for the Site Frequency Spectrum of a Rescued Population

This module formalizes the rate parameters, generating-function parameters, asymptotic Taylor
expansions, and small-family site-frequency-spectrum integral kernels for `arXiv:2303.04069v2`
(`2023-03-07`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_04069.lambda0`, `Papers.arxiv_2303_04069.delta0`,
  `Papers.arxiv_2303_04069.lambda1`: sensitive decay rate, total sensitive event rate, and
  resistant net growth rate.
* `Papers.arxiv_2303_04069.gammaSeq`, `Papers.arxiv_2303_04069.timeScale`,
  `Papers.arxiv_2303_04069.divProb`, `Papers.arxiv_2303_04069.leafMarkProb`,
  `Papers.arxiv_2303_04069.genParam`, `Papers.arxiv_2303_04069.conjDivProb`: mutation-rate
  scaling, logarithmic observation time, and marked-tree parameters with their exact identities
  and `N → ∞` asymptotic expansions.
* `Papers.arxiv_2303_04069.sfsShapeIntegral`, `Papers.arxiv_2303_04069.sfsPartialIntegral`,
  `Papers.arxiv_2303_04069.bdTransitionKernel`: small-family shape integral, finite-time
  partial integral, and supercritical birth-death transition kernel.

## Source correspondence

* Rate and tree parameters (`main.tex:118-126`): `lambda0`, `delta0`, `lambda1`, `gammaSeq`,
  `timeScale`, `divProb`,
  `leafMarkProb`, `genParam`, `conjDivProb`.
* Parameter asymptotics:
  `genParam_sub_linear_isLittleO`, `tendsto_one_sub_genParam_ratio`,
  `singleAncestralFactor_sub_isLittleO`, `multiAncestralFactor_sub_isLittleO`,
  `hitchhikingMultiFactor_isBigO`.
* Small-family integral kernels: `sfsShapeIntegral`, `sfsPartialIntegral`, `bdTransitionKernel`.

## Formalization Notes

* In `main.tex:162`, the statement quantifies over `i ∈ ℕ`, whereas the site
  frequency spectrum definition (`main.tex:142`) and proof (`main.tex:485`)
  require `i ≥ 1`; at `i = 0`, the literal integrand `(1 - y) / (1 - d₁ y / b₁) * y⁻¹` is not
  integrable on `(0, 1)` (`not_integrableOn_sfsShapeIntegrand_zero`).
-/

public section

namespace Papers.arxiv_2303_04069

open Real MeasureTheory Filter Asymptotics Set Finset
open scoped Topology ENNReal

/-! ### Model parameters and tree parameter identities -/

/-- Absolute net decay rate `d₀ - b₀` of the subcritical sensitive population. -/
noncomputable def lambda0 (b₀ d₀ : ℝ) : ℝ := d₀ - b₀

theorem lambda0_def : lambda0 = fun b₀ d₀ ↦ d₀ - b₀ := by rfl

@[simp, grind =]
theorem lambda0_apply (b₀ d₀ : ℝ) : lambda0 b₀ d₀ = d₀ - b₀ := by rfl

/-- Total event rate `b₀ + d₀` of an individual sensitive cell. -/
noncomputable def delta0 (b₀ d₀ : ℝ) : ℝ := b₀ + d₀

theorem delta0_def : delta0 = fun b₀ d₀ ↦ b₀ + d₀ := by rfl

@[simp, grind =]
theorem delta0_apply (b₀ d₀ : ℝ) : delta0 b₀ d₀ = b₀ + d₀ := by rfl

/-- Net growth rate `b₁ - d₁` of the supercritical resistant population. -/
noncomputable def lambda1 (b₁ d₁ : ℝ) : ℝ := b₁ - d₁

theorem lambda1_def : lambda1 = fun b₁ d₁ ↦ b₁ - d₁ := by rfl

@[simp, grind =]
theorem lambda1_apply (b₁ d₁ : ℝ) : lambda1 b₁ d₁ = b₁ - d₁ := by rfl

/-- Rare resistant mutation probability `γ / N ^ α` per daughter cell at sensitive division. -/
noncomputable def gammaSeq (γ α : ℝ) (N : ℕ) : ℝ := γ / (N : ℝ) ^ α

theorem gammaSeq_def (γ α : ℝ) : gammaSeq γ α = fun N : ℕ ↦ γ / (N : ℝ) ^ α := by rfl

@[simp, grind =]
theorem gammaSeq_apply (γ α : ℝ) (N : ℕ) : gammaSeq γ α N = γ / (N : ℝ) ^ α := by rfl

/-- Logarithmic observation time `t * log N` on the extinction timescale. -/
noncomputable def timeScale (t : ℝ) (N : ℕ) : ℝ := t * Real.log (N : ℝ)

theorem timeScale_def (t : ℝ) : timeScale t = fun N : ℕ ↦ t * Real.log (N : ℝ) := by rfl

@[simp, grind =]
theorem timeScale_apply (t : ℝ) (N : ℕ) : timeScale t N = t * Real.log (N : ℝ) := by rfl

/-- Binary division probability `(1 - γ_N) b₀ / (b₀ + d₀)` of the coupled Galton-Watson tree. -/
noncomputable def divProb (b₀ d₀ γ_N : ℝ) : ℝ := (1 - γ_N) * b₀ / (b₀ + d₀)

theorem divProb_def : divProb = fun b₀ d₀ γ_N ↦ (1 - γ_N) * b₀ / (b₀ + d₀) := by rfl

@[simp, grind =]
theorem divProb_apply (b₀ d₀ γ_N : ℝ) : divProb b₀ d₀ γ_N = (1 - γ_N) * b₀ / (b₀ + d₀) := by
  rfl

/-- Leaf-marking probability `(b₀ + d₀) γ_N / (d₀ + b₀ γ_N)` in the coupled binary tree. -/
noncomputable def leafMarkProb (b₀ d₀ γ_N : ℝ) : ℝ := (b₀ + d₀) * γ_N / (d₀ + b₀ * γ_N)

theorem leafMarkProb_def :
    leafMarkProb = fun b₀ d₀ γ_N ↦ (b₀ + d₀) * γ_N / (d₀ + b₀ * γ_N) := by rfl

@[simp, grind =]
theorem leafMarkProb_apply (b₀ d₀ γ_N : ℝ) :
    leafMarkProb b₀ d₀ γ_N = (b₀ + d₀) * γ_N / (d₀ + b₀ * γ_N) := by rfl

/-- Geometric generation parameter `√(1 - 4 p_N (1 - p_N) (1 - β_N))` of a single ancestral
resistant lineage. -/
noncomputable def genParam (b₀ d₀ γ_N : ℝ) : ℝ :=
  Real.sqrt (1 - 4 * divProb b₀ d₀ γ_N * (1 - divProb b₀ d₀ γ_N) * (1 - leafMarkProb b₀ d₀ γ_N))

theorem genParam_def :
    genParam = fun b₀ d₀ γ_N ↦
      Real.sqrt
        (1 - 4 * divProb b₀ d₀ γ_N * (1 - divProb b₀ d₀ γ_N) * (1 - leafMarkProb b₀ d₀ γ_N)) := by
  rfl

@[simp, grind =]
theorem genParam_apply (b₀ d₀ γ_N : ℝ) :
    genParam b₀ d₀ γ_N =
      Real.sqrt
        (1 - 4 * divProb b₀ d₀ γ_N * (1 - divProb b₀ d₀ γ_N) * (1 - leafMarkProb b₀ d₀ γ_N)) := by
  rfl

/-- Conjugate division probability `(1 - x_N) / 2` for trees with at least one marked leaf. -/
noncomputable def conjDivProb (b₀ d₀ γ_N : ℝ) : ℝ := (1 - genParam b₀ d₀ γ_N) / 2

theorem conjDivProb_def : conjDivProb = fun b₀ d₀ γ_N ↦ (1 - genParam b₀ d₀ γ_N) / 2 := by rfl

@[simp, grind =]
theorem conjDivProb_apply (b₀ d₀ γ_N : ℝ) :
    conjDivProb b₀ d₀ γ_N = (1 - genParam b₀ d₀ γ_N) / 2 := by rfl

/-- When `b₀ < d₀`, the sensitive net decay rate `lambda0 b₀ d₀` is strictly positive. -/
theorem lambda0_pos {b₀ d₀ : ℝ} (hd₀ : b₀ < d₀) : 0 < lambda0 b₀ d₀ := by
  simp only [lambda0_apply]
  linarith

/-- When `0 < b₀` and `b₀ < d₀`, the total sensitive rate `delta0 b₀ d₀` is strictly positive. -/
theorem delta0_pos {b₀ d₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) : 0 < delta0 b₀ d₀ := by
  simp only [delta0_apply]
  linarith

/-- When `d₁ < b₁`, the resistant net growth rate `lambda1 b₁ d₁` is strictly positive. -/
theorem lambda1_pos {b₁ d₁ : ℝ} (hb₁ : d₁ < b₁) : 0 < lambda1 b₁ d₁ := by
  simp only [lambda1_apply]
  linarith

/-- For `1 ≤ N`, exponentiating a multiple of `timeScale t N` yields `(N : ℝ) ^ (c * t)`. -/
theorem exp_mul_timeScale (c t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (c * timeScale t N) = (N : ℝ) ^ (c * t) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [timeScale_apply, Real.rpow_def_of_pos hNpos]
  ring_nf

section ParameterIdentities

variable {b₀ d₀ γ_N : ℝ}

/-- For `0 < b₀ < d₀` and `γ_N ∈ (0, 1)`, the coupled division probability lies in `(0, 1/2)`. -/
theorem divProb_bounds (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    0 < divProb b₀ d₀ γ_N ∧ divProb b₀ d₀ γ_N < 1 / 2 := by
  rcases hγ with ⟨hγ₀, hγ₁⟩
  have hsum : 0 < b₀ + d₀ := by linarith
  simp only [divProb_apply]
  constructor
  · exact div_pos (mul_pos (by linarith) hb₀) hsum
  · rw [div_lt_div_iff₀ hsum two_pos]
    nlinarith

/-- For `0 < b₀ < d₀` and `γ_N ∈ (0, 1)`, the leaf-marking probability lies in `(0, 1)`. -/
theorem leafMarkProb_bounds (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    0 < leafMarkProb b₀ d₀ γ_N ∧ leafMarkProb b₀ d₀ γ_N < 1 := by
  rcases hγ with ⟨hγ₀, hγ₁⟩
  have hden : 0 < d₀ + b₀ * γ_N := by nlinarith
  simp only [leafMarkProb_apply]
  constructor
  · exact div_pos (mul_pos (by linarith) hγ₀) hden
  · rw [div_lt_one hden]
    nlinarith

/-- Product identity `β_N (1 - p_N) = γ_N` relating leaf marking and non-division
probabilities. -/
theorem leafMarkProb_mul_one_sub_divProb
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    leafMarkProb b₀ d₀ γ_N * (1 - divProb b₀ d₀ γ_N) = γ_N := by
  rcases hγ with ⟨hγ₀, _⟩
  have hsum : b₀ + d₀ ≠ 0 := by linarith
  have hden : d₀ + b₀ * γ_N ≠ 0 := by nlinarith
  simp only [leafMarkProb_apply, divProb_apply]
  field_simp
  ring

/-- Exact linear identity `1 - 2 p_N = (λ₀ + 2 b₀ γ_N) / δ₀` for the tree drift. -/
theorem one_sub_two_mul_divProb (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) :
    1 - 2 * divProb b₀ d₀ γ_N = (lambda0 b₀ d₀ + 2 * b₀ * γ_N) / delta0 b₀ d₀ := by
  have hsum : b₀ + d₀ ≠ 0 := by linarith
  simp only [divProb_apply, lambda0_apply, delta0_apply]
  field_simp
  ring

/-- Simplified radical expression `√(1 - 4 (1 - γ_N)² b₀ d₀ / δ₀²)` for `genParam`. -/
theorem genParam_eq_sqrt (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    genParam b₀ d₀ γ_N =
      Real.sqrt (1 - 4 * (1 - γ_N) ^ 2 * b₀ * d₀ / (delta0 b₀ d₀) ^ 2) := by
  rcases hγ with ⟨hγ₀, _⟩
  have hd₀pos : 0 < d₀ := lt_trans hb₀ hd₀
  simp only [genParam_apply, divProb_apply, leafMarkProb_apply, delta0_apply]
  congr 1
  field_simp
  ring

/-- Strict lower bound `λ₀ / δ₀ < x_N` for `0 < b₀ < d₀` and `γ_N ∈ (0, 1)`. -/
theorem lambda0_div_delta0_lt_genParam
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    lambda0 b₀ d₀ / delta0 b₀ d₀ < genParam b₀ d₀ γ_N := by
  rcases hγ with ⟨hγ₀, hγ₁⟩
  rw [genParam_eq_sqrt hb₀ hd₀ ⟨hγ₀, hγ₁⟩]
  have hδ : 0 < delta0 b₀ d₀ := delta0_pos hb₀ hd₀
  have hlam : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  rw [← Real.sqrt_sq (div_nonneg hlam.le hδ.le)]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  rw [div_pow, lt_sub_iff_add_lt, ← add_div, div_lt_one (pow_pos hδ 2)]
  simp only [lambda0_apply, delta0_apply]
  have hprod : 0 < b₀ * d₀ := mul_pos hb₀ (by linarith)
  have hγterm : 0 < γ_N * (2 - γ_N) := mul_pos hγ₀ (by linarith)
  have hmul : 0 < 4 * (b₀ * d₀) * (γ_N * (2 - γ_N)) := by positivity
  linarith [
    show (d₀ - b₀) ^ 2 + 4 * (1 - γ_N) ^ 2 * b₀ * d₀ =
        (b₀ + d₀) ^ 2 - 4 * (b₀ * d₀) * (γ_N * (2 - γ_N)) by ring]

/-- For `0 < b₀ < d₀` and `γ_N ∈ (0, 1)`, the generation parameter `x_N` lies in `(0, 1)`. -/
theorem genParam_bounds (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    0 < genParam b₀ d₀ γ_N ∧ genParam b₀ d₀ γ_N < 1 := by
  have hlow := lambda0_div_delta0_lt_genParam hb₀ hd₀ hγ
  have hpos : 0 < lambda0 b₀ d₀ / delta0 b₀ d₀ :=
    div_pos (lambda0_pos hd₀) (delta0_pos hb₀ hd₀)
  refine ⟨lt_trans hpos hlow, ?_⟩
  rcases hγ with ⟨hγ₀, hγ₁⟩
  rw [genParam_eq_sqrt hb₀ hd₀ ⟨hγ₀, hγ₁⟩]
  conv_rhs => rw [← Real.sqrt_one]
  have hsub_pos : 0 < 4 * (1 - γ_N) ^ 2 * b₀ * d₀ / (delta0 b₀ d₀) ^ 2 := by
    have hd₀pos : 0 < d₀ := lt_trans hb₀ hd₀
    have h1g : 0 < 1 - γ_N := by linarith
    have hδ : 0 < delta0 b₀ d₀ := delta0_pos hb₀ hd₀
    positivity
  have hnonneg : 0 ≤ 1 - 4 * (1 - γ_N) ^ 2 * b₀ * d₀ / (delta0 b₀ d₀) ^ 2 := by
    have hlt : (lambda0 b₀ d₀ / delta0 b₀ d₀) ^ 2 <
        1 - 4 * (1 - γ_N) ^ 2 * b₀ * d₀ / (delta0 b₀ d₀) ^ 2 := by
      have hδ : 0 < delta0 b₀ d₀ := delta0_pos hb₀ hd₀
      rw [div_pow, lt_sub_iff_add_lt, ← add_div, div_lt_one (pow_pos hδ 2)]
      simp only [lambda0_apply, delta0_apply]
      have hmul : 0 < 4 * (b₀ * d₀) * (γ_N * (2 - γ_N)) :=
        mul_pos (mul_pos four_pos (mul_pos hb₀ (lt_trans hb₀ hd₀)))
          (mul_pos hγ₀ (by linarith))
      linarith [
        show (d₀ - b₀) ^ 2 + 4 * (1 - γ_N) ^ 2 * b₀ * d₀ =
            (b₀ + d₀) ^ 2 - 4 * (b₀ * d₀) * (γ_N * (2 - γ_N)) by ring]
    exact le_trans (sq_nonneg _) hlt.le
  exact Real.sqrt_lt_sqrt hnonneg (by linarith)

/-- Quadratic conjugate identity `p̃_N (1 - p̃_N) = p_N (1 - p_N) (1 - β_N)`. -/
theorem conjDivProb_mul_one_sub
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    conjDivProb b₀ d₀ γ_N * (1 - conjDivProb b₀ d₀ γ_N) =
      divProb b₀ d₀ γ_N * (1 - divProb b₀ d₀ γ_N) * (1 - leafMarkProb b₀ d₀ γ_N) := by
  have hrad : 0 ≤ 1 - 4 * divProb b₀ d₀ γ_N * (1 - divProb b₀ d₀ γ_N) *
      (1 - leafMarkProb b₀ d₀ γ_N) := by
    have hx := (genParam_bounds hb₀ hd₀ hγ).1
    by_contra hneg
    push Not at hneg
    have hzero : genParam b₀ d₀ γ_N = 0 := by
      rw [genParam_apply]
      exact Real.sqrt_eq_zero_of_nonpos hneg.le
    linarith
  have hsq : genParam b₀ d₀ γ_N ^ 2 =
      1 - 4 * divProb b₀ d₀ γ_N * (1 - divProb b₀ d₀ γ_N) * (1 - leafMarkProb b₀ d₀ γ_N) := by
    rw [genParam_apply]
    exact Real.sq_sqrt hrad
  rw [conjDivProb_apply]
  linarith [show (1 - genParam b₀ d₀ γ_N) / 2 * (1 - (1 - genParam b₀ d₀ γ_N) / 2) =
      (1 - genParam b₀ d₀ γ_N ^ 2) / 4 by ring]

/-- For `0 < b₀ < d₀` and `γ_N ∈ (0, 1)`, the conjugate division probability satisfies
`0 < p̃_N < p_N`. -/
theorem conjDivProb_bounds (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    0 < conjDivProb b₀ d₀ γ_N ∧ conjDivProb b₀ d₀ γ_N < divProb b₀ d₀ γ_N := by
  have hx := genParam_bounds hb₀ hd₀ hγ
  have hp := divProb_bounds hb₀ hd₀ hγ
  have hβ := leafMarkProb_bounds hb₀ hd₀ hγ
  rw [conjDivProb_apply]
  constructor
  · linarith
  · have h12p : 0 < 1 - 2 * divProb b₀ d₀ γ_N := by linarith
    have hlt_sq : (1 - 2 * divProb b₀ d₀ γ_N) ^ 2 < genParam b₀ d₀ γ_N ^ 2 := by
      have hquad := conjDivProb_mul_one_sub hb₀ hd₀ hγ
      rw [conjDivProb_apply] at hquad
      have hp1 : 0 < divProb b₀ d₀ γ_N := hp.1
      have h1p : 0 < 1 - divProb b₀ d₀ γ_N := by linarith [hp.2]
      have hβ1 : 0 < leafMarkProb b₀ d₀ γ_N := hβ.1
      have hpos : 0 < 4 * divProb b₀ d₀ γ_N * (1 - divProb b₀ d₀ γ_N) *
          leafMarkProb b₀ d₀ γ_N := by positivity
      nlinarith
    have hlt : 1 - 2 * divProb b₀ d₀ γ_N < genParam b₀ d₀ γ_N := by
      nlinarith [hx.1, h12p]
    linarith

end ParameterIdentities

/-! ### Asymptotic expansions of tree parameters as `N → ∞` -/

section ParameterAsymptotics

variable {b₀ d₀ α γ : ℝ}

/-- As `N → ∞`, `gammaSeq γ α N = γ / N ^ α` tends to `0` when `0 < α`. -/
theorem tendsto_gammaSeq_zero (γ : ℝ) (hα : 0 < α) :
    Tendsto (gammaSeq γ α) atTop (nhds 0) := by
  simp only [gammaSeq_def]
  exact (tendsto_const_nhds (x := γ)).div_atTop
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)

/-- Eventually as `N → ∞`, `gammaSeq γ α N` belongs to `(0, 1)` when `0 < α` and `0 < γ`. -/
theorem eventually_gammaSeq_mem_Ioo (hα : 0 < α) (hγ : 0 < γ) :
    ∀ᶠ N : ℕ in atTop, gammaSeq γ α N ∈ Set.Ioo 0 1 := by
  have hlt1 : ∀ᶠ N : ℕ in atTop, gammaSeq γ α N < 1 :=
    (tendsto_gammaSeq_zero γ hα).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hlt1, eventually_ge_atTop 1] with N h1 hN
  refine ⟨?_, h1⟩
  rw [gammaSeq_apply]
  exact div_pos hγ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) α)

private lemma genParam_sq_sub_linear_sq {γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    genParam b₀ d₀ γ_N ^ 2 -
        (lambda0 b₀ d₀ / delta0 b₀ d₀ +
          4 * b₀ * d₀ / (lambda0 b₀ d₀ * delta0 b₀ d₀) * γ_N) ^ 2 =
      -(4 * b₀ * d₀ / (lambda0 b₀ d₀) ^ 2) * γ_N ^ 2 := by
  have hgx := genParam_eq_sqrt hb₀ hd₀ hγ
  have hxpos := (genParam_bounds hb₀ hd₀ hγ).1
  have hnonneg : 0 ≤ 1 - 4 * (1 - γ_N) ^ 2 * b₀ * d₀ / (delta0 b₀ d₀) ^ 2 := by
    by_contra hneg
    push Not at hneg
    rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hgx
    linarith
  have hsq : genParam b₀ d₀ γ_N ^ 2 =
      1 - 4 * (1 - γ_N) ^ 2 * b₀ * d₀ / (delta0 b₀ d₀) ^ 2 := by
    rw [hgx, Real.sq_sqrt hnonneg]
  have hlam : lambda0 b₀ d₀ ≠ 0 := (lambda0_pos hd₀).ne'
  have hδ : delta0 b₀ d₀ ≠ 0 := (delta0_pos hb₀ hd₀).ne'
  rw [hsq]
  simp only [lambda0_apply, delta0_apply] at hlam hδ ⊢
  field_simp
  ring

/-- As `N → ∞`, `genParam b₀ d₀ (gammaSeq γ α N)` converges to `λ₀ / δ₀`. -/
theorem tendsto_genParam (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun N : ℕ ↦ genParam b₀ d₀ (gammaSeq γ α N)) atTop
      (nhds (lambda0 b₀ d₀ / delta0 b₀ d₀)) := by
  have hδ : 0 < delta0 b₀ d₀ := delta0_pos hb₀ hd₀
  have hlam : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hcont : Tendsto
      (fun N : ℕ ↦ Real.sqrt
        (1 - 4 * (1 - gammaSeq γ α N) ^ 2 * b₀ * d₀ / (delta0 b₀ d₀) ^ 2))
      atTop (nhds (lambda0 b₀ d₀ / delta0 b₀ d₀)) := by
    have hlim : 1 - 4 * (1 - (0 : ℝ)) ^ 2 * b₀ * d₀ / (delta0 b₀ d₀) ^ 2 =
        (lambda0 b₀ d₀ / delta0 b₀ d₀) ^ 2 := by
      have hδne : delta0 b₀ d₀ ≠ 0 := hδ.ne'
      simp only [lambda0_apply, delta0_apply] at hδne ⊢
      field_simp
      ring
    have hinner : Tendsto
        (fun N : ℕ ↦ 1 - 4 * (1 - gammaSeq γ α N) ^ 2 * b₀ * d₀ / (delta0 b₀ d₀) ^ 2)
        atTop (nhds ((lambda0 b₀ d₀ / delta0 b₀ d₀) ^ 2)) := by
      rw [← hlim]
      exact tendsto_const_nhds.sub
        ((((tendsto_const_nhds.sub (tendsto_gammaSeq_zero γ hα)).pow 2).const_mul 4
          |>.mul_const b₀ |>.mul_const d₀).div_const _)
    rw [← Real.sqrt_sq (div_nonneg hlam.le hδ.le)]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hinner
  refine hcont.congr' ?_
  filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hN
  exact (genParam_eq_sqrt hb₀ hd₀ hN).symm

/-- First-order Taylor expansion of `genParam b₀ d₀ (gammaSeq γ α N)` with `o(γ_N)` remainder. -/
theorem genParam_sub_linear_isLittleO
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hα : 0 < α) (hγ : 0 < γ) :
    (fun N : ℕ ↦
      genParam b₀ d₀ (gammaSeq γ α N) -
        (lambda0 b₀ d₀ / delta0 b₀ d₀ +
          4 * b₀ * d₀ / (lambda0 b₀ d₀ * delta0 b₀ d₀) * gammaSeq γ α N)) =o[atTop]
      (gammaSeq γ α) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlam : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
    have hδ : 0 < delta0 b₀ d₀ := delta0_pos hb₀ hd₀
    have hden_lim : Tendsto
        (fun N : ℕ ↦
          genParam b₀ d₀ (gammaSeq γ α N) +
            (lambda0 b₀ d₀ / delta0 b₀ d₀ +
              4 * b₀ * d₀ / (lambda0 b₀ d₀ * delta0 b₀ d₀) * gammaSeq γ α N))
        atTop (nhds (2 * (lambda0 b₀ d₀ / delta0 b₀ d₀))) := by
      have hc0 := (tendsto_gammaSeq_zero γ hα).const_mul
        (4 * b₀ * d₀ / (lambda0 b₀ d₀ * delta0 b₀ d₀))
      rw [mul_zero] at hc0
      have hlin := (tendsto_const_nhds (x := lambda0 b₀ d₀ / delta0 b₀ d₀)).add hc0
      rw [add_zero] at hlin
      rw [two_mul]
      exact (tendsto_genParam hb₀ hd₀ hα hγ).add hlin
    have hnum : Tendsto
        (fun N : ℕ ↦ -(4 * b₀ * d₀ / (lambda0 b₀ d₀) ^ 2) * gammaSeq γ α N)
        atTop (nhds 0) := by
      have hc1 := (tendsto_gammaSeq_zero γ hα).const_mul
        (-(4 * b₀ * d₀ / (lambda0 b₀ d₀) ^ 2))
      rwa [mul_zero] at hc1
    have hquot : Tendsto
        (fun N : ℕ ↦
          (-(4 * b₀ * d₀ / (lambda0 b₀ d₀) ^ 2) * gammaSeq γ α N) /
            (genParam b₀ d₀ (gammaSeq γ α N) +
              (lambda0 b₀ d₀ / delta0 b₀ d₀ +
                4 * b₀ * d₀ / (lambda0 b₀ d₀ * delta0 b₀ d₀) * gammaSeq γ α N)))
        atTop (nhds 0) := by
      have h2ne : 2 * (lambda0 b₀ d₀ / delta0 b₀ d₀) ≠ 0 :=
        mul_ne_zero two_ne_zero (div_pos hlam hδ).ne'
      have hdiv := hnum.div hden_lim h2ne
      rwa [zero_div] at hdiv
    refine hquot.congr' ?_
    filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hN
    have hx := (genParam_bounds hb₀ hd₀ hN).1
    have hg0 : gammaSeq γ α N ≠ 0 := hN.1.ne'
    have hsum_pos : 0 < genParam b₀ d₀ (gammaSeq γ α N) +
        (lambda0 b₀ d₀ / delta0 b₀ d₀ +
          4 * b₀ * d₀ / (lambda0 b₀ d₀ * delta0 b₀ d₀) * gammaSeq γ α N) := by
      have hdpos : 0 < d₀ := lt_trans hb₀ hd₀
      have hgpos : 0 < gammaSeq γ α N := hN.1
      positivity
    have hsq := genParam_sq_sub_linear_sq hb₀ hd₀ hN
    apply mul_right_cancel₀ hsum_pos.ne'
    rw [div_mul_cancel₀ _ hsum_pos.ne', div_mul_eq_mul_div]
    have hdiff : (genParam b₀ d₀ (gammaSeq γ α N) -
          (lambda0 b₀ d₀ / delta0 b₀ d₀ +
            4 * b₀ * d₀ / (lambda0 b₀ d₀ * delta0 b₀ d₀) * gammaSeq γ α N)) *
        (genParam b₀ d₀ (gammaSeq γ α N) +
          (lambda0 b₀ d₀ / delta0 b₀ d₀ +
            4 * b₀ * d₀ / (lambda0 b₀ d₀ * delta0 b₀ d₀) * gammaSeq γ α N)) =
        -(4 * b₀ * d₀ / (lambda0 b₀ d₀) ^ 2) * (gammaSeq γ α N) ^ 2 := by
      linarith [
        show (genParam b₀ d₀ (gammaSeq γ α N) -
              (lambda0 b₀ d₀ / delta0 b₀ d₀ +
                4 * b₀ * d₀ / (lambda0 b₀ d₀ * delta0 b₀ d₀) * gammaSeq γ α N)) *
            (genParam b₀ d₀ (gammaSeq γ α N) +
              (lambda0 b₀ d₀ / delta0 b₀ d₀ +
                4 * b₀ * d₀ / (lambda0 b₀ d₀ * delta0 b₀ d₀) * gammaSeq γ α N)) =
          genParam b₀ d₀ (gammaSeq γ α N) ^ 2 -
            (lambda0 b₀ d₀ / delta0 b₀ d₀ +
              4 * b₀ * d₀ / (lambda0 b₀ d₀ * delta0 b₀ d₀) * gammaSeq γ α N) ^ 2 by ring]
    rw [hdiff]
    field_simp
  · filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hN h0
    exact absurd h0 hN.1.ne'

/-- Limit `(1 - x_N) / (x_N (1 - γ_N)) → 2 b₀ / λ₀` as `N → ∞`. -/
theorem tendsto_one_sub_genParam_ratio
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto
      (fun N : ℕ ↦
        (1 - genParam b₀ d₀ (gammaSeq γ α N)) /
          (genParam b₀ d₀ (gammaSeq γ α N) * (1 - gammaSeq γ α N)))
      atTop (nhds (2 * b₀ / lambda0 b₀ d₀)) := by
  have hlam : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hδ : 0 < delta0 b₀ d₀ := delta0_pos hb₀ hd₀
  have hx := tendsto_genParam hb₀ hd₀ hα hγ
  have hg := tendsto_gammaSeq_zero γ hα
  have hnum : Tendsto (fun N : ℕ ↦ 1 - genParam b₀ d₀ (gammaSeq γ α N)) atTop
      (nhds (1 - lambda0 b₀ d₀ / delta0 b₀ d₀)) :=
    tendsto_const_nhds.sub hx
  have hden : Tendsto
      (fun N : ℕ ↦ genParam b₀ d₀ (gammaSeq γ α N) * (1 - gammaSeq γ α N)) atTop
      (nhds ((lambda0 b₀ d₀ / delta0 b₀ d₀) * (1 - 0))) :=
    hx.mul (tendsto_const_nhds.sub hg)
  have hden_ne : (lambda0 b₀ d₀ / delta0 b₀ d₀) * (1 - (0 : ℝ)) ≠ 0 := by
    simp only [sub_zero, mul_one]
    exact (div_pos hlam hδ).ne'
  have hlim_eq : (1 - lambda0 b₀ d₀ / delta0 b₀ d₀) /
      ((lambda0 b₀ d₀ / delta0 b₀ d₀) * (1 - 0)) = 2 * b₀ / lambda0 b₀ d₀ := by
    have hlam_ne : lambda0 b₀ d₀ ≠ 0 := hlam.ne'
    have hδne : delta0 b₀ d₀ ≠ 0 := hδ.ne'
    simp only [lambda0_apply, delta0_apply] at hlam_ne hδne ⊢
    field_simp
    ring
  rw [← hlim_eq]
  exact hnum.div hden hden_ne

/-- First-order asymptotic expansion of the single-ancestral-resistant probability
`((1 - x_N) / (x_N (1 - γ_N))) γ_N = (2 b₀ / λ₀) γ_N + o(γ_N)`. -/
theorem singleAncestralFactor_sub_isLittleO
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hα : 0 < α) (hγ : 0 < γ) :
    (fun N : ℕ ↦
      (1 - genParam b₀ d₀ (gammaSeq γ α N)) /
          (genParam b₀ d₀ (gammaSeq γ α N) * (1 - gammaSeq γ α N)) * gammaSeq γ α N -
        (2 * b₀ / lambda0 b₀ d₀) * gammaSeq γ α N) =o[atTop]
      (gammaSeq γ α) := by
  have hsub : Tendsto
      (fun N : ℕ ↦
        (1 - genParam b₀ d₀ (gammaSeq γ α N)) /
            (genParam b₀ d₀ (gammaSeq γ α N) * (1 - gammaSeq γ α N)) -
          2 * b₀ / lambda0 b₀ d₀)
      atTop (nhds 0) := by
    rw [← sub_self (2 * b₀ / lambda0 b₀ d₀)]
    exact (tendsto_one_sub_genParam_ratio hb₀ hd₀ hα hγ).sub tendsto_const_nhds
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine hsub.congr' ?_
    filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hN
    have hg0 : gammaSeq γ α N ≠ 0 := hN.1.ne'
    field_simp
  · filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hN h0
    exact absurd h0 hN.1.ne'

private lemma tendsto_genParam_sub_one_sub_two_divProb_div
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto
      (fun N : ℕ ↦
        (genParam b₀ d₀ (gammaSeq γ α N) - (1 - 2 * divProb b₀ d₀ (gammaSeq γ α N))) /
          gammaSeq γ α N)
      atTop (nhds (2 * b₀ / lambda0 b₀ d₀)) := by
  have ho := genParam_sub_linear_isLittleO hb₀ hd₀ hα hγ
  have ho' := (Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hN h0
    exact absurd h0 hN.1.ne')).mp ho
  have hlam : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hδ : 0 < delta0 b₀ d₀ := delta0_pos hb₀ hd₀
  have hconst :
      4 * b₀ * d₀ / (lambda0 b₀ d₀ * delta0 b₀ d₀) - 2 * b₀ / delta0 b₀ d₀ =
        2 * b₀ / lambda0 b₀ d₀ := by
    have hlam_ne : lambda0 b₀ d₀ ≠ 0 := hlam.ne'
    have hδ_ne : delta0 b₀ d₀ ≠ 0 := hδ.ne'
    simp only [lambda0_apply, delta0_apply] at hlam_ne hδ_ne ⊢
    field_simp
    ring
  have hlim : Tendsto
      (fun N : ℕ ↦
        (genParam b₀ d₀ (gammaSeq γ α N) -
            (lambda0 b₀ d₀ / delta0 b₀ d₀ +
              4 * b₀ * d₀ / (lambda0 b₀ d₀ * delta0 b₀ d₀) * gammaSeq γ α N)) /
          gammaSeq γ α N + 2 * b₀ / lambda0 b₀ d₀)
      atTop (nhds (0 + 2 * b₀ / lambda0 b₀ d₀)) :=
    ho'.add tendsto_const_nhds
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hN
  have hg0 : gammaSeq γ α N ≠ 0 := hN.1.ne'
  rw [one_sub_two_mul_divProb hb₀ hd₀, ← hconst]
  field_simp
  ring

/-- Second-order asymptotic expansion of the multi-ancestral-resistant expectation
`(γ_N / (1 - γ_N)) (1 / (1 - 2 p_N) - 1 / x_N) = (2 b₀ δ₀² / λ₀³) γ_N² + o(γ_N²)`. -/
theorem multiAncestralFactor_sub_isLittleO
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hα : 0 < α) (hγ : 0 < γ) :
    (fun N : ℕ ↦
      let g := gammaSeq γ α N
      (g / (1 - g)) * (1 / (1 - 2 * divProb b₀ d₀ g) - 1 / genParam b₀ d₀ g) -
        (2 * b₀ * (delta0 b₀ d₀) ^ 2 / (lambda0 b₀ d₀) ^ 3) * g ^ 2) =o[atTop]
      (fun N : ℕ ↦ (gammaSeq γ α N) ^ 2) := by
  have hlam : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hδ : 0 < delta0 b₀ d₀ := delta0_pos hb₀ hd₀
  have hx := tendsto_genParam hb₀ hd₀ hα hγ
  have hg := tendsto_gammaSeq_zero γ hα
  have h12p : Tendsto (fun N : ℕ ↦ 1 - 2 * divProb b₀ d₀ (gammaSeq γ α N)) atTop
      (nhds (lambda0 b₀ d₀ / delta0 b₀ d₀)) := by
    have h := ((tendsto_const_nhds (x := lambda0 b₀ d₀)).add
      (hg.const_mul (2 * b₀))).div_const (delta0 b₀ d₀)
    simp only [mul_zero, add_zero] at h
    exact h.congr (fun N ↦ (one_sub_two_mul_divProb hb₀ hd₀).symm)
  have hratio : Tendsto
      (fun N : ℕ ↦
        (1 / (1 - gammaSeq γ α N)) *
          (1 / ((1 - 2 * divProb b₀ d₀ (gammaSeq γ α N)) *
            genParam b₀ d₀ (gammaSeq γ α N))) *
          ((genParam b₀ d₀ (gammaSeq γ α N) -
              (1 - 2 * divProb b₀ d₀ (gammaSeq γ α N))) /
            gammaSeq γ α N))
      atTop (nhds (2 * b₀ * (delta0 b₀ d₀) ^ 2 / (lambda0 b₀ d₀) ^ 3)) := by
    have h1g : Tendsto (fun N : ℕ ↦ 1 / (1 - gammaSeq γ α N)) atTop (nhds (1 / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hg) (by norm_num)
    have hprod_ne : (lambda0 b₀ d₀ / delta0 b₀ d₀) * (lambda0 b₀ d₀ / delta0 b₀ d₀) ≠ 0 :=
      mul_ne_zero (div_pos hlam hδ).ne' (div_pos hlam hδ).ne'
    have hinv : Tendsto
        (fun N : ℕ ↦
          1 / ((1 - 2 * divProb b₀ d₀ (gammaSeq γ α N)) *
            genParam b₀ d₀ (gammaSeq γ α N)))
        atTop (nhds (1 / ((lambda0 b₀ d₀ / delta0 b₀ d₀) *
          (lambda0 b₀ d₀ / delta0 b₀ d₀)))) :=
      tendsto_const_nhds.div (h12p.mul hx) hprod_ne
    have hdiff := tendsto_genParam_sub_one_sub_two_divProb_div hb₀ hd₀ hα hγ
    have hval : (1 / (1 - (0 : ℝ))) *
        (1 / ((lambda0 b₀ d₀ / delta0 b₀ d₀) * (lambda0 b₀ d₀ / delta0 b₀ d₀))) *
        (2 * b₀ / lambda0 b₀ d₀) =
        2 * b₀ * (delta0 b₀ d₀) ^ 2 / (lambda0 b₀ d₀) ^ 3 := by
      have hlam_ne : lambda0 b₀ d₀ ≠ 0 := hlam.ne'
      have hδne : delta0 b₀ d₀ ≠ 0 := hδ.ne'
      field_simp
      ring
    rw [← hval]
    exact (h1g.mul hinv).mul hdiff
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hsub : Tendsto
        (fun N : ℕ ↦
          (1 / (1 - gammaSeq γ α N)) *
              (1 / ((1 - 2 * divProb b₀ d₀ (gammaSeq γ α N)) *
                 genParam b₀ d₀ (gammaSeq γ α N))) *
              ((genParam b₀ d₀ (gammaSeq γ α N) -
                  (1 - 2 * divProb b₀ d₀ (gammaSeq γ α N))) /
                gammaSeq γ α N) -
            2 * b₀ * (delta0 b₀ d₀) ^ 2 / (lambda0 b₀ d₀) ^ 3)
        atTop (nhds 0) := by
      rw [← sub_self (2 * b₀ * (delta0 b₀ d₀) ^ 2 / (lambda0 b₀ d₀) ^ 3)]
      exact hratio.sub tendsto_const_nhds
    refine hsub.congr' ?_
    filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hN
    have hg0 : gammaSeq γ α N ≠ 0 := hN.1.ne'
    have hg1 : 1 - gammaSeq γ α N ≠ 0 := by linarith [hN.2]
    have hp := divProb_bounds hb₀ hd₀ hN
    have h12p_ne : 1 - 2 * divProb b₀ d₀ (gammaSeq γ α N) ≠ 0 := by linarith [hp.2]
    have hx_ne : genParam b₀ d₀ (gammaSeq γ α N) ≠ 0 := (genParam_bounds hb₀ hd₀ hN).1.ne'
    dsimp only
    field_simp
  · filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hN h0
    exact absurd h0 (pow_ne_zero 2 hN.1.ne')

/-- Big-O bound `2 p_N / (1 - 2 p_N)² - (1 - x_N) / x_N² = O(γ_N)` as `N → ∞`. -/
theorem hitchhikingMultiFactor_isBigO
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hα : 0 < α) (hγ : 0 < γ) :
    (fun N : ℕ ↦
      let g := gammaSeq γ α N
      2 * divProb b₀ d₀ g / (1 - 2 * divProb b₀ d₀ g) ^ 2 -
        (1 - genParam b₀ d₀ g) / (genParam b₀ d₀ g) ^ 2) =O[atTop]
      (gammaSeq γ α) := by
  have hlam : 0 < lambda0 b₀ d₀ := lambda0_pos hd₀
  have hδ : 0 < delta0 b₀ d₀ := delta0_pos hb₀ hd₀
  have hx := tendsto_genParam hb₀ hd₀ hα hγ
  have hg := tendsto_gammaSeq_zero γ hα
  have hy : Tendsto (fun N : ℕ ↦ 1 - 2 * divProb b₀ d₀ (gammaSeq γ α N)) atTop
      (nhds (lambda0 b₀ d₀ / delta0 b₀ d₀)) := by
    have h := ((tendsto_const_nhds (x := lambda0 b₀ d₀)).add
      (hg.const_mul (2 * b₀))).div_const (delta0 b₀ d₀)
    simp only [mul_zero, add_zero] at h
    exact h.congr (fun N ↦ (one_sub_two_mul_divProb hb₀ hd₀).symm)
  set c := lambda0 b₀ d₀ / delta0 b₀ d₀
  have hc_ne : c ^ 2 * c ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (div_pos hlam hδ).ne') (pow_ne_zero 2 (div_pos hlam hδ).ne')
  have hquot : Tendsto
      (fun N : ℕ ↦
        ((genParam b₀ d₀ (gammaSeq γ α N) -
            (1 - 2 * divProb b₀ d₀ (gammaSeq γ α N))) / gammaSeq γ α N) *
          ((genParam b₀ d₀ (gammaSeq γ α N) +
              (1 - 2 * divProb b₀ d₀ (gammaSeq γ α N)) -
              genParam b₀ d₀ (gammaSeq γ α N) *
                (1 - 2 * divProb b₀ d₀ (gammaSeq γ α N))) /
            (genParam b₀ d₀ (gammaSeq γ α N) ^ 2 *
              (1 - 2 * divProb b₀ d₀ (gammaSeq γ α N)) ^ 2)))
      atTop
      (nhds ((2 * b₀ / lambda0 b₀ d₀) * ((c + c - c * c) / (c ^ 2 * c ^ 2)))) :=
    (tendsto_genParam_sub_one_sub_two_divProb_div hb₀ hd₀ hα hγ).mul
      (((hx.add hy).sub (hx.mul hy)).div ((hx.pow 2).mul (hy.pow 2)) hc_ne)
  have hbigO := hquot.isBigO_one ℝ
  rw [Asymptotics.isBigO_one_iff] at hbigO
  rw [Asymptotics.isBigO_iff]
  rcases hbigO with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_gammaSeq_mem_Ioo hα hγ] with N hNC hN
  have hgpos : 0 < gammaSeq γ α N := hN.1
  have hp := divProb_bounds hb₀ hd₀ hN
  have hy_ne : 1 - 2 * divProb b₀ d₀ (gammaSeq γ α N) ≠ 0 := by linarith [hp.2]
  have hx_ne : genParam b₀ d₀ (gammaSeq γ α N) ≠ 0 := (genParam_bounds hb₀ hd₀ hN).1.ne'
  have heq :
      2 * divProb b₀ d₀ (gammaSeq γ α N) /
          (1 - 2 * divProb b₀ d₀ (gammaSeq γ α N)) ^ 2 -
        (1 - genParam b₀ d₀ (gammaSeq γ α N)) /
          (genParam b₀ d₀ (gammaSeq γ α N)) ^ 2 =
      (((genParam b₀ d₀ (gammaSeq γ α N) -
          (1 - 2 * divProb b₀ d₀ (gammaSeq γ α N))) / gammaSeq γ α N) *
        ((genParam b₀ d₀ (gammaSeq γ α N) +
            (1 - 2 * divProb b₀ d₀ (gammaSeq γ α N)) -
            genParam b₀ d₀ (gammaSeq γ α N) *
              (1 - 2 * divProb b₀ d₀ (gammaSeq γ α N))) /
          (genParam b₀ d₀ (gammaSeq γ α N) ^ 2 *
            (1 - 2 * divProb b₀ d₀ (gammaSeq γ α N)) ^ 2))) *
        gammaSeq γ α N := by
    have hgne : gammaSeq γ α N ≠ 0 := hgpos.ne'
    field_simp
    ring
  dsimp only
  rw [heq, norm_mul]
  exact mul_le_mul_of_nonneg_right hNC (norm_nonneg _)

end ParameterAsymptotics

/-! ### Small-family SFS integral kernels and kernel calculus -/

section SmallFamilyKernels

variable {b₁ d₁ : ℝ}

/-- Small-family site frequency spectrum shape integral
`I(i) = ∫_0^1 (1 - y)/(1 - d₁ y / b₁) y^{i-1} dy`. -/
noncomputable def sfsShapeIntegral (b₁ d₁ : ℝ) (i : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1)

theorem sfsShapeIntegral_def :
    sfsShapeIntegral = fun b₁ d₁ i ↦
      ∫ y in (0 : ℝ)..1, (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1) := by rfl

@[simp, grind =]
theorem sfsShapeIntegral_apply (b₁ d₁ : ℝ) (i : ℕ) :
    sfsShapeIntegral b₁ d₁ i =
      ∫ y in (0 : ℝ)..1, (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1) := by rfl

/-- Finite-time SFS partial integral
`h_i(x) = ∫_0^{(x-1)/(x - d₁/b₁)} (1 - y)/(1 - d₁ y/b₁) y^{i-1} dy`. -/
noncomputable def sfsPartialIntegral (b₁ d₁ : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..((x - 1) / (x - d₁ / b₁)), (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1)

theorem sfsPartialIntegral_def :
    sfsPartialIntegral = fun b₁ d₁ i x ↦
      ∫ y in (0 : ℝ)..((x - 1) / (x - d₁ / b₁)),
        (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1) := by rfl

@[simp, grind =]
theorem sfsPartialIntegral_apply (b₁ d₁ : ℝ) (i : ℕ) (x : ℝ) :
    sfsPartialIntegral b₁ d₁ i x =
      ∫ y in (0 : ℝ)..((x - 1) / (x - d₁ / b₁)),
        (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1) := by rfl

/-- Supercritical birth-death transition kernel
`κ_i(x) = (λ₁ / b₁)² x (1 - x)^{i-1} / (1 - d₁ x / b₁)^{i+1}`. -/
noncomputable def bdTransitionKernel (b₁ d₁ : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  (lambda1 b₁ d₁) ^ 2 / b₁ ^ 2 * (x * (1 - x) ^ (i - 1) / (1 - (d₁ / b₁) * x) ^ (i + 1))

theorem bdTransitionKernel_def :
    bdTransitionKernel = fun b₁ d₁ i x ↦
      (lambda1 b₁ d₁) ^ 2 / b₁ ^ 2 *
        (x * (1 - x) ^ (i - 1) / (1 - (d₁ / b₁) * x) ^ (i + 1)) := by rfl

@[simp, grind =]
theorem bdTransitionKernel_apply (b₁ d₁ : ℝ) (i : ℕ) (x : ℝ) :
    bdTransitionKernel b₁ d₁ i x =
      (lambda1 b₁ d₁) ^ 2 / b₁ ^ 2 *
        (x * (1 - x) ^ (i - 1) / (1 - (d₁ / b₁) * x) ^ (i + 1)) := by rfl

private lemma sfsShapeIntegrand_denom_pos (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    {y : ℝ} (hy1 : y ≤ 1) :
    lambda1 b₁ d₁ / b₁ ≤ 1 - (d₁ / b₁) * y ∧ 0 < 1 - (d₁ / b₁) * y := by
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  have hlam : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hle : lambda1 b₁ d₁ / b₁ ≤ 1 - (d₁ / b₁) * y := by
    rw [lambda1_apply, sub_div, div_self hb₁pos.ne', sub_le_sub_iff_left]
    exact mul_le_of_le_one_right (div_nonneg hd₁ hb₁pos.le) hy1
  exact ⟨hle, lt_of_lt_of_le (div_pos hlam hb₁pos) hle⟩

private lemma continuousOn_sfsShapeIntegrand (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (i : ℕ) :
    ContinuousOn (fun y : ℝ ↦ (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1)) (Set.Icc 0 1) := by
  refine ContinuousOn.mul ?_ (continuous_pow (i - 1)).continuousOn
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_
  exact (sfsShapeIntegrand_denom_pos hd₁ hb₁ hy.2).2.ne'

/-- Positivity of the small-family SFS shape integral `I(i) > 0` for `0 ≤ d₁ < b₁` and `i ≥ 1`. -/
theorem sfsShapeIntegral_pos (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {i : ℕ} (hi : 1 ≤ i) :
    0 < sfsShapeIntegral b₁ d₁ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  rw [sfsShapeIntegral_apply]
  refine intervalIntegral.integral_pos zero_lt_one (continuousOn_sfsShapeIntegrand hd₁ hb₁ (m + 1))
    (fun y hy ↦ ?_) ⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · have hden := (sfsShapeIntegrand_denom_pos hd₁ hb₁ hy.2).2
    have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
    have hy0 : 0 ≤ y := hy.1.le
    positivity
  · have hden := (sfsShapeIntegrand_denom_pos hd₁ hb₁ (by norm_num : (1 : ℝ) / 2 ≤ 1)).2
    have h12 : 0 < 1 - (1 : ℝ) / 2 := by norm_num
    have hhalf : (0 : ℝ) < (1 : ℝ) / 2 := by norm_num
    positivity

/-- Uniform upper bound `I(i) ≤ b₁ / λ₁` for `0 ≤ d₁ < b₁` and all `i`. -/
theorem sfsShapeIntegral_le (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (i : ℕ) :
    sfsShapeIntegral b₁ d₁ i ≤ b₁ / lambda1 b₁ d₁ := by
  rw [sfsShapeIntegral_apply]
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  have hlam : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hcont := continuousOn_sfsShapeIntegrand hd₁ hb₁ i
  calc
    ∫ y in (0 : ℝ)..1, (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1)
      ≤ ∫ _ in (0 : ℝ)..1, (b₁ / lambda1 b₁ d₁) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const fun y hy ↦ ?_
        have hden := sfsShapeIntegrand_denom_pos hd₁ hb₁ hy.2
        have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
        have hpow : y ^ (i - 1) ≤ 1 := pow_le_one₀ hy.1 hy.2
        have h1 : (1 - y) / (1 - (d₁ / b₁) * y) ≤ b₁ / lambda1 b₁ d₁ := by
          calc
            (1 - y) / (1 - (d₁ / b₁) * y) ≤ 1 / (1 - (d₁ / b₁) * y) :=
              div_le_div_of_nonneg_right (sub_le_self 1 hy.1) hden.2.le
            _ ≤ 1 / (lambda1 b₁ d₁ / b₁) :=
              one_div_le_one_div_of_le (div_pos hlam hb₁pos) hden.1
            _ = b₁ / lambda1 b₁ d₁ := one_div_div _ _
        calc
          (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1)
            ≤ (b₁ / lambda1 b₁ d₁) * 1 :=
              mul_le_mul h1 hpow (pow_nonneg hy.1 _) (div_nonneg hb₁pos.le hlam.le)
          _ = b₁ / lambda1 b₁ d₁ := mul_one _
    _ = b₁ / lambda1 b₁ d₁ := by simp

/-- Boundary counterexample at `i = 0`:
`(1 - y)/(1 - d₁ y/b₁) * y⁻¹` is not integrable on `(0, 1)`. -/
theorem not_integrableOn_sfsShapeIntegrand_zero (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) :
    ¬ IntegrableOn (fun y : ℝ ↦ (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (-1 : ℤ))
      (Set.Ioo 0 1) volume := by
  intro hint
  have hsub : IntegrableOn (fun y : ℝ ↦ 2 * ((1 - y) / (1 - (d₁ / b₁) * y) * y ^ (-1 : ℤ)))
      (Set.Ioo 0 (1 / 2)) volume :=
    (hint.mono (Set.Ioo_subset_Ioo le_rfl (by norm_num)) le_rfl).const_mul 2
  have hinv_int : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Set.Ioo 0 (1 / 2)) volume := by
    refine hsub.mono' (measurable_inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hden := (sfsShapeIntegrand_denom_pos hd₁ hb₁ (hy.2.le.trans (by norm_num))).2
    have hden_le1 : 1 - (d₁ / b₁) * y ≤ 1 := by
      have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
      have hdy : 0 ≤ (d₁ / b₁) * y := mul_nonneg (div_nonneg hd₁ hb₁pos.le) hy.1.le
      linarith
    have h2 : 1 / 2 ≤ (1 - y) / (1 - (d₁ / b₁) * y) := by
      calc
        (1 : ℝ) / 2 ≤ 1 - y := by linarith [hy.2]
        _ = (1 - y) / 1 := (div_one _).symm
        _ ≤ (1 - y) / (1 - (d₁ / b₁) * y) :=
          div_le_div_of_nonneg_left (by linarith [hy.2]) hden hden_le1
    have hle_y : 0 ≤ (1 - y) / (1 - (d₁ / b₁) * y) * y⁻¹ :=
      mul_nonneg (div_nonneg (by linarith [hy.2]) hden.le) (inv_nonneg.mpr hy.1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hy.1.le), zpow_neg_one]
    have hyinv : 0 < y⁻¹ := inv_pos.mpr hy.1
    nlinarith
  have hii : IntervalIntegrable (fun y : ℝ ↦ y⁻¹) volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hinv_int
  rw [intervalIntegrable_inv_iff] at hii
  rcases hii with h0 | hmem
  · norm_num at h0
  · exact hmem (Set.left_mem_uIcc)

private lemma partialEndpoint_mem_Ico (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ (x - 1) / (x - d₁ / b₁) ∧ (x - 1) / (x - d₁ / b₁) < 1 := by
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  have hdb : d₁ / b₁ < 1 := (div_lt_one hb₁pos).mpr hb₁
  have hden : 0 < x - d₁ / b₁ := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr hx) hden.le, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- Nonnegativity and domination `0 ≤ h_i(x) ≤ I(i)` for `x ≥ 1` and `0 ≤ d₁ < b₁`. -/
theorem sfsPartialIntegral_bounds (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (i : ℕ)
    {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ sfsPartialIntegral b₁ d₁ i x ∧
      sfsPartialIntegral b₁ d₁ i x ≤ sfsShapeIntegral b₁ d₁ i := by
  have hend := partialEndpoint_mem_Ico hd₁ hb₁ hx
  have hcont := continuousOn_sfsShapeIntegrand hd₁ hb₁ i
  have hnn : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1) := by
    intro y hy
    have hden := (sfsShapeIntegrand_denom_pos hd₁ hb₁ hy.2).2
    have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
    have hy0 : 0 ≤ y := hy.1
    positivity
  rw [sfsPartialIntegral_apply, sfsShapeIntegral_apply]
  refine ⟨?_, ?_⟩
  · refine intervalIntegral.integral_nonneg hend.1 fun y hy ↦ ?_
    exact hnn y ⟨hy.1, hy.2.trans hend.2.le⟩
  · refine intervalIntegral.integral_mono_interval le_rfl hend.1 hend.2.le ?_
      (hcont.intervalIntegrable_of_Icc zero_le_one)
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with y hy
    exact hnn y ⟨hy.1.le, hy.2⟩

/-- Telescoping polynomial bound `h_i(x) ≤ (b₁ / λ₁) (r^i / i - r^{i+1} / (i + 1))`
where `r = (x - 1) / (x - d₁ / b₁)`. -/
theorem sfsPartialIntegral_le_telescoping (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    {i : ℕ} (hi : 1 ≤ i) {x : ℝ} (hx : 1 ≤ x) :
    let r := (x - 1) / (x - d₁ / b₁)
    sfsPartialIntegral b₁ d₁ i x ≤
      (b₁ / lambda1 b₁ d₁) * (r ^ i / (i : ℝ) - r ^ (i + 1) / ((i : ℝ) + 1)) := by
  intro r
  have hend : 0 ≤ r ∧ r < 1 := partialEndpoint_mem_Ico hd₁ hb₁ hx
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  have hlam : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hcont := continuousOn_sfsShapeIntegrand hd₁ hb₁ i
  have hcont_dom : ContinuousOn (fun y : ℝ ↦ (b₁ / lambda1 b₁ d₁) * ((1 - y) * y ^ (i - 1)))
      (Set.Icc 0 r) := by fun_prop
  rw [sfsPartialIntegral_apply]
  have hmono :
      ∫ y in (0 : ℝ)..r, (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1) ≤
        ∫ y in (0 : ℝ)..r, (b₁ / lambda1 b₁ d₁) * ((1 - y) * y ^ (i - 1)) := by
    refine intervalIntegral.integral_mono_on hend.1
      ((hcont.mono (Set.Icc_subset_Icc le_rfl hend.2.le)).intervalIntegrable_of_Icc hend.1)
      (hcont_dom.intervalIntegrable_of_Icc hend.1) fun y hy ↦ ?_
    have hy1 : y ≤ 1 := hy.2.trans hend.2.le
    have hden := sfsShapeIntegrand_denom_pos hd₁ hb₁ hy1
    have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy1
    have hy0 : 0 ≤ y := hy.1
    have hinv_le : (1 - (d₁ / b₁) * y)⁻¹ ≤ b₁ / lambda1 b₁ d₁ := by
      rw [← one_div, ← one_div_div (lambda1 b₁ d₁) b₁]
      exact one_div_le_one_div_of_le (div_pos hlam hb₁pos) hden.1
    have hfrac : (1 - y) / (1 - (d₁ / b₁) * y) ≤ (b₁ / lambda1 b₁ d₁) * (1 - y) := by
      rw [div_eq_mul_inv, mul_comm (1 - y)]
      exact mul_le_mul_of_nonneg_right hinv_le h1y
    calc
      (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1)
        ≤ (b₁ / lambda1 b₁ d₁) * (1 - y) * y ^ (i - 1) :=
          mul_le_mul_of_nonneg_right hfrac (pow_nonneg hy0 _)
      _ = (b₁ / lambda1 b₁ d₁) * ((1 - y) * y ^ (i - 1)) := by ring
  have heval :
      ∫ y in (0 : ℝ)..r, (b₁ / lambda1 b₁ d₁) * ((1 - y) * y ^ (i - 1)) =
        (b₁ / lambda1 b₁ d₁) * (r ^ i / (i : ℝ) - r ^ (i + 1) / ((i : ℝ) + 1)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hsub : ∀ y : ℝ, (1 - y) * y ^ (i - 1) = y ^ (i - 1) - y ^ i := by
      intro y
      have : y * y ^ (i - 1) = y ^ i := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hi]
      linarith [show (1 - y) * y ^ (i - 1) = y ^ (i - 1) - y * y ^ (i - 1) by ring]
    simp_rw [hsub]
    rw [intervalIntegral.integral_sub ((continuous_pow (i - 1)).intervalIntegrable 0 r)
      ((continuous_pow i).intervalIntegrable 0 r), integral_pow, integral_pow]
    have h01 : (0 : ℝ) ^ (i - 1 + 1) = 0 := by
      rw [Nat.sub_add_cancel hi]
      exact zero_pow (by omega)
    have h02 : (0 : ℝ) ^ (i + 1) = 0 := zero_pow (Nat.succ_ne_zero i)
    have hi_sub : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hi
    rw [h01, h02, Nat.sub_add_cancel hi, hi_sub]
    ring
  exact hmono.trans_eq heval

private lemma sum_Ico_telescoping (g : ℕ → ℝ) {m N : ℕ} (hmN : m ≤ N) :
    ∑ i ∈ Finset.Ico m N, (g i - g (i + 1)) = g m - g N := by
  have h := Finset.sum_Ico_sub (fun k ↦ -g k) hmN
  simpa [sub_eq_add_neg, add_comm] using h

/-- Uniform tail-sum bound `∑'_{i ≥ m} h_i(x) ≤ b₁ / (λ₁ m)` for `1 ≤ m` and `x ≥ 1`. -/
theorem tsum_sfsPartialIntegral_tail_le (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i : ℕ, (if m ≤ i then sfsPartialIntegral b₁ d₁ i x else 0) ≤
      b₁ / (lambda1 b₁ d₁ * (m : ℝ)) := by
  set r := (x - 1) / (x - d₁ / b₁)
  have hend : 0 ≤ r ∧ r < 1 := partialEndpoint_mem_Ico hd₁ hb₁ hx
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  have hlam : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hnonneg : ∀ i : ℕ, 0 ≤ if m ≤ i then sfsPartialIntegral b₁ d₁ i x else 0 := by
    intro i
    split_ifs
    · exact (sfsPartialIntegral_bounds hd₁ hb₁ i hx).1
    · exact le_rfl
  refine Real.tsum_le_of_sum_le hnonneg fun u ↦ ?_
  have hsub : u ⊆ Finset.range (u.sup id + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hle_range :
      ∑ i ∈ u, (if m ≤ i then sfsPartialIntegral b₁ d₁ i x else 0) ≤
        ∑ i ∈ Finset.range (u.sup id + 1),
          (if m ≤ i then sfsPartialIntegral b₁ d₁ i x else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hnonneg i
  refine hle_range.trans ?_
  set N := u.sup id + 1
  by_cases hNm : N ≤ m
  · have hzero : ∑ i ∈ Finset.range N,
        (if m ≤ i then sfsPartialIntegral b₁ d₁ i x else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have him : ¬ m ≤ i := by
        rw [Finset.mem_range] at hi
        omega
      simp [him]
    rw [hzero]
    positivity
  · push Not at hNm
    have htele :
        ∑ i ∈ Finset.range N, (if m ≤ i then sfsPartialIntegral b₁ d₁ i x else 0) ≤
          (b₁ / lambda1 b₁ d₁) *
            ∑ i ∈ Finset.Ico m N, (r ^ i / (i : ℝ) - r ^ (i + 1) / ((i : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      have hsplit :
          ∑ i ∈ Finset.range N, (if m ≤ i then sfsPartialIntegral b₁ d₁ i x else 0) =
            ∑ i ∈ Finset.Ico m N, sfsPartialIntegral b₁ d₁ i x := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun i _ ↦ rfl
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        tauto
      rw [hsplit]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him : m ≤ i := (Finset.mem_Ico.mp hi).1
      exact sfsPartialIntegral_le_telescoping hd₁ hb₁ (hm.trans him) hx
    have hsum_ico :
        ∑ i ∈ Finset.Ico m N, (r ^ i / (i : ℝ) - r ^ (i + 1) / ((i : ℝ) + 1)) =
          r ^ m / (m : ℝ) - r ^ N / (N : ℝ) := by
      let g : ℕ → ℝ := fun k ↦ r ^ k / (k : ℝ)
      have hstep : ∀ i ∈ Finset.Ico m N,
          r ^ i / (i : ℝ) - r ^ (i + 1) / ((i : ℝ) + 1) = g i - g (i + 1) := by
        intro i _
        simp only [g, Nat.cast_add, Nat.cast_one]
      rw [Finset.sum_congr rfl hstep, sum_Ico_telescoping g hNm.le]
    have hrm : r ^ m ≤ 1 := pow_le_one₀ hend.1 hend.2.le
    have hrN : 0 ≤ r ^ N / (N : ℝ) := div_nonneg (pow_nonneg hend.1 _) (Nat.cast_nonneg _)
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    calc
      ∑ i ∈ Finset.range N, (if m ≤ i then sfsPartialIntegral b₁ d₁ i x else 0)
        ≤ (b₁ / lambda1 b₁ d₁) * (r ^ m / (m : ℝ) - r ^ N / (N : ℝ)) := by
          rwa [← hsum_ico]
      _ ≤ (b₁ / lambda1 b₁ d₁) * (1 / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hb₁pos.le hlam.le)
          exact le_trans (sub_le_self _ hrN) (div_le_div_of_nonneg_right hrm hmpos.le)
      _ = b₁ / (lambda1 b₁ d₁ * (m : ℝ)) := by ring

/-- Exponential time-integral representation of `h_i(e^{λ₁ u})` (`0 ≤ u`, `1 ≤ i`). -/
theorem sfsPartialIntegral_exp (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {i : ℕ} (hi : 1 ≤ i)
    {u : ℝ} (hu : 0 ≤ u) :
    sfsPartialIntegral b₁ d₁ i (Real.exp (lambda1 b₁ d₁ * u)) =
      (lambda1 b₁ d₁) ^ 2 / b₁ *
        ∫ v in (0 : ℝ)..u,
          (1 / (Real.exp (lambda1 b₁ d₁ * v) - d₁ / b₁) ^ 2) *
            ((Real.exp (lambda1 b₁ d₁ * v) - 1) /
              (Real.exp (lambda1 b₁ d₁ * v) - d₁ / b₁)) ^ (i - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  have hlam : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hdb : d₁ / b₁ < 1 := (div_lt_one hb₁pos).mpr hb₁
  let φ : ℝ → ℝ := fun v ↦
    (Real.exp (lambda1 b₁ d₁ * v) - 1) / (Real.exp (lambda1 b₁ d₁ * v) - d₁ / b₁)
  let φ' : ℝ → ℝ := fun v ↦
    lambda1 b₁ d₁ * (1 - d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * v) /
      (Real.exp (lambda1 b₁ d₁ * v) - d₁ / b₁) ^ 2
  have hderiv : ∀ v ∈ Set.uIcc 0 u, HasDerivAt φ (φ' v) v := by
    intro v hv
    rw [Set.uIcc_of_le hu] at hv
    have he1 : 1 ≤ Real.exp (lambda1 b₁ d₁ * v) := Real.one_le_exp (mul_nonneg hlam.le hv.1)
    have hden_ne : Real.exp (lambda1 b₁ d₁ * v) - d₁ / b₁ ≠ 0 := by linarith
    have hnum : HasDerivAt (fun t ↦ Real.exp (lambda1 b₁ d₁ * t) - 1)
        (lambda1 b₁ d₁ * Real.exp (lambda1 b₁ d₁ * v)) v := by
      simpa [mul_comm] using (((hasDerivAt_id v).const_mul (lambda1 b₁ d₁)).exp).sub_const 1
    have hden : HasDerivAt (fun t ↦ Real.exp (lambda1 b₁ d₁ * t) - d₁ / b₁)
        (lambda1 b₁ d₁ * Real.exp (lambda1 b₁ d₁ * v)) v := by
      simpa [mul_comm] using
        (((hasDerivAt_id v).const_mul (lambda1 b₁ d₁)).exp).sub_const (d₁ / b₁)
    convert hnum.div hden hden_ne using 1
    simp only [φ']
    ring
  have hcont_exp : Continuous (fun v : ℝ ↦ Real.exp (lambda1 b₁ d₁ * v)) := by fun_prop
  have hcont_φ' : ContinuousOn φ' (Set.uIcc 0 u) := by
    rw [Set.uIcc_of_le hu]
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun v hv ↦ ?_
    have he1 : 1 ≤ Real.exp (lambda1 b₁ d₁ * v) := Real.one_le_exp (mul_nonneg hlam.le hv.1)
    exact pow_ne_zero 2 (by linarith)
  have himg : φ '' Set.uIcc 0 u ⊆ Set.Ico 0 1 := by
    rintro y ⟨v, hv, rfl⟩
    rw [Set.uIcc_of_le hu] at hv
    have he1 : 1 ≤ Real.exp (lambda1 b₁ d₁ * v) := Real.one_le_exp (mul_nonneg hlam.le hv.1)
    have hden : 0 < Real.exp (lambda1 b₁ d₁ * v) - d₁ / b₁ := by linarith
    exact ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).mpr (by linarith)⟩
  have hg_cont : ContinuousOn (fun y : ℝ ↦ (1 - y) / (1 - (d₁ / b₁) * y) * y ^ ((m + 1) - 1))
      (φ '' Set.uIcc 0 u) :=
    (continuousOn_sfsShapeIntegrand hd₁ hb₁ (m + 1)).mono (himg.trans Set.Ico_subset_Icc_self)
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_φ' hg_cont
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφu : φ u =
      (Real.exp (lambda1 b₁ d₁ * u) - 1) / (Real.exp (lambda1 b₁ d₁ * u) - d₁ / b₁) := rfl
  rw [hφ0, hφu] at hcomp
  rw [sfsPartialIntegral_apply, ← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [Set.uIcc_of_le hu] at hv
  have he1 : 1 ≤ Real.exp (lambda1 b₁ d₁ * v) := Real.one_le_exp (mul_nonneg hlam.le hv.1)
  have hden_ne : Real.exp (lambda1 b₁ d₁ * v) - d₁ / b₁ ≠ 0 := by linarith
  have h1y : 1 - φ v = (1 - d₁ / b₁) / (Real.exp (lambda1 b₁ d₁ * v) - d₁ / b₁) := by
    simp only [φ]
    rw [one_sub_div hden_ne]
    ring
  have hden_y : 1 - (d₁ / b₁) * φ v =
      (1 - d₁ / b₁) * Real.exp (lambda1 b₁ d₁ * v) /
        (Real.exp (lambda1 b₁ d₁ * v) - d₁ / b₁) := by
    simp only [φ]
    rw [mul_div_assoc', one_sub_div hden_ne]
    ring
  have h1db : 1 - d₁ / b₁ = lambda1 b₁ d₁ / b₁ := by
    rw [lambda1_apply]
    field_simp
  have h1db_ne : 1 - d₁ / b₁ ≠ 0 := by linarith
  have hφ_eq : φ v =
      b₁ * (Real.exp (lambda1 b₁ d₁ * v) - 1) /
        (b₁ * Real.exp (lambda1 b₁ d₁ * v) - d₁) := by
    simp only [φ]
    field_simp [hb₁pos.ne', hden_ne]
  dsimp only [Function.comp_def]
  rw [h1y, hden_y, hφ_eq]
  simp only [φ']
  have hexp_ne : Real.exp (lambda1 b₁ d₁ * v) ≠ 0 := (Real.exp_pos _).ne'
  rw [h1db]
  field_simp [hden_ne, hb₁pos.ne', hlam.ne', hexp_ne]

/-- Convergence `h_i(x) → I(i)` as `x → ∞` for `0 ≤ d₁ < b₁` and all `i`. -/
theorem tendsto_sfsPartialIntegral (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (i : ℕ) :
    Tendsto (fun x : ℝ ↦ sfsPartialIntegral b₁ d₁ i x) atTop
      (nhds (sfsShapeIntegral b₁ d₁ i)) := by
  have hcont_prim : ContinuousOn
      (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1))
      (Set.Icc 0 1) := by
    have hint_uIcc : IntegrableOn
        (fun y : ℝ ↦ (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact (continuousOn_sfsShapeIntegrand hd₁ hb₁ i).integrableOn_Icc
    simpa [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval hint_uIcc
  have hlim_end : Tendsto (fun x : ℝ ↦ (x - 1) / (x - d₁ / b₁)) atTop (nhds 1) := by
    have hrew : (fun x : ℝ ↦ (1 - 1 / x) / (1 - (d₁ / b₁) / x)) =ᶠ[atTop]
        fun x : ℝ ↦ (x - 1) / (x - d₁ / b₁) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    refine Tendsto.congr' hrew ?_
    have hinv : Tendsto (fun x : ℝ ↦ 1 / x) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
    have hdb_inv : Tendsto (fun x : ℝ ↦ (d₁ / b₁) / x) atTop (nhds 0) :=
      (tendsto_const_nhds (x := d₁ / b₁)).div_atTop tendsto_id
    have hq : Tendsto (fun x : ℝ ↦ (1 - 1 / x) / (1 - (d₁ / b₁) / x)) atTop
        (nhds ((1 - 0) / (1 - 0))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hdb_inv) (by norm_num)
    simpa using hq
  have hmem : ∀ᶠ x : ℝ in atTop, (x - 1) / (x - d₁ / b₁) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hend := partialEndpoint_mem_Ico hd₁ hb₁ hx
    exact ⟨hend.1, hend.2.le⟩
  have hwithin : Tendsto (fun x : ℝ ↦ (x - 1) / (x - d₁ / b₁)) atTop
      (nhdsWithin 1 (Set.Icc 0 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_end hmem
  have h1 : Tendsto (fun x : ℝ ↦ sfsPartialIntegral b₁ d₁ i x) atTop
      (nhds (∫ y in (0 : ℝ)..1, (1 - y) / (1 - (d₁ / b₁) * y) * y ^ (i - 1))) :=
    (hcont_prim.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.comp hwithin
  simpa [sfsShapeIntegral_apply] using h1

/-- Bounds `0 ≤ κ_i(x) ≤ 1` on `[0, 1]` for `0 ≤ d₁ < b₁` and `i ≥ 1`. -/
theorem bdTransitionKernel_bounds (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) {i : ℕ} (hi : 1 ≤ i)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ bdTransitionKernel b₁ d₁ i x ∧ bdTransitionKernel b₁ d₁ i x ≤ 1 := by
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  have hlam : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hden := sfsShapeIntegrand_denom_pos hd₁ hb₁ hx.2
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hden0 : 0 ≤ 1 - (d₁ / b₁) * x := hden.2.le
  rw [bdTransitionKernel_apply]
  refine ⟨by positivity, ?_⟩
  have hratio : (1 - x) / (1 - (d₁ / b₁) * x) ≤ 1 := by
    rw [div_le_one hden.2]
    have hdb1 : d₁ / b₁ ≤ 1 := (div_le_one hb₁pos).mpr hb₁.le
    have hdx : (d₁ / b₁) * x ≤ x := by nlinarith
    linarith
  have hfac1 : (lambda1 b₁ d₁ / b₁) * x / (1 - (d₁ / b₁) * x) ≤ 1 := by
    rw [div_le_one hden.2]
    rw [lambda1_apply, sub_div, div_self hb₁pos.ne']
    nlinarith [div_nonneg hd₁ hb₁pos.le]
  have hfac2 : (lambda1 b₁ d₁ / b₁) / (1 - (d₁ / b₁) * x) ≤ 1 :=
    (div_le_one hden.2).mpr hden.1
  have hpow : ((1 - x) / (1 - (d₁ / b₁) * x)) ^ (i - 1) ≤ 1 :=
    pow_le_one₀ (div_nonneg hx1 hden.2.le) hratio
  have hid :
      (lambda1 b₁ d₁) ^ 2 / b₁ ^ 2 * (x * (1 - x) ^ (i - 1) / (1 - (d₁ / b₁) * x) ^ (i + 1)) =
        ((lambda1 b₁ d₁ / b₁) / (1 - (d₁ / b₁) * x)) *
          ((lambda1 b₁ d₁ / b₁) * x / (1 - (d₁ / b₁) * x)) *
          ((1 - x) / (1 - (d₁ / b₁) * x)) ^ (i - 1) := by
    have he : i + 1 = 2 + (i - 1) := by omega
    rw [he, pow_add (1 - (d₁ / b₁) * x) 2 (i - 1), div_pow]
    field_simp [hb₁pos.ne', hden.2.ne']
  rw [hid]
  have hf1 : 0 ≤ (lambda1 b₁ d₁ / b₁) * x / (1 - (d₁ / b₁) * x) := by positivity
  have hf2 : 0 ≤ (lambda1 b₁ d₁ / b₁) / (1 - (d₁ / b₁) * x) := by positivity
  have hp0 : 0 ≤ ((1 - x) / (1 - (d₁ / b₁) * x)) ^ (i - 1) := by positivity
  have h12 : ((lambda1 b₁ d₁ / b₁) / (1 - (d₁ / b₁) * x)) *
      ((lambda1 b₁ d₁ / b₁) * x / (1 - (d₁ / b₁) * x)) ≤ 1 := by
    nlinarith
  calc
    ((lambda1 b₁ d₁ / b₁) / (1 - (d₁ / b₁) * x)) *
        ((lambda1 b₁ d₁ / b₁) * x / (1 - (d₁ / b₁) * x)) *
        ((1 - x) / (1 - (d₁ / b₁) * x)) ^ (i - 1)
      ≤ 1 * 1 := mul_le_mul h12 hpow hp0 zero_le_one
    _ = 1 := one_mul 1

/-- Geometric tail sum identity for `bdTransitionKernel` on `(0, 1)`. -/
theorem tsum_bdTransitionKernel_tail (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (m : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    ∑' i : ℕ, (if m + 1 ≤ i then bdTransitionKernel b₁ d₁ i x else 0) =
      (lambda1 b₁ d₁ / b₁) * (1 / (1 - (d₁ / b₁) * x)) *
        ((1 - x) / (1 - (d₁ / b₁) * x)) ^ m := by
  have hb₁pos : 0 < b₁ := lt_of_le_of_lt hd₁ hb₁
  have hlam : 0 < lambda1 b₁ d₁ := lambda1_pos hb₁
  have hden := (sfsShapeIntegrand_denom_pos hd₁ hb₁ hx.2.le).2
  set q := (1 - x) / (1 - (d₁ / b₁) * x)
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx.2.le) hden.le
  have hq1 : q < 1 := by
    rw [div_lt_one hden]
    have hdx : (d₁ / b₁) * x < x := mul_lt_of_lt_one_left hx.1 ((div_lt_one hb₁pos).mpr hb₁)
    linarith
  have h1q : 1 - q = (lambda1 b₁ d₁ / b₁) * x / (1 - (d₁ / b₁) * x) := by
    simp only [q, lambda1_apply]
    rw [one_sub_div hden.ne']
    field_simp [hden.ne', hb₁pos.ne']
    ring
  let c := (lambda1 b₁ d₁ / b₁) ^ 2 * x / (1 - (d₁ / b₁) * x) ^ 2
  have hgeom : HasSum (fun k : ℕ ↦ c * (q ^ m * q ^ k)) (c * q ^ m * (1 - q)⁻¹) := by
    have hg := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (c * q ^ m)
    refine hg.congr_fun fun k ↦ ?_
    ring
  have hval : c * q ^ m * (1 - q)⁻¹ =
      (lambda1 b₁ d₁ / b₁) * (1 / (1 - (d₁ / b₁) * x)) * q ^ m := by
    rw [h1q]
    simp only [c]
    have hxne : x ≠ 0 := hx.1.ne'
    have hlamne : lambda1 b₁ d₁ ≠ 0 := hlam.ne'
    field_simp [hden.ne', hb₁pos.ne', hxne, hlamne]
  rw [hval] at hgeom
  let f : ℕ → ℝ := fun i ↦ if m + 1 ≤ i then bdTransitionKernel b₁ d₁ i x else 0
  have hshift : HasSum (fun k : ℕ ↦ f (k + (m + 1)))
      ((lambda1 b₁ d₁ / b₁) * (1 / (1 - (d₁ / b₁) * x)) * q ^ m) := by
    refine hgeom.congr_fun fun k ↦ ?_
    simp only [f, Nat.le_add_left, ↓reduceIte, bdTransitionKernel_apply]
    have hk1 : k + (m + 1) - 1 = m + k := by omega
    have hk2 : k + (m + 1) + 1 = 2 + (m + k) := by omega
    rw [hk1, hk2, pow_add (1 - (d₁ / b₁) * x) 2 (m + k), ← pow_add q m k]
    simp only [c, q, div_eq_mul_inv, mul_pow, inv_pow, mul_inv]
    ring
  have hzero : ∑ i ∈ Finset.range (m + 1), f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have him : ¬ (m + 1 ≤ i) := by
        rw [Finset.mem_range] at hi
        omega
      dsimp only [f]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h him
  have hhas : HasSum f ((lambda1 b₁ d₁ / b₁) * (1 / (1 - (d₁ / b₁) * x)) * q ^ m) := by
    rw [← hasSum_nat_add_iff' (m + 1), hzero, sub_zero]
    exact hshift
  exact hhas.tsum_eq

end SmallFamilyKernels

end Papers.arxiv_2303_04069
