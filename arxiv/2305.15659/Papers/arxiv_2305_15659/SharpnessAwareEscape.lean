module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v1),
   https://arxiv.org/abs/2305.15659v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_15659.AuxiliaryGeometry
public import Papers.arxiv_2305_15659.Defs
public import Papers.arxiv_2305_15659.MarkovTelescope
public import Papers.arxiv_2305_15659.SharpnessAwareStep
public import Papers.arxiv_2305_15659.TaylorCalculus
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2305_15659.RandomlySmoothedStep
import TauCeti.Analysis.Calculus.Gradient

/-!
# Expected Trace Descent and GD Refinement for Sharpness-Aware Perturbation

This module proves the one-step expected trace descent (`sam_trace_descent_formal`,
`sam_trace_descent`, `sam_trace_descent_small`) and deterministic Stage 2 gradient-descent
refinement (`sam_gd_refinement`) for the Sharpness-Aware Perturbation algorithm (`Algorithm 2`).

## Main declarations

- `Papers.arxiv_2305_15659.samNu`: dimension-dependent perturbation exponent parameter
  `ν = min d (ε ^ (-1 / 3))`.
- `Papers.arxiv_2305_15659.samL0` and `Papers.arxiv_2305_15659.samCEta`: uniform sample
  smoothness and step-size denominator constants for Sharpness-Aware Perturbation.
- `Papers.arxiv_2305_15659.sam_trace_descent_formal`,
  `Papers.arxiv_2305_15659.sam_trace_descent`, and
  `Papers.arxiv_2305_15659.sam_trace_descent_small`: one-step expected trace change bounds with
  the improved dimension factor `d ν³`.
- `Papers.arxiv_2305_15659.sam_gd_refinement`: Stage 2 gradient descent refinement from an
  `(O(√ε), √ε / 2)`-flat minimum to an `(ε, √ε)`-flat minimum in `O(ε⁻¹ log (1 / ε))` steps.

## Source correspondence

- Expected one-step trace descent:
  `main_ICML.tex` (Section 4.2, lines 683--697, Appendix C,
  lines 1070--1083, and Appendix D.7, lines 1376--1407, `arXiv:2305.15659v1`).
- Stage 2 GD refinement:
  `main_ICML.tex` (Appendix C, lines 1109--1126, `arXiv:2305.15659v1`).

## Formalization Notes

- In `Appendix C` (`\label{pf:thm:SAM}`, line 1122 of `main_ICML.tex`), the algebraic product
  `O(ε³ · ε⁻¹ log(1 / ε))` is simplified as `O(ε⁻² log(1 / ε))` rather than `O(ε² log(1 / ε))`;
  `sam_gd_refinement` establishes the corrected `O(ε²)` bound and
  `sam_gd_exponent_counterexample` certifies the exponent sign error.
-/

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section ParameterBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Dimension-capped perturbation scaling factor `ν = min d (ε ^ (-1 / 3))` from `Theorem 2`. -/
@[expose] def samNu (d : ℕ) (ε : ℝ) : ℝ :=
  min (d : ℝ) (ε ^ (-1 / 3 : ℝ))

/-- Unfolding lemma for `samNu`. -/
theorem samNu_def (d : ℕ) (ε : ℝ) : samNu d ε = min (d : ℝ) (ε ^ (-1 / 3 : ℝ)) :=
  rfl

/-- Positivity of `samNu d ε` when `0 < d` and `0 < ε`. -/
theorem samNu_pos {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) : 0 < samNu d ε :=
  lt_min (Nat.cast_pos.mpr hd) (Real.rpow_pos_of_pos hε _)

private lemma samNu_rpow_three_halves_mul_le {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    samNu d ε ^ (3 / 2 : ℝ) * ε ≤ Real.sqrt ε := by
  have h1 : samNu d ε ^ (3 / 2 : ℝ) ≤ (ε ^ (-1 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (samNu_pos hd hε).le (min_le_right _ _) (by norm_num)
  have h2 : (ε ^ (-1 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ε ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_mul hε.le]; congr 1; norm_num
  have h3 : ε ^ (-1 / 2 : ℝ) * ε = Real.sqrt ε := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by norm_num,
      Real.rpow_add hε, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right (h1.trans_eq h2) hε.le).trans_eq h3

private lemma samNu_mul_sqrt_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    samNu d ε * Real.sqrt ε ≤ ε ^ (1 / 6 : ℝ) := by
  have h1 : samNu d ε * Real.sqrt ε ≤ ε ^ (-1 / 3 : ℝ) * ε ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg ε)
  exact h1.trans_eq (by rw [← Real.rpow_add hε]; congr 1; norm_num)

private lemma samNu_mul_eps_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    samNu d ε * ε ≤ ε ^ (2 / 3 : ℝ) := by
  have h1 : samNu d ε * ε ≤ ε ^ (-1 / 3 : ℝ) * ε ^ (1 : ℝ) := by
    rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le
  exact h1.trans_eq (by rw [← Real.rpow_add hε]; congr 1; norm_num)

/-- Complexity rewrite `1 / (d * ν³ * ε³) = d⁻¹ * ε⁻² * max 1 (1 / (d³ * ε))` for
`ν = min d (ε ^ (-1 / 3))`. -/
theorem one_div_finrank_mul_samNu_cube_mul_eps_cube {d : ℕ} {ε : ℝ}
    (hd : 0 < d) (hε : 0 < ε) :
    1 / ((d : ℝ) * samNu d ε ^ 3 * ε ^ 3) =
      (d : ℝ)⁻¹ * ε ^ (-2 : ℝ) * max 1 (1 / ((d : ℝ) ^ 3 * ε)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have he3 : (ε ^ (-1 / 3 : ℝ)) ^ 3 = ε⁻¹ := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hε.le,
      show (-1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hν_cube : samNu d ε ^ 3 = min ((d : ℝ) ^ 3) ε⁻¹ := by
    dsimp only [samNu]
    rcases le_total (d : ℝ) (ε ^ (-1 / 3 : ℝ)) with h | h
    · rw [min_eq_left h, min_eq_left ((pow_le_pow_left₀ hd_pos.le h 3).trans_eq he3)]
    · rw [min_eq_right h, he3, min_eq_right
        (he3.symm.le.trans (pow_le_pow_left₀ (Real.rpow_pos_of_pos hε _).le h 3))]
  have hε_m2 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
    rw [Real.rpow_neg hε.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases le_total ((d : ℝ) ^ 3) ε⁻¹ with h | h
  · have hmax : 1 ≤ 1 / ((d : ℝ) ^ 3 * ε) := (one_le_div (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right h hε.le).trans_eq (inv_mul_cancel₀ hε.ne'))
    rw [hν_cube, min_eq_left h, max_eq_right hmax, hε_m2]; field_simp [hd_pos.ne', hε.ne']
  · have hmax : 1 / ((d : ℝ) ^ 3 * ε) ≤ 1 := (div_le_one (by positivity)).mpr
      ((inv_mul_cancel₀ hε.ne').symm.trans_le (mul_le_mul_of_nonneg_right h hε.le))
    rw [hν_cube, min_eq_right h, max_eq_left hmax, hε_m2]; field_simp [hd_pos.ne', hε.ne']

/-- Uniform higher-derivative smoothness constant `L₀` across `f` and all sample losses `fᵢ`. -/
@[expose] def samL0 {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hn : 0 < n) (sb : SmoothnessBounds f Φ XStar ζ)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) : ℝ :=
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  max (sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f)
    (Finset.univ.sup' hne fun i ↦
      sb.bound_d2Phi * (ssb.sampleBounds i).bound_d3f +
        sb.bound_dPhi * (ssb.sampleBounds i).bound_d4f)

/-- Unfolding lemma for `samL0`. -/
theorem samL0_def {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hn : 0 < n) (sb : SmoothnessBounds f Φ XStar ζ)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) :
    samL0 hn sb ssb =
      max (sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f)
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦
          sb.bound_d2Phi * (ssb.sampleBounds i).bound_d3f +
            sb.bound_dPhi * (ssb.sampleBounds i).bound_d4f) :=
  rfl

private def samL2 {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hn : 0 < n) (sb : SmoothnessBounds f Φ XStar ζ)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦
    sb.bound_dPhi * (ssb.sampleBounds i).bound_d3f

/-- Step-size denominator constant `c_η ≥ 512` ensuring all error terms in the SAM expected
trace descent inequality are dominated at threshold `√ε / 2` and `√ε`. -/
@[expose] def samCEta {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hn : 0 < n) (α : ℝ) (sb : SmoothnessBounds f Φ XStar ζ)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) : ℝ :=
  let L0 := samL0 hn sb ssb
  let L2 := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦
    sb.bound_dPhi * (ssb.sampleBounds i).bound_d3f
  let M_du := max (ssb.bound_du * L2) ((1 / 2) * L0)
  max 512 ((3 * M_du * sb.beta ^ (3 / 2 : ℝ) / (L0 ^ (3 / 2 : ℝ) * sb.bound_dPhi * α ^ 2)) ^ 2)

/-- Unfolding lemma for `samCEta`. -/
theorem samCEta_def {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hn : 0 < n) (α : ℝ) (sb : SmoothnessBounds f Φ XStar ζ)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) :
    samCEta hn α sb ssb =
      let L0 := samL0 hn sb ssb
      let L2 := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦
        sb.bound_dPhi * (ssb.sampleBounds i).bound_d3f
      let M_du := max (ssb.bound_du * L2) ((1 / 2) * L0)
      max 512
        ((3 * M_du * sb.beta ^ (3 / 2 : ℝ) /
          (L0 ^ (3 / 2 : ℝ) * sb.bound_dPhi * α ^ 2)) ^ 2) :=
  rfl

/-- Explicit smallness bound on `ε ^ (1 / 6)` ensuring all step-size, radius, and neighborhood
conditions for Sharpness-Aware Perturbation hold simultaneously. -/
@[expose] def samSmallSixthBound {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hn : 0 < n) (α : ℝ) (sb : SmoothnessBounds f Φ XStar ζ)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) (c_η : ℝ) : ℝ :=
  let L0 := samL0 hn sb ssb
  let C_η := 1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)
  let C_ρ := 1 / (128 * L0)
  let C_eps0 := (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ
  min 1
    (min (1 / (C_η * sb.beta))
      (min (2 / (C_η * α))
        (min ((ζ / 2) / ((8 * sb.beta / α + 4) * C_ρ))
          (min (1 / ((4 * sb.beta ^ (3 / 2 : ℝ) / α) * Real.sqrt C_η))
            (min (1 / ((12 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2) * Real.sqrt C_η))
              (min (sb.bound_dPhi / (2 * sb.bound_d2Phi * sb.beta * C_η * C_ρ))
                (min (sb.bound_dPhi / (2 * sb.bound_d2Phi * C_η * C_eps0))
                  ((ζ / 2) / (5 * sb.bound_dPhi * sb.beta * C_η * C_ρ)))))))))

/-- Positivity of `samL0`. -/
theorem samL0_pos {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hn : 0 < n) (sb : SmoothnessBounds f Φ XStar ζ)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) :
    0 < samL0 hn sb ssb :=
  lt_of_lt_of_le (add_pos (mul_pos sb.bound_d2Phi_pos sb.bound_d3f_pos)
    (mul_pos sb.bound_dPhi_pos sb.bound_d4f_pos)) (le_max_left _ _)

private lemma samL2_pos {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hn : 0 < n) (sb : SmoothnessBounds f Φ XStar ζ)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) :
    0 < samL2 hn sb ssb :=
  lt_of_lt_of_le (mul_pos sb.bound_dPhi_pos (ssb.sampleBounds ⟨0, hn⟩).bound_d3f_pos)
    (Finset.le_sup' (f := fun i ↦ sb.bound_dPhi * (ssb.sampleBounds i).bound_d3f)
      (Finset.mem_univ ⟨0, hn⟩))

/-- Lower bound `512 ≤ samCEta hn α sb ssb`. -/
theorem samCEta_ge {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ : ℝ}
    (hn : 0 < n) (α : ℝ) (sb : SmoothnessBounds f Φ XStar ζ)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) :
    512 ≤ samCEta hn α sb ssb :=
  le_max_left _ _

/-- Positivity of `samSmallSixthBound`. -/
theorem samSmallSixthBound_pos {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ}
    {ell : ℝ → ℝ → ℝ} {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (hn : 0 < n)
    (sb : SmoothnessBounds f Φ XStar ζ) (ssb : SampleSmoothnessBounds n p y ell fi sb)
    {c_η : ℝ} (hc_η : 512 ≤ c_η) :
    0 < samSmallSixthBound hn α sb ssb c_η := by
  have hα := hnb.alpha_pos; have hζ := hnb.zeta_pos; have hβ := sb.beta_pos
  have hdPhi := sb.bound_dPhi_pos; have hd2Phi := sb.bound_d2Phi_pos
  have hL0 := samL0_pos hn sb ssb; have hc : 0 < c_η := by linarith
  have hβ32 : 0 < sb.beta ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hβ _
  have hβ52 : 0 < sb.beta ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hβ _
  dsimp only [samSmallSixthBound]; positivity

/-- Parameter regime consequences whenever `0 < ε ≤ (samSmallSixthBound hn α sb ssb c_η) ^ 6`
and `δ ∈ (0, 1)`. -/
theorem sam_params_regimes_of_le_sixthBound
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (hn : 0 < n)
    (sb : SmoothnessBounds f Φ XStar ζ) (ssb : SampleSmoothnessBounds n p y ell fi sb)
    {d : ℕ} (hd : 0 < d) {c_η ε δ : ℝ} (hc_η : 512 ≤ c_η)
    (hε_pos : 0 < ε) (hε_le : ε ≤ (samSmallSixthBound hn α sb ssb c_η) ^ 6)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) :
    let L0 := samL0 hn sb ssb
    let ν := samNu d ε
    let η := (1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)) * ν * δ * ε
    let ρ := (1 / (128 * L0)) * ν * δ * Real.sqrt ε
    let eps0 := (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ
    0 < η ∧ η ≤ 1 / sb.beta ∧ η ≤ 2 / α ∧ 0 < ρ ∧ 0 < eps0 ∧
    (4 * sb.beta ^ (3 / 2 : ℝ) / α) * Real.sqrt η ≤ 1 ∧
    4 * ρ < ζ ∧ eps0 ≤ 2 * sb.beta * ρ ∧ (1 / α) * eps0 ≤ (1 / 3) * ρ ∧
    2 * sb.bound_d2Phi * sb.beta * η * ρ ≤ sb.bound_dPhi ∧
    sb.bound_d2Phi * η * eps0 ≤ (1 / 2) * sb.bound_dPhi ∧
    5 * sb.bound_dPhi * sb.beta * η * ρ < ζ := by
  intro L0 ν η ρ eps0
  have hα := hnb.alpha_pos; have hζ := hnb.zeta_pos; have hβ := sb.beta_pos
  have hdPhi := sb.bound_dPhi_pos; have hd2Phi := sb.bound_d2Phi_pos
  have hL0 := samL0_pos hn sb ssb; have hc : 0 < c_η := by linarith only [hc_η]
  set C_η : ℝ := 1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)
  set C_ρ : ℝ := 1 / (128 * L0)
  set C_eps0 : ℝ := (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt C_η * C_ρ
  have hCη_pos : 0 < C_η := one_div_pos.mpr (by positivity)
  have hCρ_pos : 0 < C_ρ := one_div_pos.mpr (by positivity)
  have hβ32 : 0 < sb.beta ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hβ _
  have hβ52 : 0 < sb.beta ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hβ _
  set s : ℝ := ε ^ (1 / 6 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hε_pos _
  have hs_le_B : s ≤ samSmallSixthBound hn α sb ssb c_η := by
    have hr : ∀ x : ℝ, 0 ≤ x → (x ^ 6) ^ (1 / 6 : ℝ) = x := fun x hx ↦ by
      rw [← Real.rpow_natCast x 6, ← Real.rpow_mul hx, show (6 : ℕ) * (1 / 6 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    have hs6 : s ^ 6 = ε := by
      dsimp [s]; rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hε_pos.le]; norm_num
    have hpow := Real.rpow_le_rpow (pow_nonneg hs_pos.le 6) (hs6.symm ▸ hε_le)
      (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rwa [hr s hs_pos.le, hr _ (samSmallSixthBound_pos hnb hn sb ssb hc_η).le] at hpow
  simp only [samSmallSixthBound, le_min_iff] at hs_le_B
  rcases hs_le_B with ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9⟩
  have hν_pos : 0 < ν := samNu_pos hd hε_pos
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have heps0_pos : 0 < eps0 := by dsimp [eps0]; positivity
  have hs4_eq : s ^ 4 = ε ^ (2 / 3 : ℝ) := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le]; congr 1; norm_num
  have hs_sq_le : s ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hs_pos.le hB1 2
  have hη_le_Cs2 : η ≤ C_η * s ^ 2 := by
    have h1 : ν * δ * ε ≤ s ^ 2 :=
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_lt.le hν_pos.le)
          hε_pos.le).trans_eq (by ring)).trans
        ((samNu_mul_eps_le (d := d) hε_pos).trans
          (by rw [← hs4_eq]; linarith only [mul_le_mul_of_nonneg_right hs_sq_le (sq_nonneg s)]))
    exact (mul_le_mul_of_nonneg_left h1 hCη_pos.le).trans_eq' (by dsimp [η]; ring)
  have hss_le_s : s * s ≤ s := (mul_le_mul_of_nonneg_right hB1 hs_pos.le).trans_eq (one_mul s)
  have hη_le_Cs : η ≤ C_η * s := hη_le_Cs2.trans
    ((mul_le_mul_of_nonneg_left hss_le_s hCη_pos.le).trans_eq' (by ring))
  have hρ_lt_Cs : ρ < C_ρ * s := by
    have h1 : ν * δ * Real.sqrt ε < ν * Real.sqrt ε := by
      have : 0 < ν * Real.sqrt ε := mul_pos hν_pos (Real.sqrt_pos.mpr hε_pos); nlinarith
    exact (mul_lt_mul_of_pos_left (h1.trans_le (samNu_mul_sqrt_le hε_pos)) hCρ_pos).trans_eq'
      (by dsimp [ρ]; ring)
  have hsqrt_η_le : Real.sqrt η ≤ Real.sqrt C_η * s :=
    (Real.sqrt_le_sqrt hη_le_Cs2).trans_eq
      ((Real.sqrt_mul hCη_pos.le _).trans (by rw [Real.sqrt_sq hs_pos.le]))
  have hη_beta : η ≤ 1 / sb.beta := (le_div_iff₀' hβ).mpr
    (by linarith only [mul_le_mul_of_nonneg_left hη_le_Cs hβ.le,
      (le_div_iff₀ (mul_pos hCη_pos hβ)).mp hB2])
  have hη_alpha : η ≤ 2 / α := (le_div_iff₀' hα).mpr
    (by linarith only [mul_le_mul_of_nonneg_left hη_le_Cs hα.le,
      (le_div_iff₀ (mul_pos hCη_pos hα)).mp hB3])
  have hη_rho : (4 * sb.beta ^ (3 / 2 : ℝ) / α) * Real.sqrt η ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity :
      0 < (4 * sb.beta ^ (3 / 2 : ℝ) / α) * Real.sqrt C_η)).mp hB5,
      mul_le_mul_of_nonneg_left hsqrt_η_le (by positivity : 0 ≤ 4 * sb.beta ^ (3 / 2 : ℝ) / α)]
  have h12_bound : (12 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2) * Real.sqrt η ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity :
      0 < (12 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2) * Real.sqrt C_η)).mp hB6,
      mul_le_mul_of_nonneg_left hsqrt_η_le (by positivity : 0 ≤ 12 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2)]
  have heps0_ρ3 : (1 / α) * eps0 ≤ (1 / 3) * ρ := by
    calc (1 / α) * eps0 = (1 / 3) * (((12 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2) * Real.sqrt η) * ρ) :=
        by dsimp [eps0]; ring
      _ ≤ (1 / 3) * (1 * ρ) := by gcongr
      _ = (1 / 3) * ρ := by ring
  have heps0_2βρ : eps0 ≤ 2 * sb.beta * ρ := by
    have h52 : sb.beta ^ (5 / 2 : ℝ) = sb.beta ^ (3 / 2 : ℝ) * sb.beta := by
      rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hβ, Real.rpow_one]
    have h1 : ((4 * sb.beta ^ (3 / 2 : ℝ) / α) * Real.sqrt η) * (sb.beta * ρ) ≤ 1 * (sb.beta * ρ) :=
      mul_le_mul_of_nonneg_right hη_rho (by positivity)
    have heps0_fac : eps0 = ((4 * sb.beta ^ (3 / 2 : ℝ) / α) * Real.sqrt η) * (sb.beta * ρ) := by
      dsimp only [eps0]; rw [h52]; ring
    linarith only [h1, mul_pos hβ hρ_pos, heps0_fac]
  have h4ρ_lt : 4 * ρ < ζ := by
    have hm : (8 * sb.beta / α + 4) * (C_ρ * s) ≤ ζ / 2 :=
      (by ring : (8 * sb.beta / α + 4) * (C_ρ * s) =
        s * ((8 * sb.beta / α + 4) * C_ρ)).trans_le
          ((le_div_iff₀ (by positivity : 0 < (8 * sb.beta / α + 4) * C_ρ)).mp hB4)
    have hlt := mul_lt_mul_of_pos_left hρ_lt_Cs (by positivity : 0 < 8 * sb.beta / α + 4)
    have h4_eq : (8 * sb.beta / α + 4) * ρ = (8 * sb.beta / α) * ρ + 4 * ρ := by ring
    linarith only [hm, hlt, h4_eq, hζ, (by positivity : 0 ≤ (8 * sb.beta / α) * ρ)]
  have hηρ_le : η * ρ ≤ C_η * C_ρ * s := by
    linarith only [mul_le_mul hη_le_Cs hρ_lt_Cs.le hρ_pos.le (by positivity),
      mul_le_mul_of_nonneg_left hss_le_s (by positivity : 0 ≤ C_η * C_ρ)]
  have hηρ_dPhi : 2 * sb.bound_d2Phi * sb.beta * η * ρ ≤ sb.bound_dPhi := by
    have hbd :=
      (le_div_iff₀ (by positivity : 0 < 2 * sb.bound_d2Phi * sb.beta * C_η * C_ρ)).mp hB7
    linarith only [hbd,
      mul_le_mul_of_nonneg_left hηρ_le (by positivity : 0 ≤ 2 * sb.bound_d2Phi * sb.beta)]
  have hηeps0_dPhi : sb.bound_d2Phi * η * eps0 ≤ (1 / 2) * sb.bound_dPhi := by
    have heps0_le : eps0 ≤ C_eps0 * s := by
      have h1 : Real.sqrt η * ρ ≤ Real.sqrt C_η * C_ρ * s := by
        linarith only [mul_le_mul hsqrt_η_le hρ_lt_Cs.le hρ_pos.le (by positivity),
          mul_le_mul_of_nonneg_left hss_le_s (by positivity : 0 ≤ Real.sqrt C_η * C_ρ)]
      exact ((mul_le_mul_of_nonneg_left h1
        (by positivity : 0 ≤ 4 * sb.beta ^ (5 / 2 : ℝ) / α)).trans_eq'
          (by dsimp [eps0]; ring)).trans_eq (by dsimp [C_eps0]; ring)
    have h1 : η * eps0 ≤ C_η * C_eps0 * s := by
      linarith only [mul_le_mul hη_le_Cs heps0_le heps0_pos.le (by positivity),
        mul_le_mul_of_nonneg_left hss_le_s (by positivity : 0 ≤ C_η * C_eps0)]
    have hm : 2 * sb.bound_d2Phi * (C_η * C_eps0 * s) ≤ sb.bound_dPhi :=
      (by ring : 2 * sb.bound_d2Phi * (C_η * C_eps0 * s) =
        s * (2 * sb.bound_d2Phi * C_η * C_eps0)).trans_le
          ((le_div_iff₀ (by positivity : 0 < 2 * sb.bound_d2Phi * C_η * C_eps0)).mp hB8)
    linarith only [hm, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * sb.bound_d2Phi)]
  have hPhi_step_lt : 5 * sb.bound_dPhi * sb.beta * η * ρ < ζ := by
    have hm : 5 * sb.bound_dPhi * sb.beta * (C_η * C_ρ * s) ≤ ζ / 2 :=
      (by ring : 5 * sb.bound_dPhi * sb.beta * (C_η * C_ρ * s) =
        s * (5 * sb.bound_dPhi * sb.beta * C_η * C_ρ)).trans_le
          ((le_div_iff₀ (by positivity : 0 < 5 * sb.bound_dPhi * sb.beta * C_η * C_ρ)).mp hB9)
    have hmul := (mul_le_mul_of_nonneg_left hηρ_le
      (by positivity : 0 ≤ 5 * sb.bound_dPhi * sb.beta)).trans hm
    have h_eq : 5 * sb.bound_dPhi * sb.beta * η * ρ =
        5 * sb.bound_dPhi * sb.beta * (η * ρ) := by ring
    linarith only [h_eq, hmul, hζ]
  exact ⟨hη_pos, hη_beta, hη_alpha, hρ_pos, heps0_pos, hη_rho, h4ρ_lt, heps0_2βρ, heps0_ρ3,
    hηρ_dPhi, hηeps0_dPhi, hPhi_step_lt⟩

end ParameterBounds

section TraceDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma closedBall_subset_thickening_of_dist
    {XStar : Set E} {ζ ρ : ℝ} {x c : E} (hc : c ∈ XStar) (hdist : ‖x - c‖ + ρ < ζ) :
    Metric.closedBall x ρ ⊆ Metric.thickening ζ XStar := fun z hz ↦ by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  refine Metric.ball_subset_thickening hc ζ ?_
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖z - c‖ = ‖(z - x) + (x - c)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖z - x‖ + ‖x - c‖ := norm_add_le _ _
    _ < ζ := by linarith

private lemma sam_step_pointwise_trace_upper
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (sb : SmoothnessBounds f Φ XStar ζ)
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    (ssb : SampleSmoothnessBounds n p y ell fi sb)
    {η η' ρ eps0 : ℝ} {x : E} (hx : x ∈ Metric.thickening ζ XStar)
    (hη_pos : 0 < η) (hη_beta : η ≤ 1 / sb.beta) (hρ_pos : 0 < ρ) (heps0_pos : 0 < eps0)
    (hgrad : ‖gradient f x‖ ≤ eps0) (h4ρ_lt : 4 * ρ < ζ) (heps0_2βρ : eps0 ≤ 2 * sb.beta * ρ)
    (hdist_ρ3 : ‖x - Φ x‖ ≤ (1 / 3) * ρ)
    (hηρ_dPhi : 2 * sb.bound_d2Phi * sb.beta * η * ρ ≤ sb.bound_dPhi)
    (hηeps0_dPhi : sb.bound_d2Phi * η * eps0 ≤ (1 / 2) * sb.bound_dPhi)
    (hPhi_step_lt : 5 * sb.bound_dPhi * sb.beta * η * ρ < ζ)
    {sample : Fin n × ℝ} (hσ : |sample.2| ≤ 1) :
    let L0 := samL0 her.n_pos sb ssb
    let partr := gradient (normalizedHessianTrace f ∘ Φ) (Φ x)
    let xPlus := samStep f fi η η' ρ eps0 x sample
    xPlus ∈ Metric.thickening ζ XStar ∧
    normalizedHessianTrace f (Φ xPlus) - normalizedHessianTrace f (Φ x) ≤
      -η * ⟪partr, fderiv ℝ Φ x (samPerturbDir f fi ρ x sample)⟫ +
        16 * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
  intro L0 partr xPlus
  have hβ := sb.beta_pos; have hdPhi := sb.bound_dPhi_pos; have hd2Phi := sb.bound_d2Phi_pos
  have hL0_f : sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f ≤ L0 := le_max_left _ _
  have hL0_pos : 0 < L0 := samL0_pos her.n_pos sb ssb
  have hxPlus_eq : xPlus = x - η • (gradient f x + samPerturbDir f fi ρ x sample) :=
    samStep_of_le_eq_samPerturbDir hgrad sample
  have hPhi_mem_xStar : Φ x ∈ XStar := hnb.Phi_mem_xStar x hx
  have hPhi_mem_thick : Φ x ∈ Metric.thickening ζ XStar :=
    Metric.self_subset_thickening hnb.zeta_pos XStar hPhi_mem_xStar
  have hball_x : Metric.closedBall x ρ ⊆ Metric.thickening ζ XStar :=
    closedBall_subset_thickening_of_dist hPhi_mem_xStar
      (by linarith only [hdist_ρ3, h4ρ_lt, hρ_pos])
  have hv_norm : ‖samPerturbDir f fi ρ x sample‖ ≤ 2 * sb.beta * ρ := by
    have h1 := norm_samPerturbDir_le (f := f) (ssb.sampleBounds sample.1) hρ_pos.le hσ hball_x
    have hgi_le : ‖gradient (fi sample.1) x‖ ≤ sb.beta * ρ := by
      have hlip := (ssb.sampleBounds sample.1).lipschitz_gradient x hx (Φ x) hPhi_mem_thick
      have hg0 : gradient (fi sample.1) (Φ x) = 0 := by
        have hx' : Φ x ∈ {z : E | ∀ j : Fin n, p j z = y j} := her.xStar_eq ▸ hPhi_mem_xStar
        have hmin : IsLocalMin (fi sample.1) (Φ x) := Filter.Eventually.of_forall fun z ↦ by
          rw [her.fi_eq sample.1 z, her.fi_eq sample.1 (Φ x), hx' sample.1]
          exact her.ell_min (y sample.1) (p sample.1 z)
        apply ext_inner_right ℝ; intro v
        rw [inner_gradient_left, hmin.fderiv_eq_zero, zero_apply, inner_zero_left]
      rw [hg0, sub_zero] at hlip
      exact hlip.trans (mul_le_mul (ssb.beta_sample_le sample.1)
        (by linarith only [hdist_ρ3, hρ_pos]) (norm_nonneg _) hβ.le)
    linarith only [h1, hgi_le, mul_le_mul_of_nonneg_right (ssb.beta_sample_le sample.1) hρ_pos.le]
  have hseg_step :
      segment ℝ x (x - η • (gradient f x + samPerturbDir f fi ρ x sample)) ⊆
        Metric.thickening ζ XStar := by
    have hx_lt : ‖x - Φ x‖ < ζ := by linarith only [hdist_ρ3, h4ρ_lt, hρ_pos]
    have hxPlus_lt : ‖x - η • (gradient f x + samPerturbDir f fi ρ x sample) - Φ x‖ < ζ := by
      have hsplit : x - η • (gradient f x + samPerturbDir f fi ρ x sample) - Φ x =
          (x - Φ x) - η • gradient f x - η • samPerturbDir f fi ρ x sample := by rw [smul_add]; abel
      have hn1 := norm_sub_le (x - Φ x - η • gradient f x) (η • samPerturbDir f fi ρ x sample)
      have hn2 := norm_sub_le (x - Φ x) (η • gradient f x)
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le] at hn1 hn2
      have hβη : sb.beta * η ≤ 1 := (le_div_iff₀' hβ).mp hη_beta
      have h2 : η * ‖gradient f x‖ ≤ (sb.beta * η) * ((1 / 3) * ρ) :=
        (mul_le_mul_of_nonneg_left ((local_pl_and_lipschitz_bounds hnb sb hx).2.2.2.1.trans
          (mul_le_mul_of_nonneg_left hdist_ρ3 hβ.le)) hη_pos.le).trans_eq (by ring)
      have h2' : η * ‖gradient f x‖ ≤ (1 / 3) * ρ := by
        calc η * ‖gradient f x‖ ≤ (sb.beta * η) * ((1 / 3) * ρ) := h2
          _ ≤ 1 * ((1 / 3) * ρ) := mul_le_mul_of_nonneg_right hβη (by positivity)
          _ = (1 / 3) * ρ := one_mul _
      have h3' : η * ‖samPerturbDir f fi ρ x sample‖ ≤ 2 * ρ := by
        calc η * ‖samPerturbDir f fi ρ x sample‖ ≤ 2 * ((sb.beta * η) * ρ) :=
              (mul_le_mul_of_nonneg_left hv_norm hη_pos.le).trans_eq (by ring)
          _ ≤ 2 * (1 * ρ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβη hρ_pos.le) zero_le_two
          _ = 2 * ρ := by ring
      rw [hsplit]
      linarith only [hn1, hn2, h2', h3', hdist_ρ3, h4ρ_lt, hρ_pos]
    exact segment_subset_thickening_of_ball_Phi hnb hx hx_lt hxPlus_lt
  have hxPlus_mem : xPlus ∈ Metric.thickening ζ XStar := by
    rw [hxPlus_eq]; exact hseg_step (right_mem_segment ℝ _ _)
  have hη_small :
      3 * sb.bound_d2Phi ^ 2 * η ^ 2 * ‖samPerturbDir f fi ρ x sample‖ ^ 2 ≤
        4 * sb.bound_dPhi ^ 2 := by
    have h1 : sb.bound_d2Phi * η * ‖samPerturbDir f fi ρ x sample‖ ≤ sb.bound_dPhi := by
      linarith only [mul_le_mul_of_nonneg_left hv_norm (mul_nonneg hd2Phi.le hη_pos.le), hηρ_dPhi]
    linarith only [pow_le_pow_left₀ (by positivity) h1 2, sq_nonneg sb.bound_dPhi,
      (by ring : 3 * sb.bound_d2Phi ^ 2 * η ^ 2 * ‖samPerturbDir f fi ρ x sample‖ ^ 2 =
        3 * (sb.bound_d2Phi * η * ‖samPerturbDir f fi ρ x sample‖) ^ 2)]
  have hest := Phi_sub_Phi_estimates hnb sb hη_pos
    (inner_samPerturbDir_gradient_eq_zero f fi ρ x sample) hη_small hseg_step
  have hPhi_diff_sq :
      ‖Φ xPlus - Φ x‖ ^ 2 ≤ 20 * sb.bound_dPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
    have hstep2 : ‖Φ xPlus - Φ x‖ ^ 2 ≤ 4 * sb.bound_dPhi ^ 2 * η ^ 2 *
        ‖samPerturbDir f fi ρ x sample‖ ^ 2 +
        3 * sb.bound_d2Phi ^ 2 * η ^ 4 * ‖gradient f x‖ ^ 4 := by
      simpa only [hxPlus_eq] using hest.2.1
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_norm 2)
      (by positivity : 0 ≤ 4 * sb.bound_dPhi ^ 2 * η ^ 2)
    have hmul := mul_le_mul (pow_le_pow_left₀ (by positivity) hηeps0_dPhi 2)
      (pow_le_pow_left₀ heps0_pos.le heps0_2βρ 2) (sq_nonneg _) (sq_nonneg _)
    have hg4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgrad 4)
      (by positivity : 0 ≤ 3 * sb.bound_d2Phi ^ 2 * η ^ 4)
    have h3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul zero_le_three) (sq_nonneg η)
    linarith only [hstep2, h1, hg4, h3,
      (by positivity : 0 ≤ sb.bound_dPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2)]
  have hPhi_seg : segment ℝ (Φ x) (Φ xPlus) ⊆ Metric.thickening ζ XStar := by
    have hle_5 : ‖Φ xPlus - Φ x‖ ≤ 5 * sb.bound_dPhi * sb.beta * η * ρ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity :
        0 ≤ 5 * sb.bound_dPhi * sb.beta * η * ρ)]
      exact Real.sqrt_le_sqrt (hPhi_diff_sq.trans (by
        linarith only [(by positivity : 0 ≤ sb.bound_dPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2)]))
    exact ((convex_ball (Φ x) ζ).segment_subset (mem_ball_self hnb.zeta_pos)
      (by simpa only [mem_ball, dist_eq_norm] using hle_5.trans_lt hPhi_step_lt)).trans
      (Metric.ball_subset_thickening hPhi_mem_xStar ζ)
  have hpartr_eq :=
    gradient_normalizedHessianTrace_comp_eq_fderiv_of_mem_xStar hnb sb hPhi_mem_xStar
  have hquad := trace_comp_Phi_smooth_upper_bound hnb sb
    hPhi_mem_xStar (hnb.Phi_mem_xStar xPlus hxPlus_mem) hPhi_seg
  let r_Phi := Φ xPlus - Φ x - (-η • fderiv ℝ Φ x (samPerturbDir f fi ρ x sample))
  have hr_norm : ‖r_Phi‖ ≤ 4 * sb.bound_d2Phi * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
    have hest1 : ‖r_Phi‖ ≤ (sb.bound_d2Phi / 2) * η ^ 2 *
        (‖gradient f x‖ ^ 2 + ‖samPerturbDir f fi ρ x sample‖ ^ 2) := by
      simpa only [r_Phi, hxPlus_eq] using hest.1
    have hsum := add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hgrad.trans heps0_2βρ) 2)
      (pow_le_pow_left₀ (norm_nonneg _) hv_norm 2)
    linarith only [hest1,
      mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (sb.bound_d2Phi / 2) * η ^ 2)]
  have hinner_split : ⟪partr, Φ xPlus - Φ x⟫ =
      -η * ⟪partr, fderiv ℝ Φ x (samPerturbDir f fi ρ x sample)⟫ + ⟪partr, r_Phi⟫ := by
    have hsplit : Φ xPlus - Φ x = (-η • fderiv ℝ Φ x (samPerturbDir f fi ρ x sample)) + r_Phi :=
      (add_sub_cancel _ _).symm
    rw [hsplit, inner_add_right, neg_smul, inner_neg_right, inner_smul_right]; ring
  have hrem_inner : ⟪partr, r_Phi⟫ ≤ 4 * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
    by_cases hf0 : fderiv ℝ Φ (Φ x) = 0
    · have hp0 : partr = 0 := by dsimp only [partr]; rw [hpartr_eq, hf0, zero_apply]
      rw [hp0, inner_zero_left]; positivity
    · have hpartr_norm : ‖partr‖ ≤ sb.bound_d3f := by
        dsimp only [partr]; rw [hpartr_eq]
        exact ((fderiv ℝ Φ (Φ x)).le_opNorm _).trans ((mul_le_mul
          (norm_fderiv_Phi_le_one_of_mem_xStar hnb sb hPhi_mem_xStar)
          (norm_gradient_normalizedHessianTrace_le hnb.contDiffOn_f sb hPhi_mem_thick)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hd3_d2 : ‖partr‖ * sb.bound_d2Phi ≤ L0 := by
        linarith only [mul_le_mul_of_nonneg_right hpartr_norm hd2Phi.le,
          mul_nonneg hdPhi.le sb.bound_d4f_pos.le, hL0_f]
      have h1_dPhi_sq : 1 ≤ sb.bound_dPhi ^ 2 := by
        simpa using pow_le_pow_left₀ zero_le_one
          (one_le_bound_dPhi_of_fderiv_Phi_ne_zero hnb sb hPhi_mem_xStar hf0) 2
      have hprod := (real_inner_le_norm partr r_Phi).trans
        (mul_le_mul_of_nonneg_left hr_norm (norm_nonneg partr))
      have h1 :=
        mul_le_mul_of_nonneg_right hd3_d2 (by positivity : 0 ≤ 4 * (sb.beta ^ 2 * η ^ 2 * ρ ^ 2))
      have h2 := mul_le_mul_of_nonneg_left h1_dPhi_sq
        (by positivity : 0 ≤ 4 * L0 * (sb.beta ^ 2 * η ^ 2 * ρ ^ 2))
      linarith only [hprod, h1, h2]
  have hquad_err : (1 / 2) * (sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f) *
      ‖Φ xPlus - Φ x‖ ^ 2 ≤ 10 * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_right hL0_f
      (by positivity : 0 ≤ (1 / 2) * ‖Φ xPlus - Φ x‖ ^ 2)
    have hm2 := mul_le_mul_of_nonneg_left hPhi_diff_sq (by positivity : 0 ≤ (1 / 2) * L0)
    linarith only [hm1, hm2]
  refine ⟨hxPlus_mem, ?_⟩
  dsimp only [partr] at hinner_split hrem_inner ⊢
  linarith only [hquad, hinner_split, hrem_inner, hquad_err,
    (by positivity : 0 ≤ L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2)]

/-- One-step expected trace change inequality for Sharpness-Aware Perturbation parametrized by
`c_η ≥ samCEta`, holding under the relaxed large-gradient threshold `√ε / 2 ≤ ‖partr‖` and the
standard small-gradient threshold `‖partr‖ ≤ √ε`. -/
theorem sam_trace_descent_of_c_ge
    [Nontrivial E]
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (sb : SmoothnessBounds f Φ XStar ζ)
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    (ssb : SampleSmoothnessBounds n p y ell fi sb)
    {c_η ε δ η' : ℝ} (hc_η : samCEta her.n_pos α sb ssb ≤ c_η)
    (hε_pos : 0 < ε) (hε_le : ε ≤ (samSmallSixthBound her.n_pos α sb ssb c_η) ^ 6)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    {x : E} (hx : x ∈ Metric.thickening ζ XStar)
    (hwd : ∀ i : Fin n, gradient (fi i) x ≠ 0) :
    let d := (Module.finrank ℝ E : ℝ)
    let L0 := samL0 her.n_pos sb ssb
    let D := L0 ^ 3 * sb.bound_dPhi ^ 2 * sb.beta ^ 2
    let ν := samNu (Module.finrank ℝ E) ε
    let η := (1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)) * ν * δ * ε
    let ρ := (1 / (128 * L0)) * ν * δ * Real.sqrt ε
    let eps0 := (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ
    let partr := gradient (normalizedHessianTrace f ∘ Φ) (Φ x)
    ‖gradient f x‖ ≤ eps0 →
    (Real.sqrt ε / 2 ≤ ‖partr‖ →
      ∫ sample : Fin n × ℝ, normalizedHessianTrace f (Φ (samStep f fi η η' ρ eps0 x sample))
          ∂samStepMeasure n -
        normalizedHessianTrace f (Φ x) ≤
        -(1 / (16 * 128 ^ 2 * c_η * D)) * d * ν ^ 3 * δ ^ 3 * ε ^ 3) ∧
    (‖partr‖ ≤ Real.sqrt ε →
      ∫ sample : Fin n × ℝ, normalizedHessianTrace f (Φ (samStep f fi η η' ρ eps0 x sample))
          ∂samStepMeasure n -
        normalizedHessianTrace f (Φ x) ≤
        (1 / (16 * 128 ^ 2 * c_η * D)) * d * ν ^ 3 * δ ^ 4 * ε ^ 3) := by
  intro d L0 D ν η ρ eps0 partr hgrad
  have hd_nat : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hd_pos : 0 < d := Nat.cast_pos.mpr hd_nat
  have hc_ge : 512 ≤ c_η := (samCEta_ge her.n_pos α sb ssb).trans hc_η
  obtain ⟨hη_pos, hη_beta, _, hρ_pos, heps0_pos, _, h4ρ_lt, heps0_2βρ, heps0_ρ3, hηρ_dPhi,
    hηeps0_dPhi, hPhi_step_lt⟩ :=
    sam_params_regimes_of_le_sixthBound hnb her.n_pos sb ssb hd_nat hc_ge hε_pos hε_le hδ_pos hδ_lt
  have hα := hnb.alpha_pos; have hβ := sb.beta_pos; have hdPhi := sb.bound_dPhi_pos
  have hc_pos : 0 < c_η := by linarith only [hc_ge]
  have hL0 : 0 < L0 := samL0_pos her.n_pos sb ssb
  have hD_pos : 0 < D := mul_pos (mul_pos (pow_pos hL0 3) (pow_pos hdPhi 2)) (pow_pos hβ 2)
  have hν_pos : 0 < ν := samNu_pos hd_nat hε_pos
  have hx_dist : ‖x - Φ x‖ ≤ (1 / α) * eps0 :=
    (local_pl_and_lipschitz_bounds hnb sb hx).2.2.1.trans
      (mul_le_mul_of_nonneg_left hgrad (by positivity))
  have hdist_ρ3 : ‖x - Φ x‖ ≤ (1 / 3) * ρ := hx_dist.trans heps0_ρ3
  have hp : ∀ᵐ sample ∂samStepMeasure n,
      normalizedHessianTrace f (Φ (samStep f fi η η' ρ eps0 x sample)) -
        normalizedHessianTrace f (Φ x) ≤
      -η * ⟪partr, fderiv ℝ Φ x (samPerturbDir f fi ρ x sample)⟫ +
        16 * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
    filter_upwards [ae_abs_snd_le_one_samStepMeasure n] with sample hσ
    exact (sam_step_pointwise_trace_upper hnb sb her ssb hx hη_pos hη_beta hρ_pos heps0_pos
      hgrad h4ρ_lt heps0_2βρ hdist_ρ3 hηρ_dPhi hηeps0_dPhi hPhi_step_lt hσ).2
  let μ := samStepMeasure n
  have hint_next := integrable_samStepMeasure n fun sample : Fin n × ℝ ↦
    normalizedHessianTrace f (Φ (samStep f fi η η' ρ eps0 x sample))
  have hint_v := integrable_samStepMeasure n fun sample : Fin n × ℝ ↦
    fderiv ℝ Φ x (samPerturbDir f fi ρ x sample)
  have hint1 := integrable_samStepMeasure n fun sample : Fin n × ℝ ↦
    -η * ⟪partr, fderiv ℝ Φ x (samPerturbDir f fi ρ x sample)⟫
  have : NeZero n := ⟨her.n_pos.ne'⟩
  have hconst_int : ∫ _sample : Fin n × ℝ, normalizedHessianTrace f (Φ x) ∂μ =
      normalizedHessianTrace f (Φ x) := by simp
  have hint_mono :
      ∫ sample : Fin n × ℝ, normalizedHessianTrace f (Φ (samStep f fi η η' ρ eps0 x sample)) ∂μ -
        normalizedHessianTrace f (Φ x) ≤
      -η * ⟪partr, ∫ sample : Fin n × ℝ, fderiv ℝ Φ x (samPerturbDir f fi ρ x sample) ∂μ⟫ +
        16 * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 := by
    rw [← hconst_int, ← integral_sub hint_next (integrable_const _)]
    have hm :=
      integral_mono_ae (hint_next.sub (integrable_const _)) (hint1.add (integrable_const _)) hp
    simp only [Pi.sub_apply, Pi.add_apply] at hm
    rw [integral_add hint1 (integrable_const _), integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_const_mul, integral_inner hint_v partr] at hm
    exact hm
  have hPhi_mem_xStar : Φ x ∈ XStar := hnb.Phi_mem_xStar x hx
  have hball : Metric.closedBall x ρ ⊆ Metric.thickening ζ XStar :=
    closedBall_subset_thickening_of_dist hPhi_mem_xStar
      (by linarith only [hdist_ρ3, h4ρ_lt, hρ_pos])
  have hpartr_eq :=
    gradient_normalizedHessianTrace_comp_eq_fderiv_of_mem_xStar hnb sb hPhi_mem_xStar
  let E_v := ∫ sample : Fin n × ℝ, fderiv ℝ Φ x (samPerturbDir f fi ρ x sample) ∂μ
  let target := ((1 / 2) * d * ρ ^ 2) • partr
  let L2 := samL2 her.n_pos sb ssb
  have hE_diff : ‖E_v - target‖ ≤
      ssb.bound_du * L2 * d * ρ ^ 2 * ‖x - Φ x‖ + (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ +
        (1 / 6) * L0 * ρ ^ 3 := by
    have hexp := sam_trace_gradient_expectation hnb sb her ssb hρ_pos.le
      (by linarith only [hdist_ρ3, h4ρ_lt, hρ_pos]) hball hwd
    have hrew : target = ((1 / 2) * d * ρ ^ 2) •
        fderiv ℝ Φ (Φ x) (gradient (normalizedHessianTrace f) (Φ x)) := by
      dsimp [target]; rw [← hpartr_eq]
    rw [← hrew] at hexp
    let L0_step := Finset.univ.sup' ⟨⟨0, her.n_pos⟩, Finset.mem_univ _⟩ fun i ↦
      sb.bound_d2Phi * (ssb.sampleBounds i).bound_d3f +
        sb.bound_dPhi * (ssb.sampleBounds i).bound_d4f
    change ‖E_v - target‖ ≤ ssb.bound_du * L2 * d * ρ ^ 2 * ‖x - Φ x‖ +
      (1 / 2) * L0_step * ρ ^ 2 * ‖x - Φ x‖ + (1 / 6) * L0_step * ρ ^ 3 at hexp
    have hL0_step : L0_step ≤ L0 := le_max_right _ _
    calc ‖E_v - target‖
        ≤ ssb.bound_du * L2 * d * ρ ^ 2 * ‖x - Φ x‖ +
            (1 / 2) * L0_step * ρ ^ 2 * ‖x - Φ x‖ + (1 / 6) * L0_step * ρ ^ 3 := hexp
      _ ≤ ssb.bound_du * L2 * d * ρ ^ 2 * ‖x - Φ x‖ +
            (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ + (1 / 6) * L0 * ρ ^ 3 := by gcongr
  let S : ℝ := (1 / (2 * 128 ^ 2 * c_η * D)) * d * ν ^ 3 * δ ^ 3 * ε ^ 2
  have hS_nn : 0 ≤ S := by positivity
  have hsq_ε : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε_pos.le
  have hη_alt : η = (L0 ^ 2 / (c_η * D)) * ν * δ * ε := by
    dsimp [η, D]; field_simp [hc_pos.ne', hL0.ne', hdPhi.ne', hβ.ne']
  have hρ_sq : ρ ^ 2 = (1 / (128 ^ 2 * L0 ^ 2)) * ν ^ 2 * δ ^ 2 * ε := by
    dsimp [ρ]; rw [mul_pow, mul_pow, mul_pow, hsq_ε]; field_simp [hL0.ne']
  have hηρ2_eq : (1 / 2) * d * η * ρ ^ 2 = S := by
    rw [hη_alt, hρ_sq]; dsimp only [S]; field_simp [hc_pos.ne', hL0.ne', hD_pos.ne']
  have hinner_main : -η * ⟪partr, E_v⟫ ≤
      S * (-‖partr‖ ^ 2) +
        η * ‖partr‖ * (ssb.bound_du * L2 * d * ρ ^ 2 * ‖x - Φ x‖ +
          (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ + (1 / 6) * L0 * ρ ^ 3) := by
    have h1 : ⟪partr, E_v⟫ = (1 / 2) * d * ρ ^ 2 * ‖partr‖ ^ 2 + ⟪partr, E_v - target⟫ := by
      calc ⟪partr, E_v⟫ = ⟪partr, target + (E_v - target)⟫ := by rw [add_sub_cancel]
        _ = ⟪partr, target⟫ + ⟪partr, E_v - target⟫ := inner_add_right _ _ _
        _ = (1 / 2) * d * ρ ^ 2 * ‖partr‖ ^ 2 + ⟪partr, E_v - target⟫ := by
          dsimp [target]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have h2 : -⟪partr, E_v - target⟫ ≤ ‖partr‖ * (ssb.bound_du * L2 * d * ρ ^ 2 * ‖x - Φ x‖ +
        (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ + (1 / 6) * L0 * ρ ^ 3) :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hE_diff (norm_nonneg _)))
    calc -η * ⟪partr, E_v⟫ =
          ((1 / 2) * d * η * ρ ^ 2) * (-‖partr‖ ^ 2) + η * (-⟪partr, E_v - target⟫) := by
          rw [h1]; ring
      _ ≤ S * (-‖partr‖ ^ 2) + η * (‖partr‖ * _) := by rw [hηρ2_eq]; gcongr
      _ = _ := by ring
  have hMdu_bound :
      max (ssb.bound_du * L2) ((1 / 2) * L0) * ((1 / α) * eps0) ≤ (1 / 96) * δ * Real.sqrt ε := by
    let M_du := max (ssb.bound_du * L2) ((1 / 2) * L0)
    have hc_du : (3 * M_du * sb.beta ^ (3 / 2 : ℝ) /
        (L0 ^ (3 / 2 : ℝ) * sb.bound_dPhi * α ^ 2)) ^ 2 ≤ c_η := (le_max_right _ _).trans hc_η
    have hMdu_pos : 0 < M_du := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hβ32 : 0 < sb.beta ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hβ _
    have hL032 : 0 < L0 ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have hsqrt_cη : 3 * M_du * sb.beta ^ (3 / 2 : ℝ) /
        (L0 ^ (3 / 2 : ℝ) * sb.bound_dPhi * α ^ 2) ≤ Real.sqrt c_η := by
      rw [← Real.sqrt_sq (by positivity :
        0 ≤ 3 * M_du * sb.beta ^ (3 / 2 : ℝ) / (L0 ^ (3 / 2 : ℝ) * sb.bound_dPhi * α ^ 2))]
      exact Real.sqrt_le_sqrt hc_du
    have hCη_sqrt : Real.sqrt (1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)) =
        1 / (Real.sqrt c_η * Real.sqrt L0 * sb.bound_dPhi * sb.beta) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hdPhi.le,
        Real.sqrt_sq hβ.le]
    have hsqrt_η_eq : Real.sqrt η = Real.sqrt (1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)) *
        Real.sqrt ν * Real.sqrt δ * Real.sqrt ε := by
      dsimp only [η]; rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity)]
    have hν32 : Real.sqrt ν * ν = ν ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.rpow_add hν_pos, Real.rpow_one]
    have hδ32 : Real.sqrt δ * δ ≤ δ := by
      have h1 : Real.sqrt δ ≤ 1 := (Real.sqrt_le_sqrt hδ_lt.le).trans_eq Real.sqrt_one
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hδ_pos.le
    have hL032_eq : L0 * Real.sqrt L0 = L0 ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add hL0, Real.rpow_one]
    have hβ52_eq : sb.beta ^ (5 / 2 : ℝ) / sb.beta = sb.beta ^ (3 / 2 : ℝ) := by
      rw [div_eq_iff hβ.ne', show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num,
        Real.rpow_add hβ, Real.rpow_one]
    have hν_sqrt_mul : Real.sqrt η * ρ ≤
        (1 / (Real.sqrt c_η * Real.sqrt L0 * sb.bound_dPhi * sb.beta)) *
          (1 / (128 * L0)) * δ * Real.sqrt ε := by
      dsimp only [ρ]; rw [hsqrt_η_eq, hCη_sqrt]
      calc (1 / (Real.sqrt c_η * Real.sqrt L0 * sb.bound_dPhi * sb.beta) *
              Real.sqrt ν * Real.sqrt δ * Real.sqrt ε) * ((1 / (128 * L0)) * ν * δ * Real.sqrt ε)
          = (1 / (Real.sqrt c_η * Real.sqrt L0 * sb.bound_dPhi * sb.beta)) * (1 / (128 * L0)) *
              (Real.sqrt δ * δ) * ((Real.sqrt ν * ν) * (Real.sqrt ε * Real.sqrt ε)) := by ring
        _ = (1 / (Real.sqrt c_η * Real.sqrt L0 * sb.bound_dPhi * sb.beta)) * (1 / (128 * L0)) *
              (Real.sqrt δ * δ) * (ν ^ (3 / 2 : ℝ) * ε) := by
            rw [hν32, Real.mul_self_sqrt hε_pos.le]
        _ ≤ _ := by gcongr; exact samNu_rpow_three_halves_mul_le hd_nat hε_pos
    have hcoeff_le : M_du * ((4 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2) *
        ((1 / (Real.sqrt c_η * Real.sqrt L0 * sb.bound_dPhi * sb.beta)) * (1 / (128 * L0)))) ≤
        1 / 96 := by
      have hrew : M_du * ((4 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2) *
          ((1 / (Real.sqrt c_η * Real.sqrt L0 * sb.bound_dPhi * sb.beta)) * (1 / (128 * L0)))) =
          (1 / 96) * ((3 * M_du * sb.beta ^ (3 / 2 : ℝ) /
            (L0 ^ (3 / 2 : ℝ) * sb.bound_dPhi * α ^ 2)) / Real.sqrt c_η) := by
        rw [← hL032_eq, ← hβ52_eq]
        field_simp [(Real.sqrt_pos.mpr hc_pos).ne', (Real.sqrt_pos.mpr hL0).ne',
          hL0.ne', hdPhi.ne', hβ.ne', hα.ne']; norm_num
      exact hrew ▸ (mul_le_mul_of_nonneg_left ((div_le_one (Real.sqrt_pos.mpr hc_pos)).mpr hsqrt_cη)
        (by norm_num)).trans_eq (mul_one _)
    have hmul := mul_le_mul_of_nonneg_left hν_sqrt_mul
      (by positivity : 0 ≤ M_du * (4 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2))
    have hmul2 := mul_le_mul_of_nonneg_right hcoeff_le (by positivity : 0 ≤ δ * Real.sqrt ε)
    have heq1 : M_du * ((1 / α) * eps0) =
        M_du * (4 * sb.beta ^ (5 / 2 : ℝ) / α ^ 2) * (Real.sqrt η * ρ) := by dsimp [eps0]; ring
    linarith only [heq1, hmul, hmul2]
  have h1_le_d : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd_nat
  have hL2 := samL2_pos her.n_pos sb ssb; have hdu := ssb.bound_du_pos
  have hterm_du : ssb.bound_du * L2 * ‖x - Φ x‖ ≤ (1 / 96) * δ * Real.sqrt ε :=
    (mul_le_mul_of_nonneg_left hx_dist (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hMdu_bound)
  have hterm_L0 : (1 / 2) * L0 * ‖x - Φ x‖ ≤ (1 / 96) * δ * Real.sqrt ε :=
    (mul_le_mul_of_nonneg_left hx_dist (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hMdu_bound)
  have hν_le_d : ν ≤ d := min_le_left _ _
  have hterm_ρ3 : (1 / 6) * L0 * ρ ≤ (1 / 96) * d * δ * Real.sqrt ε := by
    have h1 : (1 / 6) * L0 * ρ = (1 / 768) * ν * δ * Real.sqrt ε := by
      dsimp only [ρ]; field_simp [hL0.ne']; norm_num
    have h2 : (1 / 768 : ℝ) * ν ≤ (1 / 96) * d := by linarith only [hν_le_d, hν_pos]
    calc (1 / 6) * L0 * ρ = ((1 / 768 : ℝ) * ν) * (δ * Real.sqrt ε) := by rw [h1]; ring
      _ ≤ ((1 / 96) * d) * (δ * Real.sqrt ε) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (1 / 96) * d * δ * Real.sqrt ε := by ring
  have hlinear_err :
      η * ‖partr‖ * (ssb.bound_du * L2 * d * ρ ^ 2 * ‖x - Φ x‖ +
        (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ + (1 / 6) * L0 * ρ ^ 3) ≤
        S * ((1 / 16) * δ * Real.sqrt ε * ‖partr‖) := by
    have hA : ssb.bound_du * L2 * d * ρ ^ 2 * ‖x - Φ x‖ ≤
        d * ρ ^ 2 * ((1 / 96) * δ * Real.sqrt ε) := by
      calc ssb.bound_du * L2 * d * ρ ^ 2 * ‖x - Φ x‖
          = d * ρ ^ 2 * (ssb.bound_du * L2 * ‖x - Φ x‖) := by ring
        _ ≤ d * ρ ^ 2 * ((1 / 96) * δ * Real.sqrt ε) :=
          mul_le_mul_of_nonneg_left hterm_du (by positivity)
    have hB : (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ ≤ d * ρ ^ 2 * ((1 / 96) * δ * Real.sqrt ε) := by
      linarith only [mul_le_mul_of_nonneg_left hterm_L0 (sq_nonneg ρ),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_d (sq_nonneg ρ))
          (by positivity : 0 ≤ (1 / 96) * δ * Real.sqrt ε)]
    have hC : (1 / 6) * L0 * ρ ^ 3 ≤ d * ρ ^ 2 * ((1 / 96) * δ * Real.sqrt ε) := by
      calc (1 / 6) * L0 * ρ ^ 3 = ρ ^ 2 * ((1 / 6) * L0 * ρ) := by ring
        _ ≤ ρ ^ 2 * ((1 / 96) * d * δ * Real.sqrt ε) :=
          mul_le_mul_of_nonneg_left hterm_ρ3 (sq_nonneg ρ)
        _ = d * ρ ^ 2 * ((1 / 96) * δ * Real.sqrt ε) := by ring
    have hm := mul_le_mul_of_nonneg_left (by linarith only [hA, hB, hC] :
      ssb.bound_du * L2 * d * ρ ^ 2 * ‖x - Φ x‖ + (1 / 2) * L0 * ρ ^ 2 * ‖x - Φ x‖ +
        (1 / 6) * L0 * ρ ^ 3 ≤ (1 / 32) * d * ρ ^ 2 * δ * Real.sqrt ε)
      (by positivity : 0 ≤ η * ‖partr‖)
    exact hm.trans_eq (by rw [← hηρ2_eq]; ring)
  have hquad_err :
      16 * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 ≤ S * ((1 / 16) * δ * ε) := by
    have hD_sub : sb.bound_dPhi ^ 2 * sb.beta ^ 2 = D / L0 ^ 3 := by
      dsimp only [D]; field_simp [hL0.ne']
    have heq_lhs : 16 * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 =
        (16 / (128 ^ 2 * c_η ^ 2 * D)) * (ν ^ 4 * δ ^ 4 * ε ^ 3) := by
      rw [show 16 * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 =
        16 * L0 * (sb.bound_dPhi ^ 2 * sb.beta ^ 2) * η ^ 2 * ρ ^ 2 by ring, hD_sub, hη_alt, hρ_sq]
      field_simp [hc_pos.ne', hL0.ne', hD_pos.ne']
    have hν4 : ν ^ 4 ≤ d * ν ^ 3 := (by ring : ν ^ 4 = ν * ν ^ 3).symm ▸
      mul_le_mul_of_nonneg_right hν_le_d (by positivity)
    have hcoeff : 16 / (128 ^ 2 * c_η ^ 2 * D) ≤ 1 / (32 * 128 ^ 2 * c_η * D) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hc_ge (by positivity : 0 ≤ 128 ^ 2 * c_η * D)]
    have hpow_le : ν ^ 4 * δ ^ 4 * ε ^ 3 ≤ d * ν ^ 3 * δ ^ 4 * ε ^ 3 := by
      calc ν ^ 4 * δ ^ 4 * ε ^ 3 = ν ^ 4 * (δ ^ 4 * ε ^ 3) := by ring
        _ ≤ (d * ν ^ 3) * (δ ^ 4 * ε ^ 3) :=
            mul_le_mul_of_nonneg_right hν4 (by positivity)
        _ = d * ν ^ 3 * δ ^ 4 * ε ^ 3 := by ring
    have hS_rhs : (1 / (32 * 128 ^ 2 * c_η * D)) * (d * ν ^ 3 * δ ^ 4 * ε ^ 3) =
        S * ((1 / 16) * δ * ε) := by
      dsimp only [S]; field_simp [hc_pos.ne', hD_pos.ne']; ring
    exact heq_lhs ▸ (mul_le_mul hcoeff hpow_le (by positivity) (by positivity)).trans_eq hS_rhs
  have hquad_bound :
      ∫ sample : Fin n × ℝ, normalizedHessianTrace f (Φ (samStep f fi η η' ρ eps0 x sample)) ∂μ -
        normalizedHessianTrace f (Φ x) ≤
      S * (-‖partr‖ ^ 2 + (1 / 16) * δ * Real.sqrt ε * ‖partr‖ + (1 / 16) * δ * ε) := by
    have hm1 : ∫ sample : Fin n × ℝ,
        normalizedHessianTrace f (Φ (samStep f fi η η' ρ eps0 x sample)) ∂μ -
        normalizedHessianTrace f (Φ x) ≤
        -η * ⟪partr, E_v⟫ + 16 * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2 * η ^ 2 * ρ ^ 2 :=
      hint_mono
    linarith only [hm1, hinner_main, hlinear_err, hquad_err]
  refine ⟨fun hlarge ↦ ?_, fun hsmall ↦ ?_⟩
  · have hsqrt_le : Real.sqrt ε * ‖partr‖ ≤ 2 * ‖partr‖ ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right hlarge (norm_nonneg partr), sq ‖partr‖]
    have hε_le_sq : ε ≤ 4 * ‖partr‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt ε / 2) hlarge 2
      rw [div_pow, hsq_ε] at hsq; linarith only [hsq]
    have hm1 : δ * Real.sqrt ε * ‖partr‖ ≤ 2 * ‖partr‖ ^ 2 := by
      rw [mul_assoc]
      exact (mul_le_mul hδ_lt.le hsqrt_le (by positivity) zero_le_one).trans_eq (one_mul _)
    have hm2 : δ * ε ≤ 4 * ‖partr‖ ^ 2 :=
      (mul_le_mul hδ_lt.le hε_le_sq hε_pos.le zero_le_one).trans_eq (one_mul _)
    have hpoly : -‖partr‖ ^ 2 + (1 / 16) * δ * Real.sqrt ε * ‖partr‖ + (1 / 16) * δ * ε ≤
        -(1 / 8) * ε := by
      linarith only [hm1, hm2, hε_le_sq, sq_nonneg ‖partr‖]
    exact hquad_bound.trans ((mul_le_mul_of_nonneg_left hpoly hS_nn).trans_eq (by
      dsimp only [S]; field_simp [hc_pos.ne', hD_pos.ne']; ring))
  · have hsqrt_le : Real.sqrt ε * ‖partr‖ ≤ ε :=
      (mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hε_pos.le)
    have hm1 : δ * Real.sqrt ε * ‖partr‖ ≤ δ * ε := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt_le hδ_pos.le
    have hpoly : -‖partr‖ ^ 2 + (1 / 16) * δ * Real.sqrt ε * ‖partr‖ + (1 / 16) * δ * ε ≤
        (1 / 8) * δ * ε := by
      linarith only [hm1, sq_nonneg ‖partr‖]
    exact hquad_bound.trans ((mul_le_mul_of_nonneg_left hpoly hS_nn).trans_eq (by
      dsimp only [S]; field_simp [hc_pos.ne', hD_pos.ne']; ring))

/-- Formal one-step expected trace change inequality for Sharpness-Aware Perturbation: for
sufficiently small `ε > 0`, `δ ∈ (0, 1)`, and
`x ∈ Metric.thickening ζ XStar` with `‖∇f(x)‖ ≤ eps0` and nonvanishing sample gradients
(Remark 2), the expected Hessian trace change scales with the improved `d ν³` factor in both the
large-gradient descent regime (`-(c / D) d ν³ δ³ ε³`) and the small-gradient drift regime
(`(c / D) d ν³ δ⁴ ε³`). -/
theorem sam_trace_descent_formal
    [Nontrivial E]
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (sb : SmoothnessBounds f Φ XStar ζ)
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) :
    let L0 := samL0 her.n_pos sb ssb
    let D := L0 ^ 3 * sb.bound_dPhi ^ 2 * sb.beta ^ 2
    let c_η := samCEta her.n_pos α sb ssb
    ∃ c > (0 : ℝ), ∃ ε_max > (0 : ℝ), ∀ ⦃ε δ η' : ℝ⦄, 0 < ε → ε ≤ ε_max → 0 < δ → δ < 1 →
      let ν := samNu (Module.finrank ℝ E) ε
      let η := (1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)) * ν * δ * ε
      let ρ := (1 / (128 * L0)) * ν * δ * Real.sqrt ε
      let eps0 := (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ
      ∀ ⦃x : E⦄, x ∈ Metric.thickening ζ XStar → ‖gradient f x‖ ≤ eps0 →
        (∀ i : Fin n, gradient (fi i) x ≠ 0) →
        let partr := gradient (normalizedHessianTrace f ∘ Φ) (Φ x)
        (Real.sqrt ε ≤ ‖partr‖ →
          ∫ sample : Fin n × ℝ, normalizedHessianTrace f (Φ (samStep f fi η η' ρ eps0 x sample))
              ∂samStepMeasure n -
            normalizedHessianTrace f (Φ x) ≤
            -(c / D) * (Module.finrank ℝ E : ℝ) * ν ^ 3 * δ ^ 3 * ε ^ 3) ∧
        (‖partr‖ ≤ Real.sqrt ε →
          ∫ sample : Fin n × ℝ, normalizedHessianTrace f (Φ (samStep f fi η η' ρ eps0 x sample))
              ∂samStepMeasure n -
            normalizedHessianTrace f (Φ x) ≤
            (c / D) * (Module.finrank ℝ E : ℝ) * ν ^ 3 * δ ^ 4 * ε ^ 3) := by
  intro L0 D c_η
  have hc_pos : 0 < c_η := by linarith only [samCEta_ge her.n_pos α sb ssb]
  refine ⟨1 / (16 * 128 ^ 2 * c_η), by positivity,
    (samSmallSixthBound her.n_pos α sb ssb c_η) ^ 6,
    pow_pos (samSmallSixthBound_pos hnb her.n_pos sb ssb (samCEta_ge her.n_pos α sb ssb)) 6, ?_⟩
  intro ε δ η' hε_pos hε_le hδ_pos hδ_lt ν η ρ eps0 x hx hgrad hwd partr
  have hm := sam_trace_descent_of_c_ge hnb sb her ssb (η' := η') le_rfl hε_pos hε_le hδ_pos hδ_lt
    hx hwd hgrad
  have hL0_pos : 0 < L0 := samL0_pos her.n_pos sb ssb
  have hD_pos : 0 < D := mul_pos (mul_pos (pow_pos hL0_pos 3) (pow_pos sb.bound_dPhi_pos 2))
    (pow_pos sb.beta_pos 2)
  have hconst_eq : (1 / (16 * 128 ^ 2 * c_η)) / D = 1 / (16 * 128 ^ 2 * c_η * D) := by
    field_simp [hc_pos.ne', hD_pos.ne']
  exact ⟨fun hl ↦ (hm.1 (by linarith only [hl, Real.sqrt_nonneg ε])).trans_eq (by rw [hconst_eq]),
    fun hs ↦ (hm.2 hs).trans_eq (by rw [hconst_eq])⟩

/-- Large-gradient trace descent corollary: when
`√ε ≤ ‖∇(tr̄ ∘ Φ)(Φ(x))‖`, one step of Sharpness-Aware Perturbation decreases `tr̄(Φ(x))` in
expectation by at least `(c / D) * d * ν³ * δ³ * ε³`. -/
theorem sam_trace_descent
    [Nontrivial E]
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (sb : SmoothnessBounds f Φ XStar ζ)
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) :
    let L0 := samL0 her.n_pos sb ssb
    let D := L0 ^ 3 * sb.bound_dPhi ^ 2 * sb.beta ^ 2
    let c_η := samCEta her.n_pos α sb ssb
    ∃ c > (0 : ℝ), ∃ ε_max > (0 : ℝ), ∀ ⦃ε δ η' : ℝ⦄, 0 < ε → ε ≤ ε_max → 0 < δ → δ < 1 →
      let ν := samNu (Module.finrank ℝ E) ε
      let η := (1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)) * ν * δ * ε
      let ρ := (1 / (128 * L0)) * ν * δ * Real.sqrt ε
      ∀ ⦃x : E⦄, x ∈ Metric.thickening ζ XStar →
        ‖gradient f x‖ ≤ (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ →
        (∀ i : Fin n, gradient (fi i) x ≠ 0) →
        Real.sqrt ε ≤ ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ →
        ∫ sample : Fin n × ℝ, normalizedHessianTrace f
            (Φ (samStep f fi η η' ρ ((4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ) x sample))
            ∂samStepMeasure n -
          normalizedHessianTrace f (Φ x) ≤
          -(c / D) * (Module.finrank ℝ E : ℝ) * ν ^ 3 * δ ^ 3 * ε ^ 3 := by
  obtain ⟨c, hc, ε_max, hε_max, hformal⟩ := sam_trace_descent_formal hnb sb her ssb
  exact ⟨c, hc, ε_max, hε_max, fun ε δ η' hε hεm hδ0 hδ1 x hx hgrad hwd hlarge ↦
    (hformal hε hεm hδ0 hδ1 hx hgrad hwd).1 hlarge⟩

/-- Small-gradient trace drift corollary: when `‖∇(tr̄ ∘ Φ)(Φ(x))‖ ≤ √ε`, one step of
Sharpness-Aware Perturbation increases `tr̄(Φ(x))` in expectation by at most
`(c / D) * d * ν³ * δ⁴ * ε³`. -/
theorem sam_trace_descent_small
    [Nontrivial E]
    {n : ℕ} {p : Fin n → E → ℝ} {y : Fin n → ℝ} {ell : ℝ → ℝ → ℝ}
    {fi : Fin n → E → ℝ} {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (sb : SmoothnessBounds f Φ XStar ζ)
    (her : EmpiricalRiskLoss n p y ell fi f XStar)
    (ssb : SampleSmoothnessBounds n p y ell fi sb) :
    let L0 := samL0 her.n_pos sb ssb
    let D := L0 ^ 3 * sb.bound_dPhi ^ 2 * sb.beta ^ 2
    let c_η := samCEta her.n_pos α sb ssb
    ∃ c > (0 : ℝ), ∃ ε_max > (0 : ℝ), ∀ ⦃ε δ η' : ℝ⦄, 0 < ε → ε ≤ ε_max → 0 < δ → δ < 1 →
      ∀ ⦃x : E⦄, x ∈ Metric.thickening ζ XStar →
        let ν := samNu (Module.finrank ℝ E) ε
        let η := (1 / (c_η * L0 * sb.bound_dPhi ^ 2 * sb.beta ^ 2)) * ν * δ * ε
        let ρ := (1 / (128 * L0)) * ν * δ * Real.sqrt ε
        let eps0 := (4 * sb.beta ^ (5 / 2 : ℝ) / α) * Real.sqrt η * ρ
        ‖gradient f x‖ ≤ eps0 →
        (∀ i : Fin n, gradient (fi i) x ≠ 0) →
        ‖gradient (normalizedHessianTrace f ∘ Φ) (Φ x)‖ ≤ Real.sqrt ε →
        ∫ sample : Fin n × ℝ, normalizedHessianTrace f (Φ (samStep f fi η η' ρ eps0 x sample))
            ∂samStepMeasure n -
          normalizedHessianTrace f (Φ x) ≤
          (c / D) * (Module.finrank ℝ E : ℝ) * ν ^ 3 * δ ^ 4 * ε ^ 3 := by
  obtain ⟨c, hc, ε_max, hε_max, hformal⟩ := sam_trace_descent_formal hnb sb her ssb
  exact ⟨c, hc, ε_max, hε_max, fun ε δ η' hε hεm hδ0 hδ1 x hx hgrad hwd hsmall ↦
    (hformal hε hεm hδ0 hδ1 hx hgrad hwd).2 hsmall⟩

end TraceDescent

section GDRefinement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma gap_nonneg_of_mem
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (sb : SmoothnessBounds f Φ XStar ζ)
    {z : E} (hz : z ∈ Metric.thickening ζ XStar) : 0 ≤ f z - f (Φ z) := by
  by_contra hlt
  have hsq0 : Real.sqrt (f z - f (Φ z)) = 0 := Real.sqrt_eq_zero_of_nonpos (not_le.mp hlt).le
  have h1 := (local_pl_and_lipschitz_bounds hnb sb hz).1
  rw [hsq0, mul_zero] at h1
  have heq : z = Φ z := sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  rw [← heq, sub_self] at hlt
  exact hlt le_rfl

private lemma alpha_le_beta_of_gap_pos
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (sb : SmoothnessBounds f Φ XStar ζ)
    {x0 : E} (hx0 : x0 ∈ Metric.thickening ζ XStar) (hΔ0 : 0 < f x0 - f (Φ x0)) :
    α ≤ sb.beta := by
  obtain ⟨_, _, hd, hg, hsg, _⟩ := local_pl_and_lipschitz_bounds hnb sb hx0
  have hgn : 0 < ‖gradient f x0‖ := by
    by_contra hg0
    have h0 : ‖gradient f x0‖ = 0 := le_antisymm (not_lt.mp hg0) (norm_nonneg _)
    rw [h0, mul_zero] at hsg
    linarith only [Real.sqrt_pos.mpr hΔ0, hsg]
  have hch : ‖gradient f x0‖ ≤ (sb.beta / α) * ‖gradient f x0‖ :=
    hg.trans ((mul_le_mul_of_nonneg_left hd sb.beta_pos.le).trans_eq (by ring))
  exact (one_le_div hnb.alpha_pos).mp (le_of_mul_le_mul_right (by simpa using hch) hgn)

/-- Stage 2 gradient-descent refinement: starting from any point
`xHat ∈ Metric.thickening ζ XStar` satisfying `IsApproxFlatLocalMin f Φ (C_init * √ε) (√ε / 2)`,
unperturbed gradient descent with step size `η_gd = c_gd * ε` reaches an `(ε, √ε)`-flat local
minimum in `T_gd ≤ C_gd * ε⁻¹ * log (1 / ε)` iterations while moving `tr̄ ∘ Φ` by at most
`√ε / 2`. -/
theorem sam_gd_refinement
    {f : E → ℝ} {Φ : E → E} {XStar : Set E} {ζ α : ℝ}
    (hnb : LocalMinimaNeighborhood f Φ XStar ζ α) (sb : SmoothnessBounds f Φ XStar ζ)
    {C_init : ℝ} (hC_init : 0 < C_init) :
    ∃ c_gd > (0 : ℝ), ∃ C_gd > (0 : ℝ), ∃ ε_max > (0 : ℝ),
      ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ ε_max →
        ∀ ⦃xHat : E⦄, xHat ∈ Metric.thickening ζ XStar →
          IsApproxFlatLocalMin f Φ (C_init * Real.sqrt ε) (Real.sqrt ε / 2) xHat →
          let η_gd := c_gd * ε
          let gdIter : ℕ → E := fun k ↦ (fun z ↦ z - η_gd • gradient f z)^[k] xHat
          ∃ T_gd : ℕ,
            (T_gd : ℝ) ≤ C_gd * ε⁻¹ * Real.log (1 / ε) ∧
            gdIter T_gd ∈ Metric.thickening ζ XStar ∧
            IsApproxFlatLocalMin f Φ ε (Real.sqrt ε) (gdIter T_gd) := by
  have hα := hnb.alpha_pos; have hβ := sb.beta_pos; have hζ := hnb.zeta_pos
  have hdPhi := sb.bound_dPhi_pos; have hd2Phi := sb.bound_d2Phi_pos
  let L0_f := sb.bound_d2Phi * sb.bound_d3f + sb.bound_dPhi * sb.bound_d4f
  have hL0_f : 0 < L0_f :=
    add_pos (mul_pos hd2Phi sb.bound_d3f_pos) (mul_pos hdPhi sb.bound_d4f_pos)
  let c_gd := 1 / sb.beta
  let R_log := sb.beta ^ 2 * C_init / α ^ 2
  let C_gd := (2 * sb.beta / α) * (max 0 (Real.log R_log) + 1) + 1
  let B_rad := (1 + 2 * sb.beta ^ 2 / α ^ 2) * C_init
  let B_tr := L0_f * sb.bound_d2Phi * sb.beta * C_init ^ 2 / (2 * α)
  let ε_max := min (Real.exp (-1)) (min ((ζ / (4 * B_rad)) ^ 2) (1 / (2 * B_tr)))
  refine ⟨c_gd, by positivity, C_gd, by positivity, ε_max, by positivity, ?_⟩
  intro ε hε_pos hε_le xHat hxHat hflat η_gd gdIter
  have hε_exp : ε ≤ Real.exp (-1) := hε_le.trans (min_le_left _ _)
  have hε_lt1 : ε < 1 := hε_exp.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hε_inv_ge1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε_lt1.le
  have hlog_ge1 : 1 ≤ Real.log (1 / ε) := by
    have h1 : Real.exp 1 ≤ 1 / ε := by
      rw [one_div, le_inv_comm₀ (Real.exp_pos 1) hε_pos, ← Real.exp_neg]; exact hε_exp
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hsqrt_le1 : Real.sqrt ε ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε_lt1.le
  have hsqrt_rad : Real.sqrt ε ≤ ζ / (4 * B_rad) := by
    have h := Real.sqrt_le_sqrt (hε_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [Real.sqrt_sq (by positivity)] at h
  have hε_tr : ε ≤ 1 / (2 * B_tr) := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη_pos : 0 < η_gd := by dsimp only [η_gd]; positivity
  have hη_le : η_gd ≤ 1 / sb.beta :=
    (mul_le_of_le_one_right (one_div_pos.mpr hβ).le hε_lt1.le).trans_eq (by ring)
  let Δ : ℕ → ℝ := fun k ↦ f (gdIter k) - f (Φ (gdIter k))
  have hΔ0_nn : 0 ≤ Δ 0 := gap_nonneg_of_mem hnb sb hxHat
  have hsqrt_Δ0 : Real.sqrt (Δ 0) ≤ (sb.beta / Real.sqrt (2 * α)) * C_init * Real.sqrt ε :=
    (local_pl_and_lipschitz_bounds hnb sb hxHat).2.1.trans
      ((mul_le_mul_of_nonneg_left hflat.1 (by positivity)).trans_eq (by ring))
  have h2α_eq : Real.sqrt (2 / α) * (1 / Real.sqrt (2 * α)) = 1 / α := by
    have hsqα : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr hα).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    linarith only [hsqα]
  have h2α_beta : Real.sqrt (2 / α) * (sb.beta / Real.sqrt (2 * α)) = sb.beta / α := by
    rw [show Real.sqrt (2 / α) * (sb.beta / Real.sqrt (2 * α)) =
      sb.beta * (Real.sqrt (2 / α) * (1 / Real.sqrt (2 * α))) by ring, h2α_eq]; ring
  rcases eq_or_lt_of_le hΔ0_nn with hΔ0_zero | hΔ0_pos
  · have hdist0 : ‖xHat - Φ xHat‖ ≤ ε := by
      have h1 := (local_pl_and_lipschitz_bounds hnb sb hxHat).1
      change ‖xHat - Φ xHat‖ ≤ Real.sqrt (2 / α) * Real.sqrt (Δ 0) at h1
      rw [← hΔ0_zero, Real.sqrt_zero, mul_zero] at h1; exact h1.trans hε_pos.le
    have hlog_nn : 0 ≤ Real.log (1 / ε) := zero_le_one.trans hlog_ge1
    refine ⟨0, ?_, hxHat, hdist0, hflat.2.trans (half_le_self (Real.sqrt_nonneg ε))⟩
    rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) hlog_nn
  · have hα_le_β := alpha_le_beta_of_gap_pos hnb sb hxHat hΔ0_pos
    have hαη_le1 : α * η_gd ≤ 1 :=
      (mul_le_mul_of_nonneg_right hα_le_β hη_pos.le).trans ((le_div_iff₀' hβ).mp hη_le)
    have hq_nn : 0 ≤ 1 - α * η_gd := sub_nonneg.mpr hαη_le1
    have hq_le1 : 1 - α * η_gd ≤ 1 := sub_le_self _ (by positivity)
    have h2Δ0 : Real.sqrt (2 / α) * Real.sqrt (Δ 0) ≤ (sb.beta / α) * C_init * Real.sqrt ε :=
      (mul_le_mul_of_nonneg_left hsqrt_Δ0 (Real.sqrt_nonneg _)).trans_eq
        (by rw [← mul_assoc, ← mul_assoc, h2α_beta])
    have hB_rad_le : B_rad * Real.sqrt ε ≤ ζ / 4 :=
      (mul_le_mul_of_nonneg_left hsqrt_rad (by positivity)).trans_eq
        (by field_simp [(by positivity : B_rad ≠ 0)])
    have hrad_pl : ‖xHat - Φ xHat‖ +
        (2 * sb.beta / (α * η_gd)) * η_gd * Real.sqrt (2 / α) * Real.sqrt (Δ 0) < ζ := by
      have h3 : (2 * sb.beta / (α * η_gd)) * η_gd * Real.sqrt (2 / α) * Real.sqrt (Δ 0) ≤
          (2 * sb.beta ^ 2 / α ^ 2) * C_init * Real.sqrt ε := by
        rw [show (2 * sb.beta / (α * η_gd)) * η_gd * Real.sqrt (2 / α) * Real.sqrt (Δ 0) =
          (2 * sb.beta / α) * (Real.sqrt (2 / α) * Real.sqrt (Δ 0)) by
            field_simp [hα.ne', hη_pos.ne']]
        exact (mul_le_mul_of_nonneg_left h2Δ0 (by positivity)).trans_eq (by ring)
      linarith only [hflat.1, h3, hB_rad_le, hζ, show B_rad * Real.sqrt ε =
        C_init * Real.sqrt ε + (2 * sb.beta ^ 2 / α ^ 2) * C_init * Real.sqrt ε by
          dsimp only [B_rad]; ring]
    obtain ⟨hgd_inv, T_gd, hT_gd_le, hT_gd_grad⟩ :=
      gradient_descent_pl_convergence hnb sb hxHat hη_pos hη_le (by positivity : 0 < α * ε) hrad_pl
    refine ⟨T_gd, ?_, (hgd_inv T_gd).1, ?_, ?_⟩
    · let M0 := Real.sqrt (2 * sb.beta ^ 2 / α) * Real.sqrt (Δ 0)
      have hM0_pos : 0 < M0 :=
        mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hΔ0_pos)
      have hM0_le : M0 ≤ (sb.beta ^ 2 / α) * C_init * Real.sqrt ε := by
        dsimp only [M0]
        rw [show 2 * sb.beta ^ 2 / α = sb.beta ^ 2 * (2 / α) by ring, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq hβ.le, mul_assoc]
        exact (mul_le_mul_of_nonneg_left h2Δ0 hβ.le).trans_eq (by ring)
      have hratio_le : M0 / (α * ε) ≤ R_log * (1 / ε) := by
        calc M0 / (α * ε)
            ≤ ((sb.beta ^ 2 / α) * C_init * Real.sqrt ε) / (α * ε) :=
              div_le_div_of_nonneg_right hM0_le (by positivity)
          _ = R_log * (Real.sqrt ε * (1 / ε)) := by
              dsimp only [R_log]; field_simp [hα.ne', hε_pos.ne']
          _ ≤ R_log * (1 * (1 / ε)) := by gcongr
          _ = R_log * (1 / ε) := by ring
      have hlog_le : Real.log (M0 / (α * ε)) ≤
          (max 0 (Real.log R_log) + 1) * Real.log (1 / ε) := by
        calc Real.log (M0 / (α * ε)) ≤ Real.log (R_log * (1 / ε)) :=
              Real.log_le_log (div_pos hM0_pos (by positivity)) hratio_le
          _ = Real.log R_log + Real.log (1 / ε) := Real.log_mul (by positivity) (by positivity)
          _ ≤ max 0 (Real.log R_log) * Real.log (1 / ε) + Real.log (1 / ε) :=
              add_le_add
                ((le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left _ _) hlog_ge1))
                le_rfl
          _ = (max 0 (Real.log R_log) + 1) * Real.log (1 / ε) := by ring
      have h2_eq : 2 / (α * η_gd) = (2 * sb.beta / α) * ε⁻¹ := by
        dsimp only [η_gd, c_gd]; field_simp [hα.ne', hβ.ne', hε_pos.ne']
      have hterm1 : max 0 ((2 / (α * η_gd)) * Real.log (M0 / (α * ε))) ≤
          ((2 * sb.beta / α) * (max 0 (Real.log R_log) + 1)) * ε⁻¹ * Real.log (1 / ε) :=
        max_le (by positivity) (h2_eq ▸ (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq
          (by ring))
      have h1_le : (1 : ℝ) ≤ 1 * ε⁻¹ * Real.log (1 / ε) := by
        simpa only [one_mul] using one_le_mul_of_one_le_of_one_le hε_inv_ge1 hlog_ge1
      exact hT_gd_le.trans ((add_le_add hterm1 h1_le).trans_eq (by dsimp only [C_gd]; ring))
    · exact (local_pl_and_lipschitz_bounds hnb sb (hgd_inv T_gd).1).2.2.1.trans
        ((mul_le_mul_of_nonneg_left hT_gd_grad (by positivity)).trans_eq (by field_simp [hα.ne']))
    · have hPhi_dist : ‖Φ (gdIter T_gd) - Φ xHat‖ ≤
          (sb.bound_d2Phi * sb.beta * C_init ^ 2 / (2 * α)) * ε ^ 2 := by
        have hstep : ∀ k : ℕ, ‖Φ (gdIter (k + 1)) - Φ (gdIter k)‖ ≤
            sb.bound_d2Phi * η_gd * (Δ k - Δ (k + 1)) := fun k ↦ by
          have hk_mem := (hgd_inv k).1
          have hΔk_le : Δ k ≤ Δ 0 :=
            (hgd_inv k).2.trans (mul_le_of_le_one_left hΔ0_nn (pow_le_one₀ hq_nn hq_le1))
          have hk_dist : ‖gdIter k - Φ (gdIter k)‖ < ζ / 3 := by
            have h3 := ((local_pl_and_lipschitz_bounds hnb sb hk_mem).1.trans
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΔk_le)
                (Real.sqrt_nonneg _))).trans h2Δ0
            have hle1 : sb.beta / α ≤ 1 + 2 * sb.beta ^ 2 / α ^ 2 := by
              have h1 : sb.beta / α ≤ 1 + (sb.beta / α) ^ 2 := by
                nlinarith [sq_nonneg (sb.beta / α - 1)]
              have h2 : (sb.beta / α) ^ 2 = sb.beta ^ 2 / α ^ 2 := by ring
              have hnn : 0 ≤ sb.beta ^ 2 / α ^ 2 := by positivity
              calc sb.beta / α ≤ 1 + (sb.beta / α) ^ 2 := h1
                _ = 1 + sb.beta ^ 2 / α ^ 2 := by rw [h2]
                _ ≤ 1 + 2 * (sb.beta ^ 2 / α ^ 2) := by linarith only [hnn]
                _ = 1 + 2 * sb.beta ^ 2 / α ^ 2 := by ring
            have hle_B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle1 hC_init.le)
              (Real.sqrt_nonneg ε)
            have hB_eq : B_rad * Real.sqrt ε =
                (1 + 2 * sb.beta ^ 2 / α ^ 2) * C_init * Real.sqrt ε := by
              dsimp [B_rad]
            linarith only [h3, hle_B, hB_rad_le, hζ, hB_eq]
          have hiter_eq : gdIter (k + 1) = gdIter k - η_gd • gradient f (gdIter k) :=
            Function.iterate_succ_apply' (fun z ↦ z - η_gd • gradient f z) k xHat
          have hk1_dist : ‖gdIter (k + 1) - Φ (gdIter k)‖ < ζ := by
            have hsub : gdIter (k + 1) - Φ (gdIter k) =
                (gdIter k - Φ (gdIter k)) - η_gd • gradient f (gdIter k) := by rw [hiter_eq]; abel
            have hβη : η_gd * sb.beta ≤ 1 := (le_div_iff₀ hβ).mp hη_le
            have hηg : ‖η_gd • gradient f (gdIter k)‖ ≤ ‖gdIter k - Φ (gdIter k)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
              calc η_gd * ‖gradient f (gdIter k)‖
                  ≤ η_gd * (sb.beta * ‖gdIter k - Φ (gdIter k)‖) :=
                    mul_le_mul_of_nonneg_left (local_pl_and_lipschitz_bounds hnb sb hk_mem).2.2.2.1
                      hη_pos.le
                _ = (η_gd * sb.beta) * ‖gdIter k - Φ (gdIter k)‖ := by ring
                _ ≤ 1 * ‖gdIter k - Φ (gdIter k)‖ := mul_le_mul_of_nonneg_right hβη (norm_nonneg _)
                _ = ‖gdIter k - Φ (gdIter k)‖ := one_mul _
            have htri_step :=
              hsub ▸ norm_sub_le (gdIter k - Φ (gdIter k)) (η_gd • gradient f (gdIter k))
            linarith only [htri_step, hηg, hk_dist, hζ]
          have hseg := segment_subset_thickening_of_ball_Phi hnb hk_mem
            (hk_dist.trans (by linarith only [hζ])) hk1_dist
          have hseg' : segment ℝ (gdIter k) (gdIter k - η_gd • (gradient f (gdIter k) + 0)) ⊆
              Metric.thickening ζ XStar := by rwa [add_zero, ← hiter_eq]
          have hPhi_norm : ‖Φ (gdIter (k + 1)) - Φ (gdIter k)‖ ≤
              (sb.bound_d2Phi / 2) * η_gd ^ 2 * ‖gradient f (gdIter k)‖ ^ 2 := by
            have he := (Phi_sub_Phi_estimates hnb sb hη_pos (inner_zero_left _)
              (by simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                mul_zero]; positivity) hseg').1
            simpa only [add_zero, ← hiter_eq, map_zero, smul_zero, sub_zero, norm_zero,
              zero_pow two_ne_zero] using he
          have hdesc := perturbed_descent_step hnb sb hη_pos hη_le (inner_zero_left _) hseg'
          simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero] at hdesc
          rw [← hiter_eq] at hdesc
          have hPhi_eq : f (Φ (gdIter (k + 1))) = f (Φ (gdIter k)) :=
            f_Phi_eq_of_segment_mem hnb hseg
          have hgrad_le : (1 / 2) * η_gd * ‖gradient f (gdIter k)‖ ^ 2 ≤ Δ k - Δ (k + 1) := by
            dsimp only [Δ]; linarith only [hdesc, hPhi_eq]
          calc ‖Φ (gdIter (k + 1)) - Φ (gdIter k)‖
              ≤ (sb.bound_d2Phi / 2) * η_gd ^ 2 * ‖gradient f (gdIter k)‖ ^ 2 := hPhi_norm
            _ = (sb.bound_d2Phi * η_gd) * ((1 / 2) * η_gd * ‖gradient f (gdIter k)‖ ^ 2) := by ring
            _ ≤ (sb.bound_d2Phi * η_gd) * (Δ k - Δ (k + 1)) :=
                mul_le_mul_of_nonneg_left hgrad_le (mul_pos hd2Phi hη_pos).le
        have hΔT_nn : 0 ≤ Δ T_gd := gap_nonneg_of_mem hnb sb (hgd_inv T_gd).1
        have hΔT_le : Δ T_gd ≤ Δ 0 :=
          (hgd_inv T_gd).2.trans (mul_le_of_le_one_left hΔ0_nn (pow_le_one₀ hq_nn hq_le1))
        have hΔ0_sq : Δ 0 ≤ (sb.beta ^ 2 / (2 * α)) * C_init ^ 2 * ε := by
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_Δ0 2
          rw [Real.sq_sqrt hΔ0_nn, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt hε_pos.le] at hsq
          exact hsq.trans_eq (by ring)
        have hgd0 : gdIter 0 = xHat := rfl
        calc ‖Φ (gdIter T_gd) - Φ xHat‖
            = ‖∑ k ∈ Finset.range T_gd, (Φ (gdIter (k + 1)) - Φ (gdIter k))‖ := by
              rw [Finset.sum_range_sub (fun k ↦ Φ (gdIter k)) T_gd, hgd0]
          _ ≤ ∑ k ∈ Finset.range T_gd, sb.bound_d2Phi * η_gd * (Δ k - Δ (k + 1)) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hstep k)
          _ = sb.bound_d2Phi * η_gd * (Δ 0 - Δ T_gd) := by
              rw [← Finset.mul_sum, Finset.sum_range_sub' Δ T_gd]
          _ ≤ sb.bound_d2Phi * ((1 / sb.beta) * ε) * ((sb.beta ^ 2 / (2 * α)) * C_init ^ 2 * ε) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (le_refl η_gd) (by positivity))
                ((sub_le_self _ hΔT_nn).trans hΔ0_sq) (sub_nonneg.mpr hΔT_le) (by positivity)
          _ = (sb.bound_d2Phi * sb.beta * C_init ^ 2 / (2 * α)) * ε ^ 2 := by
              field_simp [hβ.ne', hα.ne']
      have hy1 : Φ (gdIter T_gd) ∈ XStar := hnb.Phi_mem_xStar _ (hgd_inv T_gd).1
      have hy0 : Φ xHat ∈ XStar := hnb.Phi_mem_xStar _ hxHat
      have hlip := lipschitz_adjoint_fderiv_Phi_gradient_normalizedHessianTrace hnb.contDiffOn_f sb
        (Metric.self_subset_thickening hζ XStar hy1) (Metric.self_subset_thickening hζ XStar hy0)
      rw [(isSelfAdjoint_fderiv_Phi_of_mem_xStar hnb sb hy1).adjoint_eq,
        (isSelfAdjoint_fderiv_Phi_of_mem_xStar hnb sb hy0).adjoint_eq,
        ← gradient_normalizedHessianTrace_comp_eq_fderiv_of_mem_xStar hnb sb hy1,
        ← gradient_normalizedHessianTrace_comp_eq_fderiv_of_mem_xStar hnb sb hy0] at hlip
      have hε_le_sqrt : ε ≤ Real.sqrt ε := by
        calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
          _ ≤ 1 * Real.sqrt ε := mul_le_mul_of_nonneg_right hsqrt_le1 (Real.sqrt_nonneg ε)
          _ = Real.sqrt ε := one_mul _
      have hBtr_le : B_tr * ε ^ 2 ≤ Real.sqrt ε / 2 := by
        calc B_tr * ε ^ 2 = (B_tr * ε) * ε := by ring
          _ ≤ (1 / 2) * Real.sqrt ε :=
              mul_le_mul
                ((mul_le_mul_of_nonneg_left hε_tr (by positivity : 0 ≤ B_tr)).trans_eq
                  (by field_simp [(by positivity : B_tr ≠ 0)]))
                hε_le_sqrt hε_pos.le (by positivity)
          _ = Real.sqrt ε / 2 := by ring
      have hdiff_le := hlip.trans ((mul_le_mul_of_nonneg_left hPhi_dist hL0_f.le).trans
        (hBtr_le.trans_eq' (by dsimp only [B_tr, L0_f]; ring)))
      have htri := norm_add_le (gradient (normalizedHessianTrace f ∘ Φ) (Φ (gdIter T_gd)) -
        gradient (normalizedHessianTrace f ∘ Φ) (Φ xHat))
        (gradient (normalizedHessianTrace f ∘ Φ) (Φ xHat))
      rw [sub_add_cancel] at htri
      linarith only [htri, hdiff_le, hflat.2]

end GDRefinement

end Papers.arxiv_2305_15659
