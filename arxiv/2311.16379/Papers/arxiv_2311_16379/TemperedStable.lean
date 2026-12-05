module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, "Enhanced Fractional Fourier
   Transform (FRFT) scheme based on closed Newton-Cotes rules", arXiv:2311.16379,
   https://arxiv.org/abs/2311.16379. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FastFourier.DiscreteFractional
public import PaperLib.NumericalAnalysis.Quadrature.NewtonCotesWeights
public import PaperLib.Probability.LevyProcess.GeneralizedTemperedStable.Basic
public import PaperLib.Probability.LevyProcess.GeneralizedTemperedStable.CharExp
public import PaperLib.Probability.LevyProcess.GeneralizedTemperedStable.Tails
public import TauCeti.Analysis.Bochner.CharFun.Inversion

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Generalized Tempered Stable (GTS) Distribution (Section 4.2)

This module formalizes Section 4.2 of A. H. Nzokem, *Enhanced Fractional Fourier Transform (FRFT)
scheme based on closed Newton-Cotes rules* (`arXiv:2311.16379`), using the canonical
`ProbabilityTheory.GTSParameters`, `ProbabilityTheory.gtsCharExp`, `ProbabilityTheory.gtsMeasure`,
and `MeasureTheory.Measure.charFunDensity` frameworks:

1. **Table 3 GTS & GTS\* parameters (`tab3`)**: concrete parameter records `table3GTS` and
   `table3GTSStar`, proofs of `IsInterior`, finite variation, infinite jump activity, finite mean,
   and two-sided exponential moments.
2. **Literal `eq:l27` missing-`i` disproof and sharp repair**: the printed formula
   `literalGtsCharExp` omits `i` in `((λ₋ + ξ)^β₋ - λ₋^β₋)`, violating Hermitian symmetry
   `φ(-ξ) = star (φ ξ)` for every interior GTS parameter vector `p` (disproved in full generality
   and concretely at `table3GTS` and `table3GTSStar`). The repaired exponent
   `ProbabilityTheory.gtsCharExp` satisfies Hermitian symmetry and equals the characteristic
   exponent of `gtsMeasure p 1`.
3. **Subordinator decomposition, characteristic function, and Fourier inversion (`eq:l2`)**:
   independent subordinator representation `μ + X₊ - X₋`, Fourier transform identity
   `F[f](ξ) = ϑ(-ξ)`, continuous bounded inversion density matching
   `(2π)⁻¹ ∫ exp (i y x + Ψ(-x)) dx` (including the 0.8-year risk-neutral marginals), and
   algebraic factorization of the composite Newton-Cotes FRFT sum applied to `F[f]`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2311_16379

/-! ### 1. Table 3 GTS and GTS* Parameter Estimations -/

section Table3Parameters

/-- Empirical GTS MLE parameter estimation from row 1 of Table 3 (`tab3`). -/
def table3GTS : GTSParameters where
  μ := -693477 / 1000000
  βPos := 682290 / 1000000
  βNeg := 242579 / 1000000
  αPos := 458582 / 1000000
  αNeg := 414443 / 1000000
  lamPos := 822222 / 1000000
  lamNeg := 727607 / 1000000

/-- Definitional unfolding of `table3GTS`. -/
theorem table3GTS_def :
    table3GTS =
      ⟨-693477 / 1000000, 682290 / 1000000, 242579 / 1000000,
        458582 / 1000000, 414443 / 1000000, 822222 / 1000000, 727607 / 1000000⟩ := by
  rw [table3GTS]

/-- Risk-neutral (EMM) GTS\* parameter estimation from row 2 of Table 3 (`tab3`). -/
def table3GTSStar : GTSParameters where
  μ := -208043 / 1000000
  βPos := 682290 / 1000000
  βNeg := 242579 / 1000000
  αPos := 594234 / 1000000
  αNeg := 4068436 / 1000000
  lamPos := 84667097 / 1000000
  lamNeg := 70315910 / 1000000

/-- Definitional unfolding of `table3GTSStar`. -/
theorem table3GTSStar_def :
    table3GTSStar =
      ⟨-208043 / 1000000, 682290 / 1000000, 242579 / 1000000,
        594234 / 1000000, 4068436 / 1000000, 84667097 / 1000000, 70315910 / 1000000⟩ := by
  rw [table3GTSStar]

/-- `table3GTS` satisfies all strict interior GTS admissibility bounds. -/
theorem table3GTS_isInterior : table3GTS.IsInterior := by
  rw [GTSParameters.isInterior_iff, table3GTS_def]
  norm_num

/-- `table3GTSStar` satisfies all strict interior GTS admissibility bounds. -/
theorem table3GTSStar_isInterior : table3GTSStar.IsInterior := by
  rw [GTSParameters.isInterior_iff, table3GTSStar_def]
  norm_num

/-- The Lévy measure of any interior GTS parameter vector has finite variation and infinite jump
activity, and its unit-time law has a finite mean and two-sided exponential moments. -/
theorem gts_interior_activity_variation_moments {p : GTSParameters} (hp : p.IsInterior) :
    IsFiniteVariationLevyMeasure (gtsLevyMeasure p) ∧
      gtsLevyMeasure p Set.univ = ⊤ ∧
      Integrable id (gtsMeasure p 1) ∧
      ∀ θ : ℝ, -p.lamNeg < θ → θ < p.lamPos →
        Integrable (fun y : ℝ ↦ Real.exp (θ * y)) (gtsMeasure p 1) :=
  ⟨isFiniteVariationLevyMeasure_gtsLevyMeasure hp.isFiniteVar
      (Or.inr (Or.inl hp.2.2.2.2.2.2.1)) (Or.inr (Or.inl hp.2.2.2.2.2.2.2)),
    gtsLevyMeasure_univ_eq_top hp.isFiniteVar (add_pos hp.2.2.2.2.1 hp.2.2.2.2.2.1),
    integrable_id_gtsMeasure hp,
    fun _ hneg hpos ↦ integrable_exp_mul_gtsMeasure hp hneg hpos⟩

/-- Table 3 GTS parameters exhibit finite variation, infinite activity, finite mean, and
exponential moments on `(-λ₋, λ₊)`. -/
theorem table3GTS_regularity :
    IsFiniteVariationLevyMeasure (gtsLevyMeasure table3GTS) ∧
      gtsLevyMeasure table3GTS Set.univ = ⊤ ∧
      Integrable id (gtsMeasure table3GTS 1) ∧
      ∀ θ : ℝ, -table3GTS.lamNeg < θ → θ < table3GTS.lamPos →
        Integrable (fun y : ℝ ↦ Real.exp (θ * y)) (gtsMeasure table3GTS 1) :=
  gts_interior_activity_variation_moments table3GTS_isInterior

/-- Table 3 GTS\* parameters exhibit finite variation, infinite activity, finite mean, and
exponential moments on `(-λ₋, λ₊)`. -/
theorem table3GTSStar_regularity :
    IsFiniteVariationLevyMeasure (gtsLevyMeasure table3GTSStar) ∧
      gtsLevyMeasure table3GTSStar Set.univ = ⊤ ∧
      Integrable id (gtsMeasure table3GTSStar 1) ∧
      ∀ θ : ℝ, -table3GTSStar.lamNeg < θ → θ < table3GTSStar.lamPos →
        Integrable (fun y : ℝ ↦ Real.exp (θ * y)) (gtsMeasure table3GTSStar 1) :=
  gts_interior_activity_variation_moments table3GTSStar_isInterior

end Table3Parameters

/-! ### 2. Literal `eq:l27` Missing-`i` Disproof and Repaired Exponent -/

section EqL27DisproofAndRepair

/-- Literal printed characteristic exponent from `eq:l27` (`Enhanced_FRFT.tex:656`), which omits
the imaginary unit `i` inside `(λ₋ + ξ)^β₋`. -/
def literalGtsCharExp (p : GTSParameters) (ξ : ℝ) : ℂ :=
  Complex.I * p.μ * ξ +
    p.αPos * Complex.Gamma (-p.βPos) *
      (((p.lamPos : ℂ) - Complex.I * ξ) ^ (p.βPos : ℂ) - (p.lamPos : ℂ) ^ (p.βPos : ℂ)) +
    p.αNeg * Complex.Gamma (-p.βNeg) *
      (((p.lamNeg : ℂ) + ξ) ^ (p.βNeg : ℂ) - (p.lamNeg : ℂ) ^ (p.βNeg : ℂ))

/-- Definitional unfolding of `literalGtsCharExp`. -/
theorem literalGtsCharExp_def (p : GTSParameters) (ξ : ℝ) :
    literalGtsCharExp p ξ =
      Complex.I * p.μ * ξ +
        p.αPos * Complex.Gamma (-p.βPos) *
          (((p.lamPos : ℂ) - Complex.I * ξ) ^ (p.βPos : ℂ) - (p.lamPos : ℂ) ^ (p.βPos : ℂ)) +
        p.αNeg * Complex.Gamma (-p.βNeg) *
          (((p.lamNeg : ℂ) + ξ) ^ (p.βNeg : ℂ) - (p.lamNeg : ℂ) ^ (p.βNeg : ℂ)) := by
  rw [literalGtsCharExp]

private lemma gamma_neg_lt_zero_of_Ioo {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Real.Gamma (-β) < 0 := by
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hβ0.ne')
  rw [show -β + 1 = 1 - β by ring] at hrec
  have hpos : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  nlinarith

private lemma slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hz)

private lemma cpow_conj_real_exp {z : ℂ} (hz : z ∈ Complex.slitPlane) (r : ℝ) :
    star (z ^ (r : ℂ)) = (star z) ^ (r : ℂ) := by
  have hz' : starRingEnd ℂ z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff] at hz ⊢
    rcases hz with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  simpa [Complex.star_def, Complex.conj_ofReal] using
    (Complex.cpow_conj (starRingEnd ℂ z) (r : ℂ) (Complex.mem_slitPlane_iff_arg.mp hz').1).symm

private lemma real_cpow_of_pos {x y : ℝ} (hx : 0 < x) :
    ((x : ℂ) ^ (y : ℂ)) = ((x ^ y : ℝ) : ℂ) :=
  (Complex.ofReal_cpow hx.le y).symm

/-- For every interior GTS parameter vector `p`, the literal `eq:l27` formula has unequal real parts
at `±(p.lamNeg / 2)`, and hence fails Hermitian symmetry for both the exponent and its exponential
and cannot be the characteristic function of any probability measure on `ℝ`. -/
theorem eq_l27_literal_missing_i_false {p : GTSParameters} (hp : p.IsInterior) :
    (literalGtsCharExp p (-(p.lamNeg / 2))).re ≠ (literalGtsCharExp p (p.lamNeg / 2)).re ∧
      literalGtsCharExp p (-(p.lamNeg / 2)) ≠ star (literalGtsCharExp p (p.lamNeg / 2)) ∧
      Complex.exp (literalGtsCharExp p (-(p.lamNeg / 2))) ≠
        star (Complex.exp (literalGtsCharExp p (p.lamNeg / 2))) ∧
      ∀ P : Measure ℝ, IsProbabilityMeasure P →
        (fun ξ ↦ Complex.exp (literalGtsCharExp p ξ)) ≠ charFun P := by
  let ξ : ℝ := p.lamNeg / 2
  have hlamNeg_sub : 0 < p.lamNeg - ξ := by dsimp [ξ]; linarith [hp.2.2.2.2.2.2.2]
  have hlamNeg_three_half : 0 < p.lamNeg + ξ := by dsimp [ξ]; linarith [hp.2.2.2.2.2.2.2]
  have hpos_conj :
      star ((p.lamPos : ℂ) - Complex.I * (ξ : ℂ)) =
        (p.lamPos : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) := by
    simp [Complex.conj_ofReal]
  have hpos_term_conj :
      star (((p.lamPos : ℂ) - Complex.I * (ξ : ℂ)) ^ (p.βPos : ℂ) -
          (p.lamPos : ℂ) ^ (p.βPos : ℂ)) =
        ((p.lamPos : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ)) ^ (p.βPos : ℂ) -
          (p.lamPos : ℂ) ^ (p.βPos : ℂ) := by
    rw [star_sub, cpow_conj_real_exp (slitPlane_of_re_pos (by simp [hp.2.2.2.2.2.2.1])), hpos_conj,
      cpow_conj_real_exp (slitPlane_of_re_pos (by simp [hp.2.2.2.2.2.2.1]))]
    simp [Complex.conj_ofReal]
  have hre_pos_eq :
      ((p.αPos : ℂ) * Complex.Gamma (-p.βPos) *
          (((p.lamPos : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ)) ^ (p.βPos : ℂ) -
            (p.lamPos : ℂ) ^ (p.βPos : ℂ))).re =
        ((p.αPos : ℂ) * Complex.Gamma (-p.βPos) *
          (((p.lamPos : ℂ) - Complex.I * (ξ : ℂ)) ^ (p.βPos : ℂ) -
            (p.lamPos : ℂ) ^ (p.βPos : ℂ))).re := by
    have hc : star ((p.αPos : ℂ) * Complex.Gamma (-p.βPos) *
        (((p.lamPos : ℂ) - Complex.I * (ξ : ℂ)) ^ (p.βPos : ℂ) -
          (p.lamPos : ℂ) ^ (p.βPos : ℂ))) =
        (p.αPos : ℂ) * Complex.Gamma (-p.βPos) *
          (((p.lamPos : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ)) ^ (p.βPos : ℂ) -
            (p.lamPos : ℂ) ^ (p.βPos : ℂ)) := by
      rw [star_mul, star_mul, hpos_term_conj, Complex.star_def, ← Complex.Gamma_conj,
        Complex.conj_ofReal]
      simp [Complex.conj_ofReal]
      ring
    rw [← hc]
    exact Complex.conj_re _
  have hneg_re_neg :
      ((p.αNeg : ℂ) * Complex.Gamma (-p.βNeg) *
          (((p.lamNeg : ℂ) + ((-ξ : ℝ) : ℂ)) ^ (p.βNeg : ℂ) -
            (p.lamNeg : ℂ) ^ (p.βNeg : ℂ))).re =
        p.αNeg * Real.Gamma (-p.βNeg) *
          ((p.lamNeg - ξ) ^ p.βNeg - p.lamNeg ^ p.βNeg) := by
    have hsum : ((p.lamNeg : ℂ) + ((-ξ : ℝ) : ℂ)) = ((p.lamNeg - ξ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsum, real_cpow_of_pos hlamNeg_sub,
      real_cpow_of_pos hp.2.2.2.2.2.2.2, ← Complex.ofReal_neg, Complex.Gamma_ofReal]
    norm_cast
  have hneg_re_pos :
      ((p.αNeg : ℂ) * Complex.Gamma (-p.βNeg) *
          (((p.lamNeg : ℂ) + (ξ : ℂ)) ^ (p.βNeg : ℂ) -
            (p.lamNeg : ℂ) ^ (p.βNeg : ℂ))).re =
        p.αNeg * Real.Gamma (-p.βNeg) *
          ((p.lamNeg + ξ) ^ p.βNeg - p.lamNeg ^ p.βNeg) := by
    have hsum : ((p.lamNeg : ℂ) + (ξ : ℂ)) = ((p.lamNeg + ξ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsum, real_cpow_of_pos hlamNeg_three_half, real_cpow_of_pos hp.2.2.2.2.2.2.2,
      ← Complex.ofReal_neg, Complex.Gamma_ofReal]
    norm_cast
  have hrpow_lt : (p.lamNeg - ξ) ^ p.βNeg < (p.lamNeg + ξ) ^ p.βNeg :=
    Real.rpow_lt_rpow hlamNeg_sub.le (by dsimp [ξ]; linarith [hp.2.2.2.2.2.2.2]) hp.2.2.1
  have hcoef_neg : p.αNeg * Real.Gamma (-p.βNeg) < 0 :=
    mul_neg_of_pos_of_neg hp.2.2.2.2.2.1 (gamma_neg_lt_zero_of_Ioo hp.2.2.1 hp.2.2.2.1)
  have hre_ne :
      (literalGtsCharExp p (-ξ)).re ≠ (literalGtsCharExp p ξ).re := by
    rw [literalGtsCharExp_def, literalGtsCharExp_def,
      Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re]
    have hi1 : (Complex.I * (p.μ : ℂ) * ((-ξ : ℝ) : ℂ)).re = 0 := by simp
    have hi2 : (Complex.I * (p.μ : ℂ) * (ξ : ℂ)).re = 0 := by simp
    rw [hi1, hi2, zero_add, zero_add, hre_pos_eq, hneg_re_neg, hneg_re_pos]
    intro heq
    have hdiff :
        p.αNeg * Real.Gamma (-p.βNeg) * ((p.lamNeg - ξ) ^ p.βNeg - (p.lamNeg + ξ) ^ p.βNeg) =
          0 := by
      linarith
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact hcoef_neg.ne h0
    · linarith
  have hexp_ne :
      literalGtsCharExp p (-ξ) ≠ star (literalGtsCharExp p ξ) := by
    intro h
    exact hre_ne (by simpa [Complex.conj_re] using congrArg Complex.re h)
  have hcexp_ne :
      Complex.exp (literalGtsCharExp p (-ξ)) ≠ star (Complex.exp (literalGtsCharExp p ξ)) := by
    intro h
    have hnorm := congrArg norm h
    rw [norm_star, Complex.norm_exp, Complex.norm_exp] at hnorm
    exact hre_ne (Real.exp_injective hnorm)
  refine ⟨hre_ne, hexp_ne, hcexp_ne, fun P _ heq ↦ ?_⟩
  have hcf_conj : charFun P (-ξ) = star (charFun P ξ) := by
    rw [charFun_apply_real, charFun_apply_real, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  have hleft : Complex.exp (literalGtsCharExp p (-ξ)) = charFun P (-ξ) := congrFun heq (-ξ)
  have hright : Complex.exp (literalGtsCharExp p ξ) = charFun P ξ := congrFun heq ξ
  exact hcexp_ne (hleft.trans (hcf_conj.trans (congrArg star hright.symm)))

/-- Concrete counterexample to the literal `eq:l27` formula on Table 3 `GTS` parameters:
at `ξ = table3GTS.lamNeg / 2`, it violates Hermitian symmetry and cannot be a characteristic
function of any probability measure (or of `gtsMeasure table3GTS 1`). -/
theorem eq_l27_table3GTS_false :
    Complex.exp (literalGtsCharExp table3GTS (-(table3GTS.lamNeg / 2))) ≠
        star (Complex.exp (literalGtsCharExp table3GTS (table3GTS.lamNeg / 2))) ∧
      ∀ P : Measure ℝ, IsProbabilityMeasure P →
        (fun ξ ↦ Complex.exp (literalGtsCharExp table3GTS ξ)) ≠ charFun P :=
  ⟨(eq_l27_literal_missing_i_false table3GTS_isInterior).2.2.1,
    (eq_l27_literal_missing_i_false table3GTS_isInterior).2.2.2⟩

/-- Concrete counterexample to the literal `eq:l27` formula on Table 3 `GTS*` parameters. -/
theorem eq_l27_table3GTSStar_false :
    Complex.exp (literalGtsCharExp table3GTSStar (-(table3GTSStar.lamNeg / 2))) ≠
        star (Complex.exp (literalGtsCharExp table3GTSStar (table3GTSStar.lamNeg / 2))) ∧
      ∀ P : Measure ℝ, IsProbabilityMeasure P →
        (fun ξ ↦ Complex.exp (literalGtsCharExp table3GTSStar ξ)) ≠ charFun P :=
  ⟨(eq_l27_literal_missing_i_false table3GTSStar_isInterior).2.2.1,
    (eq_l27_literal_missing_i_false table3GTSStar_isInterior).2.2.2⟩

/-- **Repaired `eq:l27` (`gtsCharExp`)**: restoring the imaginary unit `i` inside
`((λ₋ + i ξ)^β₋ - λ₋^β₋)` yields exact Hermitian symmetry `Ψ(-ξ) = star (Ψ(ξ))` whenever
`0 < λ₊, λ₋`. -/
theorem eq_l27_repaired_hermitian {p : GTSParameters} (hlamPos : 0 < p.lamPos)
    (hlamNeg : 0 < p.lamNeg) (ξ : ℝ) :
    gtsCharExp p (-ξ) = star (gtsCharExp p ξ) := by
  rw [gtsCharExp_def, gtsCharExp_def]
  have h1 :
      star (Complex.I * (p.μ : ℂ) * (ξ : ℂ)) = Complex.I * (p.μ : ℂ) * ((-ξ : ℝ) : ℂ) := by
    simp [Complex.conj_ofReal]
  have hpos :
      star ((p.lamPos : ℂ) - Complex.I * (ξ : ℂ)) =
        (p.lamPos : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) := by
    simp [Complex.conj_ofReal]
  have hneg :
      star ((p.lamNeg : ℂ) + Complex.I * (ξ : ℂ)) =
        (p.lamNeg : ℂ) + Complex.I * ((-ξ : ℝ) : ℂ) := by
    simp [Complex.conj_ofReal]
  have h2 :
      star ((p.αPos : ℂ) * Complex.Gamma (-p.βPos) *
          (((p.lamPos : ℂ) - Complex.I * (ξ : ℂ)) ^ (p.βPos : ℂ) -
            (p.lamPos : ℂ) ^ (p.βPos : ℂ))) =
        (p.αPos : ℂ) * Complex.Gamma (-p.βPos) *
          (((p.lamPos : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ)) ^ (p.βPos : ℂ) -
            (p.lamPos : ℂ) ^ (p.βPos : ℂ)) := by
    rw [star_mul, star_mul, star_sub,
      cpow_conj_real_exp (slitPlane_of_re_pos (by simp [hlamPos])), hpos,
      cpow_conj_real_exp (slitPlane_of_re_pos (by simp [hlamPos])),
      Complex.star_def, ← Complex.Gamma_conj, Complex.conj_ofReal]
    simp [Complex.conj_ofReal]
    ring
  have h3 :
      star ((p.αNeg : ℂ) * Complex.Gamma (-p.βNeg) *
          (((p.lamNeg : ℂ) + Complex.I * (ξ : ℂ)) ^ (p.βNeg : ℂ) -
            (p.lamNeg : ℂ) ^ (p.βNeg : ℂ))) =
        (p.αNeg : ℂ) * Complex.Gamma (-p.βNeg) *
          (((p.lamNeg : ℂ) + Complex.I * ((-ξ : ℝ) : ℂ)) ^ (p.βNeg : ℂ) -
            (p.lamNeg : ℂ) ^ (p.βNeg : ℂ)) := by
    rw [star_mul, star_mul, star_sub,
      cpow_conj_real_exp (slitPlane_of_re_pos (by simp [hlamNeg])), hneg,
      cpow_conj_real_exp (slitPlane_of_re_pos (by simp [hlamNeg])),
      Complex.star_def, ← Complex.Gamma_conj, Complex.conj_ofReal]
    simp [Complex.conj_ofReal]
    ring
  rw [star_add, star_add, h1, h2, h3]

end EqL27DisproofAndRepair

/-! ### 3. Subordinator Decomposition, Characteristic Function, and Fourier Inversion -/

section SubordinatorAndFourierInversion

/-- **GTS subordinator decomposition (`Enhanced_FRFT.tex:654`)**: for every interior `p`, there
exist a probability space `(Ω, P)` and independent zero-drift subordinators `XPos, XNeg` with Lévy
measures `gtsPosLevyMeasure p` and `gtsNegLevyMeasure p` such that `μ + XPos 1 - XNeg 1` has
law `gtsMeasure p 1` and characteristic function `Complex.exp (gtsCharExp p ξ)`. -/
theorem gts_subordinator_decomposition {p : GTSParameters} (hp : p.IsInterior) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (XPos XNeg : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      HasZeroDriftSubordinatorLaw P XPos (gtsPosLevyMeasure p) ∧
      HasZeroDriftSubordinatorLaw P XNeg (gtsNegLevyMeasure p) ∧
      (∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → IndepFun (XPos s) (XNeg t) P) ∧
      IsLevyProcess P (fun t ω ↦ p.μ * t + XPos t ω - XNeg t ω) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t →
        P.map (fun ω ↦ p.μ * t + XPos t ω - XNeg t ω) = gtsMeasure p t) ∧
      ∀ ξ : ℝ,
        charFun (P.map (fun ω ↦ p.μ + XPos 1 ω - XNeg 1 ω)) ξ =
          Complex.exp (gtsCharExp p ξ) := by
  obtain ⟨Ω, hΩ, P, XPos, XNeg, hP, hPos, hNeg, _, hind, hLevy, hlaw⟩ :=
    exists_independent_gts_subordinator_decomposition hp.1.le hp.2.1 hp.2.2.1.le hp.2.2.2.1
      hp.2.2.2.2.1.le hp.2.2.2.2.2.1.le hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2
  refine ⟨Ω, hΩ, P, XPos, XNeg, hP, hPos, hNeg, hind, hLevy, hlaw, fun ξ ↦ ?_⟩
  have h1 := hlaw zero_le_one
  simp only [mul_one] at h1
  rw [h1, charFun_gtsMeasure hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1.le hp.2.2.2.2.2.1.le
    hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2 zero_le_one ξ]
  simp

/-- GTS characteristic function `ϑ(ξ) = exp (gtsCharExp p ξ)` (`eq:l2`). -/
def gtsCharFun (p : GTSParameters) (ξ : ℝ) : ℂ :=
  Complex.exp (gtsCharExp p ξ)

/-- Definitional unfolding of `gtsCharFun`. -/
theorem gtsCharFun_def (p : GTSParameters) (ξ : ℝ) :
    gtsCharFun p ξ = Complex.exp (gtsCharExp p ξ) := by rw [gtsCharFun]

/-- GTS Fourier transform `F[f](ξ) = ϑ(-ξ) = exp (gtsCharExp p (-ξ))` (`eq:l2`). -/
def gtsFourierTransform (p : GTSParameters) (ξ : ℝ) : ℂ :=
  gtsCharFun p (-ξ)

/-- Definitional unfolding of `gtsFourierTransform`. -/
theorem gtsFourierTransform_def (p : GTSParameters) (ξ : ℝ) :
    gtsFourierTransform p ξ = Complex.exp (gtsCharExp p (-ξ)) := by
  rw [gtsFourierTransform, gtsCharFun_def]

/-- Time-scaled GTS parameter vector for marginal law at `t > 0` (used e.g. for `t = 0.8` year
risk-neutral densities in Table 3 / `Enhanced_FRFT.tex:676`). -/
def scaleGTSParameters (p : GTSParameters) (t : ℝ) : GTSParameters where
  μ := t * p.μ
  βPos := p.βPos
  βNeg := p.βNeg
  αPos := t * p.αPos
  αNeg := t * p.αNeg
  lamPos := p.lamPos
  lamNeg := p.lamNeg

/-- Definitional unfolding of `scaleGTSParameters`. -/
theorem scaleGTSParameters_def (p : GTSParameters) (t : ℝ) :
    scaleGTSParameters p t =
      ⟨t * p.μ, p.βPos, p.βNeg, t * p.αPos, t * p.αNeg, p.lamPos, p.lamNeg⟩ := by
  rw [scaleGTSParameters]

/-- Time-scaling by `t > 0` preserves `GTSParameters.IsInterior`. -/
theorem scaleGTSParameters_isInterior {p : GTSParameters} (hp : p.IsInterior) {t : ℝ}
    (ht : 0 < t) : (scaleGTSParameters p t).IsInterior := by
  rw [GTSParameters.isInterior_iff, scaleGTSParameters_def]
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, mul_pos ht hp.2.2.2.2.1,
    mul_pos ht hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩

/-- Scaling characteristic exponent identity: `t * gtsCharExp p ξ = gtsCharExp (scale p t) ξ`. -/
theorem mul_gtsCharExp_eq_scale (p : GTSParameters) (t ξ : ℝ) :
    (t : ℂ) * gtsCharExp p ξ = gtsCharExp (scaleGTSParameters p t) ξ := by
  rw [gtsCharExp_def, gtsCharExp_def, scaleGTSParameters_def]
  push_cast
  ring

/-- Marginal law scaling identity: for interior `p` and `t > 0`,
`gtsMeasure p t = gtsMeasure (scaleGTSParameters p t) 1`. -/
theorem gtsMeasure_eq_scale_one {p : GTSParameters} (hp : p.IsInterior) {t : ℝ} (ht : 0 < t) :
    gtsMeasure p t = gtsMeasure (scaleGTSParameters p t) 1 := by
  have hp' := scaleGTSParameters_isInterior hp ht
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_gtsMeasure hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1.le hp.2.2.2.2.2.1.le
      hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2 ht.le ξ,
    charFun_gtsMeasure hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2.1 hp'.2.2.2.2.1.le hp'.2.2.2.2.2.1.le
      hp'.2.2.2.2.2.2.1 hp'.2.2.2.2.2.2.2 zero_le_one ξ,
    Complex.ofReal_one, one_mul, mul_gtsCharExp_eq_scale]

/-- Characteristic function and Fourier transform identities (`eq:l2`, `Enhanced_FRFT.tex:681`):
`charFun (gtsMeasure p 1) ξ = ϑ(ξ)` and `∫ y, exp (-i ξ y) d(gtsMeasure p 1) = F[f](ξ) = ϑ(-ξ)`. -/
theorem gts_charFun_and_fourierTransform {p : GTSParameters} (hp : p.IsInterior) (ξ : ℝ) :
    charFun (gtsMeasure p 1) ξ = gtsCharFun p ξ ∧
      charFun (gtsMeasure p 1) (-ξ) = gtsFourierTransform p ξ ∧
      ∫ y : ℝ, Complex.exp (-Complex.I * ξ * y) ∂(gtsMeasure p 1) =
        gtsFourierTransform p ξ := by
  have hcf : ∀ u : ℝ, charFun (gtsMeasure p 1) u = Complex.exp (gtsCharExp p u) := fun u ↦ by
    rw [charFun_gtsMeasure hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1.le hp.2.2.2.2.2.1.le
      hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2 zero_le_one u, Complex.ofReal_one, one_mul]
  refine ⟨hcf ξ, hcf (-ξ), ?_⟩
  rw [gtsFourierTransform_def, ← hcf (-ξ), charFun_apply_real]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  push_cast
  ring

private lemma gts_inversion_integrand_eq_charFun {p : GTSParameters} (hp : p.IsInterior)
    (y x : ℝ) :
    Complex.exp (Complex.I * y * x + gtsCharExp p (-x)) =
      Complex.exp (-((-x : ℝ) * (y : ℂ) * Complex.I)) * charFun (gtsMeasure p 1) (-x) := by
  rw [(gts_charFun_and_fourierTransform hp (-x)).1, gtsCharFun_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma gts_charFunDensity_eq_inversion {p : GTSParameters} (hp : p.IsInterior) (y : ℝ) :
    (gtsMeasure p 1).charFunDensity y =
      (2 * Real.pi)⁻¹ *
        (∫ x : ℝ, Complex.exp (Complex.I * y * x + gtsCharExp p (-x))).re ∧
      (∫ x : ℝ, Complex.exp (Complex.I * y * x + gtsCharExp p (-x))).im = 0 ∧
      ((2 * Real.pi : ℂ)⁻¹ *
          ∫ x : ℝ, Complex.exp (Complex.I * y * x + gtsCharExp p (-x)) =
        (((gtsMeasure p 1).charFunDensity y : ℝ) : ℂ)) := by
  have hsub :
      (∫ t : ℝ, Complex.exp (-(t * (y : ℂ) * Complex.I)) * charFun (gtsMeasure p 1) t) =
        ∫ x : ℝ, Complex.exp (Complex.I * y * x + gtsCharExp p (-x)) := by
    rw [← integral_neg_eq_self (fun t : ℝ ↦
      Complex.exp (-(t * (y : ℂ) * Complex.I)) * charFun (gtsMeasure p 1) t)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact (gts_inversion_integrand_eq_charFun hp y x).symm
  have him_zero :
      (∫ x : ℝ, Complex.exp (Complex.I * y * x + gtsCharExp p (-x))).im = 0 := by
    have hconj :
        starRingEnd ℂ (∫ x : ℝ, Complex.exp (Complex.I * y * x + gtsCharExp p (-x))) =
          ∫ x : ℝ, Complex.exp (Complex.I * y * x + gtsCharExp p (-x)) := by
      rw [← integral_conj, ← integral_neg_eq_self
        (fun x : ℝ ↦ starRingEnd ℂ (Complex.exp (Complex.I * y * x + gtsCharExp p (-x))))]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← Complex.exp_conj, map_add,
        show starRingEnd ℂ (Complex.I * (y : ℂ) * ((-x : ℝ) : ℂ)) =
          Complex.I * (y : ℂ) * (x : ℂ) by simp [Complex.conj_ofReal],
        neg_neg, ← Complex.star_def,
        ← eq_l27_repaired_hermitian hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2 x]
    have him := congrArg Complex.im hconj
    rw [Complex.conj_im] at him
    linarith
  have hre :
      (gtsMeasure p 1).charFunDensity y =
        (2 * Real.pi)⁻¹ *
          (∫ x : ℝ, Complex.exp (Complex.I * y * x + gtsCharExp p (-x))).re := by
    rw [Measure.charFunDensity_def, hsub]
  refine ⟨hre, him_zero, ?_⟩
  apply Complex.ext
  · rw [hre]
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  · simp [him_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

/-- **GTS PDF existence and Fourier inversion formula (`eq:l2`, `Enhanced_FRFT.tex:681`)**:
for every interior GTS parameter vector `p`, `charFun (gtsMeasure p 1)` is integrable,
`gtsMeasure p 1` has continuous bounded density `(gtsMeasure p 1).charFunDensity`, and
`f(y) = (2π)⁻¹ * ∫ exp (i y x + Ψ(-x)) dx`. -/
theorem gts_hasPDF_and_fourier_inversion {p : GTSParameters} (hp : p.IsInterior) :
    Integrable (charFun (gtsMeasure p 1)) ∧
      gtsMeasure p 1 =
        volume.withDensity (fun y ↦ ENNReal.ofReal ((gtsMeasure p 1).charFunDensity y)) ∧
      Continuous (gtsMeasure p 1).charFunDensity ∧
      (∀ y : ℝ,
        (((gtsMeasure p 1).charFunDensity y : ℝ) : ℂ) =
          (2 * Real.pi : ℂ)⁻¹ *
            ∫ x : ℝ, Complex.exp (Complex.I * y * x + gtsCharExp p (-x))) ∧
      ∀ ξ : ℝ,
        ∫ u : ℝ, Complex.exp (-Complex.I * ξ * u) *
            ((gtsMeasure p 1).charFunDensity u : ℂ) =
          gtsFourierTransform p ξ := by
  obtain ⟨hint, hwd, hcont, _⟩ := hasPDF_gtsMeasure hp
  refine ⟨hint, hwd, hcont, fun y ↦ (gts_charFunDensity_eq_inversion hp y).2.2.symm, fun ξ ↦ ?_⟩
  have hcf := (gts_charFun_and_fourierTransform hp ξ).2.2
  rw [hwd] at hcf
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun u ↦
      ENNReal.ofReal ((gtsMeasure p 1).charFunDensity u))
      (hcont.measurable.ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hcf
  rw [← hcf]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Measure.charFunDensity_nonneg u), Complex.real_smul, mul_comm]

/-- Risk-neutral 0.8-year (`t = 4 / 5`) GTS\* density existence and Fourier inversion
(`Enhanced_FRFT.tex:676, Fig. 4c`). -/
theorem table3GTSStar_riskNeutral_hasPDF :
    Integrable (charFun (gtsMeasure table3GTSStar (4 / 5))) ∧
      gtsMeasure table3GTSStar (4 / 5) =
        volume.withDensity
          (fun y ↦ ENNReal.ofReal ((gtsMeasure table3GTSStar (4 / 5)).charFunDensity y)) ∧
      Continuous (gtsMeasure table3GTSStar (4 / 5)).charFunDensity ∧
      ∀ y : ℝ,
        (((gtsMeasure table3GTSStar (4 / 5)).charFunDensity y : ℝ) : ℂ) =
          (2 * Real.pi : ℂ)⁻¹ *
            ∫ x : ℝ,
              Complex.exp
                (Complex.I * y * x + ((4 / 5 : ℝ) : ℂ) * gtsCharExp table3GTSStar (-x)) := by
  have ht : (0 : ℝ) < 4 / 5 := by norm_num
  have hsc := gtsMeasure_eq_scale_one table3GTSStar_isInterior ht
  have hp' := scaleGTSParameters_isInterior table3GTSStar_isInterior ht
  obtain ⟨hint, hwd, hcont, hinv, _⟩ := gts_hasPDF_and_fourier_inversion hp'
  rw [← hsc] at hint hwd hcont hinv
  refine ⟨hint, hwd, hcont, fun y ↦ ?_⟩
  rw [hinv y]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [mul_gtsCharExp_eq_scale table3GTSStar (4 / 5 : ℝ) (-x)]

/-- Connection between Section 4.2 GTS Fourier inversion and the composite Newton-Cotes FRFT
scheme of Section 3 (`Enhanced_FRFT.tex:684, Fig. 5`): applying composite weights `w` on nodes
`y_{j+Qp} = (Qp + j - M/2) β` to `F[f](x) = gtsFourierTransform p x` factors into an inner
length-`N` FRFT and outer length-`(Q+1)` FRFT via `FastFourier.frft`. -/
theorem gts_compositeFRFT_factorization (p : GTSParameters) (Q N : ℕ) (hQ : 0 < Q)
    (w : Fin (Q + 1) → ℂ) (β γ : ℝ) (l f : ℕ) (s : ℝ) :
    let M : ℕ := Q * N
    let δ : ℝ := β * γ / (2 * Real.pi)
    let y : ℕ → ℝ := fun n ↦ ((n : ℝ) - (M : ℝ) / 2) * β
    let x : ℝ → ℝ := fun u ↦ (u - (M : ℝ) / 2) * γ
    let u : ℝ := (Q * l + f : ℕ) + s
    (β / (2 * Real.pi) : ℂ) *
        ∑ pIdx : Fin N, ∑ j : Fin (Q + 1),
          w j * gtsFourierTransform p (y (j.1 + Q * pIdx.1)) *
            Complex.exp (Complex.I * (x u : ℂ) * (y (j.1 + Q * pIdx.1) : ℂ)) =
      (β / (2 * Real.pi) : ℂ) *
        Complex.exp (-Real.pi * Complex.I * δ * M * (u - (M : ℝ) / 2)) *
        FastFourier.frft (M := Q + 1)
          (fun j : Fin (Q + 1) ↦
            w j *
              FastFourier.frft (M := N)
                (fun pIdx : Fin N ↦
                  Complex.exp (-Real.pi * Complex.I * M * (pIdx.1 : ℂ) * Q * δ) *
                    gtsFourierTransform p (y (j.1 + Q * pIdx.1)))
                ((l : ℂ) + (f + s : ℂ) / Q) (-δ * (Q : ℂ) ^ 2) *
              Complex.exp (2 * Real.pi * Complex.I * δ * (Q * l - (M : ℝ) / 2) * j.1))
          ((f : ℂ) + s) (-δ) := by
  intro M δ y x u
  rw [FastFourier.frft_apply_complex]
  simp_rw [FastFourier.frft_apply_complex, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun pIdx _ ↦ ?_
  have hδ : (2 * Real.pi : ℂ) * δ = (β : ℂ) * (γ : ℂ) := by
    dsimp [δ]
    push_cast
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    field_simp [h2pi]
  have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  rw [mul_assoc ((β / (2 * Real.pi) : ℂ)) _ _,
    show Complex.exp (-Real.pi * Complex.I * δ * M * (u - (M : ℝ) / 2)) * _ =
      w j * gtsFourierTransform p (y (j.1 + Q * pIdx.1)) *
        Complex.exp (Complex.I * (x u : ℂ) * (y (j.1 + Q * pIdx.1) : ℂ)) by
      have harg :
          (-Real.pi * Complex.I * δ * M * (u - (M : ℝ) / 2)) +
            ((-Real.pi * Complex.I * M * (pIdx.1 : ℂ) * Q * δ) +
              (-2 * Real.pi * Complex.I * (pIdx.1 : ℂ) *
                ((l : ℂ) + (f + s : ℂ) / Q) * (-δ * (Q : ℂ) ^ 2)) +
              2 * Real.pi * Complex.I * δ * (Q * l - (M : ℝ) / 2) * j.1 +
              (-2 * Real.pi * Complex.I * (j.1 : ℂ) * ((f : ℂ) + s) * (-δ))) =
            Complex.I * (x u : ℂ) * (y (j.1 + Q * pIdx.1) : ℂ) := by
        have hRHS : Complex.I * (x u : ℂ) * (y (j.1 + Q * pIdx.1) : ℂ) =
            (2 * Real.pi * δ) * Complex.I *
              ((Q * l + f + s - (M : ℂ) / 2) *
                ((j.1 : ℂ) + Q * (pIdx.1 : ℂ) - (M : ℂ) / 2)) := by
          dsimp [x, y, u]
          push_cast
          rw [hδ]
          ring
        rw [hRHS]
        dsimp [u]
        push_cast
        field_simp [hQne]
        ring
      calc Complex.exp (-Real.pi * Complex.I * δ * M * (u - (M : ℝ) / 2)) *
            (w j *
              (Complex.exp (-Real.pi * Complex.I * M * (pIdx.1 : ℂ) * Q * δ) *
                  gtsFourierTransform p (y (j.1 + Q * pIdx.1)) *
                Complex.exp (-2 * Real.pi * Complex.I * (pIdx.1 : ℂ) *
                  ((l : ℂ) + (f + s : ℂ) / Q) * (-δ * (Q : ℂ) ^ 2))) *
              Complex.exp (2 * Real.pi * Complex.I * δ * (Q * l - (M : ℝ) / 2) * j.1) *
              Complex.exp (-2 * Real.pi * Complex.I * (j.1 : ℂ) * ((f : ℂ) + s) * (-δ)))
          = w j * gtsFourierTransform p (y (j.1 + Q * pIdx.1)) *
              (Complex.exp (-Real.pi * Complex.I * δ * M * (u - (M : ℝ) / 2)) *
                (Complex.exp (-Real.pi * Complex.I * M * (pIdx.1 : ℂ) * Q * δ) *
                  Complex.exp (-2 * Real.pi * Complex.I * (pIdx.1 : ℂ) *
                    ((l : ℂ) + (f + s : ℂ) / Q) * (-δ * (Q : ℂ) ^ 2)) *
                  Complex.exp (2 * Real.pi * Complex.I * δ * (Q * l - (M : ℝ) / 2) * j.1) *
                  Complex.exp (-2 * Real.pi * Complex.I * (j.1 : ℂ) * ((f : ℂ) + s) * (-δ)))) := by
            ring
        _ = w j * gtsFourierTransform p (y (j.1 + Q * pIdx.1)) *
              Complex.exp (Complex.I * (x u : ℂ) * (y (j.1 + Q * pIdx.1) : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, harg]]

/-- Connecting Section 4.2 GTS composite quadrature to canonical `Quadrature.newtonCotesWeight`:
when the weights `w j` in `gts_compositeFRFT_factorization` are chosen as closed Newton–Cotes
weights `Quadrature.newtonCotesWeight Q j`, the weights sum to `Q`. -/
theorem sum_gts_newtonCotesWeight (Q : ℕ) :
    (∑ j : Fin (Q + 1), (Quadrature.newtonCotesWeight Q j.1 : ℂ)) = (Q : ℂ) := by
  exact_mod_cast (by
    rw [Fin.sum_univ_eq_sum_range]
    exact Quadrature.sum_newtonCotesWeight Q)

end SubordinatorAndFourierInversion

end Papers.arxiv_2311_16379
