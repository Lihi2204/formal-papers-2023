module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Partha Pratim Roy, Molla
   Basir Ahamed, "Sharp bounds for second Hankel determinant of logarithmic coefficients for
   certain classes of univalent functions", arXiv:2305.12500, https://arxiv.org/abs/2305.12500v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.EfraimidisCoeff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_12500.BoundsPoly
public import Papers.arxiv_2305_12500.Defs

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff

/-!
# Second Logarithmic Hankel Determinant on $\mathcal{S}^*_S$ (`arXiv:2305.12500`)

Formalizes all main results and examples of Section 2.1 (`main.tex:330-427`) for
`IsStarlikeSymmetricPoints`:

- `starlikeSymm_logHankelDet_two_two_eq_schwarz`: identity `\eqref{eq-2.3}` expressing
  `logHankelDet f 2 2` in terms of `c₁..c₄` of the associated Schwarz map `ω`.
- `starlikeSymm_norm_logHankelDet_le_polyM` and `starlikeSymm_norm_logHankelDet_two_two_le`:
  the polynomial bound `288 * ‖H_{2,2}(F_f / 2)‖ ≤ M(|c₁|, |c₂|)` (`\eqref{eq-2.5}`) and the
  claimed upper bound `‖logHankelDet f 2 2‖ ≤ starlikeSymmBound` (`Theorem 2.1`).
- `norm_logHankelDet_two_two_le_one_eighth`: the sharp fourth-order Schur refinement
  `‖logHankelDet f 2 2‖ ≤ 1 / 8` for all `f ∈ S^*_S`.
- `starlikeSymmExampleTwo` (`f₂(z) = z / (1 - z²)`, `Example 1`, `main.tex:414-427`),
  `sSup_norm_logHankelDet_starlikeSymm`, and `exists_isStarlikeSymmetricPoints`.
- `not_exists_isStarlikeSymmetricPoints_norm_logHankelDet_eq`: disproof under standard Lean axioms
  of the sharpness assertion in `Theorem 2.1` (`1 / 8 < starlikeSymmBound`), together with
  `not_isStarlikeSymmetricPoints_starlikeSymmCandidateF1` showing the paper's extremal candidate
  `f₁` (`main.tex:401`) has pole `1 / r₁ ∈ Metric.ball 0 1`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2305_12500

open Complex

/-! ### Exact Schwarz formula and `Theorem 2.1` upper bound on `S^*_S` -/

section Theorem21Upper

/-- Equation `\eqref{eq-2.3}` (`main.tex:351-353`): for `f ∈ S^*_S` with associated Schwarz map
`ω` satisfying `2 z f'(z) / (f(z) - f(-z)) = (1 + ω z) / (1 - ω z)`, `H_{2,2}(F_f / 2)` equals
the eight-term polynomial in `c₁..c₄`. -/
theorem starlikeSymm_logHankelDet_two_two_eq_schwarz {f ω : ℂ → ℂ}
    (hf : IsStarlikeSymmetricPoints f) (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 - ω z ≠ 0 ∧ starlikeSymmQuot f z = (1 + ω z) / (1 - ω z)) :
    logHankelDet f 2 2 =
      (1 / 288 : ℂ) * ((taylorCoeffZero ω 1) ^ 6 +
        30 * (taylorCoeffZero ω 1) ^ 4 * taylorCoeffZero ω 2 -
        6 * (taylorCoeffZero ω 1) ^ 3 * taylorCoeffZero ω 3 +
        72 * (taylorCoeffZero ω 1) ^ 2 * (taylorCoeffZero ω 2) ^ 2 +
        18 * (taylorCoeffZero ω 1) ^ 2 * taylorCoeffZero ω 4 +
        36 * (taylorCoeffZero ω 2) ^ 3 - 18 * (taylorCoeffZero ω 3) ^ 2 +
        36 * taylorCoeffZero ω 2 * taylorCoeffZero ω 4) := by
  obtain ⟨ha2, ha3, ha4, ha5⟩ := starlikeSymm_coeffs_of_eq hf.isNormalizedAnalytic hω heq
  rw [logHankelDet_two_two_eq_taylorCoeffZero hf.isNormalizedAnalytic, ha2, ha3, ha4, ha5]
  ring

/-- Inequality `\eqref{eq-2.5}` (`main.tex:360`, with the `\eqref{eq-2.4}` typo `|c₃|^3`
corrected to `|c₂|^3`): `288 * ‖H_{2,2}(F_f / 2)‖ ≤ M(|c₁|, |c₂|)`. -/
theorem starlikeSymm_norm_logHankelDet_le_polyM {f ω : ℂ → ℂ}
    (hf : IsStarlikeSymmetricPoints f) (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 - ω z ≠ 0 ∧ starlikeSymmQuot f z = (1 + ω z) / (1 - ω z)) :
    288 * ‖logHankelDet f 2 2‖ ≤
      starlikeSymmPolyM ‖taylorCoeffZero ω 1‖ ‖taylorCoeffZero ω 2‖ := by
  set c₁ : ℂ := taylorCoeffZero ω 1
  set c₂ : ℂ := taylorCoeffZero ω 2
  set c₃ : ℂ := taylorCoeffZero ω 3
  set c₄ : ℂ := taylorCoeffZero ω 4
  set x : ℝ := ‖c₁‖
  set y : ℝ := ‖c₂‖
  have h288 : (288 : ℂ) * logHankelDet f 2 2 =
      c₁ ^ 6 + 30 * c₁ ^ 4 * c₂ - 6 * c₁ ^ 3 * c₃ + 72 * c₁ ^ 2 * c₂ ^ 2 +
        18 * c₁ ^ 2 * c₄ + 36 * c₂ ^ 3 - 18 * c₃ ^ 2 + 36 * c₂ * c₄ := by
    rw [starlikeSymm_logHankelDet_two_two_eq_schwarz hf hω heq]
    ring
  have hnorm_lhs : ‖(288 : ℂ) * logHankelDet f 2 2‖ = 288 * ‖logHankelDet f 2 2‖ := by
    rw [norm_mul, show ‖(288 : ℂ)‖ = 288 by norm_num]
  have htri :
      288 * ‖logHankelDet f 2 2‖ ≤
        x ^ 6 + 30 * x ^ 4 * y + 6 * x ^ 3 * ‖c₃‖ + 72 * x ^ 2 * y ^ 2 +
          18 * x ^ 2 * ‖c₄‖ + 36 * y ^ 3 + 18 * ‖c₃‖ ^ 2 + 36 * y * ‖c₄‖ := by
    rw [← hnorm_lhs, h288]
    calc ‖c₁ ^ 6 + 30 * c₁ ^ 4 * c₂ - 6 * c₁ ^ 3 * c₃ + 72 * c₁ ^ 2 * c₂ ^ 2 +
            18 * c₁ ^ 2 * c₄ + 36 * c₂ ^ 3 - 18 * c₃ ^ 2 + 36 * c₂ * c₄‖
        ≤ ‖c₁ ^ 6 + 30 * c₁ ^ 4 * c₂ - 6 * c₁ ^ 3 * c₃ + 72 * c₁ ^ 2 * c₂ ^ 2 +
            18 * c₁ ^ 2 * c₄ + 36 * c₂ ^ 3 - 18 * c₃ ^ 2‖ + ‖36 * c₂ * c₄‖ :=
          norm_add_le _ _
      _ ≤ ‖c₁ ^ 6 + 30 * c₁ ^ 4 * c₂ - 6 * c₁ ^ 3 * c₃ + 72 * c₁ ^ 2 * c₂ ^ 2 +
            18 * c₁ ^ 2 * c₄ + 36 * c₂ ^ 3‖ + ‖18 * c₃ ^ 2‖ + ‖36 * c₂ * c₄‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖c₁ ^ 6 + 30 * c₁ ^ 4 * c₂ - 6 * c₁ ^ 3 * c₃ + 72 * c₁ ^ 2 * c₂ ^ 2 +
            18 * c₁ ^ 2 * c₄‖ + ‖36 * c₂ ^ 3‖ + ‖18 * c₃ ^ 2‖ + ‖36 * c₂ * c₄‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖c₁ ^ 6 + 30 * c₁ ^ 4 * c₂ - 6 * c₁ ^ 3 * c₃ + 72 * c₁ ^ 2 * c₂ ^ 2‖ +
            ‖18 * c₁ ^ 2 * c₄‖ + ‖36 * c₂ ^ 3‖ + ‖18 * c₃ ^ 2‖ + ‖36 * c₂ * c₄‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖c₁ ^ 6 + 30 * c₁ ^ 4 * c₂ - 6 * c₁ ^ 3 * c₃‖ + ‖72 * c₁ ^ 2 * c₂ ^ 2‖ +
            ‖18 * c₁ ^ 2 * c₄‖ + ‖36 * c₂ ^ 3‖ + ‖18 * c₃ ^ 2‖ + ‖36 * c₂ * c₄‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖c₁ ^ 6 + 30 * c₁ ^ 4 * c₂‖ + ‖6 * c₁ ^ 3 * c₃‖ + ‖72 * c₁ ^ 2 * c₂ ^ 2‖ +
            ‖18 * c₁ ^ 2 * c₄‖ + ‖36 * c₂ ^ 3‖ + ‖18 * c₃ ^ 2‖ + ‖36 * c₂ * c₄‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖c₁ ^ 6‖ + ‖30 * c₁ ^ 4 * c₂‖ + ‖6 * c₁ ^ 3 * c₃‖ + ‖72 * c₁ ^ 2 * c₂ ^ 2‖ +
            ‖18 * c₁ ^ 2 * c₄‖ + ‖36 * c₂ ^ 3‖ + ‖18 * c₃ ^ 2‖ + ‖36 * c₂ * c₄‖ := by
          gcongr; exact norm_add_le _ _
      _ = x ^ 6 + 30 * x ^ 4 * y + 6 * x ^ 3 * ‖c₃‖ + 72 * x ^ 2 * y ^ 2 +
            18 * x ^ 2 * ‖c₄‖ + 36 * y ^ 3 + 18 * ‖c₃‖ ^ 2 + 36 * y * ‖c₄‖ := by
          simp only [norm_mul, norm_pow, x, y]
          norm_num
  have h3 : ‖c₃‖ ≤ 1 - x ^ 2 - y ^ 2 / (1 + x) := hω.norm_taylorCoeffZero_three_le
  have h4 : ‖c₄‖ ≤ 1 - x ^ 2 - y ^ 2 := hω.norm_taylorCoeffZero_four_le
  have h3sq : ‖c₃‖ ^ 2 ≤ (1 - x ^ 2 - y ^ 2 / (1 + x)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have ht1 : 6 * x ^ 3 * ‖c₃‖ ≤ 6 * x ^ 3 * (1 - x ^ 2 - y ^ 2 / (1 + x)) := by gcongr
  have ht2 : 18 * x ^ 2 * ‖c₄‖ ≤ 18 * x ^ 2 * (1 - x ^ 2 - y ^ 2) := by gcongr
  have ht3 : 18 * ‖c₃‖ ^ 2 ≤ 18 * (1 - x ^ 2 - y ^ 2 / (1 + x)) ^ 2 := by gcongr
  have ht4 : 36 * y * ‖c₄‖ ≤ 36 * y * (1 - x ^ 2 - y ^ 2) := by gcongr
  rw [starlikeSymmPolyM_def]
  linarith

/-- Upper bound of `Theorem 2.1` (`\label{th-2.1}`, `main.tex:332-336`):
for every `f ∈ S^*_S`, `‖logHankelDet f 2 2‖ ≤ (1272 + 113 * Real.sqrt 678) / 32856`. -/
theorem starlikeSymm_norm_logHankelDet_two_two_le {f : ℂ → ℂ}
    (hf : IsStarlikeSymmetricPoints f) :
    ‖logHankelDet f 2 2‖ ≤ starlikeSymmBound := by
  obtain ⟨ω, hω, heq⟩ := hf.exists_schwarzMap_eq
  have hM := starlikeSymm_norm_logHankelDet_le_polyM hf hω heq
  have hbd := starlikeSymmPolyM_le (norm_nonneg _) hω.norm_taylorCoeffZero_one_le
    (norm_nonneg _) hω.norm_taylorCoeffZero_two_le
  have hscale := two_eighty_eight_mul_starlikeSymmBound
  linarith

end Theorem21Upper

/-! ### Sharp fourth-order Schur bound `1 / 8` on `S^*_S` -/

section SharpBoundOneEighth

/-- **Sharp fourth-order Schur bound on `S^*_S`**: every `f ∈ S^*_S` satisfies
`‖logHankelDet f 2 2‖ ≤ 1 / 8`, strictly improving `starlikeSymmBound` (`Theorem 2.1`). -/
theorem norm_logHankelDet_two_two_le_one_eighth {f : ℂ → ℂ}
    (hf : IsStarlikeSymmetricPoints f) :
    ‖logHankelDet f 2 2‖ ≤ 1 / 8 := by
  obtain ⟨ω, hω, heq⟩ := hf.exists_schwarzMap_eq
  have hdet := starlikeSymm_logHankelDet_two_two_eq_schwarz hf hω heq
  obtain ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, hc1, hc2, hc3, hc4⟩ :=
    hω.exists_coeff_one_to_four_repr
  set x : ℝ := ‖t₁‖
  set y : ℝ := ‖t₂‖
  set u : ℝ := ‖t₃‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hu0 : 0 ≤ u := norm_nonneg _
  have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h1y2 : 0 ≤ 1 - y ^ 2 := by nlinarith
  have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith
  have h12_11 : 0 ≤ 12 - 11 * x ^ 2 := by nlinarith
  have h2_4_3 : 0 ≤ 2 - 4 * x ^ 2 + 3 * x ^ 4 := by
    have heq : 2 - 4 * x ^ 2 + 3 * x ^ 4 = 2 * (1 - x ^ 2) ^ 2 + x ^ 4 := by ring
    rw [heq]
    positivity
  have h1py2 : 0 ≤ 1 + y ^ 2 := by positivity
  let p₁ : ℂ := ((1 - x ^ 2 : ℝ) : ℂ)
  let p₂ : ℂ := ((1 - y ^ 2 : ℝ) : ℂ)
  let p₃ : ℂ := ((1 - u ^ 2 : ℝ) : ℂ)
  let T₀ : ℂ :=
    t₁ ^ 6 + 30 * p₁ * t₁ ^ 4 * t₂ +
      6 * p₁ * ((12 - 11 * x ^ 2 : ℝ) : ℂ) * t₁ ^ 2 * t₂ ^ 2 +
      18 * p₁ * ((2 - 4 * x ^ 2 + 3 * x ^ 4 : ℝ) : ℂ) * t₂ ^ 3 +
      18 * p₁ ^ 2 * starRingEnd ℂ t₁ ^ 2 * t₂ ^ 4
  let T₁ : ℂ :=
    -6 * p₁ * p₂ * (t₁ ^ 3 + 6 * ((x ^ 2 : ℝ) : ℂ) * t₁ * t₂ +
      6 * p₁ * starRingEnd ℂ t₁ * t₂ ^ 2)
  let T₂ : ℂ :=
    -18 * p₁ * p₂ * (p₁ * ((1 + y ^ 2 : ℝ) : ℂ) + t₁ ^ 2 * starRingEnd ℂ t₂)
  let T₄ : ℂ := 18 * p₁ * p₂ * p₃ * (t₁ ^ 2 + 2 * p₁ * t₂)
  have hx_c : (x : ℂ) ^ 2 = t₁ * starRingEnd ℂ t₁ := (mul_conj' t₁).symm
  have hy_c : (y : ℂ) ^ 2 = t₂ * starRingEnd ℂ t₂ := (mul_conj' t₂).symm
  have h288 : (288 : ℂ) * logHankelDet f 2 2 = T₀ + T₁ * t₃ + T₂ * t₃ ^ 2 + T₄ * t₄ := by
    rw [hdet, hc1, hc2, hc3, hc4]
    dsimp only [T₀, T₁, T₂, T₄, p₁, p₂, p₃]
    push_cast
    rw [show (x : ℂ) ^ 4 = ((x : ℂ) ^ 2) ^ 2 by ring, hx_c, hy_c]
    ring
  have hnorm_real_nonneg : ∀ {r : ℝ}, 0 ≤ r → ‖(r : ℂ)‖ = r := fun {r} hr ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg hr]
  have hp1_n : ‖p₁‖ = 1 - x ^ 2 := hnorm_real_nonneg h1x2
  have hp2_n : ‖p₂‖ = 1 - y ^ 2 := hnorm_real_nonneg h1y2
  have hp3_n : ‖p₃‖ = 1 - u ^ 2 := hnorm_real_nonneg h1u2
  have hn6 : ‖(6 : ℂ)‖ = 6 := by norm_num
  have hn18 : ‖(18 : ℂ)‖ = 18 := by norm_num
  have hn30 : ‖(30 : ℂ)‖ = 30 := by norm_num
  have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hT₀ : ‖T₀‖ ≤ schurR0 x y := by
    dsimp only [T₀]
    calc ‖t₁ ^ 6 + 30 * p₁ * t₁ ^ 4 * t₂ +
            6 * p₁ * ((12 - 11 * x ^ 2 : ℝ) : ℂ) * t₁ ^ 2 * t₂ ^ 2 +
            18 * p₁ * ((2 - 4 * x ^ 2 + 3 * x ^ 4 : ℝ) : ℂ) * t₂ ^ 3 +
            18 * p₁ ^ 2 * starRingEnd ℂ t₁ ^ 2 * t₂ ^ 4‖
        ≤ ‖t₁ ^ 6 + 30 * p₁ * t₁ ^ 4 * t₂ +
            6 * p₁ * ((12 - 11 * x ^ 2 : ℝ) : ℂ) * t₁ ^ 2 * t₂ ^ 2 +
            18 * p₁ * ((2 - 4 * x ^ 2 + 3 * x ^ 4 : ℝ) : ℂ) * t₂ ^ 3‖ +
            ‖18 * p₁ ^ 2 * starRingEnd ℂ t₁ ^ 2 * t₂ ^ 4‖ := norm_add_le _ _
      _ ≤ ‖t₁ ^ 6 + 30 * p₁ * t₁ ^ 4 * t₂ +
            6 * p₁ * ((12 - 11 * x ^ 2 : ℝ) : ℂ) * t₁ ^ 2 * t₂ ^ 2‖ +
            ‖18 * p₁ * ((2 - 4 * x ^ 2 + 3 * x ^ 4 : ℝ) : ℂ) * t₂ ^ 3‖ +
            ‖18 * p₁ ^ 2 * starRingEnd ℂ t₁ ^ 2 * t₂ ^ 4‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖t₁ ^ 6 + 30 * p₁ * t₁ ^ 4 * t₂‖ +
            ‖6 * p₁ * ((12 - 11 * x ^ 2 : ℝ) : ℂ) * t₁ ^ 2 * t₂ ^ 2‖ +
            ‖18 * p₁ * ((2 - 4 * x ^ 2 + 3 * x ^ 4 : ℝ) : ℂ) * t₂ ^ 3‖ +
            ‖18 * p₁ ^ 2 * starRingEnd ℂ t₁ ^ 2 * t₂ ^ 4‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖t₁ ^ 6‖ + ‖30 * p₁ * t₁ ^ 4 * t₂‖ +
            ‖6 * p₁ * ((12 - 11 * x ^ 2 : ℝ) : ℂ) * t₁ ^ 2 * t₂ ^ 2‖ +
            ‖18 * p₁ * ((2 - 4 * x ^ 2 + 3 * x ^ 4 : ℝ) : ℂ) * t₂ ^ 3‖ +
            ‖18 * p₁ ^ 2 * starRingEnd ℂ t₁ ^ 2 * t₂ ^ 4‖ := by
          gcongr; exact norm_add_le _ _
      _ = schurR0 x y := by
          rw [schurR0_def]
          simp only [norm_mul, norm_pow, Complex.norm_conj, hp1_n, hn6, hn18, hn30,
            hnorm_real_nonneg h12_11, hnorm_real_nonneg h2_4_3, show ‖t₁‖ = x from rfl,
            show ‖t₂‖ = y from rfl]
  have hT₁ : ‖T₁‖ ≤ schurR1 x y := by
    have hpart :
        ‖t₁ ^ 3 + 6 * ((x ^ 2 : ℝ) : ℂ) * t₁ * t₂ + 6 * p₁ * starRingEnd ℂ t₁ * t₂ ^ 2‖ ≤
          x ^ 3 + 6 * x ^ 3 * y + 6 * (1 - x ^ 2) * x * y ^ 2 := by
      calc ‖t₁ ^ 3 + 6 * ((x ^ 2 : ℝ) : ℂ) * t₁ * t₂ + 6 * p₁ * starRingEnd ℂ t₁ * t₂ ^ 2‖
          ≤ ‖t₁ ^ 3 + 6 * ((x ^ 2 : ℝ) : ℂ) * t₁ * t₂‖ +
              ‖6 * p₁ * starRingEnd ℂ t₁ * t₂ ^ 2‖ := norm_add_le _ _
        _ ≤ ‖t₁ ^ 3‖ + ‖6 * ((x ^ 2 : ℝ) : ℂ) * t₁ * t₂‖ +
              ‖6 * p₁ * starRingEnd ℂ t₁ * t₂ ^ 2‖ := by
            gcongr; exact norm_add_le _ _
        _ = x ^ 3 + 6 * x ^ 3 * y + 6 * (1 - x ^ 2) * x * y ^ 2 := by
            simp only [norm_mul, norm_pow, Complex.norm_conj, hp1_n, hn6,
              hnorm_real_nonneg (sq_nonneg x), show ‖t₁‖ = x from rfl, show ‖t₂‖ = y from rfl]
            ring
    have hpref : ‖(-6 : ℂ) * p₁ * p₂‖ = 6 * (1 - x ^ 2) * (1 - y ^ 2) := by
      rw [norm_mul, norm_mul, norm_neg, hn6, hp1_n, hp2_n]
    have hT1_eq : T₁ = (-6 * p₁ * p₂) *
        (t₁ ^ 3 + 6 * ((x ^ 2 : ℝ) : ℂ) * t₁ * t₂ + 6 * p₁ * starRingEnd ℂ t₁ * t₂ ^ 2) := rfl
    rw [hT1_eq, norm_mul, hpref, schurR1_def]
    exact mul_le_mul_of_nonneg_left hpart (by positivity)
  have hT₂ : ‖T₂‖ ≤ schurR2 x y := by
    have hpart :
        ‖p₁ * ((1 + y ^ 2 : ℝ) : ℂ) + t₁ ^ 2 * starRingEnd ℂ t₂‖ ≤
          (1 - x ^ 2) * (1 + y ^ 2) + x ^ 2 * y := by
      calc ‖p₁ * ((1 + y ^ 2 : ℝ) : ℂ) + t₁ ^ 2 * starRingEnd ℂ t₂‖
          ≤ ‖p₁ * ((1 + y ^ 2 : ℝ) : ℂ)‖ + ‖t₁ ^ 2 * starRingEnd ℂ t₂‖ := norm_add_le _ _
        _ = (1 - x ^ 2) * (1 + y ^ 2) + x ^ 2 * y := by
            simp only [norm_mul, norm_pow, Complex.norm_conj, hp1_n,
              hnorm_real_nonneg h1py2, show ‖t₁‖ = x from rfl, show ‖t₂‖ = y from rfl]
    have hpref : ‖(-18 : ℂ) * p₁ * p₂‖ = 18 * (1 - x ^ 2) * (1 - y ^ 2) := by
      rw [norm_mul, norm_mul, norm_neg, hn18, hp1_n, hp2_n]
    have hT2_eq : T₂ =
        (-18 * p₁ * p₂) * (p₁ * ((1 + y ^ 2 : ℝ) : ℂ) + t₁ ^ 2 * starRingEnd ℂ t₂) := rfl
    rw [hT2_eq, norm_mul, hpref, schurR2_def]
    exact mul_le_mul_of_nonneg_left hpart (by positivity)
  have hT₄ : ‖T₄‖ ≤ (1 - u ^ 2) * schurR4b x y := by
    have hpart : ‖t₁ ^ 2 + 2 * p₁ * t₂‖ ≤ x ^ 2 + 2 * (1 - x ^ 2) * y := by
      calc ‖t₁ ^ 2 + 2 * p₁ * t₂‖
          ≤ ‖t₁ ^ 2‖ + ‖2 * p₁ * t₂‖ := norm_add_le _ _
        _ = x ^ 2 + 2 * (1 - x ^ 2) * y := by
            simp only [norm_mul, norm_pow, hp1_n, hn2, show ‖t₁‖ = x from rfl,
              show ‖t₂‖ = y from rfl]
    have hpref : ‖(18 : ℂ) * p₁ * p₂ * p₃‖ = 18 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - u ^ 2) := by
      rw [norm_mul, norm_mul, norm_mul, hn18, hp1_n, hp2_n, hp3_n]
    have hT4_eq : T₄ = (18 * p₁ * p₂ * p₃) * (t₁ ^ 2 + 2 * p₁ * t₂) := rfl
    rw [hT4_eq, norm_mul, hpref, schurR4b_def]
    calc (18 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - u ^ 2)) * ‖t₁ ^ 2 + 2 * p₁ * t₂‖
        ≤ (18 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - u ^ 2)) * (x ^ 2 + 2 * (1 - x ^ 2) * y) :=
          mul_le_mul_of_nonneg_left hpart (by positivity)
      _ = (1 - u ^ 2) * (18 * (1 - x ^ 2) * (1 - y ^ 2) * (x ^ 2 + 2 * (1 - x ^ 2) * y)) := by
          ring
  have hnorm_lhs : ‖(288 : ℂ) * logHankelDet f 2 2‖ = 288 * ‖logHankelDet f 2 2‖ := by
    rw [norm_mul, show ‖(288 : ℂ)‖ = 288 by norm_num]
  have hr4b_nn : 0 ≤ schurR4b x y := by
    rw [schurR4b_def]
    positivity
  have h288_le : 288 * ‖logHankelDet f 2 2‖ ≤ schurModBound x y u := by
    rw [← hnorm_lhs, h288, schurModBound_def]
    calc ‖T₀ + T₁ * t₃ + T₂ * t₃ ^ 2 + T₄ * t₄‖
        ≤ ‖T₀ + T₁ * t₃ + T₂ * t₃ ^ 2‖ + ‖T₄ * t₄‖ := norm_add_le _ _
      _ ≤ ‖T₀ + T₁ * t₃‖ + ‖T₂ * t₃ ^ 2‖ + ‖T₄ * t₄‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖T₀‖ + ‖T₁ * t₃‖ + ‖T₂ * t₃ ^ 2‖ + ‖T₄ * t₄‖ := by gcongr; exact norm_add_le _ _
      _ = ‖T₀‖ + ‖T₁‖ * u + ‖T₂‖ * u ^ 2 + ‖T₄‖ * ‖t₄‖ := by
          simp only [norm_mul, norm_pow, show ‖t₃‖ = u from rfl]
      _ ≤ schurR0 x y + schurR1 x y * u + schurR2 x y * u ^ 2 +
            ((1 - u ^ 2) * schurR4b x y) * 1 := by
          gcongr
      _ = schurR0 x y + u * schurR1 x y + u ^ 2 * schurR2 x y + (1 - u ^ 2) * schurR4b x y := by
          ring
  have h36 := schurModBound_le_thirty_six hx0 ht₁ hy0 ht₂ hu0 ht₃
  linarith

end SharpBoundOneEighth

/-! ### `Example 1`, sharpness of `1 / 8`, and refutation of `Theorem 2.1` sharpness -/

section ExampleAndRefutation

/-- The odd rational function `f₂(z) = z / (1 - z²)` from `Example 1` (`main.tex:414-427`). -/
noncomputable def starlikeSymmExampleTwo (z : ℂ) : ℂ :=
  z / (1 - z ^ 2)

/-- Definitional formula for `starlikeSymmExampleTwo`. -/
theorem starlikeSymmExampleTwo_def :
    starlikeSymmExampleTwo = fun z : ℂ ↦ z / (1 - z ^ 2) := by
  ext z
  rw [starlikeSymmExampleTwo]

/-- Pointwise evaluation formula for `starlikeSymmExampleTwo`. -/
@[simp, grind =]
theorem starlikeSymmExampleTwo_apply (z : ℂ) :
    starlikeSymmExampleTwo z = z / (1 - z ^ 2) := by
  rw [starlikeSymmExampleTwo]

/-- Positive membership check (`main.tex:419-423`): `f₂(z) = z / (1 - z²) ∈ S^*_S`. -/
theorem isStarlikeSymmetricPoints_starlikeSymmExampleTwo :
    IsStarlikeSymmetricPoints starlikeSymmExampleTwo := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 2 ≠ 0 := fun z hz ↦ by
    have hsq : ‖z ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
    exact (isUnit_one_sub_of_norm_lt_one hsq).ne_zero
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt starlikeSymmExampleTwo ((1 + z ^ 2) / (1 - z ^ 2) ^ 2) z := fun z hz ↦ by
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z := by
      have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z :=
        (((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ sq w)).congr_deriv (by ring)
      exact (hsq.const_sub 1).congr_deriv (by ring)
    have hdiv := (hasDerivAt_id' z).fun_div hden (hne z hz)
    refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      rw [starlikeSymmExampleTwo_apply])).congr_deriv ?_
    field_simp [hne z hz]
    ring
  have hfA : IsNormalizedAnalytic starlikeSymmExampleTwo := by
    refine isNormalizedAnalytic_iff.mpr ⟨?_, ?_, ?_⟩
    · exact fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt
    · simp [starlikeSymmExampleTwo_apply]
    · have h0 := (hd 0 (mem_ball_self one_pos)).deriv
      simpa using h0
  rw [isStarlikeSymmetricPoints_iff_re_pos]
  refine ⟨hfA, fun z hz hz0 ↦ ?_⟩
  have hfz_sub : starlikeSymmExampleTwo z - starlikeSymmExampleTwo (-z) = 2 * z / (1 - z ^ 2) := by
    simp only [starlikeSymmExampleTwo_apply, neg_sq]
    ring
  have hquot :
      z * deriv starlikeSymmExampleTwo z /
          (starlikeSymmExampleTwo z - starlikeSymmExampleTwo (-z)) =
        (1 / 2 : ℂ) * cayleyCaratheodoryKernel (z ^ 2) := by
    rw [(hd z hz).deriv, hfz_sub, cayleyCaratheodoryKernel_apply]
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    field_simp [hne z hz, hz0, h2]
  have hsq_mem : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
  have hre_pos := isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hsq_mem
  rw [hquot, mul_re, div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, zero_mul, sub_zero]
  linarith

/-- Exact Taylor coefficients `a₂..a₅` of `starlikeSymmExampleTwo` (`0, 1, 0, 1`). -/
theorem taylorCoeffZero_starlikeSymmExampleTwo_two_to_five :
    taylorCoeffZero starlikeSymmExampleTwo 2 = 0 ∧
      taylorCoeffZero starlikeSymmExampleTwo 3 = 1 ∧
      taylorCoeffZero starlikeSymmExampleTwo 4 = 0 ∧
      taylorCoeffZero starlikeSymmExampleTwo 5 = 1 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hfA := isStarlikeSymmetricPoints_starlikeSymmExampleTwo.isNormalizedAnalytic
  have hf_an : AnalyticAt ℂ starlikeSymmExampleTwo 0 :=
    hfA.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hD_an : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z ^ 2) 0 :=
    analyticAt_const.sub (analyticAt_id.pow 2)
  have hD0 : (1 - (0 : ℂ) ^ 2) = 1 := by norm_num
  have hev : (fun z : ℂ ↦ (1 - z ^ 2) * starlikeSymmExampleTwo z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hsq : ‖z ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
    have hne : 1 - z ^ 2 ≠ 0 := (isUnit_one_sub_of_norm_lt_one hsq).ne_zero
    rw [starlikeSymmExampleTwo_apply, mul_div_cancel₀ _ hne]
  have hd1_fun : deriv (fun z : ℂ ↦ 1 - z ^ 2) = fun z ↦ -2 * z := by
    ext z
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z :=
      (((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ sq w)).congr_deriv (by ring)
    exact ((hsq.const_sub 1).congr_deriv (by ring)).deriv
  have hD1 : taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 2) 1 = 0 := by
    rw [taylorCoeffZero_one, hd1_fun]
    norm_num
  have hD2 : taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 2) 2 = -1 := by
    rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, hd1_fun]
    have hd2 : HasDerivAt (fun z : ℂ ↦ -2 * z) (-2) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (-2 : ℂ)
    rw [hd2.deriv]
    norm_num
  have hDk : ∀ k : ℕ, 3 ≤ k → taylorCoeffZero (fun z : ℂ ↦ 1 - z ^ 2) k = 0 := by
    intro k hk
    have hk1 : k = (k - 1) + 1 := by omega
    have hk_ne : k - 1 ≠ 1 := by omega
    rw [taylorCoeffZero_def, hk1, iteratedDeriv_succ', hd1_fun, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_id_zero]
    simp [hk_ne]
  have hN1 : taylorCoeffZero (fun z : ℂ ↦ z) 1 = 1 := by simp [taylorCoeffZero_one]
  have hNk : ∀ k : ℕ, 2 ≤ k → taylorCoeffZero (fun z : ℂ ↦ z) k = 0 := by
    intro k hk
    rw [taylorCoeffZero_def]
    have hk1 : k ≠ 1 := by omega
    simp [iteratedDeriv_fun_id_zero, hk1]
  have ha0 : taylorCoeffZero starlikeSymmExampleTwo 0 = 0 := by
    rw [taylorCoeffZero_zero, hfA.map_zero]
  have ha1 : taylorCoeffZero starlikeSymmExampleTwo 1 = 1 := by
    rw [taylorCoeffZero_one, hfA.deriv_zero]
  have ha2 : taylorCoeffZero starlikeSymmExampleTwo 2 = 0 := by
    have hr := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hf_an hD0 hev 2
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self, hNk 2 le_rfl, hD1, hD2, ha1, ha0,
      zero_mul, mul_zero, add_zero, sub_zero] at hr
    exact hr
  have ha3 : taylorCoeffZero starlikeSymmExampleTwo 3 = 1 := by
    have hr := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hf_an hD0 hev 3
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hr
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
      hNk 3 (by decide), hD1, hD2, hDk 3 le_rfl, ha2, ha1, ha0, mul_zero, zero_add,
      add_zero, zero_sub, neg_one_mul, neg_neg] at hr
    exact hr
  have ha4 : taylorCoeffZero starlikeSymmExampleTwo 4 = 0 := by
    have hr := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hf_an hD0 hev 4
    rw [show Finset.Ico 1 (4 + 1) = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hr
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
      show (4 - 3 : ℕ) = 1 by rfl, Nat.sub_self, hNk 4 (by decide), hD1, hD2, hDk 3 le_rfl,
      hDk 4 (by decide), ha2, zero_mul, mul_zero, add_zero, sub_zero] at hr
    exact hr
  have ha5 : taylorCoeffZero starlikeSymmExampleTwo 5 = 1 := by
    have hr := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hf_an hD0 hev 5
    rw [show Finset.Ico 1 (5 + 1) = {1, 2, 3, 4, 5} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hr
    simp only [show (5 - 1 : ℕ) = 4 by rfl, show (5 - 2 : ℕ) = 3 by rfl,
      show (5 - 3 : ℕ) = 2 by rfl, show (5 - 4 : ℕ) = 1 by rfl, Nat.sub_self,
      hNk 5 (by decide), hD1, hD2, hDk 3 le_rfl, hDk 4 (by decide), hDk 5 (by decide), ha3,
      zero_mul, zero_add, add_zero, zero_sub, neg_one_mul, neg_neg] at hr
    exact hr
  exact ⟨ha2, ha3, ha4, ha5⟩

/-- Exact evaluation `H_{2,2}(F_{f₂} / 2) = 1 / 8` (`Example 1`, `main.tex:425`). -/
theorem logHankelDet_starlikeSymmExampleTwo_two_two :
    logHankelDet starlikeSymmExampleTwo 2 2 = 1 / 8 := by
  have hfA := isStarlikeSymmetricPoints_starlikeSymmExampleTwo.isNormalizedAnalytic
  obtain ⟨ha2, ha3, ha4, ha5⟩ := taylorCoeffZero_starlikeSymmExampleTwo_two_to_five
  rw [logHankelDet_two_two_eq_taylorCoeffZero hfA, ha2, ha3, ha4, ha5]
  norm_num

/-- `Example 1` (`main.tex:425`): `‖H_{2,2}(F_{f₂} / 2)‖ = 1 / 8 < starlikeSymmBound`. -/
theorem norm_logHankelDet_starlikeSymmExampleTwo_two_two :
    ‖logHankelDet starlikeSymmExampleTwo 2 2‖ = 1 / 8 := by
  rw [logHankelDet_starlikeSymmExampleTwo_two_two]
  norm_num

/-- Strict inequality in `Example 1` (`main.tex:425`): `1 / 8 < starlikeSymmBound`. -/
theorem norm_logHankelDet_starlikeSymmExampleTwo_lt_starlikeSymmBound :
    ‖logHankelDet starlikeSymmExampleTwo 2 2‖ < starlikeSymmBound := by
  rw [norm_logHankelDet_starlikeSymmExampleTwo_two_two]
  exact one_eighth_lt_starlikeSymmBound

/-- Non-vacuity witness for `IsStarlikeSymmetricPoints`. -/
theorem exists_isStarlikeSymmetricPoints : ∃ f : ℂ → ℂ, IsStarlikeSymmetricPoints f :=
  ⟨starlikeSymmExampleTwo, isStarlikeSymmetricPoints_starlikeSymmExampleTwo⟩

/-- Exact supremum of `‖logHankelDet f 2 2‖` over `f ∈ S^*_S` is `1 / 8`. -/
theorem sSup_norm_logHankelDet_starlikeSymm :
    sSup ((fun f ↦ ‖logHankelDet f 2 2‖) '' {f | IsStarlikeSymmetricPoints f}) = 1 / 8 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨‖logHankelDet starlikeSymmExampleTwo 2 2‖,
        starlikeSymmExampleTwo, isStarlikeSymmetricPoints_starlikeSymmExampleTwo, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact norm_logHankelDet_two_two_le_one_eighth hf
  · have hbdd : BddAbove ((fun f ↦ ‖logHankelDet f 2 2‖) '' {f | IsStarlikeSymmetricPoints f}) :=
      ⟨1 / 8, by rintro _ ⟨f, hf, rfl⟩; exact norm_logHankelDet_two_two_le_one_eighth hf⟩
    rw [← norm_logHankelDet_starlikeSymmExampleTwo_two_two]
    exact le_csSup hbdd
      ⟨starlikeSymmExampleTwo, isStarlikeSymmetricPoints_starlikeSymmExampleTwo, rfl⟩

/-- **Disproof of the sharpness claim in `Theorem 2.1` (`\label{th-2.1}`, `main.tex:337`)**:
no function `f ∈ S^*_S` attains `‖logHankelDet f 2 2‖ = (1272 + 113 * Real.sqrt 678) / 32856`. -/
theorem not_exists_isStarlikeSymmetricPoints_norm_logHankelDet_eq :
    ¬ ∃ f : ℂ → ℂ, IsStarlikeSymmetricPoints f ∧ ‖logHankelDet f 2 2‖ = starlikeSymmBound := by
  rintro ⟨f, hf, heq⟩
  have h1 := norm_logHankelDet_two_two_le_one_eighth hf
  have h2 := one_eighth_lt_starlikeSymmBound
  linarith

/-- The constant `A` in the proof of `Theorem 2.1` (`main.tex:397`). -/
noncomputable def starlikeSymmCandidateA : ℝ :=
  8696056 + 741393 * Real.sqrt 678 +
    81 * Real.sqrt (11507173440 + 1965308656 * Real.sqrt 678 + 83777409 * (Real.sqrt 678) ^ 2)

/-- The radical parameter `r₁` in `f₁(z) = z / (1 - r₁ z)` (`main.tex:401`). -/
noncomputable def starlikeSymmCandidateParam : ℝ :=
  Real.sqrt (8 / 27 + 32 * (74 : ℝ) ^ (2 / 3 : ℝ) / (27 * starlikeSymmCandidateA ^ (1 / 3 : ℝ)) +
    (2 : ℝ) ^ (1 / 3 : ℝ) * starlikeSymmCandidateA ^ (1 / 3 : ℝ) /
      (27 * (37 : ℝ) ^ (2 / 3 : ℝ)))

/-- Definitional formula for `starlikeSymmCandidateParam`. -/
theorem starlikeSymmCandidateParam_def :
    starlikeSymmCandidateParam =
      Real.sqrt (8 / 27 +
        32 * (74 : ℝ) ^ (2 / 3 : ℝ) / (27 * starlikeSymmCandidateA ^ (1 / 3 : ℝ)) +
        (2 : ℝ) ^ (1 / 3 : ℝ) * starlikeSymmCandidateA ^ (1 / 3 : ℝ) /
          (27 * (37 : ℝ) ^ (2 / 3 : ℝ))) := by
  rw [starlikeSymmCandidateParam]

/-- The candidate extremal function `f₁(z) = z / (1 - r₁ z)` from `main.tex:401`. -/
noncomputable def starlikeSymmCandidateF1 (z : ℂ) : ℂ :=
  z / (1 - (starlikeSymmCandidateParam : ℂ) * z)

/-- The parameter `r₁` in `main.tex:401` strictly exceeds `1`. -/
theorem one_lt_starlikeSymmCandidateParam : 1 < starlikeSymmCandidateParam := by
  have hs678 : 26 < Real.sqrt 678 := by
    have hsq : Real.sqrt 678 ^ 2 = 678 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 678]
  have hsbig :
      238000 <
        Real.sqrt (11507173440 + 1965308656 * Real.sqrt 678 + 83777409 * (Real.sqrt 678) ^ 2) := by
    have hsq : Real.sqrt (11507173440 + 1965308656 * Real.sqrt 678 +
        83777409 * (Real.sqrt 678) ^ 2) ^ 2 =
        11507173440 + 1965308656 * Real.sqrt 678 + 83777409 * (Real.sqrt 678) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hlo : (238000 : ℝ) ^ 2 <
        11507173440 + 1965308656 * Real.sqrt 678 + 83777409 * (Real.sqrt 678) ^ 2 := by
      have hsq678 : Real.sqrt 678 ^ 2 = 678 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [Real.sqrt_nonneg
      (11507173440 + 1965308656 * Real.sqrt 678 + 83777409 * (Real.sqrt 678) ^ 2)]
  have hA_gt : (360 : ℝ) ^ 3 < starlikeSymmCandidateA := by
    dsimp only [starlikeSymmCandidateA]
    nlinarith
  have hA_pos : 0 < starlikeSymmCandidateA := by linarith
  have hA_third : (360 : ℝ) < starlikeSymmCandidateA ^ (1 / 3 : ℝ) := by
    have h3 : ((360 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 360 := by
      rw [← Real.rpow_natCast (360 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h3]
    exact Real.rpow_lt_rpow (by positivity) hA_gt (by norm_num)
  have h2_third : (5 / 4 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by
    have hpow : ((5 / 4 : ℝ) ^ 3) < (2 : ℝ) := by norm_num
    have h3 : ((5 / 4 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 5 / 4 := by
      rw [← Real.rpow_natCast (5 / 4 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h3]
    exact Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
  have h37_two_third : (37 : ℝ) ^ (2 / 3 : ℝ) < 12 := by
    have hpow : (37 : ℝ) ^ 2 < (12 : ℝ) ^ 3 := by norm_num
    have h3 : ((12 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 12 := by
      rw [← Real.rpow_natCast (12 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [show (2 / 3 : ℝ) = (2 : ℕ) * (1 / 3 : ℝ) by norm_num, Real.rpow_mul (by norm_num),
      Real.rpow_natCast, ← h3]
    exact Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
  have h37_pos : 0 < (37 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hterm3 : (25 / 18 : ℝ) <
      (2 : ℝ) ^ (1 / 3 : ℝ) * starlikeSymmCandidateA ^ (1 / 3 : ℝ) /
        (27 * (37 : ℝ) ^ (2 / 3 : ℝ)) := by
    have hnum_strict : (450 : ℝ) <
        (2 : ℝ) ^ (1 / 3 : ℝ) * starlikeSymmCandidateA ^ (1 / 3 : ℝ) := by nlinarith
    have hden : 27 * (37 : ℝ) ^ (2 / 3 : ℝ) < 324 := by linarith
    calc (25 / 18 : ℝ) = 450 / 324 := by norm_num
      _ < ((2 : ℝ) ^ (1 / 3 : ℝ) * starlikeSymmCandidateA ^ (1 / 3 : ℝ)) / 324 :=
          div_lt_div_of_pos_right hnum_strict (by norm_num)
      _ < ((2 : ℝ) ^ (1 / 3 : ℝ) * starlikeSymmCandidateA ^ (1 / 3 : ℝ)) /
            (27 * (37 : ℝ) ^ (2 / 3 : ℝ)) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) hden
  have h74_pos : 0 ≤ 32 * (74 : ℝ) ^ (2 / 3 : ℝ) / (27 * starlikeSymmCandidateA ^ (1 / 3 : ℝ)) := by
    have h74 : 0 ≤ (74 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hA3 : 0 ≤ starlikeSymmCandidateA ^ (1 / 3 : ℝ) := Real.rpow_nonneg hA_pos.le _
    positivity
  have hrad_gt :
      1 < 8 / 27 + 32 * (74 : ℝ) ^ (2 / 3 : ℝ) / (27 * starlikeSymmCandidateA ^ (1 / 3 : ℝ)) +
        (2 : ℝ) ^ (1 / 3 : ℝ) * starlikeSymmCandidateA ^ (1 / 3 : ℝ) /
          (27 * (37 : ℝ) ^ (2 / 3 : ℝ)) := by linarith
  rw [starlikeSymmCandidateParam_def]
  calc (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ < _ := Real.sqrt_lt_sqrt zero_le_one hrad_gt

/-- The candidate function `f₁` (`main.tex:401`) fails holomorphicity on `Metric.ball 0 1`
(has a pole at `z = 1 / r₁ ∈ Metric.ball 0 1`) and therefore does not belong to `S^*_S`. -/
theorem not_isStarlikeSymmetricPoints_starlikeSymmCandidateF1 :
    ¬ IsStarlikeSymmetricPoints starlikeSymmCandidateF1 := by
  intro hf
  have hr : 1 < starlikeSymmCandidateParam := one_lt_starlikeSymmCandidateParam
  have hr0 : (starlikeSymmCandidateParam : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith)
  set z₀ : ℂ := (starlikeSymmCandidateParam : ℂ)⁻¹
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_lt_one_of_one_lt₀ hr
  have hcont : ContinuousAt starlikeSymmCandidateF1 z₀ :=
    (hf.isNormalizedAnalytic.differentiableOn.continuousOn.continuousAt
      (isOpen_ball.mem_nhds hz₀_mem))
  have hprod_cont :
      ContinuousAt (fun z : ℂ ↦ (1 - (starlikeSymmCandidateParam : ℂ) * z) *
        starlikeSymmCandidateF1 z) z₀ :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul hcont
  have hlim1 :
      Tendsto (fun z : ℂ ↦ (1 - (starlikeSymmCandidateParam : ℂ) * z) *
        starlikeSymmCandidateF1 z) (𝓝[≠] z₀) (𝓝 z₀) := by
    have heq : (fun z : ℂ ↦ (1 - (starlikeSymmCandidateParam : ℂ) * z) *
        starlikeSymmCandidateF1 z) =ᶠ[𝓝[≠] z₀] fun z ↦ z := by
      refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
      have hden : 1 - (starlikeSymmCandidateParam : ℂ) * z ≠ 0 := by
        intro h0
        apply hz
        have h1 : (starlikeSymmCandidateParam : ℂ) * z = 1 := by linear_combination -h0
        calc z = z₀ * ((starlikeSymmCandidateParam : ℂ) * z) := by
              rw [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
          _ = z₀ := by rw [h1, mul_one]
      change (1 - (starlikeSymmCandidateParam : ℂ) * z) *
        (z / (1 - (starlikeSymmCandidateParam : ℂ) * z)) = z
      rw [mul_div_cancel₀ _ hden]
    exact (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
  have hlim0 :
      Tendsto (fun z : ℂ ↦ (1 - (starlikeSymmCandidateParam : ℂ) * z) *
        starlikeSymmCandidateF1 z) (𝓝[≠] z₀) (𝓝 0) := by
    have hval : (1 - (starlikeSymmCandidateParam : ℂ) * z₀) * starlikeSymmCandidateF1 z₀ = 0 := by
      simp [z₀, mul_inv_cancel₀ hr0]
    simpa [hval] using hprod_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hz0_eq : z₀ = 0 := tendsto_nhds_unique hlim1 hlim0
  exact inv_ne_zero hr0 hz0_eq

end ExampleAndRefutation

end Papers.arxiv_2305_12500
