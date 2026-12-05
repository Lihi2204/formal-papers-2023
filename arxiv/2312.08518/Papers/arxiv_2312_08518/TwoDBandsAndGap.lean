module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ridvan Ozdemir, Junshan Lin, "A rigorous
   mathematical theory for topological phases and edge modes in spring-mass mechanical systems",
   arXiv:2312.08518, https://arxiv.org/abs/2312.08518, DOI:
   https://doi.org/10.1098/rspa.2023.0910. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08518.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Honeycomb Projected Bands and Band Gap Inclusions

Formalization of the two-dimensional honeycomb interface coupling identities (`remark_z_d_rel`),
exact projected band-gap formulas (`bandGap2DMinus_eq`, `bandGap2DPlus_eq`, `remark_opp_sign_beta`),
and unconditional band-gap inclusions (`omegaSq1_mem_gap`, `omegaSq2_mem_gap`, `omegaSq3_lt_gap`,
`omegaSq4_gt_gap`). Uses standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_08518

open Complex Real Matrix

/-! ### Interface Coupling, Projected Bands, and Gap Inclusions -/

private lemma z2D_eq_exp_mul_cos (a kPar : ℝ) :
    z2D a kPar =
      Complex.exp (Complex.I * ((kPar * a ^ 2 / 2 : ℝ) : ℂ)) *
        ((2 * Real.cos (kPar * a ^ 2 / 2) : ℝ) : ℂ) := by
  set θ : ℝ := kPar * a ^ 2 / 2
  rw [z2D_def]
  have h1 : Complex.I * ((kPar : ℂ) * (a : ℂ) ^ 2) =
      Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) := by
    push_cast [θ]
    ring
  have hcos : ((2 * Real.cos θ : ℝ) : ℂ) =
      Complex.exp (-(Complex.I * (θ : ℂ))) + Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos]
    ring_nf
  rw [h1, Complex.exp_add, hcos, mul_add]
  have hinv : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [hinv]

/-- Squared modulus identity `|z(k_||)|² = 4 cos²(k_|| a² / 2)`. -/
theorem z2D_norm_sq (a kPar : ℝ) :
    ‖z2D a kPar‖ ^ 2 = 4 * Real.cos (kPar * a ^ 2 / 2) ^ 2 := by
  rw [z2D_eq_exp_mul_cos, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- Uniform upper bound `|z(k_||)| ≤ 2`. -/
theorem z2D_norm_le_two (a kPar : ℝ) : ‖z2D a kPar‖ ≤ 2 := by
  have hsq : ‖z2D a kPar‖ ^ 2 ≤ 2 ^ 2 := by
    rw [z2D_norm_sq]
    have hc : Real.cos (kPar * a ^ 2 / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    linarith
  nlinarith [norm_nonneg (z2D a kPar)]

/-- Coupling evaluation along the reciprocal line `κ̃(k₁)` parallel to `b₁`. -/
theorem honeycombCoupling_bandGap2DLineVec (a kPar k₁ : ℝ) (ha : a ≠ 0) :
    honeycombCoupling a (bandGap2DLineVec a kPar k₁) =
      -(z2D a kPar + Complex.exp (Complex.I * ((2 * Real.pi * k₁ : ℝ) : ℂ))) := by
  rw [honeycombCoupling_def, bandGap2DLineVec_def, recipVec1_def, recipVec2_def,
    latticeVec1_def, latticeVec2_def, vec2_smul, vec2_smul, vec2_add, vec2_inner, vec2_inner]
  have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
  have h1 : (k₁ * (2 * Real.pi / a) + kPar * a ^ 2 / (2 * Real.pi) * 0) * a +
      (k₁ * -(2 * Real.pi / (a * Real.sqrt 3)) +
        kPar * a ^ 2 / (2 * Real.pi) * (4 * Real.pi / (a * Real.sqrt 3))) * 0 =
      2 * Real.pi * k₁ := by
    field_simp
    ring
  have h2 : (k₁ * (2 * Real.pi / a) + kPar * a ^ 2 / (2 * Real.pi) * 0) * (a / 2) +
      (k₁ * -(2 * Real.pi / (a * Real.sqrt 3)) +
        kPar * a ^ 2 / (2 * Real.pi) * (4 * Real.pi / (a * Real.sqrt 3))) *
        (a * Real.sqrt 3 / 2) = kPar * a ^ 2 := by
    field_simp
    ring
  rw [h1, h2, z2D_def]
  push_cast
  ring

private lemma exp_sub_int_two_pi (θ : ℂ) (m : ℤ) :
    Complex.exp (Complex.I * (θ - (m : ℂ) * (2 * (Real.pi : ℂ)))) =
      Complex.exp (Complex.I * θ) := by
  rw [mul_sub, sub_eq_add_neg, Complex.exp_add]
  have hper : Complex.exp (-(Complex.I * ((m : ℂ) * (2 * (Real.pi : ℂ))))) = 1 := by
    have hneg : -(Complex.I * ((m : ℂ) * (2 * (Real.pi : ℂ)))) =
        (((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      push_cast
      ring
    rw [hneg, Complex.exp_int_mul_two_pi_mul_I]
  rw [hper, mul_one]

private lemma exists_k1_coupling_norm (a kPar : ℝ) (ha : a ≠ 0) :
    ∃ k₁ ∈ Set.Ioo (0 : ℝ) 1,
      ‖honeycombCoupling a (bandGap2DLineVec a kPar k₁)‖ = |1 - ‖z2D a kPar‖| := by
  set θ : ℝ := kPar * a ^ 2 / 2
  by_cases hz : Real.cos θ = 0
  · refine ⟨1 / 2, by norm_num, ?_⟩
    have hz0 : z2D a kPar = 0 := by
      rw [z2D_eq_exp_mul_cos]
      change Complex.exp (Complex.I * (θ : ℂ)) * ((2 * Real.cos θ : ℝ) : ℂ) = 0
      simp [hz]
    rw [honeycombCoupling_bandGap2DLineVec a kPar (1 / 2) ha, hz0, zero_add, norm_neg]
    have hpi : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) = (Real.pi : ℂ) := by push_cast; ring
    rw [hpi, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    simp
  · have hnorm_z : ‖z2D a kPar‖ = 2 * |Real.cos θ| := by
      rw [z2D_eq_exp_mul_cos]
      change ‖Complex.exp (Complex.I * (θ : ℂ)) * ((2 * Real.cos θ : ℝ) : ℂ)‖ = _
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · set x : ℝ := θ / (2 * Real.pi)
      have hxne : x ≠ (⌊x⌋ : ℝ) := by
        intro hEq
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hθ : (⌊x⌋ : ℝ) * (2 * Real.pi) = θ := by
          dsimp [x] at hEq
          rw [← hEq, div_mul_cancel₀ θ hpi]
        linarith [(Real.cos_eq_one_iff θ).mpr ⟨⌊x⌋, hθ⟩]
      refine ⟨Int.fract x, ⟨Int.fract_pos.mpr hxne, Int.fract_lt_one x⟩, ?_⟩
      rw [honeycombCoupling_bandGap2DLineVec a kPar (Int.fract x) ha, norm_neg]
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * Int.fract x : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) := by
        have harg : ((2 * Real.pi * Int.fract x : ℝ) : ℂ) =
            (θ : ℂ) - ((⌊x⌋ : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) := by
          rw [Int.fract]
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          push_cast [x]
          field_simp
        rw [harg, exp_sub_int_two_pi]
      rw [hexp, hnorm_z]
      conv_lhs => rw [z2D_eq_exp_mul_cos]
      change ‖Complex.exp (Complex.I * (θ : ℂ)) * ((2 * Real.cos θ : ℝ) : ℂ) +
          Complex.exp (Complex.I * (θ : ℂ))‖ = _
      have hfac : Complex.exp (Complex.I * (θ : ℂ)) * ((2 * Real.cos θ : ℝ) : ℂ) +
          Complex.exp (Complex.I * (θ : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) * ((2 * Real.cos θ + 1 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hfac, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg hlt]
      ring_nf
    · set x : ℝ := 1 / 2 + θ / (2 * Real.pi)
      have hxne : x ≠ (⌊x⌋ : ℝ) := by
        intro hEq
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hθ : Real.pi + ((⌊x⌋ - 1 : ℤ) : ℝ) * (2 * Real.pi) = θ := by
          have h1 : x * (2 * Real.pi) = (⌊x⌋ : ℝ) * (2 * Real.pi) :=
            congrArg (· * (2 * Real.pi)) hEq
          dsimp [x] at h1
          push_cast
          linarith [div_mul_cancel₀ θ hpi]
        linarith [(Real.cos_eq_neg_one_iff).mpr ⟨⌊x⌋ - 1, hθ⟩]
      refine ⟨Int.fract x, ⟨Int.fract_pos.mpr hxne, Int.fract_lt_one x⟩, ?_⟩
      rw [honeycombCoupling_bandGap2DLineVec a kPar (Int.fract x) ha, norm_neg]
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * Int.fract x : ℝ) : ℂ)) =
          -Complex.exp (Complex.I * (θ : ℂ)) := by
        have harg : ((2 * Real.pi * Int.fract x : ℝ) : ℂ) =
            ((θ : ℂ) + (Real.pi : ℂ)) - ((⌊x⌋ : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) := by
          rw [Int.fract]
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          push_cast [x]
          field_simp
          ring
        rw [harg, exp_sub_int_two_pi, mul_add, Complex.exp_add]
        have hepi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
          rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
        rw [hepi]
        ring
      rw [hexp, hnorm_z]
      conv_lhs => rw [z2D_eq_exp_mul_cos]
      change ‖Complex.exp (Complex.I * (θ : ℂ)) * ((2 * Real.cos θ : ℝ) : ℂ) +
          -Complex.exp (Complex.I * (θ : ℂ))‖ = _
      have hfac : Complex.exp (Complex.I * (θ : ℂ)) * ((2 * Real.cos θ : ℝ) : ℂ) +
          -Complex.exp (Complex.I * (θ : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) * ((2 * Real.cos θ - 1 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hfac, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgt, abs_sub_comm]

/-- Coupling norm relations along the constant-`k_||` reciprocal line. -/
theorem remark_z_d_rel (a kPar : ℝ) (ha : a ≠ 0) :
    ‖z2D a kPar‖ ^ 2 = 4 * Real.cos (kPar * a ^ 2 / 2) ^ 2 ∧
    ‖z2D a kPar‖ ≤ 2 ∧
    (∀ k₁ : ℝ, |1 - ‖z2D a kPar‖| ≤ ‖honeycombCoupling a (bandGap2DLineVec a kPar k₁)‖) ∧
    (∃ k₁ ∈ Set.Ioo (0 : ℝ) 1,
      ‖honeycombCoupling a (bandGap2DLineVec a kPar k₁)‖ = |1 - ‖z2D a kPar‖|) := by
  refine ⟨z2D_norm_sq a kPar, z2D_norm_le_two a kPar, ?_, exists_k1_coupling_norm a kPar ha⟩
  intro k₁
  rw [honeycombCoupling_bandGap2DLineVec a kPar k₁ ha, norm_neg]
  have hunit : ‖Complex.exp (Complex.I * ((2 * Real.pi * k₁ : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hrev := abs_norm_sub_norm_le (Complex.exp (Complex.I * ((2 * Real.pi * k₁ : ℝ) : ℂ)))
    (-z2D a kPar)
  rw [hunit, norm_neg, sub_neg_eq_add, add_comm] at hrev
  exact hrev

private lemma band2D_eq_div (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) (hβ : |β| < 1) :
    band2DMinus a β κ =
      (3 - Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2)) / (1 - β ^ 2) ∧
    band2DPlus a β κ =
      (3 + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2)) / (1 - β ^ 2) := by
  have hc : 0 < 1 - β ^ 2 := by nlinarith [abs_lt.mp hβ]
  have hrad : 9 * β ^ 2 / (1 - β ^ 2) ^ 2 + ‖honeycombCoupling a κ‖ ^ 2 / (1 - β ^ 2) =
      (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2) / (1 - β ^ 2) ^ 2 := by
    field_simp
  have hsqrt : Real.sqrt (9 * β ^ 2 / (1 - β ^ 2) ^ 2 + ‖honeycombCoupling a κ‖ ^ 2 / (1 - β ^ 2)) =
      Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2) / (1 - β ^ 2) := by
    rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq hc.le]
  constructor
  · rw [band2DMinus_def, hsqrt, sub_div]
  · rw [band2DPlus_def, hsqrt, add_div]

/-- Exact formula for the projected lower band edge `λ₋(k_||)`. -/
theorem bandGap2DMinus_eq (a β kPar : ℝ) (ha : a ≠ 0) (hβ : |β| < 1) :
    bandGap2DMinus a β kPar =
      (3 - Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * (1 - ‖z2D a kPar‖) ^ 2)) / (1 - β ^ 2) := by
  set M := (3 - Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * (1 - ‖z2D a kPar‖) ^ 2)) / (1 - β ^ 2)
  set S := (fun k₁ ↦ band2DMinus a β (bandGap2DLineVec a kPar k₁)) '' Set.Ioo 0 1
  have hc : 0 < 1 - β ^ 2 := by nlinarith [abs_lt.mp hβ]
  obtain ⟨_, _, hlb, hex⟩ := remark_z_d_rel a kPar ha
  obtain ⟨k₀, hk₀, hd₀⟩ := hex
  have hMmem : M ∈ S := by
    refine ⟨k₀, hk₀, ?_⟩
    dsimp only
    rw [(band2D_eq_div a β _ hβ).1, hd₀, sq_abs]
  have hUb : M ∈ upperBounds S := by
    rintro y ⟨k₁, _, rfl⟩
    dsimp only
    rw [(band2D_eq_div a β _ hβ).1]
    have hnn : 0 ≤ ‖honeycombCoupling a (bandGap2DLineVec a kPar k₁)‖ := norm_nonneg _
    have hnorm : (1 - ‖z2D a kPar‖) ^ 2 ≤
        ‖honeycombCoupling a (bandGap2DLineVec a kPar k₁)‖ ^ 2 := by
      rw [← sq_abs (1 - ‖z2D a kPar‖)]
      exact sq_le_sq' (by linarith [abs_nonneg (1 - ‖z2D a kPar‖)]) (hlb k₁)
    have hle : 9 * β ^ 2 + (1 - β ^ 2) * (1 - ‖z2D a kPar‖) ^ 2 ≤
        9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a (bandGap2DLineVec a kPar k₁)‖ ^ 2 := by
      nlinarith
    exact div_le_div_of_nonneg_right (sub_le_sub_left (Real.sqrt_le_sqrt hle) 3) hc.le
  rw [bandGap2DMinus_def]
  exact le_antisymm (csSup_le ⟨M, hMmem⟩ hUb) (le_csSup ⟨M, hUb⟩ hMmem)

/-- Exact formula for the projected upper band edge `λ₊(k_||)`. -/
theorem bandGap2DPlus_eq (a β kPar : ℝ) (ha : a ≠ 0) (hβ : |β| < 1) :
    bandGap2DPlus a β kPar =
      (3 + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * (1 - ‖z2D a kPar‖) ^ 2)) / (1 - β ^ 2) := by
  set M := (3 + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * (1 - ‖z2D a kPar‖) ^ 2)) / (1 - β ^ 2)
  set S := (fun k₁ ↦ band2DPlus a β (bandGap2DLineVec a kPar k₁)) '' Set.Ioo 0 1
  have hc : 0 < 1 - β ^ 2 := by nlinarith [abs_lt.mp hβ]
  obtain ⟨_, _, hlb, hex⟩ := remark_z_d_rel a kPar ha
  obtain ⟨k₀, hk₀, hd₀⟩ := hex
  have hMmem : M ∈ S := by
    refine ⟨k₀, hk₀, ?_⟩
    dsimp only
    rw [(band2D_eq_div a β _ hβ).2, hd₀, sq_abs]
  have hLb : M ∈ lowerBounds S := by
    rintro y ⟨k₁, _, rfl⟩
    dsimp only
    rw [(band2D_eq_div a β _ hβ).2]
    have hnn : 0 ≤ ‖honeycombCoupling a (bandGap2DLineVec a kPar k₁)‖ := norm_nonneg _
    have hnorm : (1 - ‖z2D a kPar‖) ^ 2 ≤
        ‖honeycombCoupling a (bandGap2DLineVec a kPar k₁)‖ ^ 2 := by
      rw [← sq_abs (1 - ‖z2D a kPar‖)]
      exact sq_le_sq' (by linarith [abs_nonneg (1 - ‖z2D a kPar‖)]) (hlb k₁)
    have hle : 9 * β ^ 2 + (1 - β ^ 2) * (1 - ‖z2D a kPar‖) ^ 2 ≤
        9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a (bandGap2DLineVec a kPar k₁)‖ ^ 2 := by
      nlinarith
    exact div_le_div_of_nonneg_right (add_le_add_right (Real.sqrt_le_sqrt hle) 3) hc.le
  rw [bandGap2DPlus_def]
  exact le_antisymm (csInf_le ⟨M, hLb⟩ hMmem) (le_csInf ⟨M, hMmem⟩ hLb)

/-- Projected band-gap formulas and strict separation `λ₋(k_||) < λ₊(k_||)` for
`β ∈ (-1, 1) \ {0}`. -/
theorem remark_opp_sign_beta (a β kPar : ℝ) (ha : a ≠ 0)
    (hβ : β ∈ Set.Ioo (-1 : ℝ) 1 \ {0}) :
    bandGap2DMinus a β kPar =
      (3 - Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * (1 - ‖z2D a kPar‖) ^ 2)) / (1 - β ^ 2) ∧
    bandGap2DPlus a β kPar =
      (3 + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * (1 - ‖z2D a kPar‖) ^ 2)) / (1 - β ^ 2) ∧
    bandGap2DMinus a β kPar < bandGap2DPlus a β kPar := by
  have habs : |β| < 1 := abs_lt.mpr hβ.1
  have hc : 0 < 1 - β ^ 2 := by nlinarith [hβ.1.1, hβ.1.2]
  have hβsq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ.2
  have hrad : 0 < 9 * β ^ 2 + (1 - β ^ 2) * (1 - ‖z2D a kPar‖) ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * (1 - ‖z2D a kPar‖) ^ 2) :=
    Real.sqrt_pos.mpr hrad
  refine ⟨bandGap2DMinus_eq a β kPar ha habs, bandGap2DPlus_eq a β kPar ha habs, ?_⟩
  rw [bandGap2DMinus_eq a β kPar ha habs, bandGap2DPlus_eq a β kPar ha habs]
  exact div_lt_div_of_pos_right (by linarith) hc

/-- Positivity of `ω₁²(k_||)` for `|β| < 1`. -/
theorem omegaSq1_pos (β a kPar : ℝ) (hβ : |β| < 1) : 0 < omegaSq1 β a kPar := by
  have hc : 0 < 1 - β ^ 2 := by nlinarith [abs_lt.mp hβ]
  rw [omegaSq1_def]
  exact div_pos (by linarith [Real.sqrt_nonneg (4 * β ^ 2 + (1 - β ^ 2) * ‖z2D a kPar‖ ^ 2)]) hc

/-- Positivity of `ω₂²(k_||)` for `|β| < 1`. -/
theorem omegaSq2_pos (β a kPar : ℝ) (hβ : |β| < 1) : 0 < omegaSq2 β a kPar := by
  have hc : 0 < 1 - β ^ 2 := by nlinarith [abs_lt.mp hβ]
  have hz : ‖z2D a kPar‖ ≤ 2 := z2D_norm_le_two a kPar
  have hrad : 16 * β ^ 2 + (1 - β ^ 2) * ‖z2D a kPar‖ ^ 2 < 16 := by
    have hzsq : ‖z2D a kPar‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (z2D a kPar)]
    nlinarith [sq_nonneg β]
  have hsqrt : Real.sqrt (16 * β ^ 2 + (1 - β ^ 2) * ‖z2D a kPar‖ ^ 2) < 4 := by
    rw [Real.sqrt_lt' (by positivity)]
    linarith
  rw [omegaSq2_def]
  exact div_pos (by linarith) hc

/-- Helper deriving `a < b` from `a ^ 2 < b ^ 2` when `0 ≤ b`. -/
lemma lt_of_sq_lt_sq_nonneg {a b : ℝ} (h : a ^ 2 < b ^ 2) (hb : 0 ≤ b) : a < b :=
  (abs_lt_of_sq_lt_sq' h hb).2

private lemma sqrt_rd_gt_abs (β z : ℝ) (hβ : β ∈ Set.Ioo (-1 : ℝ) 1 \ {0}) (hz0 : 0 ≤ z)
    (hz2 : z ≤ 2) :
    |1 - z| < Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2) := by
  have h1z : (1 - z) ^ 2 ≤ 1 := by nlinarith
  have hlt : (1 - z) ^ 2 < 9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2 := by
    have hdiff : 9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2 - (1 - z) ^ 2 =
        β ^ 2 * (9 - (1 - z) ^ 2) := by ring
    have hpos : 0 < β ^ 2 * (9 - (1 - z) ^ 2) := mul_pos (sq_pos_of_ne_zero hβ.2) (by linarith)
    linarith
  calc
    |1 - z| = Real.sqrt ((1 - z) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ < Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) hlt

private lemma sqrt_r1_ge_z (β z : ℝ) (hz0 : 0 ≤ z) (hz2 : z ≤ 2) :
    z ≤ Real.sqrt (4 * β ^ 2 + (1 - β ^ 2) * z ^ 2) := by
  have hle : z ^ 2 ≤ 4 * β ^ 2 + (1 - β ^ 2) * z ^ 2 := by
    have hdiff : 4 * β ^ 2 + (1 - β ^ 2) * z ^ 2 - z ^ 2 = β ^ 2 * (4 - z ^ 2) := by ring
    have hnn : 0 ≤ β ^ 2 * (4 - z ^ 2) := mul_nonneg (sq_nonneg β) (by nlinarith)
    linarith
  calc
    z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz0).symm
    _ ≤ Real.sqrt (4 * β ^ 2 + (1 - β ^ 2) * z ^ 2) := Real.sqrt_le_sqrt hle

private lemma sqrt_r2_ge_z (β z : ℝ) (hz0 : 0 ≤ z) (hz2 : z ≤ 2) :
    z ≤ Real.sqrt (16 * β ^ 2 + (1 - β ^ 2) * z ^ 2) := by
  have hle : z ^ 2 ≤ 16 * β ^ 2 + (1 - β ^ 2) * z ^ 2 := by
    have hdiff : 16 * β ^ 2 + (1 - β ^ 2) * z ^ 2 - z ^ 2 = β ^ 2 * (16 - z ^ 2) := by ring
    have hnn : 0 ≤ β ^ 2 * (16 - z ^ 2) := mul_nonneg (sq_nonneg β) (by nlinarith)
    linarith
  calc
    z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz0).symm
    _ ≤ Real.sqrt (16 * β ^ 2 + (1 - β ^ 2) * z ^ 2) := Real.sqrt_le_sqrt hle

/-- Inclusion `ω₁²(k_||) ∈ (λ₋(k_||), λ₊(k_||))` for `a ≠ 0`, `β ∈ (-1, 1) \ {0}`, `k_||`. -/
theorem omegaSq1_mem_gap (a β kPar : ℝ) (ha : a ≠ 0) (hβ : β ∈ Set.Ioo (-1 : ℝ) 1 \ {0}) :
    omegaSq1 β a kPar ∈ Set.Ioo (bandGap2DMinus a β kPar) (bandGap2DPlus a β kPar) := by
  have habs : |β| < 1 := abs_lt.mpr hβ.1
  have hc : 0 < 1 - β ^ 2 := by nlinarith [hβ.1.1, hβ.1.2]
  have hβsq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ.2
  have hz0 : 0 ≤ ‖z2D a kPar‖ := norm_nonneg _
  have hz2 : ‖z2D a kPar‖ ≤ 2 := z2D_norm_le_two a kPar
  set z := ‖z2D a kPar‖
  set R1 := Real.sqrt (4 * β ^ 2 + (1 - β ^ 2) * z ^ 2)
  set Rd := Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2)
  have hR1_ge : z ≤ R1 := sqrt_r1_ge_z β z hz0 hz2
  have hRd_gt : |1 - z| < Rd := sqrt_rd_gt_abs β z hβ hz0 hz2
  have hlow : 1 < R1 + Rd := by linarith [le_abs_self (1 - z)]
  have hupper : R1 < 1 + Rd := by
    have hRd_pos : 0 < Rd := lt_of_le_of_lt (abs_nonneg _) hRd_gt
    have hid : 9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2 -
        ((1 - β ^ 2) * z - 1 - 2 * β ^ 2) ^ 2 = β ^ 2 * (1 - β ^ 2) * (z + 2) ^ 2 := by ring
    have hpos : 0 < β ^ 2 * (1 - β ^ 2) * (z + 2) ^ 2 := by positivity
    have hsq : ((1 - β ^ 2) * z - 1 - 2 * β ^ 2) ^ 2 < Rd ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith
    have hlin : (1 - β ^ 2) * z - 1 - 2 * β ^ 2 < Rd := lt_of_sq_lt_sq_nonneg hsq hRd_pos.le
    have hsq_lt : R1 ^ 2 < (1 + Rd) ^ 2 := by
      have hR1sq : R1 ^ 2 = 4 * β ^ 2 + (1 - β ^ 2) * z ^ 2 := Real.sq_sqrt (by positivity)
      have hRdsq : Rd ^ 2 = 9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    exact lt_of_sq_lt_sq_nonneg hsq_lt (by linarith)
  rw [Set.mem_Ioo, bandGap2DMinus_eq a β kPar ha habs, bandGap2DPlus_eq a β kPar ha habs,
    omegaSq1_def]
  exact ⟨div_lt_div_of_pos_right (by linarith) hc, div_lt_div_of_pos_right (by linarith) hc⟩

/-- Inclusion `ω₂²(k_||) ∈ (λ₋(k_||), λ₊(k_||))` for `a ≠ 0`, `β ∈ (-1, 1) \ {0}`, `k_||`. -/
theorem omegaSq2_mem_gap (a β kPar : ℝ) (ha : a ≠ 0) (hβ : β ∈ Set.Ioo (-1 : ℝ) 1 \ {0}) :
    omegaSq2 β a kPar ∈ Set.Ioo (bandGap2DMinus a β kPar) (bandGap2DPlus a β kPar) := by
  have habs : |β| < 1 := abs_lt.mpr hβ.1
  have hc : 0 < 1 - β ^ 2 := by nlinarith [hβ.1.1, hβ.1.2]
  have hβsq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ.2
  have hz0 : 0 ≤ ‖z2D a kPar‖ := norm_nonneg _
  have hz2 : ‖z2D a kPar‖ ≤ 2 := z2D_norm_le_two a kPar
  set z := ‖z2D a kPar‖
  set R2 := Real.sqrt (16 * β ^ 2 + (1 - β ^ 2) * z ^ 2)
  set Rd := Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2)
  have hR2_ge : z ≤ R2 := sqrt_r2_ge_z β z hz0 hz2
  have hRd_gt : |1 - z| < Rd := sqrt_rd_gt_abs β z hβ hz0 hz2
  have hhigh : 1 < R2 + Rd := by linarith [le_abs_self (1 - z)]
  have hlow : R2 < 1 + Rd := by
    have hRd_pos : 0 < Rd := lt_of_le_of_lt (abs_nonneg _) hRd_gt
    have hid : 9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2 -
        ((1 - β ^ 2) * z - 1 + 4 * β ^ 2) ^ 2 = β ^ 2 * (1 - β ^ 2) * (4 - z) ^ 2 := by ring
    have hpos : 0 < β ^ 2 * (1 - β ^ 2) * (4 - z) ^ 2 :=
      mul_pos (mul_pos hβsq hc) (by nlinarith)
    have hsq : ((1 - β ^ 2) * z - 1 + 4 * β ^ 2) ^ 2 < Rd ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith
    have hlin : (1 - β ^ 2) * z - 1 + 4 * β ^ 2 < Rd := lt_of_sq_lt_sq_nonneg hsq hRd_pos.le
    have hsq_lt : R2 ^ 2 < (1 + Rd) ^ 2 := by
      have hR2sq : R2 ^ 2 = 16 * β ^ 2 + (1 - β ^ 2) * z ^ 2 := Real.sq_sqrt (by positivity)
      have hRdsq : Rd ^ 2 = 9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    exact lt_of_sq_lt_sq_nonneg hsq_lt (by linarith)
  rw [Set.mem_Ioo, bandGap2DMinus_eq a β kPar ha habs, bandGap2DPlus_eq a β kPar ha habs,
    omegaSq2_def]
  exact ⟨div_lt_div_of_pos_right (by linarith) hc, div_lt_div_of_pos_right (by linarith) hc⟩

/-- Proof that `ω₃²(k_||) < λ₋(k_||)` for all `a ≠ 0`, `β ∈ (-1, 1) \ {0}`, `k_||`. -/
theorem omegaSq3_lt_gap (a β kPar : ℝ) (ha : a ≠ 0) (hβ : β ∈ Set.Ioo (-1 : ℝ) 1 \ {0}) :
    omegaSq3 β a kPar < bandGap2DMinus a β kPar := by
  have habs : |β| < 1 := abs_lt.mpr hβ.1
  have hc : 0 < 1 - β ^ 2 := by nlinarith [hβ.1.1, hβ.1.2]
  have hβsq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ.2
  have hz0 : 0 ≤ ‖z2D a kPar‖ := norm_nonneg _
  set z := ‖z2D a kPar‖
  set R1 := Real.sqrt (4 * β ^ 2 + (1 - β ^ 2) * z ^ 2)
  set Rd := Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2)
  have hR1_pos : 0 < R1 := Real.sqrt_pos.mpr (by positivity)
  have hid : 4 * β ^ 2 + (1 - β ^ 2) * z ^ 2 -
      (2 * β ^ 2 - (1 - β ^ 2) * z) ^ 2 = β ^ 2 * (1 - β ^ 2) * (z + 2) ^ 2 := by ring
  have hpos : 0 < β ^ 2 * (1 - β ^ 2) * (z + 2) ^ 2 := by positivity
  have hsq : (2 * β ^ 2 - (1 - β ^ 2) * z) ^ 2 < R1 ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hlin : 2 * β ^ 2 - (1 - β ^ 2) * z < R1 := lt_of_sq_lt_sq_nonneg hsq hR1_pos.le
  have hsq_lt : Rd ^ 2 < (1 + R1) ^ 2 := by
    have hR1sq : R1 ^ 2 = 4 * β ^ 2 + (1 - β ^ 2) * z ^ 2 := Real.sq_sqrt (by positivity)
    have hRdsq : Rd ^ 2 = 9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hRd_lt : Rd < 1 + R1 := lt_of_sq_lt_sq_nonneg hsq_lt (by linarith)
  rw [bandGap2DMinus_eq a β kPar ha habs, omegaSq3_def]
  exact div_lt_div_of_pos_right (by linarith) hc

/-- Proof that `λ₊(k_||) < ω₄²(k_||)` for all `a ≠ 0`, `β ∈ (-1, 1) \ {0}`, `k_||`. -/
theorem omegaSq4_gt_gap (a β kPar : ℝ) (ha : a ≠ 0) (hβ : β ∈ Set.Ioo (-1 : ℝ) 1 \ {0}) :
    bandGap2DPlus a β kPar < omegaSq4 β a kPar := by
  have habs : |β| < 1 := abs_lt.mpr hβ.1
  have hc : 0 < 1 - β ^ 2 := by nlinarith [hβ.1.1, hβ.1.2]
  have hβsq : 0 < β ^ 2 := sq_pos_of_ne_zero hβ.2
  have hz0 : 0 ≤ ‖z2D a kPar‖ := norm_nonneg _
  set z := ‖z2D a kPar‖
  set R2 := Real.sqrt (16 * β ^ 2 + (1 - β ^ 2) * z ^ 2)
  set Rd := Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2)
  have hR2_pos : 0 < R2 := Real.sqrt_pos.mpr (by positivity)
  have hR2sq : R2 ^ 2 = 16 * β ^ 2 + (1 - β ^ 2) * z ^ 2 := Real.sq_sqrt (by positivity)
  have hRdsq : Rd ^ 2 = 9 * β ^ 2 + (1 - β ^ 2) * (1 - z) ^ 2 := Real.sq_sqrt (by positivity)
  have hsq_lt : Rd ^ 2 < (1 + R2) ^ 2 := by
    have h1 : Rd ^ 2 < 1 + R2 ^ 2 := by
      have hdiff : 1 + R2 ^ 2 - Rd ^ 2 = 8 * β ^ 2 + 2 * (1 - β ^ 2) * z := by
        rw [hR2sq, hRdsq]
        ring
      have hpos : 0 < 8 * β ^ 2 + 2 * (1 - β ^ 2) * z := by positivity
      linarith
    nlinarith
  have hRd_lt : Rd < 1 + R2 := lt_of_sq_lt_sq_nonneg hsq_lt (by linarith)
  rw [bandGap2DPlus_eq a β kPar ha habs, omegaSq4_def]
  exact div_lt_div_of_pos_right (by linarith) hc

end Papers.arxiv_2312_08518
