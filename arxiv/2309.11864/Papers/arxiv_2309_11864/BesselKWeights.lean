module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Van Assche, "A Golub-Welsch version
   for simultaneous Gaussian quadrature", arXiv:2309.11864v1, https://arxiv.org/abs/2309.11864,
   DOI: https://doi.org/10.1007/s11075-024-01767-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.Defs
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Modified Bessel `(K_ν, K_{ν+1})` Weights and Vector Pearson Equation

Analytic foundations and weight measures for the modified Bessel `(K_ν, K_{ν+1})` multiple
orthogonal polynomials studied in Section 2.2 of Walter Van Assche, *A Golub-Welsch version for
simultaneous Gaussian quadrature* (`arXiv:2309.11864v1`), proved under standard Lean axioms.

1. **Macdonald integral representation (`besselK_eq_integral_exp_sub_div`)**:
   `K_ν(x) = (1 / 2) * (x / 2)^ν * ∫_0^∞ exp (-t - x^2 / (4 * t)) * t^(-ν - 1) dt` for `0 < x`.
2. **Macdonald weight `ρ_ν` (`macdonaldWeight`)**:
   `ρ_ν(x) = 2 * x^(ν / 2) * K_ν(2 * √x)` on `(0, ∞)` (extended by `0` on `(-∞, 0]`), its
   positivity, continuity, measurability, and Mellin moments
   `∫_0^∞ x^s * ρ_ν(x) dx = Γ(s + ν + 1) * Γ(s + 1)` for `-1 < s` and `-1 < s + ν`.
3. **Weighted measures `x^α (ρ_ν, ρ_{ν+1})` (`besselKMeasure`, `besselKPair`)**:
   the absolutely continuous weights `w_1 = x^α * ρ_ν` and `w_2 = x^α * ρ_{ν+1}`, Borel measures
   with finite moments for `-1 < α` and `-1 < α + ν`, moment evaluation, and integral transfer.
4. **Derivatives and vector Pearson equation**:
   `ρ_ν'(x) = (ν / x) * ρ_ν(x) - ρ_{ν+1}(x) / x`, `ρ_{ν+1}'(x) = -ρ_ν(x)`, and the matrix
   Pearson identity `(x * w_1)' = (α + ν + 1) * w_1 - w_2`,
   `(x * w_2)' = -x * w_1 + (α + 1) * w_2` on `(0, ∞)`.
5. **Boundary asymptotics**:
   decay at `+∞` for all powers `x^p * w(x) → 0` and vanishing at `0⁺` for `0 < p + α`, `0 ≤ ν`
   (covering both `0 < ν` and the logarithmic singularity at `ν = 0`).

## Main declarations

* `Papers.arxiv_2309_11864.besselK_eq_integral_exp_sub_div`: Macdonald's integral
  representation of `Real.besselK`.
* `Papers.arxiv_2309_11864.macdonaldWeight` (`_def`, `_of_pos`, `_of_nonpos`, `_pos`,
  `_nonneg`, `continuousOn_`, `measurable_`, `integrableOn_rpow_mul_`, `integral_rpow_mul_`):
  the Macdonald weight `ρ_ν` and its Mellin transform.
* `Papers.arxiv_2309_11864.besselKAlphaWeight` (`_def`, `_of_pos`, `_of_nonpos`, `_pos`,
  `_nonneg`, `continuousOn_`, `measurable_`, `integrableOn_rpow_mul_`, `integral_rpow_mul_`):
  power-shifted Macdonald weights `x^α * ρ_ν(x)`.
* `Papers.arxiv_2309_11864.besselKMeasure` (`_def`), `Papers.arxiv_2309_11864.besselKPair`
  (`_def`, `_apply`), `integrable_besselKMeasure_iff_integrableOn_Ioi`,
  `integral_eval_mul_besselKAlphaWeight_eq_integral_besselKMeasure`,
  `hasFiniteMoments_besselKMeasure`, `hasFiniteMoments_besselKPair`,
  `integral_pow_besselKMeasure`: weighted measures `x^α (ρ_ν, ρ_{ν+1})`, finite moments, and
  integral transfer.
* `Papers.arxiv_2309_11864.hasDerivAt_macdonaldWeight`,
  `Papers.arxiv_2309_11864.hasDerivAt_macdonaldWeight_add_one`,
  `Papers.arxiv_2309_11864.hasDerivAt_mul_besselKAlphaWeight_fst`,
  `Papers.arxiv_2309_11864.hasDerivAt_mul_besselKAlphaWeight_snd`:
  pointwise derivatives and the vector Pearson equation on `(0, ∞)`.
* `Papers.arxiv_2309_11864.tendsto_rpow_mul_besselKAlphaWeight_atTop`,
  `Papers.arxiv_2309_11864.tendsto_pow_mul_besselKAlphaWeight_atTop`,
  `Papers.arxiv_2309_11864.tendsto_macdonaldWeight_nhdsGT_zero`,
  `Papers.arxiv_2309_11864.tendsto_rpow_mul_besselKAlphaWeight_nhdsGT_zero`,
  `Papers.arxiv_2309_11864.tendsto_pow_mul_besselKAlphaWeight_nhdsGT_zero`:
  boundary limits at `+∞` and `0⁺`.

## Source correspondence

`main.tex` (`arXiv:2309.11864v1`, Section 2.2, lines 191–205):
* Line 193 (Macdonald integral representation): `besselK_eq_integral_exp_sub_div`.
* Line 195 (modified Bessel ODE): proved in `Real.sq_mul_deriv_deriv_besselK_sub`.
* Lines 197–199 (Macdonald weight `ρ_ν` and moments): `macdonaldWeight`,
  `integrableOn_rpow_mul_macdonaldWeight`, `integral_rpow_mul_macdonaldWeight`.
* Line 201 (weighted pair `x^α (ρ_ν, ρ_{ν+1})`): `besselKAlphaWeight`, `besselKMeasure`,
  `besselKPair`, `hasFiniteMoments_besselKMeasure`, `integral_pow_besselKMeasure`.
* Lines 202–205 (vector Pearson equation): `hasDerivAt_macdonaldWeight`,
  `hasDerivAt_macdonaldWeight_add_one`, `hasDerivAt_mul_besselKAlphaWeight_fst`,
  `hasDerivAt_mul_besselKAlphaWeight_snd`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11864

open Filter Set MeasureTheory Real
open scoped ENNReal Topology

/-! ### Section 1: Macdonald integral representation -/

/-- **Macdonald integral representation**: for every `ν : ℝ` and `0 < x`,
`K_ν(x) = (1 / 2) * (x / 2)^ν * ∫ t in Ioi 0, exp (-t - x^2 / (4 * t)) * t^(-ν - 1)`. -/
theorem besselK_eq_integral_exp_sub_div (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselK ν x =
      (1 / 2) * (x / 2) ^ ν *
        ∫ t in Ioi (0 : ℝ), exp (-t - x ^ 2 / (4 * t)) * t ^ (-ν - 1) := by
  let g : ℝ → ℝ := fun t ↦ x / (2 * t)
  have himg : g '' Ioi (0 : ℝ) = Ioi 0 := by
    ext u
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ by positivity, fun hu ↦ ⟨x / (2 * u), by positivity, ?_⟩⟩
    dsimp [g]
    field_simp [hx.ne', hu.ne']
  have hinj : InjOn g (Ioi 0) := by
    intro t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) h
    dsimp [g] at h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have hmul : t₁ = t₂ := mul_left_cancel₀ (by positivity : 2 * x ≠ 0) (by linarith)
    exact hmul
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt g (-(x / (2 * t ^ 2))) (Ioi 0) t := by
    intro t (ht : 0 < t)
    have hg_eq : g = fun s : ℝ ↦ (x / 2) * s⁻¹ := by
      ext s
      dsimp [g]
      ring
    rw [hg_eq]
    refine (((hasDerivAt_inv ht.ne').const_mul (x / 2)).congr_deriv ?_).hasDerivWithinAt
    ring
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ ↦ u ^ (ν - 1) * exp (-(x / 2) * (u + u⁻¹)))
  rw [himg] at hsub
  have hcongr :
      ∫ t in Ioi (0 : ℝ),
          |-(x / (2 * t ^ 2))| • ((g t) ^ (ν - 1) * exp (-(x / 2) * (g t + (g t)⁻¹))) =
        (x / 2) ^ ν * ∫ t in Ioi (0 : ℝ), exp (-t - x ^ 2 / (4 * t)) * t ^ (-ν - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hx2 : 0 < x / 2 := half_pos hx
    have hgt : g t = (x / 2) * t⁻¹ := by dsimp [g]; ring
    have hpow_g : (g t) ^ (ν - 1) = (x / 2) ^ (ν - 1) * t ^ (1 - ν) := by
      rw [hgt, mul_rpow hx2.le (inv_nonneg.mpr ht.le), inv_rpow ht.le, ← rpow_neg ht.le]
      congr 2
      ring
    have hpow_x : (x / 2) * (x / 2) ^ (ν - 1) = (x / 2) ^ ν := by
      conv_rhs => rw [show ν = 1 + (ν - 1) by ring, rpow_add hx2, rpow_one]
    have hpow_t : t ^ (-2 : ℝ) * t ^ (1 - ν) = t ^ (-ν - 1) := by
      rw [← rpow_add ht]
      congr 1
      ring
    have ht_sq : x / (2 * t ^ 2) = (x / 2) * t ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg ht.le, rpow_natCast]
      ring
    have hexp_arg : -(x / 2) * (g t + (g t)⁻¹) = -t - x ^ 2 / (4 * t) := by
      dsimp [g]
      field_simp [hx.ne', ht.ne']
      ring
    rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity), ht_sq, hpow_g, hexp_arg]
    calc (x / 2) * t ^ (-2 : ℝ) *
          ((x / 2) ^ (ν - 1) * t ^ (1 - ν) * exp (-t - x ^ 2 / (4 * t)))
        = ((x / 2) * (x / 2) ^ (ν - 1)) *
          (exp (-t - x ^ 2 / (4 * t)) * (t ^ (-2 : ℝ) * t ^ (1 - ν))) := by ring
      _ = (x / 2) ^ ν * (exp (-t - x ^ 2 / (4 * t)) * t ^ (-ν - 1)) := by
          rw [hpow_x, hpow_t]
  rw [besselK_eq_basset_integral ν hx, hsub, hcongr, mul_assoc]

/-! ### Section 2: Macdonald weight `ρ_ν` and its Mellin transform -/

/-- Macdonald weight `ρ_ν(x) = 2 * x ^ (ν / 2) * K_ν(2 * √x)` for `0 < x`, extended by `0` on
`(-∞, 0]`. -/
@[pp_nodot]
def macdonaldWeight (ν x : ℝ) : ℝ :=
  if 0 < x then 2 * x ^ (ν / 2) * besselK ν (2 * √x) else 0

/-- Definitional unfolding of `macdonaldWeight`. -/
theorem macdonaldWeight_def (ν x : ℝ) :
    macdonaldWeight ν x = if 0 < x then 2 * x ^ (ν / 2) * besselK ν (2 * √x) else 0 := by
  rfl

/-- Evaluation of `macdonaldWeight` on `(0, ∞)`. -/
@[simp, grind =]
theorem macdonaldWeight_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    macdonaldWeight ν x = 2 * x ^ (ν / 2) * besselK ν (2 * √x) := by
  rw [macdonaldWeight_def, ite_eq_left]
  exact hx

/-- Vanishing of `macdonaldWeight` on `(-∞, 0]`. -/
@[simp, grind =]
theorem macdonaldWeight_of_nonpos (ν : ℝ) {x : ℝ} (hx : x ≤ 0) :
    macdonaldWeight ν x = 0 := by
  rw [macdonaldWeight_def, ite_eq_right]
  intro hpos
  exact absurd hpos (not_lt.mpr hx)

/-- Strict positivity `0 < macdonaldWeight ν x` for `0 < x`. -/
theorem macdonaldWeight_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < macdonaldWeight ν x := by
  rw [macdonaldWeight_of_pos ν hx]
  exact mul_pos (mul_pos two_pos (rpow_pos_of_pos hx _)) (besselK_pos ν (by positivity))

/-- Nonnegativity `0 ≤ macdonaldWeight ν x` for all `ν, x : ℝ`. -/
theorem macdonaldWeight_nonneg (ν x : ℝ) : 0 ≤ macdonaldWeight ν x := by
  rcases lt_or_ge 0 x with hx | hx
  · exact (macdonaldWeight_pos ν hx).le
  · rw [macdonaldWeight_of_nonpos ν hx]

/-- Continuity of `macdonaldWeight ν` on `(0, ∞)`. -/
theorem continuousOn_macdonaldWeight (ν : ℝ) :
    ContinuousOn (macdonaldWeight ν) (Ioi 0) := by
  have hpow : ContinuousOn (fun x : ℝ ↦ 2 * x ^ (ν / 2)) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne')
  have hk : ContinuousOn (fun x : ℝ ↦ besselK ν (2 * √x)) (Ioi 0) :=
    (contDiffOn_besselK_Ioi ν).continuousOn.comp (by fun_prop) fun x (hx : 0 < x) ↦ by
      change 0 < 2 * √x
      positivity
  exact (hpow.mul hk).congr fun x (hx : 0 < x) ↦ macdonaldWeight_of_pos ν hx

/-- Borel measurability of `macdonaldWeight ν` on `ℝ`. -/
@[fun_prop]
theorem measurable_macdonaldWeight (ν : ℝ) : Measurable (macdonaldWeight ν) := by
  have hp : Measurable ((Ioi (0 : ℝ)).piecewise (macdonaldWeight ν) 0) :=
    (continuousOn_macdonaldWeight ν).measurable_piecewise continuousOn_const measurableSet_Ioi
  have heq : (Ioi (0 : ℝ)).piecewise (macdonaldWeight ν) 0 = macdonaldWeight ν := by
    ext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp [Set.piecewise_eq_of_mem _ _ _ hx]
    · simp [Set.piecewise_eq_of_notMem _ _ _ hx, macdonaldWeight_of_nonpos ν (not_lt.mp hx)]
  exact heq ▸ hp

private lemma macdonaldWeight_sq_div_four_mul {ν s y : ℝ} (hy : 0 < y) :
    |y / 2| • ((y ^ 2 / 4) ^ s * macdonaldWeight ν (y ^ 2 / 4)) =
      (2 : ℝ) ^ (-(2 * s + ν)) * (y ^ (2 * s + ν + 2 - 1) * besselK ν y) := by
  have hy2 : 0 < y / 2 := half_pos hy
  have harg : y ^ 2 / 4 = (y / 2) ^ 2 := by ring
  have harg_pos : 0 < y ^ 2 / 4 := by positivity
  have hsqrt : 2 * √(y ^ 2 / 4) = y := by
    rw [harg, sqrt_sq hy2.le]
    ring
  have hpow_sq (a : ℝ) : (y ^ 2 / 4) ^ a = (y / 2) ^ (2 * a) := by
    rw [harg, ← rpow_two (y / 2), ← rpow_mul hy2.le]
  have hpow_y2 : (y / 2) * ((y / 2) ^ (2 * s) * (y / 2) ^ (2 * (ν / 2))) =
      (y / 2) ^ (2 * s + ν + 1) := by
    rw [← rpow_add hy2, mul_comm (y / 2), ← rpow_add_one hy2.ne']
    congr 1
    ring
  have h2pow : 2 * (y / 2) ^ (2 * s + ν + 1) =
      (2 : ℝ) ^ (-(2 * s + ν)) * y ^ (2 * s + ν + 1) := by
    rw [div_rpow hy.le zero_le_two]
    have h2 : (2 : ℝ) * ((2 : ℝ) ^ (2 * s + ν + 1))⁻¹ = (2 : ℝ) ^ (-(2 * s + ν)) := by
      rw [← rpow_neg zero_le_two, mul_comm (2 : ℝ), ← rpow_add_one two_ne_zero]
      congr 1
      ring
    calc 2 * (y ^ (2 * s + ν + 1) / (2 : ℝ) ^ (2 * s + ν + 1))
        = (2 * ((2 : ℝ) ^ (2 * s + ν + 1))⁻¹) * y ^ (2 * s + ν + 1) := by ring
      _ = (2 : ℝ) ^ (-(2 * s + ν)) * y ^ (2 * s + ν + 1) := by rw [h2]
  rw [macdonaldWeight_of_pos ν harg_pos, hsqrt, smul_eq_mul, abs_of_pos hy2, hpow_sq s,
    hpow_sq (ν / 2), show 2 * s + ν + 2 - 1 = 2 * s + ν + 1 by ring]
  calc (y / 2) * ((y / 2) ^ (2 * s) * (2 * (y / 2) ^ (2 * (ν / 2)) * besselK ν y))
      = 2 * ((y / 2) * ((y / 2) ^ (2 * s) * (y / 2) ^ (2 * (ν / 2)))) * besselK ν y := by ring
    _ = 2 * (y / 2) ^ (2 * s + ν + 1) * besselK ν y := by rw [hpow_y2]
    _ = (2 : ℝ) ^ (-(2 * s + ν)) * (y ^ (2 * s + ν + 1) * besselK ν y) := by
        rw [h2pow, mul_assoc]

private lemma image_sq_div_four_Ioi : (fun y : ℝ ↦ y ^ 2 / 4) '' Ioi 0 = Ioi 0 := by
  ext x
  simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by positivity, fun hx ↦ ⟨2 * √x, by positivity, ?_⟩⟩
  rw [mul_pow, sq_sqrt hx.le]
  ring

private lemma injOn_sq_div_four_Ioi : InjOn (fun y : ℝ ↦ y ^ 2 / 4) (Ioi 0) := by
  intro y₁ (hy₁ : 0 < y₁) y₂ (hy₂ : 0 < y₂) h
  nlinarith [sq_nonneg (y₁ - y₂), mul_self_pos.mpr (by linarith : y₁ + y₂ ≠ 0)]

private lemma hasDerivWithinAt_sq_div_four (y : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ u ^ 2 / 4) (y / 2) (Ioi 0) y := by
  refine (((hasDerivAt_pow 2 y).div_const 4).congr_deriv ?_).hasDerivWithinAt
  norm_num
  ring

/-- Integrability of `x ↦ x ^ s * macdonaldWeight ν x` on `(0, ∞)` whenever `-1 < s` and
`-1 < s + ν`. -/
theorem integrableOn_rpow_mul_macdonaldWeight {ν s : ℝ} (hs : -1 < s) (hsν : -1 < s + ν) :
    IntegrableOn (fun x : ℝ ↦ x ^ s * macdonaldWeight ν x) (Ioi 0) := by
  have hμ : |ν| < 2 * s + ν + 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hk : IntegrableOn
      (fun y : ℝ ↦ (2 : ℝ) ^ (-(2 * s + ν)) * (y ^ (2 * s + ν + 2 - 1) * besselK ν y))
      (Ioi 0) :=
    (integrableOn_rpow_mul_besselK hμ).const_mul _
  rw [← image_sq_div_four_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun y _ ↦ hasDerivWithinAt_sq_div_four y) injOn_sq_div_four_Ioi]
  exact hk.congr_fun (fun y hy ↦ (macdonaldWeight_sq_div_four_mul hy).symm) measurableSet_Ioi

/-- **Mellin transform of `ρ_ν`**: for `-1 < s` and `-1 < s + ν`,
`∫ x in Ioi 0, x ^ s * macdonaldWeight ν x = Gamma (s + ν + 1) * Gamma (s + 1)`. -/
theorem integral_rpow_mul_macdonaldWeight {ν s : ℝ} (hs : -1 < s) (hsν : -1 < s + ν) :
    ∫ x in Ioi (0 : ℝ), x ^ s * macdonaldWeight ν x =
      Gamma (s + ν + 1) * Gamma (s + 1) := by
  have hμ : |ν| < 2 * s + ν + 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y _ ↦ hasDerivWithinAt_sq_div_four y) injOn_sq_div_four_Ioi
    (fun x : ℝ ↦ x ^ s * macdonaldWeight ν x)
  rw [image_sq_div_four_Ioi] at hsub
  have hcongr :
      ∫ y in Ioi (0 : ℝ), |y / 2| • ((y ^ 2 / 4) ^ s * macdonaldWeight ν (y ^ 2 / 4)) =
        (2 : ℝ) ^ (-(2 * s + ν)) *
          ∫ y in Ioi (0 : ℝ), y ^ (2 * s + ν + 2 - 1) * besselK ν y := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ macdonaldWeight_sq_div_four_mul hy
  rw [hsub, hcongr, integral_rpow_mul_besselK hμ,
    show (2 * s + ν + 2 - ν) / 2 = s + 1 by ring,
    show (2 * s + ν + 2 + ν) / 2 = s + ν + 1 by ring,
    show 2 * s + ν + 2 - 2 = 2 * s + ν by ring]
  have h2 : (2 : ℝ) ^ (-(2 * s + ν)) * (2 : ℝ) ^ (2 * s + ν) = 1 := by
    rw [← rpow_add two_pos, neg_add_cancel, rpow_zero]
  linear_combination Gamma (s + 1) * Gamma (s + ν + 1) * h2

/-! ### Section 3: Power-shifted weights `x^α ρ_ν(x)` -/

/-- Power-shifted Macdonald weight `w_{α, ν}(x) = x^α * ρ_ν(x)` for `0 < x`, extended by `0` on
`(-∞, 0]`. -/
@[pp_nodot]
def besselKAlphaWeight (α ν x : ℝ) : ℝ :=
  if 0 < x then x ^ α * macdonaldWeight ν x else 0

/-- Definitional unfolding of `besselKAlphaWeight`. -/
theorem besselKAlphaWeight_def (α ν x : ℝ) :
    besselKAlphaWeight α ν x = if 0 < x then x ^ α * macdonaldWeight ν x else 0 := by
  rfl

/-- Evaluation of `besselKAlphaWeight` on `(0, ∞)`. -/
@[simp, grind =]
theorem besselKAlphaWeight_of_pos (α ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselKAlphaWeight α ν x = x ^ α * macdonaldWeight ν x := by
  rw [besselKAlphaWeight_def, ite_eq_left]
  exact hx

/-- Vanishing of `besselKAlphaWeight` on `(-∞, 0]`. -/
@[simp, grind =]
theorem besselKAlphaWeight_of_nonpos (α ν : ℝ) {x : ℝ} (hx : x ≤ 0) :
    besselKAlphaWeight α ν x = 0 := by
  rw [besselKAlphaWeight_def, ite_eq_right]
  intro hpos
  exact absurd hpos (not_lt.mpr hx)

/-- Strict positivity `0 < besselKAlphaWeight α ν x` for `0 < x`. -/
theorem besselKAlphaWeight_pos (α ν : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < besselKAlphaWeight α ν x := by
  rw [besselKAlphaWeight_of_pos α ν hx]
  exact mul_pos (rpow_pos_of_pos hx α) (macdonaldWeight_pos ν hx)

/-- Nonnegativity `0 ≤ besselKAlphaWeight α ν x` for all `α, ν, x : ℝ`. -/
theorem besselKAlphaWeight_nonneg (α ν x : ℝ) : 0 ≤ besselKAlphaWeight α ν x := by
  rcases lt_or_ge 0 x with hx | hx
  · exact (besselKAlphaWeight_pos α ν hx).le
  · rw [besselKAlphaWeight_of_nonpos α ν hx]

/-- Continuity of `besselKAlphaWeight α ν` on `(0, ∞)`. -/
theorem continuousOn_besselKAlphaWeight (α ν : ℝ) :
    ContinuousOn (besselKAlphaWeight α ν) (Ioi 0) := by
  have hpow : ContinuousOn (fun x : ℝ ↦ x ^ α) (Ioi 0) :=
    continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne'
  exact (hpow.mul (continuousOn_macdonaldWeight ν)).congr fun x (hx : 0 < x) ↦
    besselKAlphaWeight_of_pos α ν hx

/-- Borel measurability of `besselKAlphaWeight α ν` on `ℝ`. -/
@[fun_prop]
theorem measurable_besselKAlphaWeight (α ν : ℝ) : Measurable (besselKAlphaWeight α ν) := by
  have hp : Measurable ((Ioi (0 : ℝ)).piecewise (besselKAlphaWeight α ν) 0) :=
    (continuousOn_besselKAlphaWeight α ν).measurable_piecewise continuousOn_const measurableSet_Ioi
  have heq : (Ioi (0 : ℝ)).piecewise (besselKAlphaWeight α ν) 0 = besselKAlphaWeight α ν := by
    ext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp [Set.piecewise_eq_of_mem _ _ _ hx]
    · simp [Set.piecewise_eq_of_notMem _ _ _ hx, besselKAlphaWeight_of_nonpos α ν (not_lt.mp hx)]
  exact heq ▸ hp

/-- Integrability of `x ↦ x ^ s * besselKAlphaWeight α ν x` on `(0, ∞)` whenever `-1 < s + α` and
`-1 < s + α + ν`. -/
theorem integrableOn_rpow_mul_besselKAlphaWeight {α ν s : ℝ} (hsα : -1 < s + α)
    (hsαν : -1 < s + α + ν) :
    IntegrableOn (fun x : ℝ ↦ x ^ s * besselKAlphaWeight α ν x) (Ioi 0) := by
  refine (integrableOn_rpow_mul_macdonaldWeight hsα hsαν).congr_fun ?_ measurableSet_Ioi
  intro x (hx : 0 < x)
  dsimp only
  rw [besselKAlphaWeight_of_pos α ν hx, ← mul_assoc, ← rpow_add hx]

/-- Mellin transform of `besselKAlphaWeight`: for `-1 < s + α` and `-1 < s + α + ν`,
`∫ x in Ioi 0, x ^ s * besselKAlphaWeight α ν x = Gamma (s + α + ν + 1) * Gamma (s + α + 1)`. -/
theorem integral_rpow_mul_besselKAlphaWeight {α ν s : ℝ} (hsα : -1 < s + α)
    (hsαν : -1 < s + α + ν) :
    ∫ x in Ioi (0 : ℝ), x ^ s * besselKAlphaWeight α ν x =
      Gamma (s + α + ν + 1) * Gamma (s + α + 1) := by
  have hcongr : (∫ x in Ioi (0 : ℝ), x ^ s * besselKAlphaWeight α ν x) =
      ∫ x in Ioi (0 : ℝ), x ^ (s + α) * macdonaldWeight ν x :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [besselKAlphaWeight_of_pos α ν hx, ← mul_assoc, ← rpow_add hx]
  rw [hcongr, integral_rpow_mul_macdonaldWeight hsα hsαν]

/-! ### Section 4: Weighted measures `x^α (ρ_ν, ρ_{ν+1})` and finite moments -/

/-- Borel measure on `ℝ` with density `besselKAlphaWeight α ν` on `(0, ∞)`. -/
@[pp_nodot]
def besselKMeasure (α ν : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (besselKAlphaWeight α ν x)

/-- Definitional unfolding of `besselKMeasure`. -/
theorem besselKMeasure_def (α ν : ℝ) :
    besselKMeasure α ν =
      volume.withDensity fun x ↦ ENNReal.ofReal (besselKAlphaWeight α ν x) := by
  rfl

/-- `besselKMeasure α ν` is sigma-finite for all real `α, ν`. -/
instance instSigmaFiniteBesselKMeasure (α ν : ℝ) : SigmaFinite (besselKMeasure α ν) := by
  rw [besselKMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- `besselKMeasure α ν` has null singletons for all real `α, ν`. -/
instance instNullSingletonClassBesselKMeasure (α ν : ℝ) :
    NullSingletonClass (besselKMeasure α ν) := by
  rw [besselKMeasure_def]
  infer_instance

/-- The two-measure system `![besselKMeasure α ν, besselKMeasure α (ν + 1)]` associated with the
weights `x^α (ρ_ν, ρ_{ν+1})`. -/
@[pp_nodot]
def besselKPair (α ν : ℝ) : Fin 2 → Measure ℝ :=
  ![besselKMeasure α ν, besselKMeasure α (ν + 1)]

/-- Definitional unfolding of `besselKPair`. -/
theorem besselKPair_def (α ν : ℝ) :
    besselKPair α ν = ![besselKMeasure α ν, besselKMeasure α (ν + 1)] := by
  rfl

/-- Coordinate evaluation of `besselKPair`. -/
@[simp, grind =]
theorem besselKPair_apply (α ν : ℝ) (j : Fin 2) :
    besselKPair α ν j = besselKMeasure α (ν + (j : ℕ)) := by
  fin_cases j <;> simp [besselKPair_def]

/-- Integrability against `besselKMeasure α ν` is equivalent to Lebesgue integrability on `(0, ∞)`
against `besselKAlphaWeight α ν`. -/
theorem integrable_besselKMeasure_iff_integrableOn_Ioi (α ν : ℝ) (f : ℝ → ℝ) :
    Integrable f (besselKMeasure α ν) ↔
      IntegrableOn (fun x : ℝ ↦ f x * besselKAlphaWeight α ν x) (Ioi 0) := by
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (besselKAlphaWeight α ν x)) volume :=
    (measurable_besselKAlphaWeight α ν).aemeasurable.ennreal_ofReal
  have htop : ∀ᵐ x ∂volume, ENNReal.ofReal (besselKAlphaWeight α ν x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [besselKMeasure_def, integrable_withDensity_iff_integrable_smul₀' hm htop]
  have heq : (fun x : ℝ ↦ (ENNReal.ofReal (besselKAlphaWeight α ν x)).toReal • f x) =
      fun x : ℝ ↦ f x * besselKAlphaWeight α ν x := by
    ext x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (besselKAlphaWeight_nonneg α ν x), mul_comm]
  rw [heq]
  have hiic : IntegrableOn (fun x : ℝ ↦ f x * besselKAlphaWeight α ν x) (Iic 0) := by
    refine integrableOn_zero.congr_fun (fun x (hx : x ≤ 0) ↦ ?_) measurableSet_Iic
    rw [besselKAlphaWeight_of_nonpos α ν hx, mul_zero]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hiic, h⟩⟩

/-- Integral bridge: `∫ x in Ioi 0, f x * besselKAlphaWeight α ν x = ∫ x, f x ∂besselKMeasure α ν`
for every `f : ℝ → ℝ`. -/
theorem integral_eval_mul_besselKAlphaWeight_eq_integral_besselKMeasure
    (α ν : ℝ) (f : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), f x * besselKAlphaWeight α ν x =
      ∫ x, f x ∂besselKMeasure α ν := by
  have hcompl : ∀ x ∉ Ioi (0 : ℝ), f x * besselKAlphaWeight α ν x = 0 := by
    intro x hx
    rw [besselKAlphaWeight_of_nonpos α ν (not_lt.mp (by simpa using hx)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, besselKMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀
      (measurable_besselKAlphaWeight α ν).aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (besselKAlphaWeight_nonneg α ν x), mul_comm]

/-- `besselKMeasure α ν` has finite moments of all orders whenever `-1 < α` and `-1 < α + ν`. -/
theorem hasFiniteMoments_besselKMeasure {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) :
    HasFiniteMoments (besselKMeasure α ν) := by
  rw [hasFiniteMoments_iff]
  intro k
  rw [integrable_besselKMeasure_iff_integrableOn_Ioi]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkα : -1 < (k : ℝ) + α := by linarith
  have hkαν : -1 < (k : ℝ) + α + ν := by linarith
  refine (integrableOn_rpow_mul_besselKAlphaWeight hkα hkαν).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast]

/-- Both measures of `besselKPair α ν` have finite moments whenever `-1 < α` and `-1 < α + ν`. -/
theorem hasFiniteMoments_besselKPair {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (j : Fin 2) :
    HasFiniteMoments (besselKPair α ν j) := by
  rw [besselKPair_apply]
  have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  exact hasFiniteMoments_besselKMeasure hα (by linarith)

/-- Exact `k`-th moment of `besselKMeasure α ν`: for `-1 < α` and `-1 < α + ν`,
`∫ x, x ^ k ∂besselKMeasure α ν = Real.Gamma (k + α + ν + 1) * Real.Gamma (k + α + 1)`. -/
theorem integral_pow_besselKMeasure {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂besselKMeasure α ν =
      Real.Gamma ((k : ℝ) + α + ν + 1) * Real.Gamma ((k : ℝ) + α + 1) := by
  rw [← integral_eval_mul_besselKAlphaWeight_eq_integral_besselKMeasure]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkα : -1 < (k : ℝ) + α := by linarith
  have hkαν : -1 < (k : ℝ) + α + ν := by linarith
  have hcongr : (∫ x in Ioi (0 : ℝ), x ^ k * besselKAlphaWeight α ν x) =
      ∫ x in Ioi (0 : ℝ), x ^ (k : ℝ) * besselKAlphaWeight α ν x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_natCast]
  rw [hcongr, integral_rpow_mul_besselKAlphaWeight hkα hkαν]

/-! ### Section 5: Derivatives and vector Pearson equation -/

private lemma hasDerivAt_besselK_sub (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (besselK ν) (ν / z * besselK ν z - besselK (ν + 1) z) z :=
  (hasDerivAt_besselK ν hz).congr_deriv
    (by linear_combination (besselK_add_one_sub_besselK_sub_one ν hz) / 2)

private lemma hasDerivAt_besselK_neg_sub (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (besselK ν) (-(ν / z * besselK ν z) - besselK (ν - 1) z) z :=
  (hasDerivAt_besselK ν hz).congr_deriv
    (by linear_combination -(besselK_add_one_sub_besselK_sub_one ν hz) / 2)

private lemma hasDerivAt_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ 2 * √t) (1 / √x) x := by
  refine ((hasDerivAt_sqrt hx.ne').const_mul 2).congr_deriv ?_
  have hsq : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
  field_simp [hsq]

private lemma macdonaldWeight_eventuallyEq_Ioi (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    macdonaldWeight ν =ᶠ[𝓝 x] fun t : ℝ ↦ 2 * t ^ (ν / 2) * besselK ν (2 * √t) := by
  filter_upwards [eventually_gt_nhds hx] with t ht
  exact macdonaldWeight_of_pos ν ht

/-- Derivative of the Macdonald weight `ρ_ν` on `(0, ∞)`:
`HasDerivAt (macdonaldWeight ν) (ν / x * macdonaldWeight ν x - macdonaldWeight (ν + 1) x / x) x`.
-/
theorem hasDerivAt_macdonaldWeight (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (macdonaldWeight ν)
      (ν / x * macdonaldWeight ν x - macdonaldWeight (ν + 1) x / x) x := by
  have hz : 0 < 2 * √x := by positivity
  have hpow : HasDerivAt (fun t : ℝ ↦ 2 * t ^ (ν / 2)) (2 * (ν / 2 * x ^ (ν / 2 - 1))) x := by
    simpa [mul_one] using ((hasDerivAt_id' x).rpow_const (Or.inl hx.ne')).const_mul 2
  have hk : HasDerivAt (fun t : ℝ ↦ besselK ν (2 * √t))
      ((ν / (2 * √x) * besselK ν (2 * √x) - besselK (ν + 1) (2 * √x)) * (1 / √x)) x :=
    (hasDerivAt_besselK_sub ν hz).comp x (hasDerivAt_two_mul_sqrt hx)
  refine ((hpow.mul hk).congr_of_eventuallyEq (macdonaldWeight_eventuallyEq_Ioi ν hx)).congr_deriv
    ?_
  rw [macdonaldWeight_of_pos ν hx, macdonaldWeight_of_pos (ν + 1) hx]
  have hsub1 : x ^ (ν / 2 - 1) = x ^ (ν / 2) / x := rpow_sub_one hx.ne' (ν / 2)
  have hadd1 : x ^ ((ν + 1) / 2) = x ^ (ν / 2) * √x := by
    rw [show (ν + 1) / 2 = ν / 2 + 1 / 2 by ring, rpow_add hx, ← sqrt_eq_rpow]
  have hsq : √x ^ 2 = x := sq_sqrt hx.le
  rw [hsub1, hadd1]
  have hsq_ne : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
  field_simp [hx.ne', hsq_ne]
  rw [hsq]
  ring

/-- Derivative of `ρ_{ν+1}` on `(0, ∞)`: `ρ_{ν+1}'(x) = -ρ_ν(x)`. -/
theorem hasDerivAt_macdonaldWeight_add_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (macdonaldWeight (ν + 1)) (-macdonaldWeight ν x) x := by
  have hz : 0 < 2 * √x := by positivity
  have hpow : HasDerivAt (fun t : ℝ ↦ 2 * t ^ ((ν + 1) / 2))
      (2 * ((ν + 1) / 2 * x ^ ((ν + 1) / 2 - 1))) x := by
    simpa [mul_one] using ((hasDerivAt_id' x).rpow_const (Or.inl hx.ne')).const_mul 2
  have hk : HasDerivAt (fun t : ℝ ↦ besselK (ν + 1) (2 * √t))
      ((-((ν + 1) / (2 * √x) * besselK (ν + 1) (2 * √x)) - besselK ν (2 * √x)) *
        (1 / √x)) x := by
    have hcomp := (hasDerivAt_besselK_neg_sub (ν + 1) hz).comp x (hasDerivAt_two_mul_sqrt hx)
    refine hcomp.congr_deriv ?_
    rw [add_sub_cancel_right]
  refine ((hpow.mul hk).congr_of_eventuallyEq
    (macdonaldWeight_eventuallyEq_Ioi (ν + 1) hx)).congr_deriv ?_
  rw [macdonaldWeight_of_pos ν hx]
  have hsub1 : x ^ ((ν + 1) / 2 - 1) = x ^ ((ν + 1) / 2) / x := rpow_sub_one hx.ne' ((ν + 1) / 2)
  have hadd1 : x ^ ((ν + 1) / 2) = x ^ (ν / 2) * √x := by
    rw [show (ν + 1) / 2 = ν / 2 + 1 / 2 by ring, rpow_add hx, ← sqrt_eq_rpow]
  have hsq : √x ^ 2 = x := sq_sqrt hx.le
  rw [hsub1, hadd1]
  have hsq_ne : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
  field_simp [hx.ne', hsq_ne]
  rw [hsq]
  ring

private lemma mul_besselKAlphaWeight_eventuallyEq_Ioi (α ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (fun t : ℝ ↦ t * besselKAlphaWeight α ν t) =ᶠ[𝓝 x]
      fun t : ℝ ↦ t ^ (α + 1) * macdonaldWeight ν t := by
  filter_upwards [eventually_gt_nhds hx] with t ht
  rw [besselKAlphaWeight_of_pos α ν ht, ← mul_assoc, mul_comm t (t ^ α), ← rpow_add_one ht.ne']

private lemma hasDerivAt_rpow_add_one (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ (α + 1)) ((α + 1) * x ^ α) x := by
  simpa [add_sub_cancel_right, mul_one] using
    (hasDerivAt_id' x).rpow_const (p := α + 1) (Or.inl hx.ne')

/-- First component of the vector Pearson equation on `(0, ∞)`:
`(t * w_1(t))'(x) = (α + ν + 1) * w_1(x) - w_2(x)`. -/
theorem hasDerivAt_mul_besselKAlphaWeight_fst (α ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * besselKAlphaWeight α ν t)
      ((α + ν + 1) * besselKAlphaWeight α ν x - besselKAlphaWeight α (ν + 1) x) x := by
  refine (((hasDerivAt_rpow_add_one α hx).mul
    (hasDerivAt_macdonaldWeight ν hx)).congr_of_eventuallyEq
      (mul_besselKAlphaWeight_eventuallyEq_Ioi α ν hx)).congr_deriv ?_
  rw [besselKAlphaWeight_of_pos α ν hx, besselKAlphaWeight_of_pos α (ν + 1) hx,
    rpow_add_one hx.ne']
  field_simp [hx.ne']
  ring

/-- Second component of the vector Pearson equation on `(0, ∞)`:
`(t * w_2(t))'(x) = -x * w_1(x) + (α + 1) * w_2(x)`. -/
theorem hasDerivAt_mul_besselKAlphaWeight_snd (α ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * besselKAlphaWeight α (ν + 1) t)
      (-x * besselKAlphaWeight α ν x + (α + 1) * besselKAlphaWeight α (ν + 1) x) x := by
  refine (((hasDerivAt_rpow_add_one α hx).mul
    (hasDerivAt_macdonaldWeight_add_one ν hx)).congr_of_eventuallyEq
      (mul_besselKAlphaWeight_eventuallyEq_Ioi α (ν + 1) hx)).congr_deriv ?_
  rw [besselKAlphaWeight_of_pos α ν hx, besselKAlphaWeight_of_pos α (ν + 1) hx,
    rpow_add_one hx.ne']
  ring

/-! ### Section 6: Boundary limits at `+∞` and `0⁺` -/

/-- Super-polynomial decay at `+∞`: for all `α, ν, p : ℝ`,
`x ^ p * besselKAlphaWeight α ν x → 0` as `x → ∞`. -/
theorem tendsto_rpow_mul_besselKAlphaWeight_atTop (α ν p : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ p * besselKAlphaWeight α ν x) atTop (𝓝 0) := by
  set C : ℝ := 2 * √Real.pi * exp (ν ^ 2 / 4)
  have hsqrt : Tendsto sqrt atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦ (sqrt_eq_rpow x).symm)
  have hlim : Tendsto (fun x : ℝ ↦ C * ((√x) ^ (2 * (p + α + ν / 2)) * exp (-2 * √x)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * (p + α + ν / 2)) 2 two_pos).comp
        hsqrt).const_mul C
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (rpow_nonneg hx.le p) (besselKAlphaWeight_nonneg α ν x)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x (hx : 1 ≤ x)
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hsq1 : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
    have hk := besselK_le_sqrt_two_mul_pi_div_mul_exp ν (show 0 < 2 * √x by positivity)
    have hrad : √(2 * Real.pi / (2 * √x)) ≤ √Real.pi := by
      refine sqrt_le_sqrt ?_
      rw [show 2 * Real.pi / (2 * √x) = Real.pi / √x by ring]
      exact div_le_self Real.pi_pos.le hsq1
    have hexp_le : exp (-(2 * √x) + ν ^ 2 / (2 * (2 * √x))) ≤
        exp (ν ^ 2 / 4) * exp (-2 * √x) := by
      rw [← exp_add]
      refine exp_le_exp.mpr ?_
      have hdiv : ν ^ 2 / (2 * (2 * √x)) ≤ ν ^ 2 / 4 := by
        rw [show 2 * (2 * √x) = 4 * √x by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg ν) four_pos (by linarith)
      linarith
    have hk_bound : besselK ν (2 * √x) ≤ √Real.pi * exp (ν ^ 2 / 4) * exp (-2 * √x) := by
      calc besselK ν (2 * √x)
          ≤ √(2 * Real.pi / (2 * √x)) * exp (-(2 * √x) + ν ^ 2 / (2 * (2 * √x))) := hk
        _ ≤ √Real.pi * (exp (ν ^ 2 / 4) * exp (-2 * √x)) :=
            mul_le_mul hrad hexp_le (exp_pos _).le (sqrt_nonneg _)
        _ = √Real.pi * exp (ν ^ 2 / 4) * exp (-2 * √x) := by ring
    have hpow_eq : x ^ (p + α + ν / 2) = (√x) ^ (2 * (p + α + ν / 2)) := by
      rw [sqrt_eq_rpow, ← rpow_mul hx0.le]
      congr 1
      ring
    rw [besselKAlphaWeight_of_pos α ν hx0, macdonaldWeight_of_pos ν hx0]
    have hcollect : x ^ p * (x ^ α * (2 * x ^ (ν / 2) * besselK ν (2 * √x))) =
        2 * x ^ (p + α + ν / 2) * besselK ν (2 * √x) := by
      have hr : x ^ p * x ^ α * x ^ (ν / 2) = x ^ (p + α + ν / 2) := by
        rw [← rpow_add hx0, ← rpow_add hx0]
      linear_combination 2 * besselK ν (2 * √x) * hr
    rw [hcollect, hpow_eq]
    calc 2 * (√x) ^ (2 * (p + α + ν / 2)) * besselK ν (2 * √x)
        ≤ 2 * (√x) ^ (2 * (p + α + ν / 2)) * (√Real.pi * exp (ν ^ 2 / 4) * exp (-2 * √x)) :=
          mul_le_mul_of_nonneg_left hk_bound (by positivity)
      _ = C * ((√x) ^ (2 * (p + α + ν / 2)) * exp (-2 * √x)) := by
          dsimp [C]
          ring

/-- Natural-power decay at `+∞`: for all `α, ν : ℝ` and `k : ℕ`,
`x ^ k * besselKAlphaWeight α ν x → 0` as `x → ∞`. -/
theorem tendsto_pow_mul_besselKAlphaWeight_atTop (α ν : ℝ) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * besselKAlphaWeight α ν x) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_besselKAlphaWeight_atTop α ν k).congr' ?_
  filter_upwards with x
  rw [rpow_natCast]

/-- Small-argument limit of the Macdonald weight for `0 < ν`: `macdonaldWeight ν x → Γ ν` as
`x → 0⁺`. -/
theorem tendsto_macdonaldWeight_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (macdonaldWeight ν) (𝓝[>] 0) (𝓝 (Gamma ν)) := by
  have hsqrt : Tendsto (fun x : ℝ ↦ 2 * √x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun x : ℝ ↦ 2 * √x := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      change 0 < 2 * √x
      positivity
  have hcomp := ((tendsto_rpow_mul_besselK_nhdsGT_zero hν).comp hsqrt).const_mul ((2 : ℝ) ^ (1 - ν))
  have hlim : (2 : ℝ) ^ (1 - ν) * ((2 : ℝ) ^ (ν - 1) * Gamma ν) = Gamma ν := by
    have h2 : (2 : ℝ) ^ (1 - ν) * (2 : ℝ) ^ (ν - 1) = 1 := by
      rw [← rpow_add two_pos, show (1 - ν) + (ν - 1) = 0 by ring, rpow_zero]
    rw [← mul_assoc, h2, one_mul]
  rw [hlim] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp only [Function.comp_apply]
  rw [macdonaldWeight_of_pos ν hx]
  have hpow : (2 : ℝ) ^ (1 - ν) * (2 * √x) ^ ν = 2 * x ^ (ν / 2) := by
    rw [mul_rpow zero_le_two (sqrt_nonneg x), sqrt_eq_rpow, ← rpow_mul hx.le,
      ← mul_assoc, ← rpow_add two_pos, show (1 - ν) + ν = 1 by ring, rpow_one]
    congr 2
    ring
  rw [← mul_assoc, hpow]

private lemma tendsto_rpow_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun x : ℝ ↦ x ^ q) (𝓝[>] 0) (𝓝 0) := by
  have hcont := (continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto
  rw [zero_rpow hq.ne'] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

/-- Small-argument vanishing at `0⁺`: for `0 < p + α` and `0 ≤ ν`,
`x ^ p * besselKAlphaWeight α ν x → 0` as `x → 0⁺`. -/
theorem tendsto_rpow_mul_besselKAlphaWeight_nhdsGT_zero {α ν p : ℝ} (hpα : 0 < p + α)
    (hν : 0 ≤ ν) :
    Tendsto (fun x : ℝ ↦ x ^ p * besselKAlphaWeight α ν x) (𝓝[>] 0) (𝓝 0) := by
  rcases hν.lt_or_eq with hν_pos | rfl
  · have hlim := (tendsto_rpow_nhdsGT_zero hpα).mul (tendsto_macdonaldWeight_nhdsGT_zero hν_pos)
    rw [zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [besselKAlphaWeight_of_pos α ν hx, ← mul_assoc, ← rpow_add hx]
  · have hlog : Tendsto (fun x : ℝ ↦ -(log x * x ^ (p + α)) + 2 * exp (-1) * x ^ (p + α))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero hpα).neg.add
        ((tendsto_rpow_nhdsGT_zero hpα).const_mul (2 * exp (-1)))
    refine squeeze_zero' ?_ ?_ hlog
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_nonneg (rpow_nonneg hx.le p) (besselKAlphaWeight_nonneg α 0 x)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hx0 : 0 < x := hx.1
      have hx1 : x ≤ 1 := hx.2.le
      have h2sq_pos : 0 < 2 * √x := by positivity
      have h2sq : 2 * √x ≤ 2 := by
        have : √x ≤ 1 := by simpa using sqrt_le_sqrt hx1
        linarith
      have hk := besselK_zero_le_log_two_div_add_exp_neg_one h2sq_pos h2sq
      have hlog_eq : log (2 / (2 * √x)) = -(1 / 2 : ℝ) * log x := by
        rw [show 2 / (2 * √x) = (√x)⁻¹ by field_simp [(sqrt_pos.mpr hx0).ne'],
          log_inv, sqrt_eq_rpow, log_rpow hx0]
        ring
      rw [besselKAlphaWeight_of_pos α 0 hx0, macdonaldWeight_of_pos 0 hx0, zero_div, rpow_zero,
        mul_one, ← mul_assoc, ← rpow_add hx0]
      rw [hlog_eq] at hk
      calc x ^ (p + α) * (2 * besselK 0 (2 * √x))
          ≤ x ^ (p + α) * (2 * (-(1 / 2 : ℝ) * log x + exp (-1))) := by
            gcongr
        _ = -(log x * x ^ (p + α)) + 2 * exp (-1) * x ^ (p + α) := by ring

/-- Natural-power small-argument vanishing at `0⁺`: for `1 ≤ k`, `-1 < α`, and `0 ≤ ν`,
`x ^ k * besselKAlphaWeight α ν x → 0` as `x → 0⁺`. -/
theorem tendsto_pow_mul_besselKAlphaWeight_nhdsGT_zero {α ν : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hα : -1 < α) (hν : 0 ≤ ν) :
    Tendsto (fun x : ℝ ↦ x ^ k * besselKAlphaWeight α ν x) (𝓝[>] 0) (𝓝 0) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpα : 0 < (k : ℝ) + α := by linarith
  refine (tendsto_rpow_mul_besselKAlphaWeight_nhdsGT_zero hpα hν).congr' ?_
  filter_upwards with x
  rw [rpow_natCast]

end Papers.arxiv_2309_11864

end
