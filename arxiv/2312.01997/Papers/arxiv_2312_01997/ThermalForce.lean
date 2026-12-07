module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Bórquez, Byron Droguett, "Casimir
   effect of a rough membrane in 2+1 Horava-Lifshitz theory", arXiv:2312.01997 (v2),
   https://arxiv.org/abs/2312.01997, DOI: https://doi.org/10.1140/epjc/s10052-024-12420-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01997.Defs
public import Papers.arxiv_2312_01997.FiniteTemperature

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Periodic Cosine Thermal Casimir Force and Temperature Growth

Formalization of the finite-temperature Casimir force results for a periodic cosine rough
membrane `h(x) = ε cos(α x + θ)` (Eq. 3.10 and Fig. 2(a)–(b), `main.tex:648–654`) of
Bórquez and Droguett, *Casimir effect of a rough membrane in 2+1 Hořava–Lifshitz theory*:
- Unconditional positivity and strict negative `a`-derivative of the effective periodic-cosine
  parameter `r₁^{cos}(a, ε) = π² (1/a² + (3/2) ε²/a⁴)`
  (`periodicCosRoughParamR1_pos`, `hasDerivAt_periodicCosRoughParamR1`).
- Unconditional attractiveness of the thermal Casimir force for all `z > 0`
  (`neg_deriv_casimirEnergyThermalCorrection_cos_neg`) and of the total Casimir force for every
  positive even scaling factor `z = 2k` (`neg_deriv_casimirEnergyThermal_cos_even_neg`).
- Strict increase of the thermal Casimir force magnitude with temperature `T = 1 / ξ`
  (`abs_neg_deriv_casimirEnergyThermalCorrection_cos_strictAnti_xi`) and strict enhancement over
  the zero-temperature force magnitude whenever `-∂_a E₀(a) ≤ 0`
  (`abs_total_force_gt_zeroT_of_attractive`).

All declarations live in `namespace Papers.arxiv_2312_01997` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section
public section

namespace Papers.arxiv_2312_01997

open Filter

/-- Unconditional positivity of the effective periodic-cosine parameter
`r₁^{cos}(a, ε) = π² (1/a² + (3/2) ε²/a⁴)` for all `a > 0` and all `ε : ℝ`. -/
theorem periodicCosRoughParamR1_pos {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    0 < Real.pi ^ 2 * (1 / a ^ 2 + (3 / 2) * ε ^ 2 / a ^ 4) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Exact negative `a`-derivative of `a' ↦ π² (1/a'² + (3/2) ε²/a'⁴)` for all `a > 0` and
all `ε : ℝ`. -/
theorem hasDerivAt_periodicCosRoughParamR1 {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    HasDerivAt (fun a' : ℝ ↦ Real.pi ^ 2 * (1 / a' ^ 2 + (3 / 2) * ε ^ 2 / a' ^ 4))
      (-2 * Real.pi ^ 2 * (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5)) a := by
  have hd_term : ∀ (c : ℝ) (k : ℕ), 0 < k →
      HasDerivAt (fun x : ℝ ↦ c / x ^ k) (-((k : ℝ) * c) / a ^ (k + 1)) a := fun c k hk ↦ by
    have h1 := (((hasDerivAt_id a).pow k).inv (pow_ne_zero k ha.ne')).const_mul c
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simp [div_eq_mul_inv])).congr_deriv ?_
    simp only [Pi.pow_apply, id_eq, mul_one]
    have hpow : (a ^ k) ^ 2 = a ^ (k - 1) * a ^ (k + 1) := by
      rw [← pow_add, show k - 1 + (k + 1) = k + k by omega, pow_add, sq]
    rw [hpow]; field_simp [ha.ne']
  refine (((hd_term 1 2 (by omega)).add (hd_term ((3 / 2) * ε ^ 2) 4 (by omega))).const_mul
    (Real.pi ^ 2)).congr_deriv ?_
  field_simp; ring

private lemma periodicCosRoughParamR1_deriv_neg {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    -2 * Real.pi ^ 2 * (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5) < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
    (by positivity)

/-- Unconditional attractiveness of the thermal Casimir force contribution for the periodic
cosine membrane `h(x) = ε cos(α x + θ)` (Eq. 3.10, `main.tex:648`) for all `z > 0` and all
amplitudes `ε : ℝ`. -/
theorem neg_deriv_casimirEnergyThermalCorrection_cos_neg {ξ l r₂ z a : ℝ} (ε : ℝ)
    (hξ : 0 < ξ) (hl : 0 < l) (hr₂ : 0 < r₂) (hz : 0 < z) (ha : 0 < a) :
    -deriv (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ l
        (Real.pi ^ 2 * (1 / a' ^ 2 + (3 / 2) * ε ^ 2 / a' ^ 4)) r₂ z) a < 0 :=
  neg_deriv_casimirEnergyThermalCorrection_neg hξ hl (periodicCosRoughParamR1_pos ha ε) hr₂ hz
    (hasDerivAt_periodicCosRoughParamR1 ha ε) (periodicCosRoughParamR1_deriv_neg ha ε)

/-- Unconditional attractiveness of the total finite-temperature Casimir force for the
periodic cosine membrane at every positive even scaling factor `z = 2k` (`1 ≤ k`, Fig. 2(a),
`main.tex:652–653`). -/
theorem neg_deriv_casimirEnergyThermal_cos_even_neg {ξ l r₂ a : ℝ} (ε : ℝ) {k : ℕ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₂ : 0 < r₂) (ha : 0 < a) (hk : 1 ≤ k) :
    -deriv (fun a' : ℝ ↦ casimirEnergyThermal ξ l
        (Real.pi ^ 2 * (1 / a' ^ 2 + (3 / 2) * ε ^ 2 / a' ^ 4)) r₂ (2 * (k : ℝ))) a < 0 :=
  neg_deriv_casimirEnergyThermal_even_neg hξ hl (periodicCosRoughParamR1_pos ha ε) hr₂ hk
    (hasDerivAt_periodicCosRoughParamR1 ha ε) (periodicCosRoughParamR1_deriv_neg ha ε)

/-- Unconditional strict growth of the thermal Casimir force magnitude with temperature
`T = 1 / ξ` (`0 < ξ₁ < ξ₂`) for the periodic cosine membrane for all `z > 0` and `ε : ℝ`
(Fig. 2(b), `main.tex:654`). -/
theorem abs_neg_deriv_casimirEnergyThermalCorrection_cos_strictAnti_xi
    {ξ₁ ξ₂ l r₂ z a : ℝ} (ε : ℝ)
    (hξ₁ : 0 < ξ₁) (hξ : ξ₁ < ξ₂) (hl : 0 < l) (hr₂ : 0 < r₂) (hz : 0 < z) (ha : 0 < a) :
    |-deriv (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ₂ l
        (Real.pi ^ 2 * (1 / a' ^ 2 + (3 / 2) * ε ^ 2 / a' ^ 4)) r₂ z) a| <
      |-deriv (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ₁ l
        (Real.pi ^ 2 * (1 / a' ^ 2 + (3 / 2) * ε ^ 2 / a' ^ 4)) r₂ z) a| :=
  abs_neg_deriv_casimirEnergyThermalCorrection_strictAnti_xi hξ₁ hξ hl
    (periodicCosRoughParamR1_pos ha ε) hr₂ hz (hasDerivAt_periodicCosRoughParamR1 ha ε)
    (periodicCosRoughParamR1_deriv_neg ha ε)

/-- Whenever the zero-temperature Casimir force `-∂_a E₀(a) ≤ 0` (e.g., at `z = 1`, Fig. 2(a),
`main.tex:651`), adding the finite-temperature thermal contribution strictly increases the
magnitude of the total Casimir force. -/
theorem abs_total_force_gt_zeroT_of_attractive {E₀ Eth : ℝ → ℝ} {a dE₀ dEth : ℝ}
    (hE₀ : HasDerivAt E₀ dE₀ a) (hEth : HasDerivAt Eth dEth a)
    (hF₀ : -dE₀ ≤ 0) (hFth : -dEth < 0) :
    |-deriv E₀ a| < |-deriv (fun a' ↦ E₀ a' + Eth a') a| := by
  have hadd : deriv (fun a' ↦ E₀ a' + Eth a') a = dE₀ + dEth := (hE₀.add hEth).deriv
  rw [hE₀.deriv, hadd, abs_of_nonpos hF₀, abs_of_neg (by linarith)]
  linarith

end Papers.arxiv_2312_01997
