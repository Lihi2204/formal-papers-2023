module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Hyeong Lee, "Chemical Integration of
   ODEs using Idealized Abstract Solutions", arXiv:2301.09987 (v1),
   https://arxiv.org/abs/2301.09987v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09987.KineticTransformations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Polynomialization Models, VKBL Circadian Network, and Cubic Bimolecularizations

Formalizes Appendix A (equilibrium constant and VKBL circadian network), Chapter 4 (`chapter5.tex`)
& Appendix D (`appendix3.tex`; `Model 1`--`Model 3`, Nonexistent Equilibrium Catastrophe,
initial-data contamination, Formulations 1--2, and 1D kineticness), and Chapter 5 (`chapter6.tex`;
linear decay kineticizations and cubic Taylor bimolecularizations) of Su Hyeong Lee, *Chemical
Integration of ODEs using Idealized Abstract Solutions* (`arXiv:2301.09987v1`).

## Source correspondence

- `appendix1.tex` (9--82; , ,
  , ):
  `reversibleTwoReactionNetwork`, `reversible_equilibriumConstant_iff`, `vkblNetwork`,
  `vkblStandardRates`, `massActionDrift_vkblNetwork`, `vkbl_printedDrift_counterexample`.
- `chapter5.tex` (5--42, 134--154, 275--285) & `appendix3.tex` (19--25; ,
  , , ,
  , , ,
  , ): `model1Drift`, `model1Equilibrium_enclosure_and_sign`,
  `model2PolyField`, `model2_nec_trajectory_identity`, `model2_steadyState_iff`,
  `model2Formulations_properties`, `isKineticPolyField_oneDimPolyField_iff`,
  `existsUnique_model3Equilibrium`.
- `chapter6.tex` (5--49, 136--191; , , ,
  , , , ,
  , , ,
  , ): `linearDecayKowalski_properties`,
  `linearDecayQsst_properties`, `linearDecay_printedQsst_counterexample`, `linearDecay_qsst_repair`,
  `taylorCubicCanonical_properties`, `taylorCubicTrimolecular_properties`,
  `taylorCubicBimolecular_properties`, `taylorCubicBimolecular_invariant_manifolds`,
  `taylorCubicQssa_network_properties`, `taylorCubicQssa_slowDrift`.

## Formalization Notes

1. **Appendix A, `(A.4)` (, `appendix1.tex` 76--80,
   `arXiv:2301.09987v1`)**: `r₁₃ : X₆ →[k₁₃] ∅` gives `-k₁₃ x₆` in `ẋ₆` and `r₁₆ : X₉ →[k₁₆] X₈`
   gives `+k₁₆ x₉` in `ẋ₈` and `-k₁₆ x₉` in `ẋ₉`. Equation `(A.4)` swaps `k₁₃` and `k₁₆`, agreeing
   at `(A.3)` (`k₁₃ = k₁₆ = 1`, `vkbl_drift_eq_printed_standard`) and differing when `k₁₃ ≠ k₁₆`
   (`vkbl_printedDrift_counterexample`, `massActionDrift_vkblNetwork`).
2. **Chapter 5, `(5.4)` (, `chapter6.tex` 34--37, `arXiv:2301.09987v1`)**:
   `Ψ_QSST` on `ẋ₁ = -1` gives `μ ẏ₁ = ω_{x₁} - x₁ p₁(x₁) y₁`
   with equilibrium `ω_{x₁} / (x₁ p₁(x₁))` and slow drift `-1`. Equation `(5.4)` prints `1` instead
   of `ω_{x₁}` in `μ ẏ₁`, giving slow drift `-ω_{x₁}⁻¹ ≠ -1` when `ω_{x₁} ≠ 1`
   (`linearDecay_printedQsst_counterexample`, `linearDecay_qsst_repair`).
-/

public section
open Finset MvPolynomial ODE Set
namespace Papers.arxiv_2301_09987

private lemma isLeeReactionNetwork_of_data {n c r : ℕ} (cols : Fin c → Fin n → ℕ)
    (src tgt : Fin r → Fin c) (k : Fin r → ℝ) (h : (∀ u v, (∀ i, cols u i = cols v i) → u = v) ∧
      (∀ i, ∃ u, cols u i ≠ 0) ∧ (∀ j, src j ≠ tgt j) ∧ (∀ u, ∃ j, src j = u ∨ tgt j = u)) :
    IsLeeReactionNetwork ⟨Matrix.of fun i u ↦ cols u i, src, tgt, k⟩ := by
  rw [isLeeReactionNetwork_def, MassActionNetwork.hasDistinctComplexes_iff_forall]; exact h

private lemma reactionOrder_le_of_data {n c r b : ℕ} (cols : Fin c → Fin n → ℕ)
    (src tgt : Fin r → Fin c) (k : Fin r → ℝ) (h : ∀ j, (∑ i, cols (src j) i) ≤ b) (j : Fin r) :
    reactionOrder ⟨Matrix.of fun i u ↦ cols u i, src, tgt, k⟩ j ≤ b := by
  rw [reactionOrder_def]; exact h j

private lemma eq_zero_on_Icc_of_hasDerivAt_mul {a b : ℝ} {w r : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc a b)) (hr_cont : ContinuousOn r (Icc a b))
    (hw0 : w a = 0) (hw_deriv : ∀ t ∈ Ioo a b, HasDerivAt w (r t * w t) t) :
    ∀ t ∈ Icc a b, w t = 0 := by
  let E : ℝ → ℝ := fun t ↦ (w t) ^ 2
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (continuousOn_const.mul hr_cont :
    ContinuousOn (fun t ↦ 2 * r t) (Icc a b))
  have hE : ∀ t ∈ Ioo a b, HasDerivAt E ((2 * r t) * E t) t := fun t ht ↦ by
    convert (hw_deriv t ht).pow 2 using 1; dsimp only [E]; ring
  have hz := TauCeti.eq_zero_on_interval_of_deriv_le_mul (a := a) (b := b) (C := C) (E := E)
    (hw_cont.pow 2) (fun t ht ↦ (hE t ht).differentiableAt) (by simp [E, hw0])
    (fun _ _ ↦ sq_nonneg _) fun t ht ↦ (hE t ht).deriv ▸
      mul_le_mul_of_nonneg_right (hC ⟨t, Ioo_subset_Icc_self ht, rfl⟩) (sq_nonneg _)
  exact fun t ht ↦ sq_eq_zero_iff.mp (hz ht)

/-! ## 1. Appendix A: Equilibrium Constant and VKBL Circadian Network -/
section AppendixA

/-- Reversible two-reaction network. -/
def reversibleTwoReactionNetwork (ν₁₁ ν₂₁ ν₃₁ ν₄₁ ν₃₂ ν₄₂ ν₁₂ ν₂₂ : ℕ) (k₁ k₂ : ℝ) :
    MassActionNetwork (Fin 4) (Fin 4) (Fin 2) ℝ :=
  ⟨!![ν₁₁, 0, 0, ν₁₂; ν₂₁, 0, 0, ν₂₂; 0, ν₃₁, ν₃₂, 0; 0, ν₄₁, ν₄₂, 0], ![0, 2], ![1, 3], ![k₁, k₂]⟩
/-- Forward and backward mass-action reaction fluxes of `reversibleTwoReactionNetwork`. -/
theorem massActionFlux_reversibleTwoReactionNetwork (ν₁₁ ν₂₁ ν₃₁ ν₄₁ ν₃₂ ν₄₂ ν₁₂ ν₂₂ : ℕ)
    (k₁ k₂ : ℝ) (x : Fin 4 → ℝ) :
    (reversibleTwoReactionNetwork ν₁₁ ν₂₁ ν₃₁ ν₄₁ ν₃₂ ν₄₂ ν₁₂ ν₂₂ k₁ k₂).massActionFlux x 0 =
      k₁ * (x 0 ^ ν₁₁ * x 1 ^ ν₂₁) ∧
    (reversibleTwoReactionNetwork ν₁₁ ν₂₁ ν₃₁ ν₄₁ ν₃₂ ν₄₂ ν₁₂ ν₂₂ k₁ k₂).massActionFlux x 1 =
      k₂ * (x 2 ^ ν₃₂ * x 3 ^ ν₄₂) := by
  refine ⟨?_, ?_⟩ <;> simp [MassActionNetwork.massActionFlux_def,
    MassActionNetwork.complexMonomial_def, reversibleTwoReactionNetwork, Fin.prod_univ_four]
/-- Equilibrium constant equivalence. -/
theorem reversible_equilibriumConstant_iff (ν₁₁ ν₂₁ ν₃₁ ν₄₁ ν₃₂ ν₄₂ ν₁₂ ν₂₂ : ℕ)
    {k₁ k₂ : ℝ} (hk₂ : k₂ ≠ 0) {x : Fin 4 → ℝ} (hx : x 0 ^ ν₁₁ * x 1 ^ ν₂₁ ≠ 0) :
    (reversibleTwoReactionNetwork ν₁₁ ν₂₁ ν₃₁ ν₄₁ ν₃₂ ν₄₂ ν₁₂ ν₂₂ k₁ k₂).massActionFlux x 0 =
      (reversibleTwoReactionNetwork ν₁₁ ν₂₁ ν₃₁ ν₄₁ ν₃₂ ν₄₂ ν₁₂ ν₂₂ k₁ k₂).massActionFlux x 1 ↔
      k₁ / k₂ = (x 2 ^ ν₃₂ * x 3 ^ ν₄₂) / (x 0 ^ ν₁₁ * x 1 ^ ν₂₁) := by
  obtain ⟨hf₀, hf₁⟩ :=
    massActionFlux_reversibleTwoReactionNetwork ν₁₁ ν₂₁ ν₃₁ ν₄₁ ν₃₂ ν₄₂ ν₁₂ ν₂₂ k₁ k₂ x
  rw [hf₀, hf₁, div_eq_div_iff hk₂ hx]; constructor <;> intro h <;> linarith

private def vkblComplexCol : Fin 19 → Fin 9 → ℕ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 1, 0, 0, 0],
    ![1, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 1, 0, 1, 0]]
private def vkblSrc : Fin 16 → Fin 19 := ![10, 3, 11, 4, 1, 3, 2, 4, 5, 7, 5, 7, 6, 8, 18, 9]
private def vkblTgt : Fin 16 → Fin 19 := ![3, 10, 4, 11, 12, 13, 14, 15, 0, 0, 16, 17, 0, 0, 9, 8]
/-- The 16-reaction, 9-species VKBL circadian network. -/
def vkblNetwork (k : Fin 16 → ℝ) : MassActionNetwork (Fin 9) (Fin 19) (Fin 16) ℝ :=
  ⟨Matrix.of fun i u ↦ vkblComplexCol u i, vkblSrc, vkblTgt, k⟩
/-- Standard VKBL rate vector. -/
noncomputable def vkblStandardRates : Fin 16 → ℝ :=
  ![1, 50, 1, 100, 50, 500, 1 / 100, 50, 10, 1 / 2, 50, 5, 1, 1 / 5, 2, 1]
/-- `vkblNetwork k` satisfies all reaction network axioms (`IsLeeReactionNetwork`). -/
theorem isLeeReactionNetwork_vkblNetwork (k : Fin 16 → ℝ) : IsLeeReactionNetwork (vkblNetwork k) :=
  isLeeReactionNetwork_of_data vkblComplexCol vkblSrc vkblTgt k (by decide)
/-- At `vkblStandardRates`, every reaction channel of `vkblNetwork` has a strictly positive rate. -/
theorem hasPosRates_vkblNetwork_standard : (vkblNetwork vkblStandardRates).HasPosRates := by
  intro j; fin_cases j <;> norm_num [vkblNetwork, vkblStandardRates]
/-- Exact RREs of `vkblNetwork k` (`ẋ₆` has `-k₁₃ x₆`, `ẋ₈` `+k₁₆ x₉`, `ẋ₉` `-k₁₆ x₉`). -/
theorem massActionDrift_vkblNetwork (k : Fin 16 → ℝ) (x : Fin 9 → ℝ) :
    (vkblNetwork k).massActionDrift x =
      ![k 1 * x 2 - k 0 * x 0 * x 5, k 3 * x 3 - k 2 * x 1 * x 5,
        k 0 * x 0 * x 5 - k 1 * x 2, k 2 * x 1 * x 5 - k 3 * x 3, k 5 * x 2 + k 4 * x 0 - k 8 * x 4,
        k 10 * x 4 + k 1 * x 2 + k 3 * x 3 - x 5 * (k 0 * x 0 + k 2 * x 1 + k 14 * x 7 + k 12),
        k 7 * x 3 + k 6 * x 1 - k 9 * x 6, k 11 * x 6 - k 14 * x 5 * x 7 + k 15 * x 8 - k 13 * x 7,
        k 14 * x 5 * x 7 - k 15 * x 8] := by
  ext i; fin_cases i <;> simp [MassActionNetwork.massActionDrift_apply,
    MassActionNetwork.massActionFlux_def, MassActionNetwork.complexMonomial_def,
    MassActionNetwork.stoichiometricMatrixRing_apply, vkblNetwork, vkblSrc, vkblTgt,
    vkblComplexCol, Fin.sum_univ_succ, Fin.prod_univ_succ] <;> ring
/-- Verbatim drift printed in `(A.4)`. -/
def vkblPrintedDrift (k : Fin 16 → ℝ) (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  ![k 1 * x 2 - k 0 * x 0 * x 5, k 3 * x 3 - k 2 * x 1 * x 5,
    k 0 * x 0 * x 5 - k 1 * x 2, k 2 * x 1 * x 5 - k 3 * x 3, k 5 * x 2 + k 4 * x 0 - k 8 * x 4,
    k 10 * x 4 + k 1 * x 2 + k 3 * x 3 - x 5 * (k 0 * x 0 + k 2 * x 1 + k 14 * x 7 + k 15),
    k 7 * x 3 + k 6 * x 1 - k 9 * x 6, k 11 * x 6 - k 14 * x 5 * x 7 + k 12 * x 8 - k 13 * x 7,
    k 14 * x 5 * x 7 - k 12 * x 8]
/-- Whenever `k 12 = k 15` (`k₁₃ = k₁₆`), the true VKBL drift agrees with `vkblPrintedDrift`. -/
theorem vkbl_drift_eq_printed_of_eq {k : Fin 16 → ℝ} (hk : k 12 = k 15) (x : Fin 9 → ℝ) :
    (vkblNetwork k).massActionDrift x = vkblPrintedDrift k x := by
  rw [massActionDrift_vkblNetwork, vkblPrintedDrift, hk]
/-- At `vkblStandardRates` (`k₁₃ = k₁₆ = 1`), the true VKBL drift agrees with `vkblPrintedDrift`. -/
theorem vkbl_drift_eq_printed_standard (x : Fin 9 → ℝ) :
    (vkblNetwork vkblStandardRates).massActionDrift x = vkblPrintedDrift vkblStandardRates x :=
  vkbl_drift_eq_printed_of_eq rfl x
/-- Erratum #1 counterexample: positive rates `k` (`k 12 ≠ k 15`) and positive state `x` where
`(vkblNetwork k).massActionDrift x ≠ vkblPrintedDrift k x`. -/
theorem vkbl_printedDrift_counterexample :
    ∃ (k : Fin 16 → ℝ) (x : Fin 9 → ℝ), k 12 ≠ k 15 ∧ (∀ i, 0 < x i) ∧
      (vkblNetwork k).HasPosRates ∧ IsLeeReactionNetwork (vkblNetwork k) ∧
      (vkblNetwork k).massActionDrift x ≠ vkblPrintedDrift k x := by
  refine ⟨Function.update vkblStandardRates 12 2, fun _ ↦ 1, by simp [vkblStandardRates],
    fun _ ↦ zero_lt_one, fun j ↦ ?_, isLeeReactionNetwork_vkblNetwork _, fun heq ↦ ?_⟩
  · by_cases hj : j = 12
    · subst hj; simp [vkblNetwork]
    · simpa [vkblNetwork, hj] using hasPosRates_vkblNetwork_standard j
  · have h8 := congrFun heq 8; rw [massActionDrift_vkblNetwork, vkblPrintedDrift] at h8
    norm_num [vkblStandardRates] at h8
end AppendixA

/-! ## 2. Chapter 4 (`chapter5.tex`) & Appendix D (`appendix3.tex`): Models 1--3 and NEC -/

section Chapter5
private lemma strictAntiOn_one_sub_mul_exp {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (fun x ↦ 1 - c * x * Real.exp x) (Ici 0) := fun a ha b _ hab ↦ by
  simp only [sub_lt_sub_iff_left]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Real.exp_strictMono hab).le (mul_nonneg hc.le ha))
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hab hc) (Real.exp_pos b))
private lemma existsUnique_one_sub_mul_exp {c : ℝ} (hc : 0 < c) :
    ∃! x : ℝ, 0 ≤ x ∧ 1 - c * x * Real.exp x = 0 := by
  let f : ℝ → ℝ := fun x ↦ 1 - c * x * Real.exp x
  have hfc : f (1 / c) < 0 := by
    have hexp : 1 < Real.exp (1 / c) := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hc)
    have hcancel : c * (1 / c) * Real.exp (1 / c) = Real.exp (1 / c) := by field_simp [hc.ne']
    dsimp only [f]; linarith
  have hcont : Continuous f := by fun_prop
  obtain ⟨xStar, ⟨hxpos, _⟩, hxEq⟩ := intermediate_value_Ioo' (one_div_pos.mpr hc).le
    hcont.continuousOn ⟨hfc, show 0 < f 0 by simp [f]⟩
  exact ⟨xStar, ⟨hxpos.le, hxEq⟩, fun y ⟨hy0, hyEq⟩ ↦
    (strictAntiOn_one_sub_mul_exp hc).injOn hy0 hxpos.le (hyEq.trans hxEq.symm)⟩

/-- Scalar drift `f(x) = 1 - x exp(x)` of `Model 1`. -/
noncomputable def model1Drift (x : ℝ) : ℝ := 1 - x * Real.exp x
@[simp] theorem model1Drift_apply (x : ℝ) : model1Drift x = 1 - x * Real.exp x := by rfl
/-- `model1Drift` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_model1Drift : StrictAntiOn model1Drift (Ici 0) :=
  fun _ ha _ hb hab ↦ by simpa using strictAntiOn_one_sub_mul_exp zero_lt_one ha hb hab
private lemma model1Drift_bounds :
    0 < model1Drift (5671 / 10000) ∧ model1Drift (5672 / 10000) < 0 := by
  refine ⟨sub_pos.mpr ?_, sub_neg.mpr ?_⟩
  · have hb := Real.exp_bound' (x := 5671 / 10000) (by norm_num) (by norm_num) (n := 7) (by decide)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 5671 / 10000))
      (by norm_num [Finset.sum_range_succ])
  · have hs := Real.sum_le_exp_of_nonneg (x := 5672 / 10000) (by norm_num) 7
    exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ])
      (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 5672 / 10000))
/-- `Model 1` possesses a unique equilibrium `x*` on `[0, ∞)`. -/
theorem existsUnique_model1Equilibrium : ∃! x : ℝ, 0 ≤ x ∧ model1Drift x = 0 := by
  simpa [model1Drift_apply] using existsUnique_one_sub_mul_exp zero_lt_one
/-- Tight numerical enclosure `0.5671 < x* < 0.5672` and sign stability for `Model 1`. -/
theorem model1Equilibrium_enclosure_and_sign {xStar : ℝ} (hxStar_nonneg : 0 ≤ xStar)
    (hxStar_eq : model1Drift xStar = 0) :
    (5671 / 10000 < xStar ∧ xStar < 5672 / 10000) ∧
      (∀ x, 0 ≤ x → x < xStar → 0 < model1Drift x) ∧
      (∀ x, xStar < x → model1Drift x < 0) := by
  refine ⟨⟨?_, ?_⟩, fun x hx0 hlt ↦ hxStar_eq ▸ strictAntiOn_model1Drift hx0 hxStar_nonneg hlt,
    fun x hgt ↦ hxStar_eq ▸ strictAntiOn_model1Drift hxStar_nonneg (hxStar_nonneg.trans hgt.le) hgt⟩
  · by_contra hle; linarith [strictAntiOn_model1Drift.antitoneOn hxStar_nonneg
      (show (0 : ℝ) ≤ 5671 / 10000 by norm_num) (not_lt.mp hle), model1Drift_bounds.1]
  · by_contra hge; linarith [strictAntiOn_model1Drift.antitoneOn
      (show (0 : ℝ) ≤ 5672 / 10000 by norm_num) hxStar_nonneg (not_lt.mp hge), model1Drift_bounds.2]

/-- Polynomial vector field `![k₁ - k₂ x₁ x₂, k₃ x₂ - k₄ x₁ x₂²]` of rate-perturbed `Model 2`. -/
noncomputable def model2PolyField (k₁ k₂ k₃ k₄ : ℝ) : PolyVectorField (Fin 2) ℝ :=
  ![C k₁ - C k₂ * X 0 * X 1, C k₃ * X 1 - C k₄ * X 0 * X 1 ^ 2]
@[simp] theorem eval_model2PolyField_zero (k₁ k₂ k₃ k₄ : ℝ) (x : Fin 2 → ℝ) :
    eval x (model2PolyField k₁ k₂ k₃ k₄ 0) = k₁ - k₂ * x 0 * x 1 := by simp [model2PolyField]
@[simp] theorem eval_model2PolyField_one (k₁ k₂ k₃ k₄ : ℝ) (x : Fin 2 → ℝ) :
    eval x (model2PolyField k₁ k₂ k₃ k₄ 1) = k₃ * x 1 - k₄ * x 0 * x 1 ^ 2 := by
  simp [model2PolyField]
/-- Exact NEC trajectory divergence/invariant identity on `[0, T]` (`k₂ ≠ 0`). -/
theorem model2_nec_trajectory_identity {k₁ k₂ k₃ k₄ T : ℝ} (hk₂ : k₂ ≠ 0) {x₁ x₂ : ℝ → ℝ}
    (hx₁_cont : ContinuousOn x₁ (Icc 0 T)) (hx₂_cont : ContinuousOn x₂ (Icc 0 T))
    (hx₁_sol : ∀ t ∈ Ioo 0 T, HasDerivAt x₁ (eval ![x₁ t, x₂ t] (model2PolyField k₁ k₂ k₃ k₄ 0)) t)
    (hx₂_sol : ∀ t ∈ Ioo 0 T,
      HasDerivAt x₂ (eval ![x₁ t, x₂ t] (model2PolyField k₁ k₂ k₃ k₄ 1)) t) :
    ∀ t ∈ Icc 0 T, x₂ t * Real.exp (-(k₄ / k₂) * x₁ t) =
      x₂ 0 * Real.exp (-(k₄ / k₂) * x₁ 0) * Real.exp ((k₃ - k₁ * k₄ / k₂) * t) := by
  let c := k₃ - k₁ * k₄ / k₂
  let g : ℝ → ℝ := fun t ↦ x₂ t * Real.exp (-(k₄ / k₂) * x₁ t - c * t)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    hx₂_cont.mul <| Real.continuous_exp.comp_continuousOn <|
      (continuousOn_const.mul hx₁_cont).sub (continuousOn_const.mul continuousOn_id)
  have hg_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun τ ↦ g τ - g 0) (0 * (g t - g 0)) t := fun t ht ↦ by
    have h1 := (hx₁_sol t ht).const_mul (-(k₄ / k₂)); have h2 := hx₂_sol t ht
    simp only [eval_model2PolyField_zero, eval_model2PolyField_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
    have hprod : HasDerivAt (fun τ ↦ g τ - g 0) _ t :=
      (h2.mul (h1.sub ((hasDerivAt_id t).const_mul c)).exp).sub_const (g 0)
    convert hprod using 1; dsimp only [c]; field_simp [hk₂]; ring
  intro t ht
  have hgt : g t = g 0 := sub_eq_zero.mp <| eq_zero_on_Icc_of_hasDerivAt_mul
    (hg_cont.sub continuousOn_const) continuousOn_const (sub_self _) hg_deriv t ht
  have hg0 : g 0 = x₂ 0 * Real.exp (-(k₄ / k₂) * x₁ 0) := by simp [g]
  have hsplit : g t * Real.exp (c * t) = x₂ t * Real.exp (-(k₄ / k₂) * x₁ t) := by
    dsimp only [g]; rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [← hsplit, hgt, hg0]
/-- Unperturbed `Model 2` contamination invariant (`appendix3.tex` 20--21). -/
theorem model2_contamination_invariant {T : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hx₁_cont : ContinuousOn x₁ (Icc 0 T)) (hx₂_cont : ContinuousOn x₂ (Icc 0 T))
    (hx₁_sol : ∀ t ∈ Ioo 0 T, HasDerivAt x₁ (eval ![x₁ t, x₂ t] (model2PolyField 1 1 1 1 0)) t)
    (hx₂_sol : ∀ t ∈ Ioo 0 T, HasDerivAt x₂ (eval ![x₁ t, x₂ t] (model2PolyField 1 1 1 1 1)) t) :
    ∀ t ∈ Icc 0 T, x₂ t * Real.exp (-x₁ t) = x₂ 0 * Real.exp (-x₁ 0) := fun t ht ↦ by
  simpa using model2_nec_trajectory_identity one_ne_zero hx₁_cont hx₂_cont hx₁_sol hx₂_sol t ht
/-- Under `x₂(0) = exp(x₁(0))`, `x₂(t) = exp(x₁(t))` on `[0, T]` and `x₁` solves `Model 1`. -/
theorem model2_reduces_to_model1 {T : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hx₁_cont : ContinuousOn x₁ (Icc 0 T)) (hx₂_cont : ContinuousOn x₂ (Icc 0 T))
    (hx₁_sol : ∀ t ∈ Ioo 0 T, HasDerivAt x₁ (eval ![x₁ t, x₂ t] (model2PolyField 1 1 1 1 0)) t)
    (hx₂_sol : ∀ t ∈ Ioo 0 T, HasDerivAt x₂ (eval ![x₁ t, x₂ t] (model2PolyField 1 1 1 1 1)) t)
    (hinit : x₂ 0 = Real.exp (x₁ 0)) :
    (∀ t ∈ Icc 0 T, x₂ t = Real.exp (x₁ t)) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt x₁ (model1Drift (x₁ t)) t := by
  have hinv : ∀ t ∈ Icc 0 T, x₂ t = Real.exp (x₁ t) := fun t ht ↦ by
    have h := model2_contamination_invariant hx₁_cont hx₂_cont hx₁_sol hx₂_sol t ht
    rw [hinit, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    simpa [mul_assoc, ← Real.exp_add] using congrArg (· * Real.exp (x₁ t)) h
  refine ⟨hinv, fun t ht ↦ ?_⟩
  have hx := hx₁_sol t ht; rw [eval_model2PolyField_zero, hinv t (Ioo_subset_Icc_self ht)] at hx
  simpa [model1Drift_apply] using hx
/-- Steady-state condition on contaminated invariant curve. -/
theorem model2_contaminated_steadyState_iff (x₁₀ x₂₀ x₁ : ℝ) :
    (∀ i, eval ![x₁, (x₂₀ / Real.exp x₁₀) * Real.exp x₁] (model2PolyField 1 1 1 1 i) = 0) ↔
      1 - (x₂₀ / Real.exp x₁₀) * x₁ * Real.exp x₁ = 0 := by
  simp only [Fin.forall_fin_two, eval_model2PolyField_zero, eval_model2PolyField_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
  have hr : x₁ * (x₂₀ / Real.exp x₁₀ * Real.exp x₁) =
      (x₂₀ / Real.exp x₁₀) * x₁ * Real.exp x₁ := by ring
  refine ⟨fun ⟨h0, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, ?_⟩⟩
  calc x₂₀ / Real.exp x₁₀ * Real.exp x₁ - x₁ * (x₂₀ / Real.exp x₁₀ * Real.exp x₁) ^ 2
      = (x₂₀ / Real.exp x₁₀ * Real.exp x₁) *
          (1 - (x₂₀ / Real.exp x₁₀) * x₁ * Real.exp x₁) := by ring
    _ = 0 := by rw [h, mul_zero]
/-- Unique nonnegative steady state on the contaminated invariant curve for `x₂₀ > 0`. -/
theorem existsUnique_model2_contaminated_steadyState (x₁₀ : ℝ) {x₂₀ : ℝ} (hx₂₀ : 0 < x₂₀) :
    ∃! x₁ : ℝ, 0 ≤ x₁ ∧ 1 - (x₂₀ / Real.exp x₁₀) * x₁ * Real.exp x₁ = 0 :=
  existsUnique_one_sub_mul_exp (div_pos hx₂₀ (Real.exp_pos x₁₀))
/-- Perturbed steady-state characterization and NEC. -/
theorem model2_steadyState_iff {k₁ k₂ k₃ k₄ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    ((∃ x : Fin 2 → ℝ, ∀ i, eval x (model2PolyField k₁ k₂ k₃ k₄ i) = 0) ↔ k₁ / k₂ = k₃ / k₄) ∧
    ((∃ x : Fin 2 → ℝ, (∀ i, 0 < x i) ∧ ∀ i, eval x (model2PolyField k₁ k₂ k₃ k₄ i) = 0) ↔
      k₁ / k₂ = k₃ / k₄) ∧ (k₁ / k₂ = k₃ / k₄ ↔ k₃ / k₁ = k₄ / k₂) := by
  have hfwd : ∀ x : Fin 2 → ℝ,
      (∀ i, eval x (model2PolyField k₁ k₂ k₃ k₄ i) = 0) → k₁ / k₂ = k₃ / k₄ := fun x hx ↦ by
    have h0 := hx 0; have h1 := hx 1
    rw [eval_model2PolyField_zero] at h0; rw [eval_model2PolyField_one] at h1
    have hx1 : x 1 ≠ 0 := fun hz ↦ hk₁.ne' (by simpa [hz] using h0)
    have hp1 : k₂ * (x 0 * x 1) = k₁ := by linarith
    have hp2 : k₄ * (x 0 * x 1) = k₃ := by
      rcases mul_eq_zero.mp (show x 1 * (k₃ - k₄ * (x 0 * x 1)) = 0 by linarith) with hz | hs
      · exact absurd hz hx1
      · linarith
    rw [div_eq_div_iff hk₂.ne' hk₄.ne']; linear_combination -k₄ * hp1 + k₂ * hp2
  have hbwd : k₁ / k₂ = k₃ / k₄ → ∃ x : Fin 2 → ℝ, (∀ i, 0 < x i) ∧
      ∀ i, eval x (model2PolyField k₁ k₂ k₃ k₄ i) = 0 := fun hratio ↦
    ⟨![1, k₃ / k₄], by simp [Fin.forall_fin_two, div_pos hk₃ hk₄], by
      simp only [Fin.forall_fin_two, eval_model2PolyField_zero, eval_model2PolyField_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨by rw [← hratio]; field_simp [hk₂.ne']; ring, by field_simp [hk₄.ne']; ring⟩⟩
  refine ⟨⟨fun ⟨x, hx⟩ ↦ hfwd x hx, fun h ↦ let ⟨x, _, hx⟩ := hbwd h; ⟨x, hx⟩⟩,
    ⟨fun ⟨x, _, hx⟩ ↦ hfwd x hx, hbwd⟩, ?_⟩
  rw [div_eq_div_iff hk₂.ne' hk₄.ne', div_eq_div_iff hk₁.ne' hk₂.ne']
  constructor <;> intro h <;> linarith

private def model2ComplexCol : Fin 6 → Fin 2 → ℕ :=
  ![![0, 0], ![1, 0], ![0, 1], ![0, 2], ![1, 1], ![1, 2]]
/-- `Formulation 1` of `Model 2`. -/
def model2Formulation1 : MassActionNetwork (Fin 2) (Fin 6) (Fin 4) ℝ :=
  ⟨Matrix.of fun i u ↦ model2ComplexCol u i, ![0, 4, 2, 5], ![1, 2, 3, 4], ![1, 1, 1, 1]⟩
/-- `Formulation 2` of `Model 2`. -/
noncomputable def model2Formulation2 : MassActionNetwork (Fin 2) (Fin 6) (Fin 4) ℝ :=
  ⟨Matrix.of fun i u ↦ model2ComplexCol u i, ![0, 4, 2, 5], ![1, 2, 3, 1], ![1, 1, 1, 1 / 2]⟩
/-- Structural and RRE properties of `model2Formulation1` and `model2Formulation2`. -/
theorem model2Formulations_properties :
    IsLeeReactionNetwork model2Formulation1 ∧ IsLeeReactionNetwork model2Formulation2 ∧
    model2Formulation1.HasPosRates ∧ model2Formulation2.HasPosRates ∧
    model2Formulation1.stoichiometricMatrix ≠ model2Formulation2.stoichiometricMatrix ∧
    model2Formulation1.massActionDriftPoly = model2PolyField 1 1 1 1 ∧
    model2Formulation2.massActionDriftPoly = model2PolyField 1 1 1 1 := by
  refine ⟨isLeeReactionNetwork_of_data _ _ _ _ (by decide),
    isLeeReactionNetwork_of_data _ _ _ _ (by decide),
    fun j ↦ by fin_cases j <;> simp [model2Formulation1],
    fun j ↦ by fin_cases j <;> norm_num [model2Formulation2], fun hmat ↦ ?_, ?_, ?_⟩
  · have h13 := congrArg (fun M ↦ M 1 3) hmat
    simp [MassActionNetwork.stoichiometricMatrix_apply, model2Formulation1, model2Formulation2,
      model2ComplexCol] at h13
  · funext i; fin_cases i <;> simp [MassActionNetwork.massActionDriftPoly_apply,
      MassActionNetwork.massActionFluxPoly_def, MassActionNetwork.complexMonomialPoly_def,
      model2Formulation1, model2ComplexCol, model2PolyField, Fin.sum_univ_four, Fin.prod_univ_two]
      <;> ring
  · have hc : (C 2 : MvPolynomial (Fin 2) ℝ) * C (1 / 2) = 1 := by rw [← map_mul]; norm_num
    funext i; fin_cases i
    · simp [MassActionNetwork.massActionDriftPoly_apply, MassActionNetwork.massActionFluxPoly_def,
        MassActionNetwork.complexMonomialPoly_def, model2Formulation2, model2ComplexCol,
        model2PolyField, Fin.sum_univ_four, Fin.prod_univ_two]; ring
    · rw [MassActionNetwork.massActionDriftPoly_apply, Fin.sum_univ_four]
      simp only [MassActionNetwork.massActionFluxPoly_def,
        MassActionNetwork.complexMonomialPoly_def, MassActionNetwork.stoichiometricMatrixRing_apply,
        model2Formulation2, model2ComplexCol, model2PolyField, Fin.prod_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
      norm_num; rw [← mul_assoc (C 2), hc, one_mul]; ring

/-- General 1D polynomial vector field `∑ l ∈ range (m + 1), a_l x₁^l`. -/
noncomputable def oneDimPolyField (m : ℕ) (a : ℕ → ℝ) : PolyVectorField (Fin 1) ℝ :=
  fun _ ↦ ∑ l ∈ range (m + 1), C (a l) * X 0 ^ l
/-- In one dimension, `oneDimPolyField m a` is kinetic iff `0 ≤ a 0` (`chapter5.tex` 278). -/
theorem isKineticPolyField_oneDimPolyField_iff (m : ℕ) (a : ℕ → ℝ) :
    IsKineticPolyField (oneDimPolyField m a) ↔ 0 ≤ a 0 := by
  rw [isKineticPolyField_def]
  have hcoeff0 : (oneDimPolyField m a 0).coeff 0 = a 0 := by
    simp only [oneDimPolyField, sum_range_succ', pow_zero, mul_one, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_sum, coeff_C, ↓reduceIte]
    have htail : (∑ k ∈ range m, (C (a (k + 1)) * X (0 : Fin 1) ^ (k + 1)).coeff 0) = 0 :=
      sum_eq_zero fun k _ ↦ by
        rw [show C (a (k + 1)) * X (0 : Fin 1) ^ (k + 1) = X 0 * (C (a (k + 1)) * X 0 ^ k) by ring]
        simp [coeff_X_mul']
    linarith
  refine ⟨fun hkin ↦ hcoeff0 ▸ hkin 0 0 rfl, fun ha0 s α hα ↦ ?_⟩
  rcases Subsingleton.elim s 0 with rfl
  have hα0 : α = 0 := Finsupp.ext fun i ↦ by simpa [Subsingleton.elim i 0] using hα
  subst hα0; exact hcoeff0 ▸ ha0
/-- Truncated Taylor expansion of `Model 1`. -/
noncomputable def model3TaylorPoly (m : ℕ) : PolyVectorField (Fin 1) ℝ :=
  fun _ ↦ 1 - ∑ k ∈ range m, C ((Nat.factorial k : ℝ)⁻¹) * X 0 ^ (k + 1)
/-- Every Taylor expansion `model3TaylorPoly m` of `Model 1` is kinetic. -/
theorem isKineticPolyField_model3TaylorPoly (m : ℕ) : IsKineticPolyField (model3TaylorPoly m) := by
  rw [isKineticPolyField_def]; intro s α hα; rcases Subsingleton.elim s 0 with rfl
  have hfac : model3TaylorPoly m 0 =
      C 1 - X 0 * ∑ k ∈ range m, C ((Nat.factorial k : ℝ)⁻¹) * X 0 ^ k := by
    simp only [model3TaylorPoly, map_one, mul_sum]
    exact congrArg (C 1 - ·) (sum_congr rfl fun _ _ ↦ by ring)
  rw [hfac]; exact (hasNoCrossNegIn_def _ _).mp
    (hasNoCrossNegIn_sub_X_self_mul (hasNoCrossNegIn_C 0 zero_le_one) _) α hα
/-- Unique positive root `x*` of `model3TaylorPoly m` (`0 < x* ≤ 1`, and `< 1` for `2 ≤ m`). -/
theorem existsUnique_model3Equilibrium {m : ℕ} (hm : 1 ≤ m) :
    (∃! x : ℝ, 0 ≤ x ∧ eval (fun _ ↦ x) (model3TaylorPoly m 0) = 0) ∧
      (∀ x : ℝ, 0 ≤ x → eval (fun _ ↦ x) (model3TaylorPoly m 0) = 0 →
        0 < x ∧ x ≤ 1 ∧ (2 ≤ m → x < 1)) := by
  let g : ℝ → ℝ := fun x ↦ eval (fun _ ↦ x) (model3TaylorPoly m 0)
  have hg_eq (x : ℝ) : g x = 1 - ∑ k ∈ range m, (Nat.factorial k : ℝ)⁻¹ * x ^ (k + 1) := by
    simp [g, model3TaylorPoly, map_sum]
  have hanti : StrictAntiOn g (Ici 0) := fun a ha b _ hab ↦ by
    rw [hg_eq a, hg_eq b, sub_lt_sub_iff_left]
    exact sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun k _ ↦
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha (Nat.succ_ne_zero k))
        (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
  have hg0 : 0 < g 0 := by
    rw [hg_eq 0]; simp_rw [zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero]; norm_num
  have hg1_le : g 1 ≤ 0 := by
    have h0 : (1 : ℝ) ≤ ∑ k ∈ range m, (Nat.factorial k : ℝ)⁻¹ * 1 ^ (k + 1) := by
      simpa using single_le_sum (f := fun k ↦ (Nat.factorial k : ℝ)⁻¹ * (1 : ℝ) ^ (k + 1))
        (fun _ _ ↦ by positivity) (mem_range.mpr hm)
    rw [hg_eq 1]; linarith
  have hg_cont : Continuous g := by rw [funext hg_eq]; fun_prop
  obtain ⟨xStar, ⟨hx0, hx1⟩, hxEq⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    hg_cont.continuousOn ⟨hg1_le, hg0.le⟩
  have huniq : ∀ y : ℝ, 0 ≤ y → g y = 0 → y = xStar := fun y hy0 hyEq ↦
    hanti.injOn hy0 hx0 (hyEq.trans hxEq.symm)
  refine ⟨⟨xStar, ⟨hx0, hxEq⟩, fun y ⟨hy0, hyEq⟩ ↦ huniq y hy0 hyEq⟩, fun x hxn hxr ↦ ?_⟩
  rcases huniq x hxn hxr with rfl
  refine ⟨lt_of_le_of_ne hx0 fun h0 ↦ by subst h0; linarith, hx1, fun hm2 ↦ ?_⟩
  have h01 : (2 : ℝ) ≤ ∑ k ∈ range m, (Nat.factorial k : ℝ)⁻¹ * 1 ^ (k + 1) :=
    calc (2 : ℝ) = ∑ k ∈ range 2, (Nat.factorial k : ℝ)⁻¹ * 1 ^ (k + 1) := by
          norm_num [sum_range_succ]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hm2) fun _ _ _ ↦ by positivity
  have hg1_lt : g 1 < 0 := by rw [hg_eq 1]; linarith
  exact lt_of_le_of_ne hx1 fun h1 ↦ by subst h1; linarith
end Chapter5

/-! ## 3. Chapter 5 (`chapter6.tex`): Linear Decay and Cubic Taylor Bimolecularizations -/
section Chapter6
private def kowalskiDecayComplexCol : Fin 4 → Fin 2 → ℕ := ![![1, 1], ![0, 1], ![0, 2], ![0, 3]]
/-- Canonically inverted Kowalski network for linear decay `ẋ₁ = -1`. -/
def linearDecayKowalskiNetwork : MassActionNetwork (Fin 2) (Fin 4) (Fin 2) ℝ :=
  ⟨Matrix.of fun i u ↦ kowalskiDecayComplexCol u i, ![0, 2], ![1, 3], ![1, 1]⟩
private lemma crossNegativePart_linearDecay :
    crossNegativePart (![-1] : PolyVectorField (Fin 1) ℝ) 0 = 1 ∧
      kineticPart (![-1] : PolyVectorField (Fin 1) ℝ) 0 = 0 := by
  refine crossNegativePart_eq_of_decomp ![-1] 0 0 1 (by simp)
    (by simpa using hasNoCrossNegIn_C 0 (le_refl (0 : ℝ))) (fun α ↦ ?_)
    (fun α hα ↦ ?_) (fun _ _ ↦ Or.inl (by simp))
  · rw [← C_1, coeff_C]; split_ifs <;> norm_num
  · rw [← C_1, coeff_C, ite_eq_right_iff]; rintro rfl; exact absurd rfl hα
/-- `linearDecayKowalskiNetwork` realizes `![-x₁ y₁, y₁²]`. -/
theorem linearDecayKowalski_properties :
    IsLeeReactionNetwork linearDecayKowalskiNetwork ∧ linearDecayKowalskiNetwork.HasPosRates ∧
    (∀ x : Fin 2 → ℝ, linearDecayKowalskiNetwork.massActionDrift x = ![-x 0 * x 1, x 1 ^ 2]) ∧
    (∀ x₁ y₁ : ℝ,
      eval (Sum.elim ![x₁] (fun _ ↦ y₁)) (kowalskiPolyField ![-1] univ (Sum.inl 0)) = -x₁ * y₁ ∧
      eval (Sum.elim ![x₁] (fun _ ↦ y₁))
        (kowalskiPolyField ![-1] univ (Sum.inr ⟨0, mem_univ 0⟩)) = y₁ ^ 2) := by
  refine ⟨isLeeReactionNetwork_of_data _ _ _ _ (by decide),
    fun j ↦ by fin_cases j <;> simp [linearDecayKowalskiNetwork], fun x ↦ ?_,
    fun x₁ y₁ ↦ ⟨?_, by rw [eval_kowalskiPolyField_inr]; simp⟩⟩
  · ext i; fin_cases i <;> simp [MassActionNetwork.massActionDrift_apply,
      MassActionNetwork.massActionFlux_def, MassActionNetwork.complexMonomial_def,
      linearDecayKowalskiNetwork, kowalskiDecayComplexCol, Fin.sum_univ_two, Fin.prod_univ_two]
    ring
  · rw [eval_kowalskiPolyField_inl_of_mem ![-1] univ ![x₁] (fun _ ↦ y₁) (mem_univ 0),
      crossNegativePart_linearDecay.1, crossNegativePart_linearDecay.2]; simp

private abbrev QsstDecaySpecies := Fin 1 ⊕ (univ : Finset (Fin 1))
private def qsstDecayComplexCol : Fin 4 → QsstDecaySpecies → ℕ :=
  ![0, Sum.elim 1 0, Sum.elim 0 1, 1]
/-- Canonically inverted QSST network for linear decay `ẋ₁ = -1`. -/
noncomputable def linearDecayQsstNetwork (μ : ℝ) :
    MassActionNetwork (Fin 1 ⊕ (univ : Finset (Fin 1))) (Fin 4) (Fin 3) ℝ :=
  ⟨Matrix.of fun i u ↦ qsstDecayComplexCol u i, ![3, 0, 3], ![2, 2, 1], ![1, μ⁻¹, μ⁻¹]⟩
/-- `linearDecayQsstNetwork μ` realizes `qsstPolyField ![-1] Finset.univ μ 1 1`. -/
theorem linearDecayQsst_properties (μ : ℝ) :
    IsLeeReactionNetwork (linearDecayQsstNetwork μ) ∧
    (0 < μ → (linearDecayQsstNetwork μ).HasPosRates) ∧
    (linearDecayQsstNetwork μ).massActionDriftPoly = qsstPolyField ![-1] univ μ 1 1 := by
  refine ⟨?_, fun hμ j ↦ by fin_cases j <;> simp [linearDecayQsstNetwork, hμ], ?_⟩
  · rw [isLeeReactionNetwork_def, MassActionNetwork.hasDistinctComplexes_iff_forall]
    refine ⟨fun u v huv ↦ ?_, ?_, fun j ↦ by fin_cases j <;> simp [linearDecayQsstNetwork],
      fun u ↦ ?_⟩
    · have h0 := huv (Sum.inl 0); have h1 := huv (Sum.inr ⟨0, mem_univ 0⟩)
      fin_cases u <;> fin_cases v <;> simp_all [linearDecayQsstNetwork, qsstDecayComplexCol]
    · rintro (_ | _); exacts [⟨1, by simp [linearDecayQsstNetwork, qsstDecayComplexCol]⟩,
        ⟨2, by simp [linearDecayQsstNetwork, qsstDecayComplexCol]⟩]
    · fin_cases u; exacts [⟨1, Or.inl rfl⟩, ⟨2, Or.inr rfl⟩, ⟨0, Or.inr rfl⟩, ⟨0, Or.inl rfl⟩]
  · have hprod (c : Fin 4) : (linearDecayQsstNetwork μ).complexMonomialPoly c =
        (X (Sum.inl 0) : MvPolynomial QsstDecaySpecies ℝ) ^ qsstDecayComplexCol c (Sum.inl 0) *
          X (Sum.inr ⟨0, mem_univ 0⟩) ^ qsstDecayComplexCol c (Sum.inr ⟨0, mem_univ 0⟩) := by
      rw [MassActionNetwork.complexMonomialPoly_def, Fintype.prod_sum_type]
      simp [linearDecayQsstNetwork, Finset.univ_unique]
    funext u; rw [MassActionNetwork.massActionDriftPoly_apply, Fin.sum_univ_three]
    simp_rw [MassActionNetwork.massActionFluxPoly_def, hprod]
    cases u with
    | inl s =>
      rcases Subsingleton.elim s 0 with rfl
      rw [qsstPolyField_inl_of_mem ![-1] univ μ 1 1 (mem_univ 0),
        crossNegativePart_linearDecay.1, crossNegativePart_linearDecay.2]
      simp [MassActionNetwork.stoichiometricMatrixRing_apply, linearDecayQsstNetwork,
        qsstDecayComplexCol, liftLeft_def]
    | inr s =>
      rcases Subsingleton.elim s ⟨0, mem_univ 0⟩ with rfl; rw [qsstPolyField_inr]
      simp [MassActionNetwork.stoichiometricMatrixRing_apply, linearDecayQsstNetwork,
        qsstDecayComplexCol, liftLeft_def]; ring
/-- Verbatim QSST drift vector field printed in equation `(5.4)`. -/
noncomputable def linearDecayPrintedQsstDrift (ω_x1 μ : ℝ) (p₁ : ℝ → ℝ → ℝ)
    (x₁ y₁ : ℝ) : Fin 2 → ℝ :=
  ![-ω_x1⁻¹ * x₁ * p₁ x₁ y₁ * y₁, μ⁻¹ * (1 - x₁ * p₁ x₁ y₁ * y₁)]
/-- Erratum #2 counterexample at `ω_{x₁} = 2`, `μ = 1`, `p₁ ≡ 1`, `x₁ = 1`. -/
theorem linearDecay_printedQsst_counterexample :
    (∀ y₁ : ℝ, linearDecayPrintedQsstDrift 2 1 (fun _ _ ↦ 1) 1 y₁ 1 = 0 ↔ y₁ = 1) ∧
    linearDecayPrintedQsstDrift 2 1 (fun _ _ ↦ 1) 1 1 0 = -1 / 2 ∧
    linearDecayPrintedQsstDrift 2 1 (fun _ _ ↦ 1) 1 1 0 ≠ -1 := by
  refine ⟨fun y₁ ↦ ?_, by norm_num [linearDecayPrintedQsstDrift],
    by norm_num [linearDecayPrintedQsstDrift]⟩
  simp only [linearDecayPrintedQsstDrift, Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_one,
    mul_one, one_mul]; constructor <;> intro h <;> linarith
/-- Sharp repair for `(5.4)` in `qsstPolyField ![-1] Finset.univ μ (fun _ ↦ ω_{x₁}) 1`. -/
theorem linearDecay_qsst_repair {μ ω_x1 x₁ : ℝ} (hμ : μ ≠ 0) (hω : 0 < ω_x1) (hx₁ : x₁ ≠ 0) :
    (∀ y₁ : ℝ, eval (Sum.elim ![x₁] (fun _ ↦ y₁))
      (qsstPolyField ![-1] univ μ (fun _ ↦ ω_x1) 1 (Sum.inr ⟨0, mem_univ 0⟩)) = 0 ↔
        y₁ = ω_x1 / x₁) ∧
    eval (Sum.elim ![x₁] (fun _ ↦ ω_x1 / x₁))
      (qsstPolyField ![-1] univ μ (fun _ ↦ ω_x1) 1 (Sum.inl 0)) = -1 := by
  refine ⟨fun y₁ ↦ ?_, ?_⟩
  · simpa [qsstEquilibrium_apply] using qsstFastDrift_eq_zero_iff (x := ![x₁]) ![-1] univ hμ
      (fun _ ↦ ω_x1) 1 (fun _ ↦ y₁) ⟨0, mem_univ 0⟩ (by simpa using hx₁) (by simp)
  · have hslow := qsstSlowDrift_eval_equilibrium (x := ![x₁]) ![-1] univ (fun _ ↦ ω_x1) 1 μ
      (fun s ↦ by simpa [Subsingleton.elim s.1 0] using hx₁) (fun _ ↦ by simp) (fun _ ↦ hω.ne') 0
    have heq : qsstEquilibrium (S₂ := (univ : Finset (Fin 1))) (fun _ ↦ ω_x1) 1 ![x₁] =
        fun _ ↦ ω_x1 / x₁ := by ext s; simp [qsstEquilibrium_apply, Subsingleton.elim s.1 0]
    rw [← heq, hslow]; simp

private def canonicalCubicComplexCol : Fin 4 → Fin 1 → ℕ := ![![0], ![1], ![2], ![3]]
/-- Canonical 4-reaction cubic Taylor network. -/
noncomputable def taylorCubicCanonicalNetwork : MassActionNetwork (Fin 1) (Fin 4) (Fin 4) ℝ :=
  ⟨Matrix.of fun i u ↦ canonicalCubicComplexCol u i,
    ![0, 1, 2, 3], ![1, 0, 1, 2], ![1, 1, 1, 1 / 2]⟩
/-- `taylorCubicCanonicalNetwork` realizes `model3TaylorPoly 3`. -/
theorem taylorCubicCanonical_properties :
    IsLeeReactionNetwork taylorCubicCanonicalNetwork ∧ taylorCubicCanonicalNetwork.HasPosRates ∧
    reactionOrder taylorCubicCanonicalNetwork 3 = 3 ∧
    taylorCubicCanonicalNetwork.massActionDriftPoly = model3TaylorPoly 3 := by
  refine ⟨isLeeReactionNetwork_of_data _ _ _ _ (by decide),
    fun j ↦ by fin_cases j <;> norm_num [taylorCubicCanonicalNetwork],
    by rw [reactionOrder_def]; simp [taylorCubicCanonicalNetwork, canonicalCubicComplexCol], ?_⟩
  funext i; rcases Subsingleton.elim i 0 with rfl
  rw [MassActionNetwork.massActionDriftPoly_apply, Fin.sum_univ_four]
  simp only [MassActionNetwork.massActionFluxPoly_def, MassActionNetwork.complexMonomialPoly_def,
    MassActionNetwork.stoichiometricMatrixRing_apply, taylorCubicCanonicalNetwork,
    canonicalCubicComplexCol, model3TaylorPoly, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply, Finset.univ_unique, Finset.prod_singleton,
    sum_range_succ, sum_range_zero]
  norm_num [← map_mul]; ring
/-- Quadraticized cubic Taylor polynomial vector field. -/
noncomputable def taylorCubicQuadPoly : PolyVectorField (Fin 2) ℝ :=
  ![1 - X 0 - X 1 - C (1 / 2) * X 0 * X 1, C 2 * X 0 - C 2 * X 1 - C 2 * X 0 * X 1 - X 1 ^ 2]
/-- `taylorCubicQuadPoly` is non-kinetic due to `-x₂` in coordinate `0`. -/
theorem not_isKineticPolyField_taylorCubicQuadPoly : ¬ IsKineticPolyField taylorCubicQuadPoly := by
  rw [isKineticPolyField_def]; intro hkin
  have h := hkin 0 (Finsupp.single 1 1) (by simp)
  have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun e ↦ by simpa using DFunLike.congr_fun e 1
  have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun e ↦ by
    simpa using DFunLike.congr_fun e 0
  have h2 :
      (C (1 / 2 : ℝ) * X 0 * X 1 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 1 1) = 0 := by
    rw [show C (1 / 2 : ℝ) * X 0 * X 1 = X (0 : Fin 2) * (C (1 / 2) * X 1) by ring,
      coeff_X_mul', ite_eq_right_iff]; intro hm; simp at hm
  simp only [taylorCubicQuadPoly, Matrix.cons_val_zero, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, coeff_one, hne0, h2, coeff_X, hne1, ↓reduceIte] at h
  linarith

private def trimolComplexCol : Fin 9 → Fin 3 → ℕ :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0],
    ![0, 2, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]
/-- 10-reaction trimolecular QSST canonical inversion. -/
noncomputable def taylorCubicTrimolecularNetwork (μ : ℝ) :
    MassActionNetwork (Fin 3) (Fin 9) (Fin 10) ℝ :=
  ⟨Matrix.of fun i u ↦ trimolComplexCol u i, ![0, 1, 8, 4, 1, 2, 4, 5, 0, 6],
    ![1, 0, 7, 2, 4, 0, 1, 2, 3, 1], ![1, 1, 1, 1 / 2, 2, 2, 2, 1, μ⁻¹, μ⁻¹]⟩
/-- Structural properties and exact RRE of `taylorCubicTrimolecularNetwork μ`. -/
theorem taylorCubicTrimolecular_properties (μ : ℝ) :
    IsLeeReactionNetwork (taylorCubicTrimolecularNetwork μ) ∧
    (0 < μ → (taylorCubicTrimolecularNetwork μ).HasPosRates) ∧
    reactionOrder (taylorCubicTrimolecularNetwork μ) 2 = 3 ∧
    (∀ x : Fin 3 → ℝ, (taylorCubicTrimolecularNetwork μ).massActionDrift x =
      ![1 - x 0 - x 0 * x 1 * x 2 - x 0 * x 1 / 2,
        2 * x 0 - 2 * x 1 - 2 * x 0 * x 1 - x 1 ^ 2, μ⁻¹ * (1 - x 0 * x 2)]) := by
  refine ⟨isLeeReactionNetwork_of_data _ _ _ _ (by decide), fun hμ j ↦ by
      have hμinv : 0 < μ⁻¹ := inv_pos.mpr hμ
      fin_cases j <;> simp [taylorCubicTrimolecularNetwork] <;> linarith,
    by rw [reactionOrder_def]; simp [taylorCubicTrimolecularNetwork, trimolComplexCol,
      Fin.sum_univ_three], fun x ↦ ?_⟩
  ext i; fin_cases i <;> simp [MassActionNetwork.massActionDrift_apply,
    MassActionNetwork.massActionFlux_def, MassActionNetwork.complexMonomial_def,
    MassActionNetwork.stoichiometricMatrixRing_apply, taylorCubicTrimolecularNetwork,
    trimolComplexCol, Fin.sum_univ_succ, Fin.prod_univ_three] <;> ring

private def bimolComplexCol : Fin 17 → Fin 5 → ℕ :=
  ![![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1], ![2, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0],
    ![1, 0, 0, 1, 0], ![1, 0, 0, 0, 1], ![0, 1, 0, 1, 0], ![0, 1, 0, 0, 1], ![0, 0, 0, 1, 1],
    ![2, 0, 0, 1, 0], ![1, 0, 1, 0, 1]]
private def bimolSrc : Fin 21 → Fin 17 :=
  ![0, 1, 11, 8, 1, 2, 8, 7, 0, 9, 6, 4, 10, 12, 2, 14, 2, 11, 9, 5, 13]
private def bimolTgt : Fin 21 → Fin 17 :=
  ![1, 0, 5, 2, 8, 0, 1, 2, 3, 1, 15, 0, 1, 2, 12, 5, 13, 1, 16, 0, 2]
/-- 21-reaction, 5-species bimolecular quadraticization network. -/
noncomputable def taylorCubicBimolecularNetwork (μ : ℝ) :
    MassActionNetwork (Fin 5) (Fin 17) (Fin 21) ℝ :=
  ⟨Matrix.of fun i u ↦ bimolComplexCol u i, bimolSrc, bimolTgt,
    ![1, 1, 1, 1 / 2, 2, 2, 2, 1, μ⁻¹, μ⁻¹, 2, 3, 2, 3 / 2, 1, 1, μ⁻¹, 2 + μ⁻¹, 2, 2, 1]⟩
/-- Bimolecularity (`reactionOrder ≤ 2`), network axioms, and RRE
for `taylorCubicBimolecularNetwork μ`. -/
theorem taylorCubicBimolecular_properties (μ : ℝ) :
    IsLeeReactionNetwork (taylorCubicBimolecularNetwork μ) ∧
    (0 < μ → (taylorCubicBimolecularNetwork μ).HasPosRates) ∧
    (∀ j : Fin 21, reactionOrder (taylorCubicBimolecularNetwork μ) j ≤ 2) ∧
    (∀ x : Fin 5 → ℝ, (taylorCubicBimolecularNetwork μ).massActionDrift x =
      ![1 - x 0 - x 0 * x 4 - x 0 * x 1 / 2,
        2 * x 0 - 2 * x 1 - 2 * x 0 * x 1 - x 1 ^ 2, μ⁻¹ * (1 - x 0 * x 2),
        x 1 - 3 * x 3 - x 3 * x 4 - 3 * x 1 * x 3 / 2 + 2 * x 0 ^ 2 - 2 * x 0 * x 3,
        μ⁻¹ * x 1 + 2 * x 0 * x 2 - 2 * x 4 - (2 + μ⁻¹) * x 0 * x 4 - x 1 * x 4]) := by
  refine ⟨isLeeReactionNetwork_of_data _ _ _ _ (by decide), fun hμ j ↦ by
      have hμinv : 0 < μ⁻¹ := inv_pos.mpr hμ
      fin_cases j <;> simp [taylorCubicBimolecularNetwork] <;> linarith,
    reactionOrder_le_of_data _ _ _ _ (by decide), fun x ↦ ?_⟩
  ext i; fin_cases i <;> simp [MassActionNetwork.massActionDrift_apply,
    MassActionNetwork.massActionFlux_def, MassActionNetwork.complexMonomial_def,
    MassActionNetwork.stoichiometricMatrixRing_apply, taylorCubicBimolecularNetwork, bimolSrc,
    bimolTgt, bimolComplexCol, Fin.sum_univ_succ, Fin.prod_univ_succ] <;> ring
/-- Invariant-manifold preservation `x₃ = x₁ x₂`, `x₄ = x₂ y₁` on `[t₀, T]` and exact reduction of
`taylorCubicBimolecularNetwork μ` to `taylorCubicTrimolecularNetwork μ`. -/
theorem taylorCubicBimolecular_invariant_manifolds (μ : ℝ) {t₀ T : ℝ} {x : ℝ → Fin 5 → ℝ}
    (hx_cont : ∀ i : Fin 5, ContinuousOn (fun t ↦ x t i) (Icc t₀ T))
    (hx_sol : ∀ (t : ℝ), t ∈ Ioo t₀ T → ∀ i : Fin 5,
      HasDerivAt (fun τ ↦ x τ i) ((taylorCubicBimolecularNetwork μ).massActionDrift (x t) i) t)
    (hinit3 : x t₀ 3 = x t₀ 0 * x t₀ 1) (hinit4 : x t₀ 4 = x t₀ 1 * x t₀ 2) :
    (∀ t ∈ Icc t₀ T, x t 3 = x t 0 * x t 1 ∧ x t 4 = x t 1 * x t 2) ∧
    (∀ t ∈ Ioo t₀ T, ∀ i : Fin 3,
      HasDerivAt (fun τ ↦ x τ (Fin.castLE (by decide) i))
        ((taylorCubicTrimolecularNetwork μ).massActionDrift ![x t 0, x t 1, x t 2] i) t) := by
  have hdrift := (taylorCubicBimolecular_properties μ).2.2.2
  have hdrift_tri := (taylorCubicTrimolecular_properties μ).2.2.2
  have hd (t : ℝ) (i : Fin 5) := congrFun (hdrift (x t)) i
  have hw₃ : ∀ t ∈ Icc t₀ T, x t 3 - x t 0 * x t 1 = 0 :=
    eq_zero_on_Icc_of_hasDerivAt_mul ((hx_cont 3).sub ((hx_cont 0).mul (hx_cont 1)))
      (r := fun t ↦ -(3 + 2 * x t 0 + (3 / 2) * x t 1 + x t 4))
      (((continuousOn_const.add (continuousOn_const.mul (hx_cont 0))).add
        (continuousOn_const.mul (hx_cont 1))).add (hx_cont 4)).neg
      (sub_eq_zero.mpr hinit3) fun t ht ↦ by
        have h0 := hx_sol t ht 0; have h1 := hx_sol t ht 1; have h3 := hx_sol t ht 3
        simp only [hd, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          at h0 h1 h3
        convert h3.sub (h0.mul h1) using 1; ring
  have hw₄ : ∀ t ∈ Icc t₀ T, x t 4 - x t 1 * x t 2 = 0 :=
    eq_zero_on_Icc_of_hasDerivAt_mul ((hx_cont 4).sub ((hx_cont 1).mul (hx_cont 2)))
      (r := fun t ↦ -(2 + (2 + μ⁻¹) * x t 0 + x t 1))
      (((continuousOn_const.add (continuousOn_const.mul (hx_cont 0))).add (hx_cont 1))).neg
      (sub_eq_zero.mpr hinit4) fun t ht ↦ by
        have h1 := hx_sol t ht 1; have h2 := hx_sol t ht 2; have h4 := hx_sol t ht 4
        simp only [hd, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          at h1 h2 h4
        convert h4.sub (h1.mul h2) using 1; ring
  have hinv : ∀ t ∈ Icc t₀ T, x t 3 = x t 0 * x t 1 ∧ x t 4 = x t 1 * x t 2 := fun t ht ↦
    ⟨sub_eq_zero.mp (hw₃ t ht), sub_eq_zero.mp (hw₄ t ht)⟩
  refine ⟨hinv, fun t ht i ↦ ?_⟩
  have hx4 := (hinv t (Ioo_subset_Icc_self ht)).2
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · have h0 := hx_sol t ht 0; simp only [hd, Fin.isValue, Matrix.cons_val_zero] at h0
    change HasDerivAt (fun τ ↦ x τ 0)
      ((taylorCubicTrimolecularNetwork μ).massActionDrift ![x t 0, x t 1, x t 2] 0) t
    rw [congrFun (hdrift_tri ![x t 0, x t 1, x t 2]) 0]
    convert h0 using 1; dsimp; rw [hx4]; ring
  · have h1 := hx_sol t ht 1; rw [hdrift (x t)] at h1; rw [hdrift_tri]; exact h1
  · have h2 := hx_sol t ht 2; rw [hdrift (x t)] at h2; rw [hdrift_tri]; exact h2
  · omega

private def qssaCubicComplexCol : Fin 5 → Fin 2 → ℕ :=
  ![![0, 0], ![1, 0], ![2, 0], ![0, 1], ![1, 1]]
/-- Bimolecular QSSA variant `(V1)` (, `X₁ + Z →[k₃] 2 X₁`). -/
def taylorCubicQssaV1 (k₁ k₂ k₃ : ℝ) : MassActionNetwork (Fin 2) (Fin 5) (Fin 6) ℝ :=
  ⟨Matrix.of fun i u ↦ qssaCubicComplexCol u i, ![0, 1, 2, 2, 3, 4], ![1, 0, 1, 3, 2, 2],
    ![1, 1, 1, k₁, k₂, k₃]⟩
/-- Bimolecular QSSA variant `(V2)` (, `X₁ + Z →[k₃] Z`). -/
def taylorCubicQssaV2 (k₁ k₂ k₃ : ℝ) : MassActionNetwork (Fin 2) (Fin 5) (Fin 6) ℝ :=
  ⟨Matrix.of fun i u ↦ qssaCubicComplexCol u i, ![0, 1, 2, 2, 3, 4], ![1, 0, 1, 3, 2, 3],
    ![1, 1, 1, k₁, k₂, k₃]⟩
/-- Structural network properties of bimolecular QSSA variants `(V1)` and `(V2)`. -/
theorem taylorCubicQssa_network_properties {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    IsLeeReactionNetwork (taylorCubicQssaV1 k₁ k₂ k₃) ∧
    IsLeeReactionNetwork (taylorCubicQssaV2 k₁ k₂ k₃) ∧
    (taylorCubicQssaV1 k₁ k₂ k₃).HasPosRates ∧ (taylorCubicQssaV2 k₁ k₂ k₃).HasPosRates ∧
    (∀ j, reactionOrder (taylorCubicQssaV1 k₁ k₂ k₃) j ≤ 2) ∧
    (∀ j, reactionOrder (taylorCubicQssaV2 k₁ k₂ k₃) j ≤ 2) ∧
    (taylorCubicQssaV1 k₁ k₂ k₃).stoichiometricMatrix ≠
      (taylorCubicQssaV2 k₁ k₂ k₃).stoichiometricMatrix := by
  refine ⟨isLeeReactionNetwork_of_data _ _ _ _ (by decide),
    isLeeReactionNetwork_of_data _ _ _ _ (by decide),
    fun j ↦ by fin_cases j <;> simp [taylorCubicQssaV1, hk₁, hk₂, hk₃],
    fun j ↦ by fin_cases j <;> simp [taylorCubicQssaV2, hk₁, hk₂, hk₃],
    reactionOrder_le_of_data _ _ _ _ (by decide),
    reactionOrder_le_of_data _ _ _ _ (by decide), fun hmat ↦ ?_⟩
  have h05 := congrArg (fun M ↦ M 0 5) hmat
  simp [MassActionNetwork.stoichiometricMatrix_apply, taylorCubicQssaV1, taylorCubicQssaV2,
    qssaCubicComplexCol] at h05
/-- Slow dimer-conserved combination `ẋ₁ + 2 ż` and matched asymptotic QSSA reduction for `(V1)`
and `(V2)`. -/
theorem taylorCubicQssa_slowDrift (k₁ k₂ k₃ : ℝ) :
    (∀ x₁ z : ℝ,
      (taylorCubicQssaV1 k₁ k₂ k₃).massActionDrift ![x₁, z] 0 +
        2 * (taylorCubicQssaV1 k₁ k₂ k₃).massActionDrift ![x₁, z] 1 =
          1 - x₁ - x₁ ^ 2 + (1 - 2) * k₃ * x₁ * z ∧
      (taylorCubicQssaV2 k₁ k₂ k₃).massActionDrift ![x₁, z] 0 +
        2 * (taylorCubicQssaV2 k₁ k₂ k₃).massActionDrift ![x₁, z] 1 =
          1 - x₁ - x₁ ^ 2 + (1 - 2) * k₃ * x₁ * z) ∧
    (k₁ * k₃ / k₂ = 1 / 2 → (1 - 2 : ℝ) * (k₁ * k₃ / k₂) = -1 / 2 ∧
      ∀ x₁ : ℝ,
        (taylorCubicQssaV1 k₁ k₂ k₃).massActionDrift ![x₁, k₁ / k₂ * x₁ ^ 2] 0 +
          2 * (taylorCubicQssaV1 k₁ k₂ k₃).massActionDrift ![x₁, k₁ / k₂ * x₁ ^ 2] 1 =
            eval (fun _ ↦ x₁) (model3TaylorPoly 3 0) ∧
        (taylorCubicQssaV2 k₁ k₂ k₃).massActionDrift ![x₁, k₁ / k₂ * x₁ ^ 2] 0 +
          2 * (taylorCubicQssaV2 k₁ k₂ k₃).massActionDrift ![x₁, k₁ / k₂ * x₁ ^ 2] 1 =
            eval (fun _ ↦ x₁) (model3TaylorPoly 3 0)) := by
  let s1 (x₁ z : ℝ) := (taylorCubicQssaV1 k₁ k₂ k₃).massActionDrift ![x₁, z] 0 +
    2 * (taylorCubicQssaV1 k₁ k₂ k₃).massActionDrift ![x₁, z] 1
  let s2 (x₁ z : ℝ) := (taylorCubicQssaV2 k₁ k₂ k₃).massActionDrift ![x₁, z] 0 +
    2 * (taylorCubicQssaV2 k₁ k₂ k₃).massActionDrift ![x₁, z] 1
  have hslow (x₁ z : ℝ) : s1 x₁ z = 1 - x₁ - x₁ ^ 2 + (1 - 2) * k₃ * x₁ * z ∧
      s2 x₁ z = 1 - x₁ - x₁ ^ 2 + (1 - 2) * k₃ * x₁ * z := by
    refine ⟨?_, ?_⟩ <;> simp [s1, s2, MassActionNetwork.massActionDrift_apply,
      MassActionNetwork.massActionFlux_def, MassActionNetwork.complexMonomial_def,
      taylorCubicQssaV1, taylorCubicQssaV2, qssaCubicComplexCol, Fin.sum_univ_six,
      Fin.prod_univ_two] <;> ring
  refine ⟨hslow, fun hrate ↦ ⟨by linarith, fun x₁ ↦ ?_⟩⟩
  obtain ⟨h1, h2⟩ := hslow x₁ (k₁ / k₂ * x₁ ^ 2)
  have hmod3 : eval (fun _ ↦ x₁) (model3TaylorPoly 3 0) = 1 - x₁ - x₁ ^ 2 - 1 / 2 * x₁ ^ 3 := by
    simp [model3TaylorPoly, sum_range_succ]; ring
  have hcalc : (1 - 2 : ℝ) * k₃ * x₁ * (k₁ / k₂ * x₁ ^ 2) = -(1 / 2 * x₁ ^ 3) := by
    linear_combination -(x₁ ^ 3) * hrate
  change s1 x₁ (k₁ / k₂ * x₁ ^ 2) = _ ∧ s2 x₁ (k₁ / k₂ * x₁ ^ 2) = _
  rw [h1, h2, hmod3, hcalc]; exact ⟨by ring, by ring⟩
end Chapter6
end Papers.arxiv_2301_09987
