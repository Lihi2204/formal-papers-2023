module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05401.Defs
public import PaperLib.Analysis.PDE.Polyharmonic.Liouville

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Equivalence Between the Sphere GJMS PDE and the Euclidean Integral Equation

This module formalizes Subsection 2.2 ("From differential equations to integral equations") of
Hyder–Ngô, proving that for odd `n ≥ 3` with `n < 2m` and arbitrary `ε, α ∈ ℝ`, every positive
smooth solution `v : Sⁿ → ℝ` of `GjmsEq m n ε α v` transfers via stereographic projection to
solutions `uNorth m n v` and `uSouth m n v` of the polyharmonic integral equations
`u_N(x) = γ_{2m, n} ∫ ‖x - y‖^{2m - n} F_{ε, u_N}(y) dy` and similarly for `u_S`, with
`0 < gammaConst m n`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_05401.gammaConst_pos`: strict positivity `0 < gammaConst m n` for odd
  `3 ≤ n < 2 * m`.
* `Papers.arxiv_2307_05401.integrable_weighted_gjmsNonlinearRHS_uNorth`,
  `Papers.arxiv_2307_05401.integrable_weighted_gjmsNonlinearRHS_uSouth`: weighted `L¹(ℝⁿ)`
  integrability `(1 + ‖y‖^{2m - n}) ‖F_{ε, u}(y)‖ ∈ L¹(ℝⁿ)` ((2.2)).
* `Papers.arxiv_2307_05401.uTildeSouth_eq_kelvin_uTildeNorth`,
  `Papers.arxiv_2307_05401.uTildeNorth_eq_kelvin_uTildeSouth`: Kelvin inversion duality for
  the integral potentials `ũ_N` and `ũ_S` (Lemma 2.4).
* `Papers.arxiv_2307_05401.exists_poly_uNorth_sub_uTildeNorth`,
  `Papers.arxiv_2307_05401.exists_poly_uSouth_sub_uTildeSouth`: polynomiality of degree at most
  `2m - n` for `u_N - ũ_N` and `u_S - ũ_S` via Martinazzi's distributional Liouville theorem.
* `Papers.arxiv_2307_05401.uNorth_eq_uTildeNorth`,
  `Papers.arxiv_2307_05401.uSouth_eq_uTildeSouth`: vanishing of the residual polynomials by
  odd-degree parity along every ray, establishing `u_N = ũ_N` and `u_S = ũ_S` everywhere.
* `Papers.arxiv_2307_05401.gjmsEq_imp_integralEq_north`,
  `Papers.arxiv_2307_05401.gjmsEq_imp_integralEq_south`: full PDE-to-integral-equation theorem
  (Theorem 2.2).
* `Papers.arxiv_2307_05401.conformalFactor_integral_identity`: specialization to `v ≡ 1` and
  `ε = 0`.
* `Papers.arxiv_2307_05401.exists_conformalBounds_uNorth`,
  `Papers.arxiv_2307_05401.exists_conformalBounds_uSouth`: conformal two-sided bound bridge from
  positive continuous sphere functions `v : Sⁿ → ℝ`.

## Source correspondence

`main.tex` (`arXiv:2307.05401`), Section 2.2:
* Theorem 2.2 ((2.1)):
  `Papers.arxiv_2307_05401.gjmsEq_imp_integralEq_north`,
  `Papers.arxiv_2307_05401.gjmsEq_imp_integralEq_south`.
* Equation (2.2):
  `Papers.arxiv_2307_05401.integrable_weighted_gjmsNonlinearRHS_uNorth`,
  `Papers.arxiv_2307_05401.integrable_weighted_gjmsNonlinearRHS_uSouth`.
* Lemma 2.4:
  `Papers.arxiv_2307_05401.uTildeSouth_eq_kelvin_uTildeNorth`,
  `Papers.arxiv_2307_05401.uTildeNorth_eq_kelvin_uTildeSouth`.
* Unlabelled polynomiality and vanishing lemmas (Subsection 2.2):
  `Papers.arxiv_2307_05401.exists_poly_uNorth_sub_uTildeNorth`,
  `Papers.arxiv_2307_05401.exists_poly_uSouth_sub_uTildeSouth`,
  `Papers.arxiv_2307_05401.uNorth_eq_uTildeNorth`,
  `Papers.arxiv_2307_05401.uSouth_eq_uTildeSouth`.
* Unlabelled positivity lemma and constant-solution identity (Subsection 2.2):
  `Papers.arxiv_2307_05401.gammaConst_pos`,
  `Papers.arxiv_2307_05401.conformalFactor_integral_identity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05401

open ConformalGeometry InnerProductSpace MeasureTheory Metric PaperLib Set TauCeti TopologicalSpace
open scoped ContDiff Distributions Laplacian Manifold RealInnerProductSpace

/-! ### Section 1: Positivity of `gammaConst` -/

/-- Strict positivity `0 < gammaConst m n` for odd `n ≥ 3` with `n < 2 * m`. -/
theorem gammaConst_pos {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m) :
    0 < gammaConst m n := by
  rw [gammaConst_def, half_sub_mul_gjmsQCurvature hnm.ne]
  exact polyharmonicFundConst_mul_gammaRatio_pos hodd hn hnm

/-! ### Section 2: Weighted Integrability and Kelvin Duality of `ũ_N, ũ_S` -/

private lemma exists_sphere_bounds_of_continuous_pos {n : ℕ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ p, 0 < v p) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ p, c₀ ≤ v p ∧ v p ≤ C₀ := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have hne : (Set.univ : Set S).Nonempty := ⟨northPole n, trivial⟩
  obtain ⟨pMin, _, hpMin⟩ := isCompact_univ.exists_isMinOn hne hv_cont.continuousOn
  obtain ⟨pMax, _, hpMax⟩ := isCompact_univ.exists_isMaxOn hne hv_cont.continuousOn
  refine ⟨v pMin, v pMax, hv_pos pMin, hv_pos pMax, fun p ↦ ⟨hpMin trivial, hpMax trivial⟩⟩

/-- Conformal two-sided bound bridge for `uNorth` from any positive continuous function `v` on
`Sⁿ`. -/
theorem exists_conformalBounds_uNorth {m n : ℕ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ p, 0 < v p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x,
      C⁻¹ * stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) ≤ uNorth m n v x ∧
        uNorth m n v x ≤ C * stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) := by
  obtain ⟨c₀, C₀, hc₀, _, hv_bds⟩ := exists_sphere_bounds_of_continuous_pos hv_cont hv_pos
  let C : ℝ := max 1 (max c₀⁻¹ C₀)
  have hC : 1 ≤ C := le_max_left _ _
  have hc₀_inv : C⁻¹ ≤ c₀ := by
    have hle : c₀⁻¹ ≤ C := (le_max_left c₀⁻¹ C₀).trans (le_max_right 1 _)
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hc₀) hle
  have hC₀_le : C₀ ≤ C := (le_max_right c₀⁻¹ C₀).trans (le_max_right 1 _)
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hf_pos : 0 < stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) :=
    Real.rpow_pos_of_pos (stereoConformalFactor_pos x) _
  obtain ⟨hlo, hhi⟩ := hv_bds (stereoNorthInv n x)
  rw [uNorth_apply]
  constructor
  · rw [mul_comm (C⁻¹)]
    exact mul_le_mul_of_nonneg_left (hc₀_inv.trans hlo) hf_pos.le
  · rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hhi.trans hC₀_le) hf_pos.le

/-- Conformal two-sided bound bridge for `uSouth` from any positive continuous function `v` on
`Sⁿ`. -/
theorem exists_conformalBounds_uSouth {m n : ℕ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ p, 0 < v p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x,
      C⁻¹ * stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) ≤ uSouth m n v x ∧
        uSouth m n v x ≤ C * stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) := by
  obtain ⟨c₀, C₀, hc₀, _, hv_bds⟩ := exists_sphere_bounds_of_continuous_pos hv_cont hv_pos
  let C : ℝ := max 1 (max c₀⁻¹ C₀)
  have hC : 1 ≤ C := le_max_left _ _
  have hc₀_inv : C⁻¹ ≤ c₀ := by
    have hle : c₀⁻¹ ≤ C := (le_max_left c₀⁻¹ C₀).trans (le_max_right 1 _)
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hc₀) hle
  have hC₀_le : C₀ ≤ C := (le_max_right c₀⁻¹ C₀).trans (le_max_right 1 _)
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hf_pos : 0 < stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) :=
    Real.rpow_pos_of_pos (stereoConformalFactor_pos x) _
  obtain ⟨hlo, hhi⟩ := hv_bds (stereoSouthInv n x)
  rw [uSouth_apply]
  constructor
  · rw [mul_comm (C⁻¹)]
    exact mul_le_mul_of_nonneg_left (hc₀_inv.trans hlo) hf_pos.le
  · rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hhi.trans hC₀_le) hf_pos.le

private lemma exists_abs_gjmsNonlinearRHS_le_of_continuous_pos {m n : ℕ} {ε α : ℝ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ p, 0 < v p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x, ∃ p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        gjmsNonlinearRHS m n ε α u x =
          stereoConformalFactor x ^ (((n : ℝ) + 2 * m) / 2) * (ε * v p + (v p) ^ (-α))) →
      ∀ x, |gjmsNonlinearRHS m n ε α u x| ≤
        M * stereoConformalFactor x ^ (((n : ℝ) + 2 * m) / 2) := by
  obtain ⟨c₀, C₀, hc₀, _, hv_bds⟩ := exists_sphere_bounds_of_continuous_pos hv_cont hv_pos
  set A : ℝ := |ε| * C₀ + max (c₀ ^ (-α)) (C₀ ^ (-α))
  refine ⟨A, by positivity, fun u hu x ↦ ?_⟩
  obtain ⟨p, hp⟩ := hu x
  have hvp_lo : c₀ ≤ v p := (hv_bds p).1
  have hvp_hi : v p ≤ C₀ := (hv_bds p).2
  have hrpow_le : (v p) ^ (-α) ≤ max (c₀ ^ (-α)) (C₀ ^ (-α)) := by
    by_cases hα : 0 ≤ -α
    · exact (Real.rpow_le_rpow (hv_pos p).le hvp_hi hα).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hc₀ hvp_lo (not_le.mp hα).le).trans (le_max_left _ _)
  have habs_val : |ε * v p + (v p) ^ (-α)| ≤ A := by
    calc |ε * v p + (v p) ^ (-α)|
        ≤ |ε * v p| + |(v p) ^ (-α)| := abs_add_le _ _
      _ = |ε| * v p + (v p) ^ (-α) := by
          rw [abs_mul, abs_of_pos (hv_pos p), abs_of_pos (Real.rpow_pos_of_pos (hv_pos p) (-α))]
      _ ≤ |ε| * C₀ + max (c₀ ^ (-α)) (C₀ ^ (-α)) := by gcongr
  rw [hp, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (stereoConformalFactor_pos x) _)]
  calc stereoConformalFactor x ^ (((n : ℝ) + 2 * m) / 2) * |ε * v p + (v p) ^ (-α)|
      ≤ stereoConformalFactor x ^ (((n : ℝ) + 2 * m) / 2) * A :=
        mul_le_mul_of_nonneg_left habs_val
          (Real.rpow_pos_of_pos (stereoConformalFactor_pos x) _).le
    _ = A * stereoConformalFactor x ^ (((n : ℝ) + 2 * m) / 2) := mul_comm _ _

private lemma integrable_weighted_stereoConformalFactor_rpow {m n : ℕ} (hn : 1 ≤ n)
    (hnm : n < 2 * m) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ (2 * m - n : ℕ)) *
        stereoConformalFactor y ^ (((n : ℝ) + 2 * m) / 2)) volume := by
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ((2 : ℝ) ^ (((n : ℝ) + 2 * m) / 2 + 1)) * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ))) volume := by
    refine Integrable.const_mul ?_ _
    have hr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < 2 * (n : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hint := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin n))
      (μ := volume) hr
    refine hint.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [show -(2 * (n : ℝ)) / 2 = -(n : ℝ) by ring]
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ (2 * m - n : ℕ)) *
        stereoConformalFactor y ^ (((n : ℝ) + 2 * m) / 2)) volume :=
    ((continuous_const.add (continuous_norm.pow _)).mul
      (continuous_stereoConformalFactor.rpow_const fun y ↦
        Or.inl (stereoConformalFactor_pos y).ne')).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  have hf_pos : 0 < stereoConformalFactor y := stereoConformalFactor_pos y
  have hf_rpow_pos : 0 < stereoConformalFactor y ^ (((n : ℝ) + 2 * m) / 2) :=
    Real.rpow_pos_of_pos hf_pos _
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hf_rpow_pos.le)]
  have hf_eq : stereoConformalFactor y ^ (((n : ℝ) + 2 * m) / 2) =
      (2 : ℝ) ^ (((n : ℝ) + 2 * m) / 2) *
        (1 + ‖y‖ ^ 2) ^ (-(((n : ℝ) + 2 * m) / 2)) := by
    rw [stereoConformalFactor_def, Real.div_rpow (by norm_num) (by positivity),
      div_eq_mul_inv, Real.rpow_neg (by positivity)]
  have h1y_pos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hpow_le : 1 + ‖y‖ ^ (2 * m - n : ℕ) ≤ 2 * (1 + ‖y‖ ^ 2) ^ (((2 * m : ℝ) - n) / 2) := by
    have h1 : 1 ≤ (1 + ‖y‖ ^ 2) ^ (((2 * m : ℝ) - n) / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖y‖]) (by
        have hnm' : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
        linarith)
    have h2 : ‖y‖ ^ (2 * m - n : ℕ) ≤ (1 + ‖y‖ ^ 2) ^ (((2 * m : ℝ) - n) / 2) := by
      have hsub : ((2 * m - n : ℕ) : ℝ) = (2 * m : ℝ) - n := by
        rw [Nat.cast_sub hnm.le]; push_cast; ring
      rw [← Real.rpow_natCast ‖y‖ (2 * m - n), hsub]
      calc ‖y‖ ^ ((2 * m : ℝ) - n)
          = (‖y‖ ^ (2 : ℝ)) ^ (((2 * m : ℝ) - n) / 2) := by
              rw [← Real.rpow_mul (norm_nonneg y)]
              congr 1; ring
        _ = (‖y‖ ^ 2) ^ (((2 * m : ℝ) - n) / 2) := by rw [Real.rpow_two]
        _ ≤ (1 + ‖y‖ ^ 2) ^ (((2 * m : ℝ) - n) / 2) :=
            Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg ‖y‖]) (by
              have hnm' : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
              linarith)
    linarith
  have hexp_sum : (((2 * m : ℝ) - n) / 2) + (-(((n : ℝ) + 2 * m) / 2)) = -(n : ℝ) := by ring
  calc (1 + ‖y‖ ^ (2 * m - n : ℕ)) * stereoConformalFactor y ^ (((n : ℝ) + 2 * m) / 2)
      ≤ (2 * (1 + ‖y‖ ^ 2) ^ (((2 * m : ℝ) - n) / 2)) *
          ((2 : ℝ) ^ (((n : ℝ) + 2 * m) / 2) *
            (1 + ‖y‖ ^ 2) ^ (-(((n : ℝ) + 2 * m) / 2))) := by
        rw [hf_eq]
        exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = (2 * (2 : ℝ) ^ (((n : ℝ) + 2 * m) / 2)) *
          ((1 + ‖y‖ ^ 2) ^ (((2 * m : ℝ) - n) / 2) *
            (1 + ‖y‖ ^ 2) ^ (-(((n : ℝ) + 2 * m) / 2))) := by ring
    _ = ((2 : ℝ) ^ (((n : ℝ) + 2 * m) / 2 + 1)) * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ)) := by
        rw [← Real.rpow_add h1y_pos, hexp_sum, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_one]
        ring

private lemma aesm_gjmsNonlinearRHS_of_continuous_pos {m n : ℕ} {ε α : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u) (hu_pos : ∀ y, 0 < u y) :
    AEStronglyMeasurable (gjmsNonlinearRHS m n ε α u) volume := by
  have hcont : Continuous (gjmsNonlinearRHS m n ε α u) := by
    rw [funext (gjmsNonlinearRHS_def m n ε α u)]
    have hcf : Continuous (stereoConformalFactor (n := n)) := continuous_stereoConformalFactor
    exact ((continuous_const.mul (hcf.pow (2 * m))).mul hu_cont).add
      ((hcf.rpow_const fun y ↦ Or.inl (stereoConformalFactor_pos y).ne').mul
        (hu_cont.rpow_const fun y ↦ Or.inl (hu_pos y).ne'))
  exact hcont.aestronglyMeasurable

/-- Weighted integrability `(1 + ‖y‖^{2m - n}) ‖F_{ε, u_N}(y)‖ ∈ L¹(ℝⁿ)` for any positive
continuous `v : Sⁿ → ℝ`, `n ≥ 1`, `n < 2m`, and arbitrary `ε, α ∈ ℝ`. -/
theorem integrable_weighted_gjmsNonlinearRHS_uNorth {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    (ε α : ℝ) {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ p, 0 < v p) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖gjmsNonlinearRHS m n ε α (uNorth m n v) y‖) volume := by
  obtain ⟨M, _, hM⟩ := exists_abs_gjmsNonlinearRHS_le_of_continuous_pos
    (m := m) (n := n) (ε := ε) (α := α) hv_cont hv_pos
  have hbound : ∀ x, |gjmsNonlinearRHS m n ε α (uNorth m n v) x| ≤
      M * stereoConformalFactor x ^ (((n : ℝ) + 2 * m) / 2) :=
    hM (uNorth m n v) fun x ↦ ⟨stereoNorthInv n x, gjmsNonlinearRHS_uNorth_eq hv_pos x⟩
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖gjmsNonlinearRHS m n ε α (uNorth m n v) y‖) volume :=
    ((continuous_const.add (continuous_norm.pow _)).aestronglyMeasurable).mul
      (aesm_gjmsNonlinearRHS_of_continuous_pos (continuous_uNorth hv_cont)
        (uNorth_pos hv_pos)).norm
  refine ((integrable_weighted_stereoConformalFactor_rpow hn hnm).const_mul M).mono' hmeas
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), Real.norm_eq_abs]
  calc (1 + ‖y‖ ^ (2 * m - n : ℕ)) * |gjmsNonlinearRHS m n ε α (uNorth m n v) y|
      ≤ (1 + ‖y‖ ^ (2 * m - n : ℕ)) *
          (M * stereoConformalFactor y ^ (((n : ℝ) + 2 * m) / 2)) :=
        mul_le_mul_of_nonneg_left (hbound y) (by positivity)
    _ = M * ((1 + ‖y‖ ^ (2 * m - n : ℕ)) *
          stereoConformalFactor y ^ (((n : ℝ) + 2 * m) / 2)) := by ring

/-- Weighted integrability `(1 + ‖y‖^{2m - n}) ‖F_{ε, u_S}(y)‖ ∈ L¹(ℝⁿ)` for any positive
continuous `v : Sⁿ → ℝ`, `n ≥ 1`, `n < 2m`, and arbitrary `ε, α ∈ ℝ`. -/
theorem integrable_weighted_gjmsNonlinearRHS_uSouth {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    (ε α : ℝ) {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ p, 0 < v p) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖gjmsNonlinearRHS m n ε α (uSouth m n v) y‖) volume := by
  obtain ⟨M, _, hM⟩ := exists_abs_gjmsNonlinearRHS_le_of_continuous_pos
    (m := m) (n := n) (ε := ε) (α := α) hv_cont hv_pos
  have hbound : ∀ x, |gjmsNonlinearRHS m n ε α (uSouth m n v) x| ≤
      M * stereoConformalFactor x ^ (((n : ℝ) + 2 * m) / 2) :=
    hM (uSouth m n v) fun x ↦ ⟨stereoSouthInv n x, gjmsNonlinearRHS_uSouth_eq hv_pos x⟩
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖gjmsNonlinearRHS m n ε α (uSouth m n v) y‖) volume :=
    ((continuous_const.add (continuous_norm.pow _)).aestronglyMeasurable).mul
      (aesm_gjmsNonlinearRHS_of_continuous_pos (continuous_uSouth hv_cont)
        (uSouth_pos hv_pos)).norm
  refine ((integrable_weighted_stereoConformalFactor_rpow hn hnm).const_mul M).mono' hmeas
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), Real.norm_eq_abs]
  calc (1 + ‖y‖ ^ (2 * m - n : ℕ)) * |gjmsNonlinearRHS m n ε α (uSouth m n v) y|
      ≤ (1 + ‖y‖ ^ (2 * m - n : ℕ)) *
          (M * stereoConformalFactor y ^ (((n : ℝ) + 2 * m) / 2)) :=
        mul_le_mul_of_nonneg_left (hbound y) (by positivity)
    _ = M * ((1 + ‖y‖ ^ (2 * m - n : ℕ)) *
          stereoConformalFactor y ^ (((n : ℝ) + 2 * m) / 2)) := by ring

/-- Kelvin inversion relation between `uTildeSouth` and `uTildeNorth`:
`ũ_S(x) = ‖x‖^{2m - n} ũ_N(x / ‖x‖²)` for `1 ≤ n ≤ 2m`, `v > 0`, and `x ≠ 0`. -/
theorem uTildeSouth_eq_kelvin_uTildeNorth {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ 2 * m)
    (ε α : ℝ) {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv_pos : ∀ p, 0 < v p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    uTildeSouth m n ε α v x = ‖x‖ ^ (2 * m - n : ℕ) * uTildeNorth m n ε α v ((‖x‖ ^ 2)⁻¹ • x) := by
  rw [uTildeSouth_apply, uTildeNorth_apply]
  have hint := integral_gjmsNonlinearRHS_inversion (m := m) (n := n) (ε := ε) (α := α)
    hn hnm hx (fun z _ ↦ uNorth_pos hv_pos z) (fun z hz ↦ uSouth_eq_kelvin_uNorth hnm v hz)
  calc gammaConst m n *
        ∫ z, ‖x - z‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α (uSouth m n v) z
      = gammaConst m n *
          (‖x‖ ^ (2 * m - n : ℕ) *
            ∫ y, ‖(‖x‖ ^ 2)⁻¹ • x - y‖ ^ (2 * m - n : ℕ) *
              gjmsNonlinearRHS m n ε α (uNorth m n v) y) := by rw [hint]
    _ = ‖x‖ ^ (2 * m - n : ℕ) *
          (gammaConst m n *
            ∫ y, ‖(‖x‖ ^ 2)⁻¹ • x - y‖ ^ (2 * m - n : ℕ) *
              gjmsNonlinearRHS m n ε α (uNorth m n v) y) := by ring

/-- Symmetric Kelvin inversion relation between `uTildeNorth` and `uTildeSouth`:
`ũ_N(x) = ‖x‖^{2m - n} ũ_S(x / ‖x‖²)` for `1 ≤ n ≤ 2m`, `v > 0`, and `x ≠ 0`. -/
theorem uTildeNorth_eq_kelvin_uTildeSouth {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ 2 * m)
    (ε α : ℝ) {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv_pos : ∀ p, 0 < v p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    uTildeNorth m n ε α v x = ‖x‖ ^ (2 * m - n : ℕ) * uTildeSouth m n ε α v ((‖x‖ ^ 2)⁻¹ • x) := by
  rw [uTildeNorth_apply, uTildeSouth_apply]
  have hint := integral_gjmsNonlinearRHS_inversion (m := m) (n := n) (ε := ε) (α := α)
    hn hnm hx (fun z _ ↦ uSouth_pos hv_pos z) (fun z hz ↦ uNorth_eq_kelvin_uSouth hnm v hz)
  calc gammaConst m n *
        ∫ z, ‖x - z‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α (uNorth m n v) z
      = gammaConst m n *
          (‖x‖ ^ (2 * m - n : ℕ) *
            ∫ y, ‖(‖x‖ ^ 2)⁻¹ • x - y‖ ^ (2 * m - n : ℕ) *
              gjmsNonlinearRHS m n ε α (uSouth m n v) y) := by rw [hint]
    _ = ‖x‖ ^ (2 * m - n : ℕ) *
          (gammaConst m n *
            ∫ y, ‖(‖x‖ ^ 2)⁻¹ • x - y‖ ^ (2 * m - n : ℕ) *
              gjmsNonlinearRHS m n ε α (uSouth m n v) y) := by ring

/-! ### Section 3: Polynomiality of `u_N - ũ_N` and `u_S - ũ_S` -/

private lemma polyharmonicPotential_scaled_eq_uTildeNorth {m n : ℕ} {ε α : ℝ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    polyharmonicPotential m n
        (fun y ↦ (((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n *
          gjmsNonlinearRHS m n ε α (uNorth m n v) y) x =
      uTildeNorth m n ε α v x := by
  rw [polyharmonicPotential_const_mul, polyharmonicPotential_eq_mul_integral, uTildeNorth_apply,
    gammaConst_def]
  ring

private lemma polyharmonicPotential_scaled_eq_uTildeSouth {m n : ℕ} {ε α : ℝ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    polyharmonicPotential m n
        (fun y ↦ (((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n *
          gjmsNonlinearRHS m n ε α (uSouth m n v) y) x =
      uTildeSouth m n ε α v x := by
  rw [polyharmonicPotential_const_mul, polyharmonicPotential_eq_mul_integral, uTildeSouth_apply,
    gammaConst_def]
  ring

private lemma exists_growth_stereo_pullback {m n : ℕ} (hnm : n ≤ 2 * m)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ p, 0 < v p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_eq : ∀ x, ∃ p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      u x = stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) * v p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ (2 * m - n : ℕ)) := by
  obtain ⟨c₀, C₀, _, hC₀, hv_bds⟩ := exists_sphere_bounds_of_continuous_pos hv_cont hv_pos
  have hsub : ((2 * m - n : ℕ) : ℝ) = (2 * m : ℝ) - n := by
    rw [Nat.cast_sub hnm]; push_cast; ring
  refine ⟨C₀, hC₀.le, fun x ↦ ?_⟩
  obtain ⟨p, hp⟩ := hu_eq x
  have hvp_pos : 0 < v p := hv_pos p
  have hvp_le : v p ≤ C₀ := (hv_bds p).2
  have hf_pos : 0 < stereoConformalFactor x := stereoConformalFactor_pos x
  have hfactor : stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) =
      (2 : ℝ) ^ (((n : ℝ) - 2 * m) / 2) * (1 + ‖x‖ ^ 2) ^ (((2 * m : ℝ) - n) / 2) := by
    rw [stereoConformalFactor_def, Real.div_rpow (by norm_num) (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity)]
    congr 2; ring
  have h1x_le : (1 + ‖x‖ ^ 2) ^ (((2 * m : ℝ) - n) / 2) ≤
      (2 : ℝ) ^ (((2 * m : ℝ) - n) / 2) * (1 + ‖x‖ ^ (2 * m - n : ℕ)) := by
    have hpow0 : (0 : ℝ) ≤ ((2 * m : ℝ) - n) / 2 := by
      have hnm' : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnm
      linarith
    by_cases hx1 : ‖x‖ ≤ 1
    · have hsq_le : 1 + ‖x‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg x]
      have hle1 : (1 + ‖x‖ ^ 2) ^ (((2 * m : ℝ) - n) / 2) ≤ (2 : ℝ) ^ (((2 * m : ℝ) - n) / 2) :=
        Real.rpow_le_rpow (by positivity) hsq_le hpow0
      have h1x : (1 : ℝ) ≤ 1 + ‖x‖ ^ (2 * m - n : ℕ) := by
        linarith [pow_nonneg (norm_nonneg x) (2 * m - n)]
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (((2 * m : ℝ) - n) / 2)]
    · push Not at hx1
      have hsq_le : 1 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith
      calc (1 + ‖x‖ ^ 2) ^ (((2 * m : ℝ) - n) / 2)
          ≤ (2 * ‖x‖ ^ 2) ^ (((2 * m : ℝ) - n) / 2) :=
            Real.rpow_le_rpow (by positivity) hsq_le hpow0
        _ = (2 : ℝ) ^ (((2 * m : ℝ) - n) / 2) * ‖x‖ ^ (2 * m - n : ℕ) := by
            rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_two ‖x‖,
              ← Real.rpow_mul (norm_nonneg x), ← Real.rpow_natCast ‖x‖ (2 * m - n), hsub]
            congr 2; ring
        _ ≤ (2 : ℝ) ^ (((2 * m : ℝ) - n) / 2) * (1 + ‖x‖ ^ (2 * m - n : ℕ)) := by
            gcongr; linarith
  have hexp2 : (2 : ℝ) ^ (((n : ℝ) - 2 * m) / 2) * (2 : ℝ) ^ (((2 * m : ℝ) - n) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hsum : (((n : ℝ) - 2 * m) / 2) + (((2 * m : ℝ) - n) / 2) = 0 := by ring
    rw [hsum, Real.rpow_zero]
  rw [hp, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hf_pos _), abs_of_pos hvp_pos, hfactor]
  calc (2 : ℝ) ^ (((n : ℝ) - 2 * m) / 2) * (1 + ‖x‖ ^ 2) ^ (((2 * m : ℝ) - n) / 2) * v p
      ≤ (2 : ℝ) ^ (((n : ℝ) - 2 * m) / 2) *
          ((2 : ℝ) ^ (((2 * m : ℝ) - n) / 2) * (1 + ‖x‖ ^ (2 * m - n : ℕ))) * C₀ := by
        gcongr
    _ = C₀ * ((2 : ℝ) ^ (((n : ℝ) - 2 * m) / 2) * (2 : ℝ) ^ (((2 * m : ℝ) - n) / 2)) *
          (1 + ‖x‖ ^ (2 * m - n : ℕ)) := by ring
    _ = C₀ * (1 + ‖x‖ ^ (2 * m - n : ℕ)) := by rw [hexp2, mul_one]

private lemma hasCompactSupport_iteratedLaplacian_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) {f : E → ℝ}
    (hc : HasCompactSupport f) : HasCompactSupport (iteratedLaplacian k f) := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [iteratedLaplacian_succ]
    exact HasCompactSupport.laplacian ih

private lemma integral_iteratedLaplacian_mul_eq_integral_mul_iteratedLaplacian {n : ℕ}
    (k : ℕ) {φ u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : ContDiff ℝ (2 * k : ℕ) u) :
    ∫ x, iteratedLaplacian k φ x * u x = ∫ x, φ x * iteratedLaplacian k u x := by
  induction k generalizing φ u with
  | zero => simp [iteratedLaplacian_zero]
  | succ k ih =>
    have hu2 : ContDiffOn ℝ 2 u (⊤ : Opens (EuclideanSpace ℝ (Fin n))) :=
      (hu.of_le (by exact_mod_cast (show 2 ≤ 2 * (k + 1) by omega))).contDiffOn
    have hu_lap : ContDiff ℝ (2 * k : ℕ) (Δ u) := by
      refine hu.laplacian ?_
      have hcast : 2 * k + 2 = 2 * (k + 1) := by omega
      have hcast' : ((2 * k : ℕ) : WithTop ℕ∞) + 2 = ((2 * (k + 1) : ℕ) : WithTop ℕ∞) := by
        rw [← hcast, Nat.cast_add]; rfl
      exact hcast'.le
    let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
      ⟨iteratedLaplacian k φ,
        hφ.iteratedLaplacian (WithTop.coe_le_coe.mpr le_top),
        hasCompactSupport_iteratedLaplacian_local k hc, subset_univ _⟩
    have hgreen := hu2.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
    simp only [smul_eq_mul] at hgreen
    have hstep : (fun x ↦ iteratedLaplacian (k + 1) φ x * u x) =
        fun x ↦ Δ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x * u x := by
      ext x; rw [iteratedLaplacian_succ]; rfl
    rw [hstep, hgreen]
    have hstep' : (fun x ↦ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x * Δ u x) =
        fun x ↦ iteratedLaplacian k φ x * Δ u x := rfl
    rw [hstep', ih hφ hc hu_lap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [iteratedLaplacian_succ']

private lemma exists_poly_sub_polyharmonicPotential_of_pde {m n : ℕ}
    (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m)
    {u F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiff ℝ (2 * m : ℕ) u)
    (hu_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C * (1 + ‖x‖ ^ (2 * m - n : ℕ)))
    (hFm : AEStronglyMeasurable F volume)
    (hF_int : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖F y‖) volume)
    (hpde : ∀ x, (-1 : ℝ) ^ m * iteratedLaplacian m u x = F x) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ 2 * m - n ∧
      ∀ x, u x - polyharmonicPotential m n F x = MvPolynomial.eval (fun i ↦ x i) p := by
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - polyharmonicPotential m n F x
  have hw_cont : Continuous w :=
    hu_cd.continuous.sub (continuous_polyharmonicPotential hFm hF_int)
  obtain ⟨C₁, hC₁, hC₁_le⟩ := hu_growth
  obtain ⟨C₂, hC₂, hC₂_le⟩ := polyharmonicPotential_growth hF_int
  have hw_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |w x| ≤ C * (1 + ‖x‖ ^ (2 * m - n : ℕ)) := by
    refine ⟨C₁ + C₂, by linarith, fun x ↦ ?_⟩
    calc |w x| = |u x - polyharmonicPotential m n F x| := rfl
      _ ≤ |u x| + |polyharmonicPotential m n F x| := abs_sub _ _
      _ ≤ C₁ * (1 + ‖x‖ ^ (2 * m - n : ℕ)) + C₂ * (1 + ‖x‖ ^ (2 * m - n : ℕ)) := by
          gcongr <;> [exact hC₁_le x; exact hC₂_le x]
      _ = (C₁ + C₂) * (1 + ‖x‖ ^ (2 * m - n : ℕ)) := by ring
  have hw_dist : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, (-1 : ℝ) ^ m * iteratedLaplacian m φ x * w x = 0 := fun φ hφ hc ↦ by
    have hLφ_cont : Continuous (iteratedLaplacian m φ) :=
      (hφ.iteratedLaplacian (k := 0) (WithTop.coe_le_coe.mpr le_top)).continuous
    have hLφ_cs : HasCompactSupport (iteratedLaplacian m φ) :=
      hasCompactSupport_iteratedLaplacian_local m hc
    have hu_int : Integrable (fun x ↦ (-1 : ℝ) ^ m * iteratedLaplacian m φ x * u x) volume :=
      ((continuous_const.mul hLφ_cont).mul hu_cd.continuous).integrable_of_hasCompactSupport
        ((hLφ_cs.comp_left (g := fun t ↦ (-1 : ℝ) ^ m * t) (mul_zero _)).mul_right)
    have hpot_cont : Continuous (polyharmonicPotential m n F) :=
      continuous_polyharmonicPotential hFm hF_int
    have hpot_int : Integrable
        (fun x ↦ (-1 : ℝ) ^ m * iteratedLaplacian m φ x * polyharmonicPotential m n F x) volume :=
      ((continuous_const.mul hLφ_cont).mul hpot_cont).integrable_of_hasCompactSupport
        ((hLφ_cs.comp_left (g := fun t ↦ (-1 : ℝ) ^ m * t) (mul_zero _)).mul_right)
    have hw_split : (fun x ↦ (-1 : ℝ) ^ m * iteratedLaplacian m φ x * w x) =
        fun x ↦ (-1 : ℝ) ^ m * iteratedLaplacian m φ x * u x -
          (-1 : ℝ) ^ m * iteratedLaplacian m φ x * polyharmonicPotential m n F x := by
      ext x; dsimp only [w]; ring
    have hgreen : ∫ x, (-1 : ℝ) ^ m * iteratedLaplacian m φ x * u x = ∫ x, φ x * F x := by
      have hpull : (fun x : EuclideanSpace ℝ (Fin n) ↦
            (-1 : ℝ) ^ m * iteratedLaplacian m φ x * u x) =
          fun x ↦ (-1 : ℝ) ^ m * (iteratedLaplacian m φ x * u x) := by
        ext x; ring
      rw [hpull, integral_const_mul,
        integral_iteratedLaplacian_mul_eq_integral_mul_iteratedLaplacian m hφ hc hu_cd,
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← hpde x]
      ring
    have hpot_eq := integral_iteratedLaplacian_mul_polyharmonicPotential hodd hn hnm hFm hF_int
      (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hc
    rw [hw_split, integral_sub hu_int hpot_int, hgreen, hpot_eq, sub_self]
  exact exists_mvPolynomial_of_signed_distributional_polyharmonic_growth
    hn1 hm1 hw_cont hw_growth hw_dist

/-- Polynomiality of `uNorth m n v - uTildeNorth m n ε α v` of total degree at most `2m - n`
for odd `3 ≤ n < 2m` and any positive smooth solution `v` of `GjmsEq m n ε α v`. -/
theorem exists_poly_uNorth_sub_uTildeNorth {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) (ε α : ℝ)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ p, 0 < v p) (hsol : GjmsEq m n ε α v) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ 2 * m - n ∧
      ∀ x, uNorth m n v x - uTildeNorth m n ε α v x = MvPolynomial.eval (fun i ↦ x i) p := by
  set c : ℝ := (((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ c * gjmsNonlinearRHS m n ε α (uNorth m n v) y
  have hn1 : 1 ≤ n := by omega
  have hF_meas : AEStronglyMeasurable F volume :=
    (aesm_gjmsNonlinearRHS_of_continuous_pos (continuous_uNorth hv.continuous)
      (uNorth_pos hv_pos)).const_mul c
  have hF_int : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖F y‖) volume := by
    have hint := integrable_weighted_gjmsNonlinearRHS_uNorth hn1 hnm ε α hv.continuous hv_pos
    refine (hint.const_mul |c|).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [F]
    rw [norm_mul, Real.norm_eq_abs c]
    ring
  have hu_cd : ContDiff ℝ (2 * m : ℕ) (uNorth m n v) :=
    (contDiff_uNorth hv).of_le (WithTop.coe_le_coe.mpr le_top)
  have hu_growth := exists_growth_stereo_pullback hnm.le hv.continuous hv_pos
    (u := uNorth m n v) fun x ↦ ⟨stereoNorthInv n x, uNorth_apply m n v x⟩
  obtain ⟨p, hp_deg, hp_eq⟩ := exists_poly_sub_polyharmonicPotential_of_pde hodd hn hnm hu_cd
    hu_growth hF_meas hF_int (fun x ↦ uNorth_solves_pde hv hv_pos hsol x)
  refine ⟨p, hp_deg, fun x ↦ ?_⟩
  rw [← hp_eq x, polyharmonicPotential_scaled_eq_uTildeNorth]

/-- Polynomiality of `uSouth m n v - uTildeSouth m n ε α v` of total degree at most `2m - n`
for odd `3 ≤ n < 2m` and any positive smooth solution `v` of `GjmsEq m n ε α v`. -/
theorem exists_poly_uSouth_sub_uTildeSouth {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) (ε α : ℝ)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ p, 0 < v p) (hsol : GjmsEq m n ε α v) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ 2 * m - n ∧
      ∀ x, uSouth m n v x - uTildeSouth m n ε α v x = MvPolynomial.eval (fun i ↦ x i) p := by
  set c : ℝ := (((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ c * gjmsNonlinearRHS m n ε α (uSouth m n v) y
  have hn1 : 1 ≤ n := by omega
  have hF_meas : AEStronglyMeasurable F volume :=
    (aesm_gjmsNonlinearRHS_of_continuous_pos (continuous_uSouth hv.continuous)
      (uSouth_pos hv_pos)).const_mul c
  have hF_int : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * ‖F y‖) volume := by
    have hint := integrable_weighted_gjmsNonlinearRHS_uSouth hn1 hnm ε α hv.continuous hv_pos
    refine (hint.const_mul |c|).congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [F]
    rw [norm_mul, Real.norm_eq_abs c]
    ring
  have hu_cd : ContDiff ℝ (2 * m : ℕ) (uSouth m n v) :=
    (contDiff_uSouth hv).of_le (WithTop.coe_le_coe.mpr le_top)
  have hu_growth := exists_growth_stereo_pullback hnm.le hv.continuous hv_pos
    (u := uSouth m n v) fun x ↦ ⟨stereoSouthInv n x, uSouth_apply m n v x⟩
  obtain ⟨p, hp_deg, hp_eq⟩ := exists_poly_sub_polyharmonicPotential_of_pde hodd hn hnm hu_cd
    hu_growth hF_meas hF_int (fun x ↦ uSouth_solves_pde hv hv_pos hsol x)
  refine ⟨p, hp_deg, fun x ↦ ?_⟩
  rw [← hp_eq x, polyharmonicPotential_scaled_eq_uTildeSouth]

/-! ### Section 4: Odd-Parity Ray Argument and Equivalence Theorem (Theorem 2.2) -/

private lemma exists_poly_ray_eval {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d)
    (e : EuclideanSpace ℝ (Fin n)) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧
      ∀ t : ℝ, MvPolynomial.eval (fun i ↦ (t • e) i) p = q.eval t := by
  let q : Polynomial ℝ :=
    ∑ s ∈ p.support, Polynomial.C (p.coeff s * ∏ i : Fin n, e i ^ s i) *
      Polynomial.X ^ (s.sum fun _ k ↦ k)
  refine ⟨q, ?_, fun t ↦ ?_⟩
  · rw [Polynomial.natDegree_le_iff_degree_le]
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have hdeg_C : (Polynomial.C (p.coeff s * ∏ i : Fin n, e i ^ s i)).degree ≤ 0 :=
      Polynomial.degree_C_le
    have hdeg_X : (Polynomial.X ^ (s.sum fun _ k ↦ k) : Polynomial ℝ).degree ≤
        ((s.sum fun _ k ↦ k : ℕ) : WithBot ℕ) := Polynomial.degree_X_pow_le _
    calc (Polynomial.C (p.coeff s * ∏ i : Fin n, e i ^ s i)).degree +
          (Polynomial.X ^ (s.sum fun _ k ↦ k) : Polynomial ℝ).degree
        ≤ 0 + ((s.sum fun _ k ↦ k : ℕ) : WithBot ℕ) := add_le_add hdeg_C hdeg_X
      _ = ((s.sum fun _ k ↦ k : ℕ) : WithBot ℕ) := zero_add _
      _ ≤ (d : WithBot ℕ) := by
          exact_mod_cast (MvPolynomial.le_totalDegree hs).trans hp
  · rw [MvPolynomial.eval_eq']
    dsimp only [q]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsum : (s.sum fun _ k ↦ k) = ∑ i : Fin n, s i := Finsupp.sum_fintype s _ (fun _ ↦ rfl)
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hsum]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring

private lemma mvPolynomial_eq_zero_of_kelvin_odd_ray {n d : ℕ} (hn : 1 ≤ n) (hd : Odd d)
    (P_N P_S : MvPolynomial (Fin n) ℝ) (hPN : P_N.totalDegree ≤ d)
    (hkelvin : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      MvPolynomial.eval (fun i ↦ x i) P_S =
        ‖x‖ ^ d * MvPolynomial.eval (fun i ↦ ((‖x‖ ^ 2)⁻¹ • x) i) P_N) :
    ∀ x : EuclideanSpace ℝ (Fin n), MvPolynomial.eval (fun i ↦ x i) P_S = 0 := by
  have hray : ∀ e : EuclideanSpace ℝ (Fin n), e ≠ 0 → ∀ t : ℝ,
      MvPolynomial.eval (fun i ↦ (t • e) i) P_S = 0 := fun e he ↦ by
    have he_norm : 0 < ‖e‖ := norm_pos_iff.mpr he
    obtain ⟨qS, _, hqS⟩ := exists_poly_ray_eval P_S le_rfl e
    let qR : Polynomial ℝ :=
      ∑ s ∈ P_N.support,
        Polynomial.C
          (P_N.coeff s * (∏ i : Fin n, e i ^ s i) * ‖e‖ ^ d *
            ((‖e‖ ^ 2) ^ (s.sum fun _ k ↦ k))⁻¹) *
          Polynomial.X ^ (d - s.sum fun _ k ↦ k)
    have hqR_eval : ∀ t : ℝ, t ≠ 0 →
        qR.eval t =
          (t * ‖e‖) ^ d * MvPolynomial.eval (fun i ↦ ((t⁻¹ * (‖e‖ ^ 2)⁻¹) • e) i) P_N :=
      fun t ht ↦ by
        dsimp only [qR]
        rw [Polynomial.eval_finsetSum, MvPolynomial.eval_eq', Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hk : (s.sum fun _ k ↦ k) ≤ d := (MvPolynomial.le_totalDegree hs).trans hPN
        have hsum : (s.sum fun _ k ↦ k) = ∑ i : Fin n, s i :=
          Finsupp.sum_fintype s _ (fun _ ↦ rfl)
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum]
        rw [inv_pow, inv_pow, ← hsum]
        have htpow : t ^ d * (t ^ (s.sum fun _ k ↦ k))⁻¹ = t ^ (d - s.sum fun _ k ↦ k) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add]
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one]
        calc P_N.coeff s * (∏ i : Fin n, e i ^ s i) * ‖e‖ ^ d *
              ((‖e‖ ^ 2) ^ (s.sum fun _ k ↦ k))⁻¹ * t ^ (d - s.sum fun _ k ↦ k)
            = P_N.coeff s * (∏ i : Fin n, e i ^ s i) * ‖e‖ ^ d *
                ((‖e‖ ^ 2) ^ (s.sum fun _ k ↦ k))⁻¹ *
                (t ^ d * (t ^ (s.sum fun _ k ↦ k))⁻¹) := by rw [htpow]
          _ = t ^ d * ‖e‖ ^ d *
                (P_N.coeff s *
                  ((t ^ (s.sum fun _ k ↦ k))⁻¹ * ((‖e‖ ^ 2) ^ (s.sum fun _ k ↦ k))⁻¹ *
                    ∏ i : Fin n, e i ^ s i)) := by ring
    have hinv_smul : ∀ t : ℝ, t ≠ 0 →
        (‖t • e‖ ^ 2)⁻¹ • (t • e) = (t⁻¹ * (‖e‖ ^ 2)⁻¹) • e := fun t ht ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
      congr 1
      field_simp [ht, he_norm.ne']
    have heq_pos : ∀ t : ℝ, 0 < t → qS.eval t = qR.eval t := fun t ht ↦ by
      have hte : t • e ≠ 0 := smul_ne_zero ht.ne' he
      have hnorm_te : ‖t • e‖ = t * ‖e‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      rw [← hqS t, hkelvin (t • e) hte, hinv_smul t ht.ne', hnorm_te, hqR_eval t ht.ne']
    have heq_neg : ∀ t : ℝ, t < 0 → qS.eval t = -qR.eval t := fun t ht ↦ by
      have hte : t • e ≠ 0 := smul_ne_zero ht.ne he
      have hnorm_te : ‖t • e‖ = -(t * ‖e‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_neg ht]
        ring
      rw [← hqS t, hkelvin (t • e) hte, hinv_smul t ht.ne, hnorm_te, hd.neg_pow,
        hqR_eval t ht.ne]
      ring
    have hpoly_eq : qS = qR :=
      Polynomial.eq_of_infinite_eval_eq qS qR
        ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht ↦ heq_pos t ht)
    have hqS_zero : qS = 0 := by
      refine Polynomial.eq_of_infinite_eval_eq qS 0
        ((Set.Iio_infinite (0 : ℝ)).mono fun t ht ↦ ?_)
      change qS.eval t = (0 : Polynomial ℝ).eval t
      have h1 : qS.eval t = qR.eval t := by rw [hpoly_eq]
      have h2 : qS.eval t = -qR.eval t := heq_neg t ht
      rw [Polynomial.eval_zero]
      linarith
    intro t
    rw [hqS t, hqS_zero, Polynomial.eval_zero]
  intro x
  by_cases hx : x = 0
  · subst hx
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀ : e₀ ≠ 0 := by
      intro h0
      have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hn⟩) h0
      simp [e₀] at hcoord
    simpa only [zero_smul] using hray e₀ he₀ 0
  · simpa only [one_smul] using hray x hx 1

/-- Exact integral representation for `uNorth`: for odd `3 ≤ n < 2m`, arbitrary `ε, α ∈ ℝ`, and
any positive smooth solution `v` of `GjmsEq m n ε α v`, we have `u_N = ũ_N` everywhere on `ℝⁿ`. -/
theorem uNorth_eq_uTildeNorth {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m)
    (ε α : ℝ) {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ p, 0 < v p) (hsol : GjmsEq m n ε α v)
    (x : EuclideanSpace ℝ (Fin n)) :
    uNorth m n v x = uTildeNorth m n ε α v x := by
  obtain ⟨pN, _, hpN_eq⟩ := exists_poly_uNorth_sub_uTildeNorth hodd hn hnm ε α hv hv_pos hsol
  obtain ⟨pS, hpS_deg, hpS_eq⟩ := exists_poly_uSouth_sub_uTildeSouth hodd hn hnm ε α hv hv_pos hsol
  have hd_odd : Odd (2 * m - n) := by
    obtain ⟨k, rfl⟩ := hodd
    exact ⟨m - k - 1, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hkelvin : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 →
      MvPolynomial.eval (fun i ↦ y i) pN =
        ‖y‖ ^ (2 * m - n : ℕ) * MvPolynomial.eval (fun i ↦ ((‖y‖ ^ 2)⁻¹ • y) i) pS :=
    fun y hy ↦ by
      rw [← hpN_eq y, ← hpS_eq ((‖y‖ ^ 2)⁻¹ • y),
        uNorth_eq_kelvin_uSouth hnm.le v hy,
        uTildeNorth_eq_kelvin_uTildeSouth hn1 hnm.le ε α hv_pos hy]
      ring
  have hzero := mvPolynomial_eq_zero_of_kelvin_odd_ray hn1 hd_odd pS pN hpS_deg hkelvin x
  rw [← hpN_eq x] at hzero
  exact sub_eq_zero.mp hzero

/-- Exact integral representation for `uSouth`: for odd `3 ≤ n < 2m`, arbitrary `ε, α ∈ ℝ`, and
any positive smooth solution `v` of `GjmsEq m n ε α v`, we have `u_S = ũ_S` everywhere on `ℝⁿ`. -/
theorem uSouth_eq_uTildeSouth {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m)
    (ε α : ℝ) {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ p, 0 < v p) (hsol : GjmsEq m n ε α v)
    (x : EuclideanSpace ℝ (Fin n)) :
    uSouth m n v x = uTildeSouth m n ε α v x := by
  obtain ⟨pN, hpN_deg, hpN_eq⟩ := exists_poly_uNorth_sub_uTildeNorth hodd hn hnm ε α hv hv_pos hsol
  obtain ⟨pS, _, hpS_eq⟩ := exists_poly_uSouth_sub_uTildeSouth hodd hn hnm ε α hv hv_pos hsol
  have hd_odd : Odd (2 * m - n) := by
    obtain ⟨k, rfl⟩ := hodd
    exact ⟨m - k - 1, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hkelvin : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 →
      MvPolynomial.eval (fun i ↦ y i) pS =
        ‖y‖ ^ (2 * m - n : ℕ) * MvPolynomial.eval (fun i ↦ ((‖y‖ ^ 2)⁻¹ • y) i) pN :=
    fun y hy ↦ by
      rw [← hpS_eq y, ← hpN_eq ((‖y‖ ^ 2)⁻¹ • y),
        uSouth_eq_kelvin_uNorth hnm.le v hy,
        uTildeSouth_eq_kelvin_uTildeNorth hn1 hnm.le ε α hv_pos hy]
      ring
  have hzero := mvPolynomial_eq_zero_of_kelvin_odd_ray hn1 hd_odd pN pS hpN_deg hkelvin x
  rw [← hpS_eq x] at hzero
  exact sub_eq_zero.mp hzero

/-- PDE-to-integral-equation equivalence for `uNorth`: for odd `3 ≤ n < 2m`, arbitrary
`ε, α ∈ ℝ`, and any positive smooth solution `v` of `GjmsEq m n ε α v`, we have
`0 < gammaConst m n` and `u_N(x) = γ_{2m, n} ∫ ‖x - y‖^{2m - n} F_{ε, u_N}(y) dy` for all
`x ∈ ℝⁿ`. -/
theorem gjmsEq_imp_integralEq_north {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m)
    (ε α : ℝ) {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ p, 0 < v p) (hsol : GjmsEq m n ε α v) :
    0 < gammaConst m n ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        uNorth m n v x =
          gammaConst m n *
            ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α (uNorth m n v) y :=
  ⟨gammaConst_pos hodd hn hnm, fun x ↦ by
    simpa only [uTildeNorth_apply] using uNorth_eq_uTildeNorth hodd hn hnm ε α hv hv_pos hsol x⟩

/-- PDE-to-integral-equation equivalence for `uSouth`: for odd `3 ≤ n < 2m`, arbitrary
`ε, α ∈ ℝ`, and any positive smooth solution `v` of `GjmsEq m n ε α v`, we have
`0 < gammaConst m n` and `u_S(x) = γ_{2m, n} ∫ ‖x - y‖^{2m - n} F_{ε, u_S}(y) dy` for all
`x ∈ ℝⁿ`. -/
theorem gjmsEq_imp_integralEq_south {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m)
    (ε α : ℝ) {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ p, 0 < v p) (hsol : GjmsEq m n ε α v) :
    0 < gammaConst m n ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        uSouth m n v x =
          gammaConst m n *
            ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α (uSouth m n v) y :=
  ⟨gammaConst_pos hodd hn hnm, fun x ↦ by
    simpa only [uTildeSouth_apply] using uSouth_eq_uTildeSouth hodd hn hnm ε α hv hv_pos hsol x⟩

/-- Conformal-factor integral identity obtained by specializing the PDE-to-integral-equation
equivalence to the constant solution `v ≡ 1` at `ε = 0`:
`(2 / (1 + ‖x‖²))^{(n - 2m) / 2}` equals
`γ_{2m, n} ∫ ‖x - y‖^{2m - n} (2 / (1 + ‖y‖²))^{(n + 2m) / 2} dy`. -/
theorem conformalFactor_integral_identity {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) (x : EuclideanSpace ℝ (Fin n)) :
    (2 / (1 + ‖x‖ ^ 2)) ^ (((n : ℝ) - 2 * m) / 2) =
      gammaConst m n *
        ∫ y : EuclideanSpace ℝ (Fin n),
          ‖x - y‖ ^ (2 * m - n : ℕ) * (2 / (1 + ‖y‖ ^ 2)) ^ (((n : ℝ) + 2 * m) / 2) := by
  have hconst := gjmsEq_const_solution (m := m) (n := n) (ε := 0) (α := 1) hodd hnm
    (by norm_num) (by norm_num)
  have hc1 : ((1 - (0 : ℝ)) ^ (-(1 / ((1 : ℝ) + 1)))) = 1 := by norm_num
  have hsol : GjmsEq m n 0 1 (fun _ ↦ 1) := by
    simpa only [hc1] using hconst.2.2
  have hv_pos : ∀ _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (0 : ℝ) < 1 := fun _ ↦
    by norm_num
  have hie := (gjmsEq_imp_integralEq_north hodd hn hnm 0 1 contMDiff_const hv_pos hsol).2 x
  have hlhs : uNorth m n (fun _ ↦ 1) x = (2 / (1 + ‖x‖ ^ 2)) ^ (((n : ℝ) - 2 * m) / 2) := by
    rw [uNorth_apply, mul_one, stereoConformalFactor_def]
  rw [hlhs] at hie
  rw [hie]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [gjmsNonlinearRHS_uNorth_eq hv_pos y, stereoConformalFactor_def]
  norm_num

end Papers.arxiv_2307_05401

end
