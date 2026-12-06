module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiling Yue, Howard H. Yang, Meng Zhang,
   Nikolaos Pappas, "Age of Information Under Frame Slotted ALOHA-Based Status Updating
   Protocol", arXiv:2303.03895 (v1), https://arxiv.org/abs/2303.03895. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2303_03895.ConditionalAoI
public import Papers.arxiv_2303_03895.PoissonBipolar
public import Papers.arxiv_2303_03895.PoissonCellularAvg
public import Papers.arxiv_2303_03895.PoissonCellularKernel
public import Papers.arxiv_2303_03895.RayleighSIR
public import Papers.arxiv_2303_03895.StochasticTools
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Variance of Age of Information in Poisson Cellular Networks Under FSA

Formalizes the generalized six-parameter double integral `GTheta`, the second inverse moments of
the transmission success probability, the exact variance of the Age of Information (AoI) in uplink
Poisson cellular networks under Frame Slotted ALOHA (FSA) and Slotted ALOHA (`F = 1`), explicit
counterexamples to the printed variance formulas on canonical Poisson random measures, and a joint
intended-domain non-vacuity witness inhabiting both the cellular and bipolar network models under
standard Lean axioms.

## Main declarations

- `GTheta`, `GTheta_def`, `measurable_GTheta`, `GTheta_eq_gTheta`, `GTheta_zero_rho`,
  `integrableOn_GTheta_var_integrand`, `GTheta_var_nonneg`, `two_mul_gTheta_le_GTheta_var`,
  `GTheta_var_le_mul_gTheta`, `integrableOn_exp_neg_add_const_mul_GTheta_var`.
- `integrable_cellular_inv_mu_sq_given_r`, `cellular_mean_inv_mu_sq_given_r`,
  `integrable_cellular_inv_mu_sq`, `cellular_mean_inv_mu_sq`, `cellular_cond_quad_aoi_given_r`,
  `cellular_quad_aoi`.
- `cellularVarAoIFormula`, `cellularVarAoIFormulaPrinted`, `cellularVarAoIFormulaPrintedRho1`,
  `cellular_var_aoi`, `cellular_var_aoi_source_erratum_counterexample`.
- `cellularSAVarAoIFormula`, `cellularSAVarAoIFormulaPrinted`, `cellularSAVarAoIFormulaPrintedRho1`,
  `cellularVarAoIFormula_one`, `cellular_sa_var_aoi`,
  `cellular_sa_var_aoi_source_erratum_counterexample`.
- `exists_joint_cellular_and_bipolar_fsa_network`.

## Source correspondence

- Theorem 6 / Eq. (40) (`FSA_final_1.tex` lines 1081–1107) and Corollary 3 / Eq. (43)
  (`FSA_final_1.tex` lines 1126–1136) in Section V-B of `arXiv:2303.03895v1`.

## Formalization Notes

- Eq. (40) (`FSA_final_1.tex` lines 1082–1090) and Corollary 3 (`FSA_final_1.tex` lines
  1129–1135) set `ϱ = 0` in the `gTheta`-type six-tuples, making `c * (d + W)^l + ϱ = 0`; setting
  `ϱ = 1` recovers `gTheta` (`GTheta_eq_gTheta`, `GTheta_zero_rho`).
- Even with `ϱ = 1`, Eq. (40) multiplies the second-moment `GTheta` term by `2 η / F` instead of
  `η / F`, integrates `e^{-2z}` inside one `z`-integral instead of squaring and multiplying
  unconditional `z`-integrals from `(𝔼[Δ₀])²`, flips the `-` sign in the `(F² - 1) η / 12`
  exponent, and writes `(F² + 2F - 3) / 4` instead of `(F² - 1) / 4` (with analogous `2 η` and
  `∫ e^{-2z}` discrepancies at `F = 1`). Both literal and `ϱ = 1`-patched formulas are refuted in
  `cellular_var_aoi_source_erratum_counterexample` and
  `cellular_sa_var_aoi_source_erratum_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_03895

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: Generalized Auxiliary Double Integral `GTheta` -/

/-- Generalized six-parameter cellular double integral `G_θ((a, b, c, d, l, ϱ), z; α, ε)`
appearing in the second-moment and variance expressions for a Poisson cellular network. -/
def GTheta (θ α ε : ℝ) (p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (z : ℝ) : ℝ :=
  let (a, b, c, d, l, ϱ) := p
  (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
    let W := q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))
    (q * Real.exp (-(z * q * s))) /
      (((a + W) ^ b / (c * (d + W) ^ l + ϱ)) * (1 - Real.exp (-(z * q))))

/-- Defining equation for `GTheta`. -/
theorem GTheta_def (θ α ε : ℝ) (p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (z : ℝ) :
    GTheta θ α ε p z =
      let (a, b, c, d, l, ϱ) := p
      (4 / 5) * z ^ 2 * ∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
        let W := q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))
        (q * Real.exp (-(z * q * s))) /
          (((a + W) ^ b / (c * (d + W) ^ l + ϱ)) * (1 - Real.exp (-(z * q)))) := by rfl

/-- Measurability of `z ↦ GTheta θ α ε p z`. -/
@[fun_prop]
theorem measurable_GTheta (θ α ε : ℝ) (p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    Measurable (fun z : ℝ ↦ GTheta θ α ε p z) := by
  rcases p with ⟨a, b, c, d, l, ϱ⟩; simp_rw [GTheta_def]
  refine (measurable_const.mul (measurable_id.pow_const 2)).mul ?_
  have hfm : Measurable fun x : (ℝ × ℝ) × ℝ ↦
      let W := x.1.2 ^ (α * (1 - ε) / 2) / (θ * x.2 ^ (α * ε / 2))
      (x.1.2 * Real.exp (-(x.1.1 * x.1.2 * x.2))) /
        (((a + W) ^ b / (c * (d + W) ^ l + ϱ)) * (1 - Real.exp (-(x.1.1 * x.1.2)))) := by fun_prop
  exact ((hfm.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))).integral_prod_right
    (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable

/-- With `ϱ = 1`, the six-tuple `(m, 1, 0, 0, 0, 1)` specializes `GTheta` to `gTheta`. -/
theorem GTheta_eq_gTheta (θ α ε m z : ℝ) :
    GTheta θ α ε (m, 1, 0, 0, 0, 1) z = gTheta θ α ε m z := by
  rw [GTheta_def, gTheta_def]; simp only [Real.rpow_one, zero_mul, zero_add, div_one]

/-- With `c = 0` and `ϱ = 0`, the denominator `c * (d + W)^l + ϱ` vanishes identically, so
`GTheta θ α ε (m, 1, 0, 0, 0, 0) z = 0` in `ℝ`. -/
theorem GTheta_zero_rho (θ α ε m z : ℝ) : GTheta θ α ε (m, 1, 0, 0, 0, 0) z = 0 := by
  rw [GTheta_def]; simp [zero_mul, add_zero, div_zero]

private lemma setIntegral_Ioi_Ioo_eq_prod {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0 ×ˢ Set.Ioo 0 1)) :
    (∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1, f (q, s)) =
      ∫ x in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1, f x := by
  symm; rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), setIntegral_prod _ hf]

private lemma var_tuple_integrand_eq {β W num den : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hW : 0 ≤ W) :
    num / ((((1 - β + W) ^ (2 : ℝ) / (2 * (1 - β + W) ^ (1 : ℝ) + β))) * den) =
      ((2 * (1 - β + W) + β) / (1 - β + W) ^ 2) * (num / den) := by
  have hpos : 0 < 1 - β + W := by linarith
  have hnum2 : 0 < 2 * (1 - β + W) + β := by linarith
  rw [Real.rpow_two, Real.rpow_one]
  by_cases hden : den = 0 <;> [simp [hden]; field_simp [hpos.ne', hnum2.ne', hden]]

private lemma GTheta_var_integrand_bounds {θ α ε β z : ℝ} (hθ : 0 < θ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hz : 0 < z) {x : ℝ × ℝ} (hx : x ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :
    let W := x.1 ^ (α * (1 - ε) / 2) / (θ * x.2 ^ (α * ε / 2))
    let g := (x.1 * Real.exp (-(z * x.1 * x.2))) / ((1 - β + W) * (1 - Real.exp (-(z * x.1))))
    let G := (x.1 * Real.exp (-(z * x.1 * x.2))) /
      ((((1 - β + W) ^ (2 : ℝ) / (2 * (1 - β + W) ^ (1 : ℝ) + β))) * (1 - Real.exp (-(z * x.1))))
    0 ≤ G ∧ 2 * g ≤ G ∧ G ≤ ((2 - β) / (1 - β)) * g := by
  intro W g G
  have h1β : 0 < 1 - β := by linarith
  have hW : 0 ≤ W :=
    div_nonneg (Real.rpow_nonneg hx.1.out.le _) (mul_nonneg hθ.le (Real.rpow_nonneg hx.2.1.le _))
  have hpos : 0 < 1 - β + W := by linarith
  have hden : 0 < 1 - Real.exp (-(z * x.1)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1.out]))
  have hnd : 0 ≤ (x.1 * Real.exp (-(z * x.1 * x.2))) / (1 - Real.exp (-(z * x.1))) :=
    div_nonneg (mul_nonneg hx.1.out.le (Real.exp_nonneg _)) hden.le
  have hg_eq : (1 / (1 - β + W)) *
      ((x.1 * Real.exp (-(z * x.1 * x.2))) / (1 - Real.exp (-(z * x.1)))) = g := by
    rw [one_div_mul_eq_div, div_div, mul_comm (1 - Real.exp (-(z * x.1)))]
  have hG_eq : G = ((2 * (1 - β + W) + β) / (1 - β + W) ^ 2) *
      ((x.1 * Real.exp (-(z * x.1 * x.2))) / (1 - Real.exp (-(z * x.1)))) :=
    var_tuple_integrand_eq hβ0 hβ1 hW
  have hlo : 2 / (1 - β + W) ≤ (2 * (1 - β + W) + β) / (1 - β + W) ^ 2 :=
    (div_le_div_iff₀ hpos (sq_pos_of_pos hpos)).mpr (by nlinarith)
  have hhi : (2 * (1 - β + W) + β) / (1 - β + W) ^ 2 ≤ ((2 - β) / (1 - β)) / (1 - β + W) := by
    rw [div_div, div_le_div_iff₀ (sq_pos_of_pos hpos) (mul_pos h1β hpos)]
    have hc : 0 ≤ (β * W) * (1 - β + W) := mul_nonneg (mul_nonneg hβ0.le hW) hpos.le
    linarith [show (2 - β) * (1 - β + W) ^ 2 - (2 * (1 - β + W) + β) * ((1 - β) * (1 - β + W)) =
      (β * W) * (1 - β + W) by ring]
  have hg_nn : 0 ≤ g := hg_eq ▸ mul_nonneg (one_div_nonneg.mpr hpos.le) hnd
  have h2g : 2 * g ≤ G := by
    rw [hG_eq, ← hg_eq, ← mul_assoc, show (2 : ℝ) * (1 / (1 - β + W)) = 2 / (1 - β + W) by ring]
    exact mul_le_mul_of_nonneg_right hlo hnd
  have hGg : G ≤ ((2 - β) / (1 - β)) * g := by
    rw [hG_eq, ← hg_eq, ← mul_assoc,
      show ((2 - β) / (1 - β)) * (1 / (1 - β + W)) = ((2 - β) / (1 - β)) / (1 - β + W) by ring]
    exact mul_le_mul_of_nonneg_right hhi hnd
  exact ⟨by linarith, h2g, hGg⟩

/-- Integrability of the `GTheta` variance integrand on `(0, ∞) × (0, 1)` for `0 < β < 1`. -/
theorem integrableOn_GTheta_var_integrand {θ α ε β z : ℝ} (hθ : 0 < θ) (hα : 2 < α)
    (hε0 : 0 ≤ ε) (hβ0 : 0 < β) (hβ1 : β < 1) (hz : 0 < z) :
    IntegrableOn (fun x : ℝ × ℝ ↦
      let W := x.1 ^ (α * (1 - ε) / 2) / (θ * x.2 ^ (α * ε / 2))
      (x.1 * Real.exp (-(z * x.1 * x.2))) /
        ((((1 - β + W) ^ (2 : ℝ) / (2 * (1 - β + W) ^ (1 : ℝ) + β))) *
          (1 - Real.exp (-(z * x.1))))) (Set.Ioi 0 ×ˢ Set.Ioo 0 1) := by
  refine ((integrableOn_gTheta_integrand hθ hα hε0 (sub_pos.mpr hβ1) hz).const_mul
    ((2 - β) / (1 - β))).mono' (by fun_prop : Measurable _).aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).mpr
      (Eventually.of_forall fun x hx ↦ ?_))
  obtain ⟨hnn, _, hle⟩ := GTheta_var_integrand_bounds (α := α) (ε := ε) hθ hβ0 hβ1 hz hx
  rwa [Real.norm_of_nonneg hnn]

/-- Nonnegativity of `GTheta` on the variance tuple `(1 - β, 2, 2, 1 - β, 1, β)`. -/
theorem GTheta_var_nonneg {θ α ε β z : ℝ} (hθ : 0 < θ) (hβ0 : 0 < β) (hβ1 : β < 1) (hz : 0 < z) :
    0 ≤ GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z := by
  rw [GTheta_def]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun q hq ↦
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      (GTheta_var_integrand_bounds (α := α) (ε := ε) hθ hβ0 hβ1 hz (x := (q, s)) ⟨hq, hs⟩).1)

/-- Lower bound `2 * gTheta ≤ GTheta` on the variance tuple `(1 - β, 2, 2, 1 - β, 1, β)`. -/
theorem two_mul_gTheta_le_GTheta_var {θ α ε β z : ℝ} (hθ : 0 < θ) (hα : 2 < α)
    (hε0 : 0 ≤ ε) (hβ0 : 0 < β) (hβ1 : β < 1) (hz : 0 < z) :
    2 * gTheta θ α ε (1 - β) z ≤ GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z := by
  have hint_g := integrableOn_gTheta_integrand hθ hα hε0 (sub_pos.mpr hβ1) hz
  have hint_G := integrableOn_GTheta_var_integrand hθ hα hε0 hβ0 hβ1 hz
  rw [gTheta_def, GTheta_def]; dsimp only
  rw [setIntegral_Ioi_Ioo_eq_prod hint_g, setIntegral_Ioi_Ioo_eq_prod hint_G]
  set Ig := ∫ x in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1, (x.1 * Real.exp (-(z * x.1 * x.2))) /
    ((1 - β + x.1 ^ (α * (1 - ε) / 2) / (θ * x.2 ^ (α * ε / 2))) * (1 - Real.exp (-(z * x.1))))
  rw [show 2 * ((4 / 5) * z ^ 2 * Ig) = (4 / 5) * z ^ 2 * (2 * Ig) by ring, ← integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (hint_g.const_mul 2) hint_G
    (measurableSet_Ioi.prod measurableSet_Ioo) fun x hx ↦
      (GTheta_var_integrand_bounds hθ hβ0 hβ1 hz hx).2.1) (by positivity)

/-- Upper bound `GTheta ≤ ((2 - β) / (1 - β)) * gTheta` on `(1 - β, 2, 2, 1 - β, 1, β)`. -/
theorem GTheta_var_le_mul_gTheta {θ α ε β z : ℝ} (hθ : 0 < θ) (hα : 2 < α)
    (hε0 : 0 ≤ ε) (hβ0 : 0 < β) (hβ1 : β < 1) (hz : 0 < z) :
    GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z ≤ ((2 - β) / (1 - β)) * gTheta θ α ε (1 - β) z := by
  have hint_g := integrableOn_gTheta_integrand hθ hα hε0 (sub_pos.mpr hβ1) hz
  have hint_G := integrableOn_GTheta_var_integrand hθ hα hε0 hβ0 hβ1 hz
  rw [GTheta_def, gTheta_def]; dsimp only
  rw [setIntegral_Ioi_Ioo_eq_prod hint_G, setIntegral_Ioi_Ioo_eq_prod hint_g]
  set Ig := ∫ x in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1, (x.1 * Real.exp (-(z * x.1 * x.2))) /
    ((1 - β + x.1 ^ (α * (1 - ε) / 2) / (θ * x.2 ^ (α * ε / 2))) * (1 - Real.exp (-(z * x.1))))
  rw [show ((2 - β) / (1 - β)) * ((4 / 5) * z ^ 2 * Ig) =
      (4 / 5) * z ^ 2 * (((2 - β) / (1 - β)) * Ig) by ring,
    ← integral_const_mul ((2 - β) / (1 - β))]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_G
    (hint_g.const_mul ((2 - β) / (1 - β))) (measurableSet_Ioi.prod measurableSet_Ioo) fun x hx ↦
      (GTheta_var_integrand_bounds hθ hβ0 hβ1 hz hx).2.2) (by positivity)

/-- Outer exponential integrability of
`z ↦ exp(-z + K * GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z)` on `(0, ∞)` for `0 < ε ≤ 1`. -/
theorem integrableOn_exp_neg_add_const_mul_GTheta_var {θ α ε β : ℝ} (K : ℝ)
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z + K * GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z))
      (Set.Ioi 0) := by
  have hm : AEStronglyMeasurable
    (fun z : ℝ ↦ Real.exp (-z + K * GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z))
    (volume.restrict (Set.Ioi 0)) := by fun_prop
  by_cases hK : K ≤ 0
  · refine (integrableOn_exp_neg_Ioi 0).mono' hm ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun z hz ↦ ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    nlinarith [GTheta_var_nonneg (α := α) (ε := ε) hθ hβ0 hβ1 hz.out]
  · have hK0 : 0 < K := not_le.mp hK
    refine (integrableOn_exp_neg_add_const_mul_gTheta (K * ((2 - β) / (1 - β)))
      hθ hα hε0 hε1 (sub_pos.mpr hβ1)).mono' hm ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun z hz ↦ ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (GTheta_var_le_mul_gTheta hθ hα hε0.le hβ0 hβ1 hz.out)
      hK0.le]

/-! ### Section 2: Second Inverse Moment `𝔼[(μ₀^Φ)⁻²]` and Quadratic AoI -/

private def cellularFactorClean (F : ℕ) (η r α ε θ : ℝ) (p : Plane × ℝ) : ℝ :=
  if 0 < p.2 then cellularFactor F η r α ε θ p else 1

private lemma measurable_cellularFactorClean (F : ℕ) (η r α ε θ : ℝ) :
    Measurable (cellularFactorClean F η r α ε θ) := by
  have hcf : Measurable (cellularFactor F η r α ε θ) := by
    rw [funext (cellularFactor_def F η r α ε θ)]; fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) hcf measurable_const

private lemma cellularFactorClean_bounds {F : ℕ} (hF : 1 ≤ F) {η r α ε θ : ℝ}
    (hη0 : 0 ≤ η) (hηF : η < F) (hr : 0 < r) (hθ : 0 < θ) (p : Plane × ℝ) :
    0 < cellularFactorClean F η r α ε θ p ∧ cellularFactorClean F η r α ε θ p ≤ 1 := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  dsimp only [cellularFactorClean]; split_ifs with hp
  · rw [cellularFactor_def]
    have hq : 0 ≤ ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))) :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (mul_pos (mul_pos hθ (Real.rpow_pos_of_pos hp _)) (Real.rpow_pos_of_pos hr _)).le
    have hlt : (η / (F : ℝ)) / (1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) < 1 :=
      (div_lt_iff₀ (by linarith)).mpr (by linarith [(div_lt_one hFpos).mpr hηF])
    have hnn : 0 ≤ (η / (F : ℝ)) / (1 + ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) :=
      div_nonneg (div_nonneg hη0 hFpos.le) (by linarith)
    exact ⟨by linarith, by linarith⟩
  · exact ⟨zero_lt_one, le_rfl⟩

private lemma voronoi_r_pos_sq {lam_d z : ℝ} (hld : 0 < lam_d) (hz : 0 < z) :
    0 < Real.sqrt (4 * z / (5 * lam_d * Real.pi)) ∧
      (5 / 4) * lam_d * Real.pi * (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) ^ 2 = z :=
  ⟨Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity)),
    by rw [Real.sq_sqrt (by positivity)]; field_simp [hld.ne', Real.pi_pos.ne']⟩

private lemma integral_lin4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (c₁ c₂ c₃ c₄ : ℝ)
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    Integrable (fun x ↦ c₁ * f₁ x - c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) μ ∧
      ∫ x, (c₁ * f₁ x - c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) ∂μ =
        c₁ * ∫ x, f₁ x ∂μ - c₂ * ∫ x, f₂ x ∂μ + c₃ * ∫ x, f₃ x ∂μ + c₄ * ∫ x, f₄ x ∂μ := by
  have h12 := (h₁.const_mul c₁).sub (h₂.const_mul c₂)
  have h123 := h12.add (h₃.const_mul c₃)
  refine ⟨h123.add (h₄.const_mul c₄), ?_⟩
  rw [integral_add (f := fun x ↦ c₁ * f₁ x - c₂ * f₂ x + c₃ * f₃ x) (g := fun x ↦ c₄ * f₄ x)
      h123 (h₄.const_mul c₄),
    integral_add (f := fun x ↦ c₁ * f₁ x - c₂ * f₂ x) (g := fun x ↦ c₃ * f₃ x)
      h12 (h₃.const_mul c₃),
    integral_sub (h₁.const_mul c₁) (h₂.const_mul c₂), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]

private lemma integrableOn_exp_neg_sub_GTheta_one {θ α ε : ℝ} (c : ℝ)
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z - c * GTheta θ α ε (1, 1, 0, 0, 0, 1) z))
      (Set.Ioi 0) := by
  simp_rw [GTheta_eq_gTheta]
  exact IntegrableOn.congr_fun
    (integrableOn_exp_neg_add_const_mul_gTheta (-c) hθ hα hε0 hε1 zero_lt_one)
    (fun z _ ↦ by congr 1; ring) measurableSet_Ioi

section CellularMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Plane × ℝ)}

private lemma cellular_inv_mu_sq_pgfl {lam_s lam_d θ α ε η r : ℝ} {F : ℕ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    Integrable (fun ω ↦ ((cellularMuOfMeasure F η r α ε θ (M ω)) ^ 2)⁻¹) P ∧
      ∫ ω, ((cellularMuOfMeasure F η r α ε θ (M ω)) ^ 2)⁻¹ ∂P =
        Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
          GTheta θ α ε (1 - η / (F : ℝ), 2, 2, 1 - η / (F : ℝ), 1, η / (F : ℝ))
            ((5 / 4) * lam_d * Real.pi * r ^ 2)) := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  let β : ℝ := η / (F : ℝ)
  have hβ0 : 0 < β := div_pos hη0 hFpos
  have hβ1 : β < 1 := (div_lt_one hFpos).mpr hηF
  let z := (5 / 4) * lam_d * Real.pi * r ^ 2
  have hz : 0 < z := by positivity
  let φ : ℝ → ℝ := fun t ↦ (β * (2 - β + 2 * t)) / (1 - β + t) ^ 2
  have hφ : Measurable φ := by dsimp only [φ]; fun_prop
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
      (x.1 * Real.exp (-(z * x.1 * x.2)) *
        φ (x.1 ^ (α * (1 - ε) / 2) / (θ * x.2 ^ (α * ε / 2)))) / (1 - Real.exp (-(z * x.1))) =
      β * ((x.1 * Real.exp (-(z * x.1 * x.2))) /
        ((((1 - β + x.1 ^ (α * (1 - ε) / 2) / (θ * x.2 ^ (α * ε / 2))) ^ (2 : ℝ) /
          (2 * (1 - β + x.1 ^ (α * (1 - ε) / 2) / (θ * x.2 ^ (α * ε / 2))) ^ (1 : ℝ) + β))) *
          (1 - Real.exp (-(z * x.1))))) := fun x hx ↦ by
    have hW : 0 ≤ x.1 ^ (α * (1 - ε) / 2) / (θ * x.2 ^ (α * ε / 2)) :=
      div_nonneg (Real.rpow_nonneg hx.1.out.le _)
        (mul_nonneg hθ.le (Real.rpow_nonneg hx.2.1.le _))
    rw [var_tuple_integrand_eq hβ0 hβ1 hW]; dsimp only [φ]
    generalize x.1 ^ (α * (1 - ε) / 2) / (θ * x.2 ^ (α * ε / 2)) = W
    rw [show 2 - β + 2 * W = 2 * (1 - β + W) + β by ring]; ring
  have hint_φ := IntegrableOn.congr_fun
    ((integrableOn_GTheta_var_integrand hθ hα hε0 hβ0 hβ1 hz).const_mul β)
    (fun x hx ↦ (hpt x hx).symm) (measurableSet_Ioi.prod measurableSet_Ioo)
  have hint_m := (integrable_cellular_cond_iff θ α ε hlams hld hr hφ).mpr hint_φ
  have hval_m : ∫ p : Plane × ℝ, φ (‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε))))
      ∂cellularMarkedIntensity lam_s lam_d hld =
      (lam_s / lam_d) * β * GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z := by
    rw [integral_cellular_cond_reduction θ α ε hlams hld hr hφ hint_φ, GTheta_def]
    have hpull : (∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
          (q * Real.exp (-(z * q * s)) * φ (q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2)))) /
            (1 - Real.exp (-(z * q)))) =
        β * ∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
          (q * Real.exp (-(z * q * s))) /
            ((((1 - β + q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) ^ (2 : ℝ) /
              (2 * (1 - β + q ^ (α * (1 - ε) / 2) / (θ * s ^ (α * ε / 2))) ^ (1 : ℝ) + β))) *
              (1 - Real.exp (-(z * q)))) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hpt (q, s) ⟨hq, hs⟩
    dsimp only [z] at hpull ⊢; rw [hpull]; ring
  let v : Plane × ℝ → ℝ := fun p ↦ ((cellularFactorClean F η r α ε θ p) ^ 2)⁻¹
  have hv_meas : Measurable v := ((measurable_cellularFactorClean F η r α ε θ).pow_const 2).inv
  have hv_ge : ∀ p, 1 ≤ v p := fun p ↦ by
    obtain ⟨hp0, hp1⟩ := cellularFactorClean_bounds hF hη0.le hηF hr hθ p
    exact (one_le_inv₀ (sq_pos_of_pos hp0)).mpr (by nlinarith)
  have hae_int : (fun p : Plane × ℝ ↦ v p - 1) =ᵐ[cellularMarkedIntensity lam_s lam_d hld]
      fun p ↦ φ (‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))) := by
    filter_upwards [ae_iff.mpr (cellularMarkedIntensity_compl_pos_eq_zero lam_s lam_d hld)]
      with p hp
    dsimp only [v, φ, cellularFactorClean]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp.2 h), cellularFactor_def]
    set Q : ℝ := ‖p.1‖ ^ α / (θ * p.2 ^ (α * ε) * r ^ (α * (1 - ε)))
    have hQ : 0 ≤ Q := div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_pos (mul_pos hθ (Real.rpow_pos_of_pos hp.2 _)) (Real.rpow_pos_of_pos hr _)).le
    have h1Q : 1 + Q ≠ 0 := by linarith
    have hden : 1 - β + Q ≠ 0 := by linarith
    dsimp only [β] at hden ⊢
    rw [show 1 - (η / (F : ℝ)) / (1 + Q) = (1 - η / (F : ℝ) + Q) / (1 + Q) by
      field_simp [h1Q]; ring, div_pow, inv_div]
    field_simp [pow_ne_zero 2 hden]; ring
  have hpgfl := poisson_pgfl_ge_one hM hv_meas hv_ge (hint_m.congr hae_int.symm)
  have hae_inv : (fun ω ↦ ((cellularMuOfMeasure F η r α ε θ (M ω)) ^ 2)⁻¹) =ᵐ[P]
      fun ω ↦ Real.exp (∫ p, Real.log (v p) ∂M ω) := by
    filter_upwards [ae_cellularMarkedIntensity_pos hld hM] with ω hω
    rw [cellularMuOfMeasure_def, sq, ← Real.exp_add, ← Real.exp_neg,
      show -(∫ p, Real.log (cellularFactor F η r α ε θ p) ∂M ω +
          ∫ p, Real.log (cellularFactor F η r α ε θ p) ∂M ω) =
        (-2 : ℝ) * ∫ p, Real.log (cellularFactor F η r α ε θ p) ∂M ω by ring, ← integral_const_mul]
    congr 1; refine integral_congr_ae (hω.mono fun p hp ↦ ?_)
    dsimp only [v, cellularFactorClean]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp.2 h), Real.log_inv, Real.log_pow]; push_cast; ring
  exact ⟨hpgfl.2.1.congr hae_inv.symm,
    by rw [integral_congr_ae hae_inv, hpgfl.2.2, integral_congr_ae hae_int, hval_m]⟩

/-- Integrability of `ω ↦ ((cellularMuOfMeasure F η r α ε θ (M ω)) ^ 2)⁻¹` given `r > 0`. -/
theorem integrable_cellular_inv_mu_sq_given_r {lam_s lam_d θ α ε η r : ℝ} {F : ℕ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    Integrable (fun ω ↦ ((cellularMuOfMeasure F η r α ε θ (M ω)) ^ 2)⁻¹) P :=
  (cellular_inv_mu_sq_pgfl hlams hld hM hθ hα hε0 hF hη0 hηF hr).1

/-- Conditional second inverse moment `𝔼[(μ₀^Φ)⁻² | r]` under `cellularMarkedIntensity`. -/
theorem cellular_mean_inv_mu_sq_given_r {lam_s lam_d θ α ε η r : ℝ} {F : ℕ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    ∫ ω, ((cellularMuOfMeasure F η r α ε θ (M ω)) ^ 2)⁻¹ ∂P =
      Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
        GTheta θ α ε (1 - η / (F : ℝ), 2, 2, 1 - η / (F : ℝ), 1, η / (F : ℝ))
          ((5 / 4) * lam_d * Real.pi * r ^ 2)) :=
  (cellular_inv_mu_sq_pgfl hlams hld hM hθ hα hε0 hF hη0 hηF hr).2

/-- Outer integrability of `r ↦ ∫ ω, ((cellularMuOfMeasure F η r α ε θ (M ω)) ^ 2)⁻¹ ∂P` under
`voronoiSensorMeasure lam_d` for `0 < ε ≤ 1`. -/
theorem integrable_cellular_inv_mu_sq {lam_s lam_d θ α ε η : ℝ} {F : ℕ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    Integrable (fun r ↦ ∫ ω, ((cellularMuOfMeasure F η r α ε θ (M ω)) ^ 2)⁻¹ ∂P)
      (voronoiSensorMeasure lam_d) := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  rw [integrable_voronoiSensorMeasure_iff hld]
  refine IntegrableOn.congr_fun
    (integrableOn_exp_neg_add_const_mul_GTheta_var ((lam_s / lam_d) * (η / (F : ℝ)))
      hθ hα hε0 hε1 (div_pos hη0 hFpos) ((div_lt_one hFpos).mpr hηF))
    (fun z hz ↦ ?_) measurableSet_Ioi
  obtain ⟨hr0, hz_eq⟩ := voronoi_r_pos_sq hld hz
  rw [cellular_mean_inv_mu_sq_given_r hlams hld hM hθ hα hε0.le hF hη0 hηF hr0, hz_eq, Real.exp_add]

/-- Unconditional second inverse moment `𝔼[(μ₀^Φ)⁻²]` averaged over `voronoiSensorMeasure lam_d`
for `0 < ε ≤ 1`. -/
theorem cellular_mean_inv_mu_sq {lam_s lam_d θ α ε η : ℝ} {F : ℕ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    ∫ r, (∫ ω, ((cellularMuOfMeasure F η r α ε θ (M ω)) ^ 2)⁻¹ ∂P) ∂voronoiSensorMeasure lam_d =
      ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) *
        GTheta θ α ε (1 - η / (F : ℝ), 2, 2, 1 - η / (F : ℝ), 1, η / (F : ℝ)) z) := by
  have hint_r := integrable_cellular_inv_mu_sq hlams hld hM hθ hα hε0 hε1 hF hη0 hηF
  have hnn_r : 0 ≤ᵐ[voronoiSensorMeasure lam_d]
      fun r ↦ ∫ ω, ((cellularMuOfMeasure F η r α ε θ (M ω)) ^ 2)⁻¹ ∂P :=
    Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ inv_nonneg.mpr (sq_nonneg _)
  have hcongr : ∀ z ∈ Set.Ioi (0 : ℝ),
      Real.exp (-z) * (∫ ω, ((cellularMuOfMeasure F η
        (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) α ε θ (M ω)) ^ 2)⁻¹ ∂P) =
      Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) *
        GTheta θ α ε (1 - η / (F : ℝ), 2, 2, 1 - η / (F : ℝ), 1, η / (F : ℝ)) z) := fun z hz ↦ by
    obtain ⟨hr0, hz_eq⟩ := voronoi_r_pos_sq hld hz
    rw [cellular_mean_inv_mu_sq_given_r hlams hld hM hθ hα hε0.le hF hη0 hηF hr0, hz_eq,
      ← Real.exp_add]
  have hint_rhs := IntegrableOn.congr_fun ((integrable_voronoiSensorMeasure_iff hld _).mp hint_r)
    hcongr measurableSet_Ioi
  have hnn_z : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun z ↦
      Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) *
        GTheta θ α ε (1 - η / (F : ℝ), 2, 2, 1 - η / (F : ℝ), 1, η / (F : ℝ)) z) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun _ _ ↦ (Real.exp_pos _).le)
  rw [integral_eq_lintegral_of_nonneg_ae hnn_r hint_r.aestronglyMeasurable,
    lintegral_voronoiSensorMeasure_eq_exp_lintegral hld,
    setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hcongr z hz],
    ← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_z,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)]

/-- Conditional second moment `𝔼[conditionalQuadAoI F η (μ₀^Φ) | r]` given `r > 0`. -/
theorem cellular_cond_quad_aoi_given_r {lam_s lam_d θ α ε η r : ℝ} {F : ℕ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 ≤ ε) (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) (hr : 0 < r) :
    ∫ ω, conditionalQuadAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P =
      (2 * (F : ℝ) ^ 2 / η ^ 2) * Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
          GTheta θ α ε (1 - η / (F : ℝ), 2, 2, 1 - η / (F : ℝ), 1, η / (F : ℝ))
            ((5 / 4) * lam_d * Real.pi * r ^ 2)) -
        ((F : ℝ) * (2 * (F : ℝ) - 1) / η) * Real.exp ((lam_s / lam_d) * (η / (F : ℝ)) *
          gTheta θ α ε (1 - η / (F : ℝ)) ((5 / 4) * lam_d * Real.pi * r ^ 2)) +
        (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η * Real.exp (-(lam_s / lam_d) * (η / (F : ℝ)) *
          gTheta θ α ε 1 ((5 / 4) * lam_d * Real.pi * r ^ 2)) +
        (F : ℝ) * ((F : ℝ) - 1) / 2 := by
  let := hM.isProbabilityMeasure
  have hlin := (integral_lin4 (2 * (F : ℝ) ^ 2 / η ^ 2) ((F : ℝ) * (2 * (F : ℝ) - 1) / η)
    ((((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η) ((F : ℝ) * ((F : ℝ) - 1) / 2)
    (integrable_cellular_inv_mu_sq_given_r hlams hld hM hθ hα hε0 hF hη0 hηF hr)
    (integrable_cellular_inv_mu_given_r hlams hld hM hθ hα hε0 hF hη0 hηF hr)
    (integrable_cellular_mu_given_r hlams hld hM hθ hα hε0 hF hη0 hηF hr)
    (integrable_const (1 : ℝ))).2
  rw [show (fun ω ↦ conditionalQuadAoI F η (cellularMuOfMeasure F η r α ε θ (M ω))) =
      fun ω ↦ (2 * (F : ℝ) ^ 2 / η ^ 2) * ((cellularMuOfMeasure F η r α ε θ (M ω)) ^ 2)⁻¹ -
        ((F : ℝ) * (2 * (F : ℝ) - 1) / η) * (cellularMuOfMeasure F η r α ε θ (M ω))⁻¹ +
        ((((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η) * cellularMuOfMeasure F η r α ε θ (M ω) +
        ((F : ℝ) * ((F : ℝ) - 1) / 2) * (1 : ℝ) by
      ext ω; rw [conditionalQuadAoI_def, mul_pow]; ring,
    hlin, integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one,
    cellular_mean_inv_mu_sq_given_r hlams hld hM hθ hα hε0 hF hη0 hηF hr,
    cellular_mean_inv_mu_given_r hlams hld hM hθ hα hε0 hF hη0 hηF hr,
    cellular_mean_mu_given_r hlams hld hM hθ hα hε0 hF hη0 hηF hr]

private lemma cellular_quad_aoi_aux {lam_s lam_d θ α ε η : ℝ} {F : ℕ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    Integrable (fun r ↦ ∫ ω, conditionalQuadAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P)
        (voronoiSensorMeasure lam_d) ∧
      ∫ r, (∫ ω, conditionalQuadAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P)
          ∂voronoiSensorMeasure lam_d =
        (2 * (F : ℝ) ^ 2 / η ^ 2) * (∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) *
              GTheta θ α ε (1 - η / (F : ℝ), 2, 2, 1 - η / (F : ℝ), 1, η / (F : ℝ)) z)) -
          ((F : ℝ) * (2 * (F : ℝ) - 1) / η) * (∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) *
              GTheta θ α ε (1 - η / (F : ℝ), 1, 0, 0, 0, 1) z)) +
          (((F : ℝ) ^ 2 - 1) * η / (12 * (F : ℝ))) * (∫ z in Set.Ioi (0 : ℝ),
            Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) *
              GTheta θ α ε (1, 1, 0, 0, 0, 1) z)) +
          (F : ℝ) * ((F : ℝ) - 1) / 2 := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  let β : ℝ := η / (F : ℝ)
  have hβ0 : 0 < β := div_pos hη0 hFpos
  have hβ1 : β < 1 := (div_lt_one hFpos).mpr hηF
  have hint_inv : IntegrableOn
      (fun z : ℝ ↦ Real.exp (-z + (lam_s / lam_d) * β * GTheta θ α ε (1 - β, 1, 0, 0, 0, 1) z))
      (Set.Ioi 0) := by
    simp_rw [GTheta_eq_gTheta]
    exact integrableOn_exp_neg_add_const_mul_gTheta ((lam_s / lam_d) * β)
      hθ hα hε0 hε1 (sub_pos.mpr hβ1)
  have hlin := integral_lin4 (2 * (F : ℝ) ^ 2 / η ^ 2) ((F : ℝ) * (2 * (F : ℝ) - 1) / η)
    (((F : ℝ) ^ 2 - 1) * η / (12 * (F : ℝ))) ((F : ℝ) * ((F : ℝ) - 1) / 2)
    (integrableOn_exp_neg_add_const_mul_GTheta_var ((lam_s / lam_d) * β) hθ hα hε0 hε1 hβ0 hβ1)
    hint_inv (integrableOn_exp_neg_sub_GTheta_one ((lam_s / lam_d) * β) hθ hα hε0 hε1)
    (integrableOn_exp_neg_Ioi 0)
  have hcongr : Set.EqOn
      (fun z : ℝ ↦ Real.exp (-z) * ∫ ω, conditionalQuadAoI F η
        (cellularMuOfMeasure F η (Real.sqrt (4 * z / (5 * lam_d * Real.pi))) α ε θ (M ω)) ∂P)
      (fun z : ℝ ↦ (2 * (F : ℝ) ^ 2 / η ^ 2) *
          Real.exp (-z + (lam_s / lam_d) * β * GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z) -
        ((F : ℝ) * (2 * (F : ℝ) - 1) / η) *
          Real.exp (-z + (lam_s / lam_d) * β * GTheta θ α ε (1 - β, 1, 0, 0, 0, 1) z) +
        (((F : ℝ) ^ 2 - 1) * η / (12 * (F : ℝ))) *
          Real.exp (-z - (lam_s / lam_d) * β * GTheta θ α ε (1, 1, 0, 0, 0, 1) z) +
        ((F : ℝ) * ((F : ℝ) - 1) / 2) * Real.exp (-z)) (Set.Ioi 0) := fun z hz ↦ by
    obtain ⟨hr0, hz_eq⟩ := voronoi_r_pos_sq hld hz; dsimp only
    rw [cellular_cond_quad_aoi_given_r hlams hld hM hθ hα hε0.le hF hη0 hηF hr0, hz_eq,
      GTheta_eq_gTheta, GTheta_eq_gTheta]; dsimp only [β]
    rw [Real.exp_add, Real.exp_add, sub_eq_add_neg (-z), Real.exp_add,
      show -((lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z) =
        -(lam_s / lam_d) * (η / (F : ℝ)) * gTheta θ α ε 1 z by ring]; ring
  exact ⟨(integrable_voronoiSensorMeasure_iff hld _).mpr
      (IntegrableOn.congr_fun hlin.1 hcongr.symm measurableSet_Ioi),
    by rw [integral_voronoiSensorMeasure_eq_exp_integral hld,
      setIntegral_congr_fun measurableSet_Ioi hcongr, hlin.2, integral_exp_neg_Ioi_zero, mul_one]⟩

/-- Unconditional second moment `𝔼[Δ₀²]` of the Age of Information in a Poisson cellular network
under Frame Slotted ALOHA for `0 < ε ≤ 1`. -/
theorem cellular_quad_aoi {lam_s lam_d θ α ε η : ℝ} {F : ℕ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    ∫ r, (∫ ω, conditionalQuadAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P)
        ∂voronoiSensorMeasure lam_d =
      (2 * (F : ℝ) ^ 2 / η ^ 2) * (∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) *
            GTheta θ α ε (1 - η / (F : ℝ), 2, 2, 1 - η / (F : ℝ), 1, η / (F : ℝ)) z)) -
        ((F : ℝ) * (2 * (F : ℝ) - 1) / η) * (∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) *
            GTheta θ α ε (1 - η / (F : ℝ), 1, 0, 0, 0, 1) z)) +
        (((F : ℝ) ^ 2 - 1) * η / (12 * (F : ℝ))) * (∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) * GTheta θ α ε (1, 1, 0, 0, 0, 1) z)) +
        (F : ℝ) * ((F : ℝ) - 1) / 2 :=
  (cellular_quad_aoi_aux hlams hld hM hθ hα hε0 hε1 hF hη0 hηF).2

end CellularMoments

/-! ### Section 3: Cellular AoI Variance Formula and Source Erratum Counterexample -/

/-- Repaired exact analytical formula for the variance of AoI over the typical link in a Poisson
cellular network under Frame Slotted ALOHA. -/
def cellularVarAoIFormula (lam_s lam_d θ α ε η : ℝ) (F : ℕ) : ℝ :=
  let β := η / (F : ℝ)
  let I2 := ∫ z in Set.Ioi (0 : ℝ),
    Real.exp (-z + (lam_s / lam_d) * β * GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z)
  let Im1 := ∫ z in Set.Ioi (0 : ℝ),
    Real.exp (-z + (lam_s / lam_d) * β * GTheta θ α ε (1 - β, 1, 0, 0, 0, 1) z)
  let I1 := ∫ z in Set.Ioi (0 : ℝ),
    Real.exp (-z - (lam_s / lam_d) * β * GTheta θ α ε (1, 1, 0, 0, 0, 1) z)
  (2 * (F : ℝ) ^ 2 / η ^ 2) * I2 - ((F : ℝ) ^ 2 / η ^ 2) * Im1 ^ 2 -
    (((F : ℝ) ^ 2 - 1) ^ 2 * η ^ 2 / (144 * (F : ℝ) ^ 2)) * I1 ^ 2 -
    (((F : ℝ) ^ 2 - 1) / 6) * Im1 * I1 - ((F : ℝ) ^ 2 / η) * Im1 +
    (((F : ℝ) ^ 2 - 1) * η / 12) * I1 + ((F : ℝ) ^ 2 - 1) / 4

/-- Defining equation for `cellularVarAoIFormula`. -/
theorem cellularVarAoIFormula_def (lam_s lam_d θ α ε η : ℝ) (F : ℕ) :
    cellularVarAoIFormula lam_s lam_d θ α ε η F =
      let β := η / (F : ℝ)
      let I2 := ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z + (lam_s / lam_d) * β * GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z)
      let Im1 := ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z + (lam_s / lam_d) * β * GTheta θ α ε (1 - β, 1, 0, 0, 0, 1) z)
      let I1 := ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z - (lam_s / lam_d) * β * GTheta θ α ε (1, 1, 0, 0, 0, 1) z)
      (2 * (F : ℝ) ^ 2 / η ^ 2) * I2 - ((F : ℝ) ^ 2 / η ^ 2) * Im1 ^ 2 -
        (((F : ℝ) ^ 2 - 1) ^ 2 * η ^ 2 / (144 * (F : ℝ) ^ 2)) * I1 ^ 2 -
        (((F : ℝ) ^ 2 - 1) / 6) * Im1 * I1 - ((F : ℝ) ^ 2 / η) * Im1 +
        (((F : ℝ) ^ 2 - 1) * η / 12) * I1 + ((F : ℝ) ^ 2 - 1) / 4 := by rfl

/-- Literal printed cellular AoI variance expression (with `ϱ = 0` in the four `gTheta`-type
six-tuples), retained for the explicit discrepancy counterexample. -/
def cellularVarAoIFormulaPrinted (lam_s lam_d θ α ε η : ℝ) (F : ℕ) : ℝ :=
  let β := η / (F : ℝ)
  let r := lam_s / lam_d
  (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
    ((2 * (F : ℝ) ^ 2 / η ^ 2) *
        Real.exp (r * (2 * β) * GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z) -
      ((F : ℝ) ^ 2 / η ^ 2) * Real.exp (-z + r * (2 * β) * GTheta θ α ε (1 - β, 1, 0, 0, 0, 0) z) -
      (((F : ℝ) ^ 2 - 1) ^ 2 * η ^ 2 / (144 * (F : ℝ) ^ 2)) *
        Real.exp (-z - r * (2 * β) * GTheta θ α ε (1, 1, 0, 0, 0, 0) z) -
      (((F : ℝ) ^ 2 - 1) / 6) * Real.exp (-z + r * β ^ 2 * GTheta θ α ε (1 - β, 1, 1, 1, -1, 0) z) -
      ((F : ℝ) ^ 2 / η) * Real.exp (r * β * GTheta θ α ε (1 - β, 1, 0, 0, 0, 0) z) +
      (((F : ℝ) ^ 2 - 1) * η / 12) * Real.exp (r * β * GTheta θ α ε (1, 1, 0, 0, 0, 0) z))) +
    ((F : ℝ) ^ 2 + 2 * (F : ℝ) - 3) / 4

/-- Defining equation for `cellularVarAoIFormulaPrinted`. -/
theorem cellularVarAoIFormulaPrinted_def (lam_s lam_d θ α ε η : ℝ) (F : ℕ) :
    cellularVarAoIFormulaPrinted lam_s lam_d θ α ε η F =
      let β := η / (F : ℝ)
      let r := lam_s / lam_d
      (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
        ((2 * (F : ℝ) ^ 2 / η ^ 2) *
            Real.exp (r * (2 * β) * GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z) -
          ((F : ℝ) ^ 2 / η ^ 2) *
            Real.exp (-z + r * (2 * β) * GTheta θ α ε (1 - β, 1, 0, 0, 0, 0) z) -
          (((F : ℝ) ^ 2 - 1) ^ 2 * η ^ 2 / (144 * (F : ℝ) ^ 2)) *
            Real.exp (-z - r * (2 * β) * GTheta θ α ε (1, 1, 0, 0, 0, 0) z) -
          (((F : ℝ) ^ 2 - 1) / 6) *
            Real.exp (-z + r * β ^ 2 * GTheta θ α ε (1 - β, 1, 1, 1, -1, 0) z) -
          ((F : ℝ) ^ 2 / η) * Real.exp (r * β * GTheta θ α ε (1 - β, 1, 0, 0, 0, 0) z) +
          (((F : ℝ) ^ 2 - 1) * η / 12) * Real.exp (r * β * GTheta θ α ε (1, 1, 0, 0, 0, 0) z))) +
        ((F : ℝ) ^ 2 + 2 * (F : ℝ) - 3) / 4 := by rfl

/-- Printed cellular AoI variance expression with `ϱ = 0` patched to `ϱ = 1` in the four
`gTheta`-type six-tuples (retaining `2 η / F`, single `∫ e^{-2z}` outer integrals, the `+`
exponent sign, and `(F² + 2F - 3) / 4`), retained for the discrepancy counterexample. -/
def cellularVarAoIFormulaPrintedRho1 (lam_s lam_d θ α ε η : ℝ) (F : ℕ) : ℝ :=
  let β := η / (F : ℝ)
  let r := lam_s / lam_d
  (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
    ((2 * (F : ℝ) ^ 2 / η ^ 2) *
        Real.exp (r * (2 * β) * GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z) -
      ((F : ℝ) ^ 2 / η ^ 2) * Real.exp (-z + r * (2 * β) * GTheta θ α ε (1 - β, 1, 0, 0, 0, 1) z) -
      (((F : ℝ) ^ 2 - 1) ^ 2 * η ^ 2 / (144 * (F : ℝ) ^ 2)) *
        Real.exp (-z - r * (2 * β) * GTheta θ α ε (1, 1, 0, 0, 0, 1) z) -
      (((F : ℝ) ^ 2 - 1) / 6) * Real.exp (-z + r * β ^ 2 * GTheta θ α ε (1 - β, 1, 1, 1, -1, 0) z) -
      ((F : ℝ) ^ 2 / η) * Real.exp (r * β * GTheta θ α ε (1 - β, 1, 0, 0, 0, 1) z) +
      (((F : ℝ) ^ 2 - 1) * η / 12) * Real.exp (r * β * GTheta θ α ε (1, 1, 0, 0, 0, 1) z))) +
    ((F : ℝ) ^ 2 + 2 * (F : ℝ) - 3) / 4

/-- Defining equation for `cellularVarAoIFormulaPrintedRho1`. -/
theorem cellularVarAoIFormulaPrintedRho1_def (lam_s lam_d θ α ε η : ℝ) (F : ℕ) :
    cellularVarAoIFormulaPrintedRho1 lam_s lam_d θ α ε η F =
      let β := η / (F : ℝ)
      let r := lam_s / lam_d
      (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
        ((2 * (F : ℝ) ^ 2 / η ^ 2) *
            Real.exp (r * (2 * β) * GTheta θ α ε (1 - β, 2, 2, 1 - β, 1, β) z) -
          ((F : ℝ) ^ 2 / η ^ 2) *
            Real.exp (-z + r * (2 * β) * GTheta θ α ε (1 - β, 1, 0, 0, 0, 1) z) -
          (((F : ℝ) ^ 2 - 1) ^ 2 * η ^ 2 / (144 * (F : ℝ) ^ 2)) *
            Real.exp (-z - r * (2 * β) * GTheta θ α ε (1, 1, 0, 0, 0, 1) z) -
          (((F : ℝ) ^ 2 - 1) / 6) *
            Real.exp (-z + r * β ^ 2 * GTheta θ α ε (1 - β, 1, 1, 1, -1, 0) z) -
          ((F : ℝ) ^ 2 / η) * Real.exp (r * β * GTheta θ α ε (1 - β, 1, 0, 0, 0, 1) z) +
          (((F : ℝ) ^ 2 - 1) * η / 12) * Real.exp (r * β * GTheta θ α ε (1, 1, 0, 0, 0, 1) z))) +
        ((F : ℝ) ^ 2 + 2 * (F : ℝ) - 3) / 4 := by rfl

/-- Exact variance of the Age of Information over the typical link in a Poisson cellular network
under Frame Slotted ALOHA for `0 < ε ≤ 1`. -/
theorem cellular_var_aoi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (Plane × ℝ)} {lam_s lam_d θ α ε η : ℝ} {F : ℕ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hF : 1 ≤ F) (hη0 : 0 < η) (hηF : η < F) :
    (∫ r, (∫ ω, conditionalQuadAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P)
        ∂voronoiSensorMeasure lam_d) -
      (∫ r, (∫ ω, conditionalAvgAoI F η (cellularMuOfMeasure F η r α ε θ (M ω)) ∂P)
        ∂voronoiSensorMeasure lam_d) ^ 2 =
      cellularVarAoIFormula lam_s lam_d θ α ε η F := by
  have hFpos : (0 : ℝ) < (F : ℝ) := by positivity
  let β : ℝ := η / (F : ℝ)
  have h1β : 0 < 1 - β := sub_pos.mpr ((div_lt_one hFpos).mpr hηF)
  rw [cellular_quad_aoi hlams hld hM hθ hα hε0 hε1 hF hη0 hηF,
    cellular_avg_aoi hlams hld hM hθ hα hε0 hε1 hF hη0 hηF,
    cellularAvgAoIFormula_def, cellularVarAoIFormula_def]
  let a : ℝ := (((F : ℝ) ^ 2 - 1) / (12 * (F : ℝ))) * η
  let b : ℝ := (F : ℝ) / η
  have hint1 := (integrableOn_exp_neg_sub_GTheta_one ((lam_s / lam_d) * β)
    hθ hα hε0 hε1).const_mul a
  have hint2 : IntegrableOn
      (fun z : ℝ ↦ b * Real.exp (-z + (lam_s / lam_d) * β * GTheta θ α ε (1 - β, 1, 0, 0, 0, 1) z))
      (Set.Ioi 0) := by
    simp_rw [GTheta_eq_gTheta]
    exact (integrableOn_exp_neg_add_const_mul_gTheta ((lam_s / lam_d) * β)
      hθ hα hε0 hε1 h1β).const_mul b
  have havg_int : (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
        (a * Real.exp (-(lam_s / lam_d) * β * gTheta θ α ε 1 z) +
          b * Real.exp ((lam_s / lam_d) * β * gTheta θ α ε (1 - β) z))) =
      a * (∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z - (lam_s / lam_d) * β * GTheta θ α ε (1, 1, 0, 0, 0, 1) z)) +
        b * (∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z + (lam_s / lam_d) * β * GTheta θ α ε (1 - β, 1, 0, 0, 0, 1) z)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    rw [GTheta_eq_gTheta, GTheta_eq_gTheta, Real.exp_add, sub_eq_add_neg (-z), Real.exp_add,
      show -((lam_s / lam_d) * β * gTheta θ α ε 1 z) =
        -(lam_s / lam_d) * β * gTheta θ α ε 1 z by ring]; ring
  dsimp only [β, a, b] at havg_int ⊢; rw [havg_int]
  set I2 := ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) *
    GTheta θ α ε (1 - η / (F : ℝ), 2, 2, 1 - η / (F : ℝ), 1, η / (F : ℝ)) z)
  set Im1 := ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + (lam_s / lam_d) * (η / (F : ℝ)) *
    GTheta θ α ε (1 - η / (F : ℝ), 1, 0, 0, 0, 1) z)
  set I1 := ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z - (lam_s / lam_d) * (η / (F : ℝ)) *
    GTheta θ α ε (1, 1, 0, 0, 0, 1) z)
  field_simp [hFpos.ne', hη0.ne']; ring

private lemma GTheta_eps_one_eq_const (θ α : ℝ) (p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) {z : ℝ} (hz : 0 < z) :
    GTheta θ α 1 p z = GTheta θ α 1 p 1 := by
  rcases p with ⟨a, b, c, d, l, ϱ⟩; rw [GTheta_def, GTheta_def]
  simp_rw [show α * (1 - (1 : ℝ)) / 2 = 0 by ring, show α * (1 : ℝ) / 2 = α / 2 by ring,
    Real.rpow_zero]
  let D : ℝ → ℝ := fun s ↦
    (a + 1 / (θ * s ^ (α / 2))) ^ b / (c * (d + 1 / (θ * s ^ (α / 2))) ^ l + ϱ)
  have himg : (fun y : ℝ ↦ y / z) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext q; exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ div_pos hy.out hz,
      fun hq ↦ ⟨z * q, mul_pos hz hq.out, by field_simp [hz.ne']⟩⟩
  have hsub := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    (f := fun y : ℝ ↦ y / z) (f' := fun _ ↦ 1 / z)
    (fun y _ ↦ by simpa using ((hasDerivAt_id y).div_const z).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ by field_simp [hz.ne'] at h; exact h)
    (fun q ↦ ∫ s in Set.Ioo (0 : ℝ) 1,
      (q * Real.exp (-(z * q * s))) / (D s * (1 - Real.exp (-(z * q)))))
  rw [himg] at hsub
  change (4 / 5) * z ^ 2 * (∫ q in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
      (q * Real.exp (-(z * q * s))) / (D s * (1 - Real.exp (-(z * q))))) =
    (4 / 5) * (1 : ℝ) ^ 2 * (∫ y in Set.Ioi (0 : ℝ), ∫ s in Set.Ioo (0 : ℝ) 1,
      (y * Real.exp (-((1 : ℝ) * y * s))) / (D s * (1 - Real.exp (-((1 : ℝ) * y)))))
  rw [hsub, (setIntegral_congr_fun measurableSet_Ioi
    (g := fun y ↦ (1 / z ^ 2) * ∫ s in Set.Ioo (0 : ℝ) 1,
      (y * Real.exp (-((1 : ℝ) * y * s))) / (D s * (1 - Real.exp (-((1 : ℝ) * y))))) fun y _ ↦ by
    dsimp only; rw [smul_eq_mul, abs_of_pos (div_pos one_pos hz),
      show (1 : ℝ) / z ^ 2 = (1 / z) * (1 / z) by ring, mul_assoc]
    congr 1; rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [show z * (y / z) * s = (1 : ℝ) * y * s by field_simp [hz.ne'],
      show z * (y / z) = (1 : ℝ) * y by field_simp [hz.ne']]; field_simp [hz.ne']),
    integral_const_mul]
  field_simp [hz.ne']

private lemma cross_GTheta_eval :
    (1 / 2 : ℝ) ^ 2 * GTheta 1 4 1 (1 / 2, 1, 1, 1, -1, 0) 1 =
      (gTheta 1 4 1 (1 / 2) 1 - gTheta 1 4 1 1 1) / 2 := by
  have hint1 := integrableOn_gTheta_integrand (θ := 1) (α := 4) (ε := 1) (m := 1 / 2) (z := 1)
    zero_lt_one (by norm_num) zero_le_one (by norm_num) zero_lt_one
  have hint2 := integrableOn_gTheta_integrand (θ := 1) (α := 4) (ε := 1) (m := 1) (z := 1)
    zero_lt_one (by norm_num) zero_le_one zero_lt_one zero_lt_one
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
      let W := x.1 ^ ((4 : ℝ) * (1 - 1) / 2) / ((1 : ℝ) * x.2 ^ ((4 : ℝ) * 1 / 2))
      (1 / 2 : ℝ) ^ 2 * ((x.1 * Real.exp (-((1 : ℝ) * x.1 * x.2))) /
        ((((1 / 2 + W) ^ (1 : ℝ) / ((1 : ℝ) * (1 + W) ^ (-1 : ℝ) + 0))) *
          (1 - Real.exp (-((1 : ℝ) * x.1))))) =
      (1 / 2) * ((x.1 * Real.exp (-((1 : ℝ) * x.1 * x.2))) /
          ((1 / 2 + W) * (1 - Real.exp (-((1 : ℝ) * x.1))))) -
        (1 / 2) * ((x.1 * Real.exp (-((1 : ℝ) * x.1 * x.2))) /
          ((1 + W) * (1 - Real.exp (-((1 : ℝ) * x.1))))) := by
    intro x hx W
    have hW : 0 ≤ W := div_nonneg (Real.rpow_nonneg hx.1.out.le _)
      (mul_nonneg zero_le_one (Real.rpow_nonneg hx.2.1.le _))
    have hden : 0 < 1 - Real.exp (-((1 : ℝ) * x.1)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hx.1.out]))
    have h1W : 0 < 1 + W := by linarith
    have h2W : 0 < 1 / 2 + W := by linarith
    rw [Real.rpow_one, Real.rpow_neg_one, one_mul, add_zero]
    field_simp [h1W.ne', h2W.ne', hden.ne']; ring
  have hsc := IntegrableOn.congr_fun ((hint1.const_mul (1 / 2)).sub (hint2.const_mul (1 / 2)))
    (fun x hx ↦ (hpt x hx).symm) (measurableSet_Ioi.prod measurableSet_Ioo)
  have hint_c : IntegrableOn (fun x : ℝ × ℝ ↦
      let W := x.1 ^ ((4 : ℝ) * (1 - 1) / 2) / ((1 : ℝ) * x.2 ^ ((4 : ℝ) * 1 / 2))
      (x.1 * Real.exp (-((1 : ℝ) * x.1 * x.2))) /
        ((((1 / 2 + W) ^ (1 : ℝ) / ((1 : ℝ) * (1 + W) ^ (-1 : ℝ) + 0))) *
          (1 - Real.exp (-((1 : ℝ) * x.1))))) (Set.Ioi 0 ×ˢ Set.Ioo 0 1) :=
    IntegrableOn.congr_fun (hsc.const_mul 4)
      (fun x _ ↦ by dsimp only; rw [← mul_assoc]; norm_num)
      (measurableSet_Ioi.prod measurableSet_Ioo)
  rw [GTheta_def, gTheta_def, gTheta_def]; dsimp only
  rw [setIntegral_Ioi_Ioo_eq_prod hint_c, setIntegral_Ioi_Ioo_eq_prod hint1,
    setIntegral_Ioi_Ioo_eq_prod hint2]
  set Ic := ∫ x in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
    (x.1 * Real.exp (-((1 : ℝ) * x.1 * x.2))) /
      ((((1 / 2 + x.1 ^ ((4 : ℝ) * (1 - 1) / 2) / ((1 : ℝ) * x.2 ^ ((4 : ℝ) * 1 / 2))) ^ (1 : ℝ) /
        ((1 : ℝ) * (1 + x.1 ^ ((4 : ℝ) * (1 - 1) / 2) /
          ((1 : ℝ) * x.2 ^ ((4 : ℝ) * 1 / 2))) ^ (-1 : ℝ) + 0))) *
        (1 - Real.exp (-((1 : ℝ) * x.1))))
  set I1 := ∫ x in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
    (x.1 * Real.exp (-((1 : ℝ) * x.1 * x.2))) /
      ((1 / 2 + x.1 ^ ((4 : ℝ) * (1 - 1) / 2) / ((1 : ℝ) * x.2 ^ ((4 : ℝ) * 1 / 2))) *
        (1 - Real.exp (-((1 : ℝ) * x.1))))
  set I2 := ∫ x in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
    (x.1 * Real.exp (-((1 : ℝ) * x.1 * x.2))) /
      ((1 + x.1 ^ ((4 : ℝ) * (1 - 1) / 2) / ((1 : ℝ) * x.2 ^ ((4 : ℝ) * 1 / 2))) *
        (1 - Real.exp (-((1 : ℝ) * x.1))))
  have heq : (1 / 2 : ℝ) ^ 2 * Ic = (1 / 2) * I1 - (1 / 2) * I2 :=
    (integral_const_mul ((1 / 2 : ℝ) ^ 2) _).symm.trans
      ((setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpt).trans
        ((integral_sub (hint1.const_mul (1 / 2)) (hint2.const_mul (1 / 2))).trans
          (by rw [integral_const_mul, integral_const_mul])))
  linear_combination (4 / 5) * (1 : ℝ) ^ 2 * heq

private lemma gTheta_one_four_one_pos {m : ℝ} (hm : 0 < m) : 0 < gTheta 1 4 1 m 1 := by
  have hint := integrableOn_gTheta_integrand (θ := 1) (α := 4) (ε := 1) (m := m) (z := 1)
    zero_lt_one (by norm_num) zero_le_one hm zero_lt_one
  rw [gTheta_def, setIntegral_Ioi_Ioo_eq_prod hint]
  let B : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4)
  have hB_sub : B ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨Set.mem_Ioi.mpr (by linarith [hx.1.1]),
      Set.mem_Ioo.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  let c : ℝ := Real.exp (-2) / (m + 16)
  have hB_vol : volume B = ENNReal.ofReal (1 / 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
  have h1 : (1 / 2) * c ≤ ∫ x in B, (x.1 * Real.exp (-((1 : ℝ) * x.1 * x.2))) /
      ((m + x.1 ^ ((4 : ℝ) * (1 - 1) / 2) / ((1 : ℝ) * x.2 ^ ((4 : ℝ) * 1 / 2))) *
        (1 - Real.exp (-((1 : ℝ) * x.1)))) := by
    rw [show (1 / 2) * c = ∫ _ in B, c by
      rw [setIntegral_const, Measure.real, hB_vol, ENNReal.toReal_ofReal (by norm_num),
        smul_eq_mul]]
    refine setIntegral_mono_on (integrableOn_const (hB_vol ▸ ENNReal.ofReal_lt_top).ne)
      (hint.mono_set hB_sub) (measurableSet_Icc.prod measurableSet_Icc)
      fun x ⟨⟨hq1, hq2⟩, hs1, hs2⟩ ↦ ?_
    rw [show (4 : ℝ) * (1 - 1) / 2 = 0 by norm_num, Real.rpow_zero,
      show (4 : ℝ) * 1 / 2 = (2 : ℝ) by norm_num, Real.rpow_two]; simp only [one_mul]
    have hW_le : 1 / x.2 ^ 2 ≤ 16 := (div_le_iff₀ (by nlinarith)).mpr (by nlinarith)
    have hden1 : 0 < 1 - Real.exp (-x.1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hexp : Real.exp (-2) ≤ x.1 * Real.exp (-(x.1 * x.2)) := by
      have := Real.exp_le_exp.mpr (by nlinarith : (-2 : ℝ) ≤ -(x.1 * x.2))
      nlinarith [Real.exp_pos (-(x.1 * x.2))]
    exact div_le_div₀ (mul_nonneg (by linarith) (Real.exp_nonneg _)) hexp
      (mul_pos (by linarith [div_pos one_pos (by nlinarith : 0 < x.2 ^ 2)]) hden1)
      (by nlinarith [Real.exp_pos (-x.1)])
  have h2 := setIntegral_mono_set hint
    ((ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).mpr
      (Eventually.of_forall fun x hx ↦ div_nonneg (mul_nonneg hx.1.out.le (Real.exp_nonneg _))
        (mul_nonneg (add_nonneg hm.le (div_nonneg (Real.rpow_nonneg hx.1.out.le _)
          (mul_nonneg zero_le_one (Real.rpow_nonneg hx.2.1.le _))))
          (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hx.1.out]))).le)))
    hB_sub.eventuallySubset
  have hc_pos : 0 < c := div_pos (Real.exp_pos _) (by linarith)
  exact mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) (h1.trans h2))

private lemma integral_exp_const_GTheta_Ioi (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z + c * GTheta 1 4 1 p z)) =
      Real.exp (c * GTheta 1 4 1 p 1) := by
  rw [(setIntegral_congr_fun measurableSet_Ioi
      (g := fun z ↦ Real.exp (c * GTheta 1 4 1 p 1) * Real.exp (-z)) fun z hz ↦ by
      dsimp only; rw [GTheta_eps_one_eq_const 1 4 p hz, Real.exp_add, mul_comm]),
    integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

private lemma integral_lin_exp_Ioi (c₁ c₂ : ℝ) :
    ∫ z in Set.Ioi (0 : ℝ), (c₁ * Real.exp (-z) + c₂ * Real.exp (-2 * z)) = c₁ + (1 / 2) * c₂ := by
  rw [integral_add ((integrableOn_exp_neg_Ioi 0).const_mul c₁)
      ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul c₂),
    integral_const_mul, integral_const_mul, integral_exp_neg_Ioi_zero,
    integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]; norm_num; ring

private lemma isPoissonRandomMeasure_cellularMarkedIntensity (lam_s lam_d : ℝ) (hld : 0 < lam_d) :
    TauCeti.Probability.IsPoissonRandomMeasure
      (cellularMarkedIntensity lam_s lam_d hld).poissonLaw id
      (cellularMarkedIntensity lam_s lam_d hld) :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
    Measure.laplaceFunctional_poissonLaw (cellularMarkedIntensity lam_s lam_d hld) hf

private def cellularVarPrintedGen (ϱ : ℝ) : ℝ :=
  let β := (1 : ℝ) / (2 : ℕ)
  let r := (1 : ℝ) / 1
  (∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
    ((2 * (2 : ℕ) ^ 2 / 1 ^ 2) *
        Real.exp (r * (2 * β) * GTheta 1 4 1 (1 - β, 2, 2, 1 - β, 1, β) z) -
      ((2 : ℕ) ^ 2 / 1 ^ 2) * Real.exp (-z + r * (2 * β) * GTheta 1 4 1 (1 - β, 1, 0, 0, 0, ϱ) z) -
      (((2 : ℕ) ^ 2 - 1) ^ 2 * 1 ^ 2 / (144 * (2 : ℕ) ^ 2)) *
        Real.exp (-z - r * (2 * β) * GTheta 1 4 1 (1, 1, 0, 0, 0, ϱ) z) -
      (((2 : ℕ) ^ 2 - 1) / 6) * Real.exp (-z + r * β ^ 2 * GTheta 1 4 1 (1 - β, 1, 1, 1, -1, 0) z) -
      ((2 : ℕ) ^ 2 / 1) * Real.exp (r * β * GTheta 1 4 1 (1 - β, 1, 0, 0, 0, ϱ) z) +
      (((2 : ℕ) ^ 2 - 1) * 1 / 12) * Real.exp (r * β * GTheta 1 4 1 (1, 1, 0, 0, 0, ϱ) z))) +
    ((2 : ℕ) ^ 2 + 2 * (2 : ℕ) - 3) / 4

private lemma printed_f2_integral_eval (ϱ : ℝ) :
    cellularVarPrintedGen ϱ =
      8 * Real.exp (GTheta 1 4 1 (1 / 2, 2, 2, 1 / 2, 1, 1 / 2) 1) -
        4 * Real.exp ((1 / 2) * GTheta 1 4 1 (1 / 2, 1, 0, 0, 0, ϱ) 1) +
        (1 / 4) * Real.exp ((1 / 2) * GTheta 1 4 1 (1, 1, 0, 0, 0, ϱ) 1) -
        2 * Real.exp (GTheta 1 4 1 (1 / 2, 1, 0, 0, 0, ϱ) 1) -
        (1 / 128) * Real.exp (-GTheta 1 4 1 (1, 1, 0, 0, 0, ϱ) 1) -
        (1 / 4) * Real.exp ((gTheta 1 4 1 (1 / 2) 1 - gTheta 1 4 1 1 1) / 2) + 5 / 4 := by
  rw [cellularVarPrintedGen, Nat.cast_ofNat]
  set Gv := GTheta 1 4 1 (1 / 2, 2, 2, 1 / 2, 1, 1 / 2) 1
  set Ga := GTheta 1 4 1 (1 / 2, 1, 0, 0, 0, ϱ) 1
  set Gb := GTheta 1 4 1 (1, 1, 0, 0, 0, ϱ) 1
  set C := (gTheta 1 4 1 (1 / 2) 1 - gTheta 1 4 1 1 1) / 2
  rw [(setIntegral_congr_fun measurableSet_Ioi
      (g := fun z ↦ (8 * Real.exp Gv - 4 * Real.exp ((1 / 2) * Ga) +
          (1 / 4) * Real.exp ((1 / 2) * Gb)) * Real.exp (-z) +
        (-(4 * Real.exp Ga + (1 / 64) * Real.exp (-Gb) + (1 / 2) * Real.exp C)) *
          Real.exp (-2 * z)) fun z hz ↦ by
      dsimp only
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, GTheta_eps_one_eq_const 1 4 _ hz,
        GTheta_eps_one_eq_const 1 4 _ hz, GTheta_eps_one_eq_const 1 4 _ hz,
        GTheta_eps_one_eq_const 1 4 _ hz]
      simp only [one_div_one, one_mul, cross_GTheta_eval, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      rw [sub_eq_add_neg (-z), Real.exp_add, Real.exp_add, Real.exp_add]
      have hz2 : Real.exp (-z) * Real.exp (-z) = Real.exp (-2 * z) := by
        rw [← Real.exp_add]; congr 1; ring
      norm_num at hz2 ⊢
      linear_combination -(4 * Real.exp Ga + 1 / 64 * Real.exp (-Gb) + 1 / 2 * Real.exp C) * hz2),
    integral_lin_exp_Ioi]; norm_num; ring

/-- Explicit counterexample on `(cellularMarkedIntensity 1 1 zero_lt_one).poissonLaw` at
`(lam_s, lam_d, θ, α, ε, η, F) = (1, 1, 1, 4, 1, 1, 2)` refuting both
`cellularVarAoIFormulaPrinted` and `cellularVarAoIFormulaPrintedRho1`. -/
theorem cellular_var_aoi_source_erratum_counterexample :
    let P := (cellularMarkedIntensity 1 1 zero_lt_one).poissonLaw
    let σSq := (∫ r, (∫ ω, conditionalQuadAoI 2 1 (cellularMuOfMeasure 2 1 r 4 1 1 ω) ∂P)
        ∂voronoiSensorMeasure 1) -
      (∫ r, (∫ ω, conditionalAvgAoI 2 1 (cellularMuOfMeasure 2 1 r 4 1 1 ω) ∂P)
        ∂voronoiSensorMeasure 1) ^ 2
    TauCeti.Probability.IsPoissonRandomMeasure P id (cellularMarkedIntensity 1 1 zero_lt_one) ∧
      σSq < cellularVarAoIFormulaPrinted 1 1 1 4 1 1 2 ∧
      σSq < cellularVarAoIFormulaPrintedRho1 1 1 1 4 1 1 2 ∧
      σSq ≠ cellularVarAoIFormulaPrinted 1 1 1 4 1 1 2 ∧
      σSq ≠ cellularVarAoIFormulaPrintedRho1 1 1 1 4 1 1 2 := by
  intro P σSq
  have hM := isPoissonRandomMeasure_cellularMarkedIntensity 1 1 zero_lt_one
  have hvar : σSq = cellularVarAoIFormula 1 1 1 4 1 1 2 := by
    simpa only [σSq, P, id_eq] using cellular_var_aoi zero_lt_one zero_lt_one hM
      zero_lt_one (by norm_num : (2 : ℝ) < 4) zero_lt_one le_rfl
      (by decide : 1 ≤ 2) zero_lt_one (by norm_num : (1 : ℝ) < (2 : ℕ))
  let A : ℝ := gTheta 1 4 1 (1 / 2) 1
  let B : ℝ := gTheta 1 4 1 1 1
  let V : ℝ := GTheta 1 4 1 (1 / 2, 2, 2, 1 / 2, 1, 1 / 2) 1
  have hA_pos : 0 < A := gTheta_one_four_one_pos (by norm_num)
  have hB_pos : 0 < B := gTheta_one_four_one_pos zero_lt_one
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity : 0 < 2 * A) (by
    simpa only [A, V, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      two_mul_gTheta_le_GTheta_var (θ := 1) (α := 4) (ε := 1) (β := 1 / 2) (z := 1)
        zero_lt_one (by norm_num) zero_le_one (by norm_num) (by norm_num) zero_lt_one)
  have htrue : cellularVarAoIFormula 1 1 1 4 1 1 2 =
      8 * Real.exp (V / 2) - 4 * Real.exp A - (1 / 64) * Real.exp (-B) -
        (1 / 2) * Real.exp ((A - B) / 2) - 4 * Real.exp (A / 2) +
        (1 / 4) * Real.exp (-B / 2) + 3 / 4 := by
    rw [cellularVarAoIFormula_def]; dsimp only
    simp_rw [Nat.cast_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_eq_add_neg (-_ : ℝ),
      show -((1 / 1 : ℝ) * (1 / 2) * GTheta 1 4 1 (1, 1, 0, 0, 0, 1) _) =
        (-(1 / 2) : ℝ) * GTheta 1 4 1 (1, 1, 0, 0, 0, 1) _ by ring,
      show (1 / 1 : ℝ) * (1 / 2) = 1 / 2 by norm_num, integral_exp_const_GTheta_Ioi,
      GTheta_eq_gTheta]
    change 2 * (2 : ℝ) ^ 2 / 1 ^ 2 * Real.exp ((1 / 2) * V) - (2 : ℝ) ^ 2 / 1 ^ 2 *
        Real.exp ((1 / 2) * A) ^ 2 -
      ((2 : ℝ) ^ 2 - 1) ^ 2 * 1 ^ 2 / (144 * (2 : ℝ) ^ 2) * Real.exp (-(1 / 2) * B) ^ 2 -
      ((2 : ℝ) ^ 2 - 1) / 6 * Real.exp ((1 / 2) * A) * Real.exp (-(1 / 2) * B) -
      (2 : ℝ) ^ 2 / 1 * Real.exp ((1 / 2) * A) +
      ((2 : ℝ) ^ 2 - 1) * 1 / 12 * Real.exp (-(1 / 2) * B) + ((2 : ℝ) ^ 2 - 1) / 4 = _
    rw [show (1 / 2 : ℝ) * V = V / 2 by ring, show (1 / 2 : ℝ) * A = A / 2 by ring,
      show -(1 / 2 : ℝ) * B = -B / 2 by ring, sq (Real.exp (A / 2)), ← Real.exp_add,
      show A / 2 + A / 2 = A by ring, sq (Real.exp (-B / 2)), ← Real.exp_add,
      show -B / 2 + -B / 2 = -B by ring,
      show (((2 : ℝ) ^ 2 - 1) / 6) * Real.exp (A / 2) * Real.exp (-B / 2) =
        (1 / 2) * (Real.exp (A / 2) * Real.exp (-B / 2)) by ring,
      ← Real.exp_add, show A / 2 + -B / 2 = (A - B) / 2 by ring]; ring
  have hp0 : cellularVarAoIFormulaPrinted 1 1 1 4 1 1 2 =
      8 * Real.exp V - 577 / 128 - (1 / 4) * Real.exp ((A - B) / 2) :=
    (printed_f2_integral_eval 0).trans (by
      simp only [GTheta_zero_rho, mul_zero, neg_zero, Real.exp_zero]; dsimp only [A, B, V]; ring)
  have hp1 : cellularVarAoIFormulaPrintedRho1 1 1 1 4 1 1 2 =
      8 * Real.exp V - 4 * Real.exp (A / 2) + (1 / 4) * Real.exp (B / 2) -
        2 * Real.exp A - (1 / 128) * Real.exp (-B) - (1 / 4) * Real.exp ((A - B) / 2) + 5 / 4 :=
    (printed_f2_integral_eval 1).trans (by
      simp only [GTheta_eq_gTheta]; dsimp only [A, B, V]
      rw [show (1 / 2 : ℝ) * A = A / 2 by ring, show (1 / 2 : ℝ) * B = B / 2 by ring])
  have hV_lt : Real.exp (V / 2) < Real.exp V := Real.exp_lt_exp.mpr (by linarith)
  have hA1 : 1 < Real.exp A := Real.one_lt_exp_iff.mpr hA_pos
  have hA2 : 1 < Real.exp (A / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hB1 : Real.exp (-B / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hB2 : Real.exp (-B / 2) < Real.exp (B / 2) := Real.exp_lt_exp.mpr (by linarith)
  have heB : 0 < Real.exp (-B) := Real.exp_pos _
  have heAB : 0 < Real.exp ((A - B) / 2) := Real.exp_pos _
  have hlt1 : σSq < cellularVarAoIFormulaPrinted 1 1 1 4 1 1 2 := by rw [hvar, htrue, hp0]; linarith
  have hlt2 : σSq < cellularVarAoIFormulaPrintedRho1 1 1 1 4 1 1 2 := by
    rw [hvar, htrue, hp1]; linarith
  exact ⟨hM, hlt1, hlt2, hlt1.ne, hlt2.ne⟩

/-! ### Section 4: Slotted ALOHA (`F = 1`) Variance Specialization and Counterexample -/

/-- Repaired exact analytical formula for the variance of AoI over the typical link in a Poisson
cellular network under Slotted ALOHA (`F = 1`). -/
def cellularSAVarAoIFormula (lam_s lam_d θ α ε η : ℝ) : ℝ :=
  let I2 := ∫ z in Set.Ioi (0 : ℝ),
    Real.exp (-z + (lam_s / lam_d) * η * GTheta θ α ε (1 - η, 2, 2, 1 - η, 1, η) z)
  let Im1 := ∫ z in Set.Ioi (0 : ℝ),
    Real.exp (-z + (lam_s / lam_d) * η * GTheta θ α ε (1 - η, 1, 0, 0, 0, 1) z)
  (2 / η ^ 2) * I2 - (1 / η ^ 2) * Im1 ^ 2 - (1 / η) * Im1

/-- Defining equation for `cellularSAVarAoIFormula`. -/
theorem cellularSAVarAoIFormula_def (lam_s lam_d θ α ε η : ℝ) :
    cellularSAVarAoIFormula lam_s lam_d θ α ε η =
      let I2 := ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z + (lam_s / lam_d) * η * GTheta θ α ε (1 - η, 2, 2, 1 - η, 1, η) z)
      let Im1 := ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-z + (lam_s / lam_d) * η * GTheta θ α ε (1 - η, 1, 0, 0, 0, 1) z)
      (2 / η ^ 2) * I2 - (1 / η ^ 2) * Im1 ^ 2 - (1 / η) * Im1 := by rfl

/-- Literal printed Slotted ALOHA variance expression (with `ϱ = 0` in `(1 - η, 1, 0, 0, 0, 0)`),
retained for the explicit discrepancy counterexample. -/
def cellularSAVarAoIFormulaPrinted (lam_s lam_d θ α ε η : ℝ) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
    ((2 / η ^ 2) * Real.exp (2 * (lam_s / lam_d) * η * GTheta θ α ε (1 - η, 2, 2, 1 - η, 1, η) z) -
      (1 / η ^ 2) *
        Real.exp (-z + 2 * (lam_s / lam_d) * η * GTheta θ α ε (1 - η, 1, 0, 0, 0, 0) z) -
      (1 / η) * Real.exp ((lam_s / lam_d) * η * GTheta θ α ε (1 - η, 1, 0, 0, 0, 0) z))

/-- Defining equation for `cellularSAVarAoIFormulaPrinted`. -/
theorem cellularSAVarAoIFormulaPrinted_def (lam_s lam_d θ α ε η : ℝ) :
    cellularSAVarAoIFormulaPrinted lam_s lam_d θ α ε η =
      ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
        ((2 / η ^ 2) *
            Real.exp (2 * (lam_s / lam_d) * η * GTheta θ α ε (1 - η, 2, 2, 1 - η, 1, η) z) -
          (1 / η ^ 2) *
            Real.exp (-z + 2 * (lam_s / lam_d) * η * GTheta θ α ε (1 - η, 1, 0, 0, 0, 0) z) -
          (1 / η) *
            Real.exp ((lam_s / lam_d) * η * GTheta θ α ε (1 - η, 1, 0, 0, 0, 0) z)) := by rfl

/-- Printed Slotted ALOHA variance expression with `ϱ = 0` patched to `ϱ = 1` in
`(1 - η, 1, 0, 0, 0, 1)` (retaining `2 * (lam_s / lam_d) * η` and `∫ e^{-2z}`), retained for the
discrepancy counterexample. -/
def cellularSAVarAoIFormulaPrintedRho1 (lam_s lam_d θ α ε η : ℝ) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
    ((2 / η ^ 2) * Real.exp (2 * (lam_s / lam_d) * η * GTheta θ α ε (1 - η, 2, 2, 1 - η, 1, η) z) -
      (1 / η ^ 2) *
        Real.exp (-z + 2 * (lam_s / lam_d) * η * GTheta θ α ε (1 - η, 1, 0, 0, 0, 1) z) -
      (1 / η) * Real.exp ((lam_s / lam_d) * η * GTheta θ α ε (1 - η, 1, 0, 0, 0, 1) z))

/-- Defining equation for `cellularSAVarAoIFormulaPrintedRho1`. -/
theorem cellularSAVarAoIFormulaPrintedRho1_def (lam_s lam_d θ α ε η : ℝ) :
    cellularSAVarAoIFormulaPrintedRho1 lam_s lam_d θ α ε η =
      ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
        ((2 / η ^ 2) *
            Real.exp (2 * (lam_s / lam_d) * η * GTheta θ α ε (1 - η, 2, 2, 1 - η, 1, η) z) -
          (1 / η ^ 2) *
            Real.exp (-z + 2 * (lam_s / lam_d) * η * GTheta θ α ε (1 - η, 1, 0, 0, 0, 1) z) -
          (1 / η) *
            Real.exp ((lam_s / lam_d) * η * GTheta θ α ε (1 - η, 1, 0, 0, 0, 1) z)) := by rfl

/-- At `F = 1`, `cellularVarAoIFormula` reduces identically to `cellularSAVarAoIFormula`. -/
theorem cellularVarAoIFormula_one (lam_s lam_d θ α ε η : ℝ) :
    cellularVarAoIFormula lam_s lam_d θ α ε η 1 = cellularSAVarAoIFormula lam_s lam_d θ α ε η := by
  rw [cellularVarAoIFormula_def, cellularSAVarAoIFormula_def]
  simp only [Nat.cast_one, div_one]; ring

/-- Exact variance of the Age of Information over the typical link in a Poisson cellular network
under Slotted ALOHA (`F = 1`) for `0 < η < 1` and `0 < ε ≤ 1`. -/
theorem cellular_sa_var_aoi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (Plane × ℝ)} {lam_s lam_d θ α ε η : ℝ}
    (hlams : 0 < lam_s) (hld : 0 < lam_d)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (cellularMarkedIntensity lam_s lam_d hld))
    (hθ : 0 < θ) (hα : 2 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1) :
    (∫ r, (∫ ω, conditionalQuadAoI 1 η (cellularMuOfMeasure 1 η r α ε θ (M ω)) ∂P)
        ∂voronoiSensorMeasure lam_d) -
      (∫ r, (∫ ω, conditionalAvgAoI 1 η (cellularMuOfMeasure 1 η r α ε θ (M ω)) ∂P)
        ∂voronoiSensorMeasure lam_d) ^ 2 =
      cellularSAVarAoIFormula lam_s lam_d θ α ε η :=
  (cellular_var_aoi hlams hld hM hθ hα hε0 hε1 le_rfl hη0 (by simpa using hη1)).trans
    (cellularVarAoIFormula_one lam_s lam_d θ α ε η)

private def cellularSAVarPrintedGen (ϱ : ℝ) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
    ((2 / (1 / 2 : ℝ) ^ 2) *
        Real.exp (2 * (1 / 1) * (1 / 2) * GTheta 1 4 1 (1 - 1 / 2, 2, 2, 1 - 1 / 2, 1, 1 / 2) z) -
      (1 / (1 / 2 : ℝ) ^ 2) *
        Real.exp (-z + 2 * (1 / 1) * (1 / 2) * GTheta 1 4 1 (1 - 1 / 2, 1, 0, 0, 0, ϱ) z) -
      (1 / (1 / 2 : ℝ)) * Real.exp ((1 / 1) * (1 / 2) * GTheta 1 4 1 (1 - 1 / 2, 1, 0, 0, 0, ϱ) z))

private lemma printed_sa_integral_eval (ϱ : ℝ) :
    cellularSAVarPrintedGen ϱ =
      8 * Real.exp (GTheta 1 4 1 (1 / 2, 2, 2, 1 / 2, 1, 1 / 2) 1) -
        2 * Real.exp (GTheta 1 4 1 (1 / 2, 1, 0, 0, 0, ϱ) 1) -
        2 * Real.exp ((1 / 2) * GTheta 1 4 1 (1 / 2, 1, 0, 0, 0, ϱ) 1) := by
  rw [cellularSAVarPrintedGen]
  set Gv := GTheta 1 4 1 (1 / 2, 2, 2, 1 / 2, 1, 1 / 2) 1
  set Ga := GTheta 1 4 1 (1 / 2, 1, 0, 0, 0, ϱ) 1
  rw [(setIntegral_congr_fun measurableSet_Ioi
      (g := fun z ↦ (8 * Real.exp Gv - 2 * Real.exp ((1 / 2) * Ga)) * Real.exp (-z) +
        (-(4 * Real.exp Ga)) * Real.exp (-2 * z)) fun z hz ↦ by
      dsimp only
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, GTheta_eps_one_eq_const 1 4 _ hz,
        GTheta_eps_one_eq_const 1 4 _ hz, show 2 * (1 / 1 : ℝ) * (1 / 2) = 1 by norm_num,
        show (1 / 1 : ℝ) * (1 / 2) = 1 / 2 by norm_num, one_mul, Real.exp_add]
      have hz2 : Real.exp (-z) * Real.exp (-z) = Real.exp (-2 * z) := by
        rw [← Real.exp_add]; congr 1; ring
      norm_num at hz2 ⊢; linear_combination -(4 * Real.exp Ga) * hz2),
    integral_lin_exp_Ioi]; ring

/-- Explicit counterexample on `(cellularMarkedIntensity 1 1 zero_lt_one).poissonLaw` at
`(lam_s, lam_d, θ, α, ε, η) = (1, 1, 1, 4, 1, 1 / 2)` refuting both `cellularSAVarAoIFormulaPrinted`
and `cellularSAVarAoIFormulaPrintedRho1`. -/
theorem cellular_sa_var_aoi_source_erratum_counterexample :
    let P := (cellularMarkedIntensity 1 1 zero_lt_one).poissonLaw
    let σSq := (∫ r, (∫ ω, conditionalQuadAoI 1 (1 / 2)
          (cellularMuOfMeasure 1 (1 / 2) r 4 1 1 ω) ∂P) ∂voronoiSensorMeasure 1) -
      (∫ r, (∫ ω, conditionalAvgAoI 1 (1 / 2)
          (cellularMuOfMeasure 1 (1 / 2) r 4 1 1 ω) ∂P) ∂voronoiSensorMeasure 1) ^ 2
    TauCeti.Probability.IsPoissonRandomMeasure P id (cellularMarkedIntensity 1 1 zero_lt_one) ∧
      σSq < cellularSAVarAoIFormulaPrinted 1 1 1 4 1 (1 / 2) ∧
      σSq < cellularSAVarAoIFormulaPrintedRho1 1 1 1 4 1 (1 / 2) ∧
      σSq ≠ cellularSAVarAoIFormulaPrinted 1 1 1 4 1 (1 / 2) ∧
      σSq ≠ cellularSAVarAoIFormulaPrintedRho1 1 1 1 4 1 (1 / 2) := by
  intro P σSq
  have hM := isPoissonRandomMeasure_cellularMarkedIntensity 1 1 zero_lt_one
  have hvar : σSq = cellularSAVarAoIFormula 1 1 1 4 1 (1 / 2) := by
    simpa only [σSq, P, id_eq] using cellular_sa_var_aoi zero_lt_one zero_lt_one hM
      zero_lt_one (by norm_num : (2 : ℝ) < 4) zero_lt_one le_rfl
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let K₁ : ℝ := gTheta 1 4 1 (1 / 2) 1
  let K₂ : ℝ := GTheta 1 4 1 (1 / 2, 2, 2, 1 / 2, 1, 1 / 2) 1
  have hK1_pos : 0 < K₁ := gTheta_one_four_one_pos (by norm_num)
  have hK2_pos : 0 < K₂ := lt_of_lt_of_le (by positivity : 0 < 2 * K₁) (by
    simpa only [K₁, K₂, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      two_mul_gTheta_le_GTheta_var (θ := 1) (α := 4) (ε := 1) (β := 1 / 2) (z := 1)
        zero_lt_one (by norm_num) zero_le_one (by norm_num) (by norm_num) zero_lt_one)
  have htrue : cellularSAVarAoIFormula 1 1 1 4 1 (1 / 2) =
      8 * Real.exp (K₂ / 2) - 4 * Real.exp K₁ - 2 * Real.exp (K₁ / 2) := by
    rw [cellularSAVarAoIFormula_def]; dsimp only
    simp_rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 / 1 : ℝ) * (1 / 2) = 1 / 2 by norm_num, integral_exp_const_GTheta_Ioi,
      GTheta_eq_gTheta]; dsimp only [K₁, K₂]
    rw [show (1 / 2 : ℝ) * K₂ = K₂ / 2 by ring, show (1 / 2 : ℝ) * K₁ = K₁ / 2 by ring,
      sq (Real.exp (K₁ / 2)), ← Real.exp_add, show K₁ / 2 + K₁ / 2 = K₁ by ring]; norm_num; ring
  have hp0 : cellularSAVarAoIFormulaPrinted 1 1 1 4 1 (1 / 2) = 8 * Real.exp K₂ - 4 :=
    (printed_sa_integral_eval 0).trans
      (by simp only [GTheta_zero_rho, mul_zero, Real.exp_zero]; dsimp only [K₂]; ring)
  have hp1 : cellularSAVarAoIFormulaPrintedRho1 1 1 1 4 1 (1 / 2) =
      8 * Real.exp K₂ - 2 * Real.exp K₁ - 2 * Real.exp (K₁ / 2) :=
    (printed_sa_integral_eval 1).trans (by
      simp only [GTheta_eq_gTheta]; dsimp only [K₁, K₂]
      rw [show (1 / 2 : ℝ) * K₁ = K₁ / 2 by ring])
  have hK2_lt : Real.exp (K₂ / 2) < Real.exp K₂ := Real.exp_lt_exp.mpr (by linarith)
  have hK1_gt1 : 1 < Real.exp K₁ := Real.one_lt_exp_iff.mpr hK1_pos
  have heK12 : 0 < Real.exp (K₁ / 2) := Real.exp_pos _
  have hlt1 : σSq < cellularSAVarAoIFormulaPrinted 1 1 1 4 1 (1 / 2) := by
    rw [hvar, htrue, hp0]; linarith
  have hlt2 : σSq < cellularSAVarAoIFormulaPrintedRho1 1 1 1 4 1 (1 / 2) := by
    rw [hvar, htrue, hp1]; linarith
  exact ⟨hM, hlt1, hlt2, hlt1.ne, hlt2.ne⟩

/-! ### Section 5: Joint Intended-Domain Non-Vacuity Witness -/

private lemma prob_sq_integral_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {X Q : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hX : Integrable X μ) (hQ : Integrable Q μ) (hle : ∀ᵐ x ∂μ, X x ^ 2 + c ≤ Q x) :
    (∫ x, X x ∂μ) ^ 2 + c ≤ ∫ x, Q x ∂μ := by
  have hX2 : Integrable (fun x ↦ X x ^ 2) μ := hQ.mono' (hX.aestronglyMeasurable.pow 2)
    (hle.mono fun x hx ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith)
  let m : ℝ := ∫ x, X x ∂μ
  have hdiff_nn : 0 ≤ ∫ x, (X x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hdiff_eq : ∫ x, (X x - m) ^ 2 ∂μ = (∫ x, X x ^ 2 ∂μ) - m ^ 2 := by
    rw [show (fun x ↦ (X x - m) ^ 2) = fun x ↦ (X x ^ 2 - (2 * m) * X x) + m ^ 2 by ext x; ring,
      integral_add (f := fun x ↦ X x ^ 2 - (2 * m) * X x) (g := fun _ ↦ m ^ 2)
        (hX2.sub (hX.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub hX2 (hX.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]; dsimp only [m]; ring
  have hmono := integral_mono_ae (f := fun x ↦ X x ^ 2 + c) (g := Q)
    (hX2.add (integrable_const c)) hQ hle
  rw [integral_add (f := fun x ↦ X x ^ 2) (g := fun _ ↦ c) hX2 (integrable_const c),
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  dsimp only [m] at hdiff_nn hdiff_eq; linarith

private lemma condQuad_sub_sq_condAvg_ge_two {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    (conditionalAvgAoI 2 (1 / 2) μ) ^ 2 + 2 ≤ conditionalQuadAoI 2 (1 / 2) μ := by
  let p : ℝ := (1 / 2) * μ
  have hp0 : 0 < p := mul_pos (by norm_num) hμ0
  have hp2 : p ≤ 1 / 2 := by dsimp only [p]; linarith
  have hid : conditionalQuadAoI 2 (1 / 2) μ - (conditionalAvgAoI 2 (1 / 2) μ) ^ 2 =
      4 * (1 - p) / p ^ 2 + (1 / 4) * (1 + p - (1 / 16) * p ^ 2) := by
    rw [conditionalQuadAoI_def, conditionalAvgAoI_def, Nat.cast_ofNat]
    have hne : (1 / 2 : ℝ) * μ ≠ 0 := hp0.ne'
    field_simp [hne]; dsimp only [p]; ring
  have ht1 : 2 ≤ 4 * (1 - p) / p ^ 2 := (le_div_iff₀ (sq_pos_of_pos hp0)).mpr (by nlinarith)
  linarith [show 0 ≤ (1 / 4) * (1 + p - (1 / 16) * p ^ 2) by nlinarith]

private lemma fsa2_half_moments_pos {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {μ : α → ℝ} (h1 : Integrable μ ν)
    (hm1 : Integrable (fun x ↦ (μ x)⁻¹) ν) (hm2 : Integrable (fun x ↦ ((μ x) ^ 2)⁻¹) ν)
    (hae : ∀ᵐ x ∂ν, 0 < μ x ∧ μ x ≤ 1) :
    (1 / 2 : ℝ) ≤ ∫ x, conditionalAvgAoI 2 (1 / 2) (μ x) ∂ν ∧
      (∫ x, conditionalAvgAoI 2 (1 / 2) (μ x) ∂ν) ^ 2 + 2 ≤
        ∫ x, conditionalQuadAoI 2 (1 / 2) (μ x) ∂ν := by
  have hX : Integrable (fun x ↦ conditionalAvgAoI 2 (1 / 2) (μ x)) ν :=
    (((h1.const_mul (1 / 16)).add (hm1.const_mul 4)).add (integrable_const (-1 / 2))).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.add_apply]; rw [conditionalAvgAoI_def, Nat.cast_ofNat,
          show (2 : ℝ) / (1 / 2 * μ x) = 4 * (μ x)⁻¹ by
            rw [div_eq_mul_inv, mul_inv]; norm_num; ring]; ring)
  have hQ : Integrable (fun x ↦ conditionalQuadAoI 2 (1 / 2) (μ x)) ν :=
    ((((hm2.const_mul 32).sub (hm1.const_mul 12)).add (h1.const_mul (1 / 16))).add
      (integrable_const 1)).congr (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]
        rw [conditionalQuadAoI_def, Nat.cast_ofNat, mul_pow,
          show 2 * (2 : ℝ) ^ 2 / ((1 / 2) ^ 2 * μ x ^ 2) = 32 * (μ x ^ 2)⁻¹ by
            rw [div_eq_mul_inv, mul_inv]; norm_num; ring,
          show (2 : ℝ) * (2 * 2 - 1) / (1 / 2 * μ x) = 12 * (μ x)⁻¹ by
            rw [div_eq_mul_inv, mul_inv]; norm_num; ring]; ring)
  have havg : (1 / 2 : ℝ) ≤ ∫ x, conditionalAvgAoI 2 (1 / 2) (μ x) ∂ν := by
    have hmono := integral_mono_ae (integrable_const (1 / 2 : ℝ)) hX (hae.mono fun x hx ↦ by
      have h := (conditionalAvgAoI_ge_amgm (F := 2) (by decide) (η := 1 / 2) (by norm_num) hx.1).le
      rw [Nat.cast_ofNat, show Real.sqrt (((2 : ℝ) ^ 2 - 1) / 12) = 1 / 2 by
        rw [show ((2 : ℝ) ^ 2 - 1) / 12 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        at h; linarith)
    simpa [integral_const, probReal_univ] using hmono
  exact ⟨havg, prob_sq_integral_add_le (by norm_num) hX hQ
    (hae.mono fun _ hx ↦ condQuad_sub_sq_condAvg_ge_two hx.1 hx.2)⟩

/-- Joint intended-domain non-vacuity witness at
`(F, η, lam_s, lam_d, r_bipo, θ, α, ε) = (2, 1/2, 2, 1, 1, 1, 4, 1/2)` realizing simultaneously
the marked cellular PPP, planar bipolar PPP, Rayleigh-FSA fading/activity channel, and FSA renewal
process with strictly positive finite AoI means and variances in both networks. -/
theorem exists_joint_cellular_and_bipolar_fsa_network :
    let P_cell := (cellularMarkedIntensity 2 1 zero_lt_one).poissonLaw
    let P_bipo := (planeLebesgue 2).poissonLaw
    let C_bipo := bipolarConst 2 1 4 1
    IsProbabilityMeasure (voronoiSensorMeasure 1) ∧
      TauCeti.Probability.IsPoissonRandomMeasure P_cell id
        (cellularMarkedIntensity 2 1 zero_lt_one) ∧
      TauCeti.Probability.IsPoissonRandomMeasure P_bipo id (planeLebesgue 2) ∧
      (∃ (Ω_ch : Type) (_ : MeasurableSpace Ω_ch) (P_ch : Measure Ω_ch)
          (_ : IsProbabilityMeasure P_ch) (h₀ : Ω_ch → ℝ) (hn : ℕ → Ω_ch → ℝ × ℝ),
        HasLaw h₀ (ProbabilityTheory.expMeasure 1) P_ch ∧
          (∀ i, HasLaw (hn i) ((ProbabilityTheory.expMeasure 1).prod
            (fsaActiveMeasure 2 (1 / 2))) P_ch) ∧
          IndepFun h₀ (fun ω i ↦ hn i ω) P_ch ∧ iIndepFun hn P_ch) ∧
      (∀ {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1),
        ∃ (Ω_ren : Type) (_ : MeasurableSpace Ω_ren) (P_ren : Measure Ω_ren)
          (G N : ℕ → Ω_ren → ℕ),
          IsProbabilityMeasure P_ren ∧ iIndepFun (fun w ω ↦ (G w ω, N w ω)) P_ren ∧
          (∀ w, HasLaw (fun ω ↦ (G w ω, N w ω))
            ((ProbabilityTheory.geometricMeasure
              (fsaSuccessProb (1 / 2) μ (by norm_num) (by norm_num) hμ0.le hμ1)).prod
              (slotUniformMeasure 2)) P_ren)) ∧
      ((∫ r, (∫ ω, conditionalAvgAoI 2 (1 / 2) (cellularMuOfMeasure 2 (1 / 2) r 4 (1 / 2) 1 ω)
          ∂P_cell) ∂voronoiSensorMeasure 1) = cellularAvgAoIFormula 2 1 1 4 (1 / 2) (1 / 2) 2 ∧
        0 < cellularAvgAoIFormula 2 1 1 4 (1 / 2) (1 / 2) 2) ∧
      (((∫ r, (∫ ω, conditionalQuadAoI 2 (1 / 2) (cellularMuOfMeasure 2 (1 / 2) r 4 (1 / 2) 1 ω)
            ∂P_cell) ∂voronoiSensorMeasure 1) -
          (∫ r, (∫ ω, conditionalAvgAoI 2 (1 / 2) (cellularMuOfMeasure 2 (1 / 2) r 4 (1 / 2) 1 ω)
            ∂P_cell) ∂voronoiSensorMeasure 1) ^ 2) =
        cellularVarAoIFormula 2 1 1 4 (1 / 2) (1 / 2) 2 ∧
        0 < cellularVarAoIFormula 2 1 1 4 (1 / 2) (1 / 2) 2) ∧
      ((∫ ω, conditionalAvgAoI 2 (1 / 2) (bipolarMuOfMeasure 2 (1 / 2) 1 4 1 ω) ∂P_bipo) =
        bipolarAvgAoIFormula C_bipo (2 / 4) (1 / 2) 2 ∧
        0 < bipolarAvgAoIFormula C_bipo (2 / 4) (1 / 2) 2) ∧
      (((∫ ω, conditionalQuadAoI 2 (1 / 2) (bipolarMuOfMeasure 2 (1 / 2) 1 4 1 ω) ∂P_bipo) -
          (∫ ω, conditionalAvgAoI 2 (1 / 2) (bipolarMuOfMeasure 2 (1 / 2) 1 4 1 ω) ∂P_bipo) ^ 2) =
        bipolarVarAoIFormula C_bipo (2 / 4) (1 / 2) 2 ∧
        0 < bipolarVarAoIFormula C_bipo (2 / 4) (1 / 2) 2) := by
  intro P_cell P_bipo C_bipo
  have hM_cell := isPoissonRandomMeasure_cellularMarkedIntensity 2 1 zero_lt_one
  have hM_bipo : TauCeti.Probability.IsPoissonRandomMeasure P_bipo id (planeLebesgue 2) :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
      Measure.laplaceFunctional_poissonLaw (planeLebesgue 2) hf
  let := hM_cell.isProbabilityMeasure
  let := hM_bipo.isProbabilityMeasure
  let := isProbabilityMeasure_voronoiSensorMeasure (lam_d := 1) zero_lt_one
  have hc_avg := cellular_avg_aoi (by norm_num : (0 : ℝ) < 2) zero_lt_one hM_cell zero_lt_one
    (by norm_num : (2 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by decide : 1 ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < (2 : ℕ))
  have hc_var := cellular_var_aoi (by norm_num : (0 : ℝ) < 2) zero_lt_one hM_cell zero_lt_one
    (by norm_num : (2 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by decide : 1 ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < (2 : ℕ))
  have hc_Q_int := (cellular_quad_aoi_aux (by norm_num : (0 : ℝ) < 2) zero_lt_one hM_cell
    zero_lt_one (by norm_num : (2 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < (2 : ℕ))).1
  have hb_avg := bipolar_avg_aoi hM_bipo (by norm_num : (0 : ℝ) < 2) zero_lt_one zero_lt_one
    (by norm_num : (2 : ℝ) < 4) (F := 2) (by decide) (η := 1 / 2) (by norm_num) (by norm_num)
  have hb_var := bipolar_var_aoi hM_bipo (by norm_num : (0 : ℝ) < 2) zero_lt_one zero_lt_one
    (by norm_num : (2 : ℝ) < 4) (F := 2) (by decide) (η := 1 / 2) (by norm_num) (by norm_num)
  dsimp only [id_eq] at hc_avg hc_var hc_Q_int hb_avg hb_var
  rw [Nat.cast_ofNat] at hb_avg hb_var
  have hfib : ∀ {r : ℝ}, 0 < r →
      (1 / 2 : ℝ) ≤ ∫ ω, conditionalAvgAoI 2 (1 / 2)
        (cellularMuOfMeasure 2 (1 / 2) r 4 (1 / 2) 1 ω) ∂P_cell ∧
      (∫ ω, conditionalAvgAoI 2 (1 / 2)
        (cellularMuOfMeasure 2 (1 / 2) r 4 (1 / 2) 1 ω) ∂P_cell) ^ 2 + 2 ≤
        ∫ ω, conditionalQuadAoI 2 (1 / 2)
          (cellularMuOfMeasure 2 (1 / 2) r 4 (1 / 2) 1 ω) ∂P_cell := fun {r} hr ↦
    fsa2_half_moments_pos
      (integrable_cellular_mu_given_r (by norm_num) zero_lt_one hM_cell zero_lt_one (by norm_num)
        (by norm_num) (by decide) (by norm_num) (by norm_num) hr)
      (integrable_cellular_inv_mu_given_r (by norm_num) zero_lt_one hM_cell zero_lt_one
        (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) hr)
      (integrable_cellular_inv_mu_sq_given_r (by norm_num) zero_lt_one hM_cell zero_lt_one
        (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) hr)
      ((ae_cellularMarkedIntensity_pos zero_lt_one hM_cell).mono fun ω hω ↦
        ⟨by rw [cellularMuOfMeasure_def]; exact Real.exp_pos _, by
          rw [cellularMuOfMeasure_def, Real.exp_le_one_iff]
          exact integral_nonpos_of_ae (hω.mono fun p hp ↦ Real.log_nonpos
            (cellularFactor_pos (by decide) 4 (1 / 2) (by norm_num) (by norm_num) hr zero_lt_one
              hp.1 hp.2).le
            (cellularFactor_le_one (by decide) 4 (1 / 2) (by norm_num) hr zero_lt_one hp.2))⟩)
  have hc_X_int : Integrable (fun r ↦ ∫ ω, conditionalAvgAoI 2 (1 / 2)
      (cellularMuOfMeasure 2 (1 / 2) r 4 (1 / 2) 1 ω) ∂P_cell) (voronoiSensorMeasure 1) := by
    rw [integrable_voronoiSensorMeasure_iff zero_lt_one]
    have h1g := integrableOn_exp_neg_sub_GTheta_one ((2 / 1) * ((1 / 2) / (2 : ℕ))) zero_lt_one
      (by norm_num : (2 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h2g := integrableOn_exp_neg_add_const_mul_gTheta (θ := 1) (α := 4) (ε := 1 / 2)
      (m := 1 - (1 / 2) / (2 : ℕ)) ((2 / 1) * ((1 / 2) / (2 : ℕ))) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    refine IntegrableOn.congr_fun
      (((h1g.const_mul (1 / 16)).add (h2g.const_mul 4)).add
        ((integrableOn_exp_neg_Ioi 0).mul_const (-1 / 2))) (fun z hz ↦ ?_) measurableSet_Ioi
    obtain ⟨hr0, hz_eq⟩ := voronoi_r_pos_sq zero_lt_one hz; dsimp only [Pi.add_apply]
    have hc := cellular_cond_avg_aoi_given_r (by norm_num : (0 : ℝ) < 2) zero_lt_one hM_cell
      zero_lt_one (by norm_num : (2 : ℝ) < 4) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by decide : 1 ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < (2 : ℕ)) hr0
    dsimp only [id_eq] at hc
    rw [hc, hz_eq, GTheta_eq_gTheta, sub_eq_add_neg (-z), Real.exp_add, Real.exp_add,
      show -((2 / 1 : ℝ) * ((1 / 2) / (2 : ℕ)) * gTheta 1 4 (1 / 2) 1 z) =
        -(2 / 1) * ((1 / 2) / (2 : ℕ)) * gTheta 1 4 (1 / 2) 1 z by ring]; norm_num; ring
  have hae_r : ∀ᵐ r ∂voronoiSensorMeasure 1, 0 < r := by
    rw [ae_iff, show {r : ℝ | ¬ 0 < r} = Set.Iic 0 by ext r; simp, voronoiSensorMeasure_def,
      withDensity_apply _ measurableSet_Iic]
    exact (setLIntegral_congr_fun measurableSet_Iic fun r hr ↦ by
      rw [voronoiSensorPDF_of_nonpos hr, ENNReal.ofReal_zero]).trans lintegral_zero
  have hc_lo := integral_mono_ae (integrable_const (1 / 2 : ℝ)) hc_X_int
    (hae_r.mono fun _ hr ↦ (hfib hr).1)
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hc_lo
  have hc_hi := prob_sq_integral_add_le (by norm_num) hc_X_int hc_Q_int
    (hae_r.mono fun _ hr ↦ (hfib hr).2)
  obtain ⟨hmu, _⟩ := bipolar_mean_mu hM_bipo (by norm_num : (0 : ℝ) < 2) zero_lt_one zero_lt_one
    (by norm_num : (2 : ℝ) < 4) (F := 2) (by decide) (η := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hinv, _⟩ := bipolar_mean_inv_mu hM_bipo (by norm_num : (0 : ℝ) < 2) zero_lt_one
    zero_lt_one (by norm_num : (2 : ℝ) < 4) (F := 2) (by decide) (η := 1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨hinv2, _⟩ := bipolar_mean_inv_mu_sq hM_bipo (by norm_num : (0 : ℝ) < 2) zero_lt_one
    zero_lt_one (by norm_num : (2 : ℝ) < 4) (F := 2) (by decide) (η := 1 / 2) (by norm_num)
    (by norm_num)
  dsimp only [id_eq] at hmu hinv hinv2
  obtain ⟨hb_lo, hb_hi⟩ := fsa2_half_moments_pos hmu hinv
    (hinv2.congr (Eventually.of_forall fun ω ↦ inv_pow _ 2))
    (Eventually.of_forall fun ω ↦ ⟨by rw [bipolarMuOfMeasure_def]; exact Real.exp_pos _, by
      rw [bipolarMuOfMeasure_def, Real.exp_le_one_iff]
      refine integral_nonpos_of_ae (Eventually.of_forall fun x ↦ Real.log_nonpos ?_
        (bipolarFactor_le_one (F := 2) (by decide) 4 (by norm_num) zero_lt_one zero_lt_one x))
      rw [bipolarFactor_def]
      have hq : 0 ≤ ‖x‖ ^ (4 : ℝ) / (1 * (1 : ℝ) ^ (4 : ℝ)) := by positivity
      have hlt : ((1 / 2 : ℝ) / (2 : ℕ)) / (1 + ‖x‖ ^ (4 : ℝ) / (1 * (1 : ℝ) ^ (4 : ℝ))) < 1 :=
        (div_lt_one (by linarith)).mpr
          (by linarith [show ((1 / 2 : ℝ) / (2 : ℕ)) = 1 / 4 by norm_num])
      linarith⟩)
  refine ⟨isProbabilityMeasure_voronoiSensorMeasure zero_lt_one, hM_cell, hM_bipo,
    exists_rayleigh_fsa_channel (F := 2) (by decide) (η := 1 / 2) (by norm_num) (by norm_num),
    fun {μ} hμ0 hμ1 ↦ ?_, ⟨hc_avg, by linarith⟩, ⟨hc_var, by linarith⟩,
    ⟨hb_avg, by linarith⟩, ⟨hb_var, by linarith⟩⟩
  obtain ⟨Ω_ren, mΩ, P_ren, G, N, _, hP, hi, hlaw, _, _⟩ :=
    exists_fsa_renewal_process (F := 2) (by decide) (η := 1 / 2) (by norm_num) (by norm_num)
      hμ0 hμ1
  exact ⟨Ω_ren, mΩ, P_ren, G, N, hP, hi, hlaw⟩

end Papers.arxiv_2303_03895
