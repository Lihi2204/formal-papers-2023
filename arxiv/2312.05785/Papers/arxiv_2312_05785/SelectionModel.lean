module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bertrand Ottino-Loffler, Gabriel Victora,
   "On Possible Indicators of Negative Selection in Germinal Centers", arXiv:2312.05785 (v1),
   https://arxiv.org/abs/2312.05785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic Two-Phenotype Germinal Center Selection Model

Formalizes Sections II–IV and Appendices A and B.1 of Ottino-Loffler and Victora,
*On Possible Indicators of Negative Selection in Germinal Centers* (`arXiv:2312.05785v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Two-phenotype (`H`/`L`) birth-death selection parameters (`SelectionParams`),
- Step probabilities, deterministic high-affinity fraction ODE, quadratic steady state `gRatio`,
  neutral limit, positive selection ceiling `1 - \beta_H`, and unbounded negative selection limit,
- Preferential ancestry ratios `F_H` and `F_L`, balance equations, and `r_B \leftrightarrow r_D`
  symmetry,
- Reduction of asymmetric two-daughter mutation models (`TwoDaughterParams`) to effective
  single-mutant parameters, and the large positive selection (`r_B \to \infty`) limit.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_05785

/-! ## Section II: Model of Generic Selection -/

/-- Parameters for the two-phenotype (`H` high-affinity, `L` low-affinity) germinal center
selection model with neutral mutation rates `alphaH, alphaL`, affinity-switching rates
`betaH, betaL`, birth fitness `rB ≥ 1`, and death fitness `rD ≥ 1`. -/
@[ext]
structure SelectionParams where
  /-- Neutral `H → H` mutation rate per division. -/
  alphaH : ℝ
  /-- Neutral `L → L` mutation rate per division. -/
  alphaL : ℝ
  /-- Affinity-switching `H → L` mutation rate per division. -/
  betaH : ℝ
  /-- Affinity-switching `L → H` mutation rate per division. -/
  betaL : ℝ
  /-- Relative birth fitness of `H` cells (`1` for `L` cells). -/
  rB : ℝ
  /-- Relative death fitness of `H` cells (`1` for `L` cells). -/
  rD : ℝ
  alphaH_nonneg : 0 ≤ alphaH
  alphaL_nonneg : 0 ≤ alphaL
  betaH_pos : 0 < betaH
  betaL_pos : 0 < betaL
  betaH_lt_one : betaH < 1
  betaL_lt_one : betaL < 1
  rhoH_le_one : alphaH + betaH ≤ 1
  rhoL_le_one : alphaL + betaL ≤ 1
  rB_ge_one : 1 ≤ rB
  rD_ge_one : 1 ≤ rD

/-- Total mutation rate `\rho_H = \alpha_H + \beta_H` of high-affinity cells. -/
@[expose] def SelectionParams.rhoH (p : SelectionParams) : ℝ := p.alphaH + p.betaH

/-- Total mutation rate `\rho_L = \alpha_L + \beta_L` of low-affinity cells. -/
@[expose] def SelectionParams.rhoL (p : SelectionParams) : ℝ := p.alphaL + p.betaL

theorem SelectionParams.rhoH_def (p : SelectionParams) : p.rhoH = p.alphaH + p.betaH := rfl
theorem SelectionParams.rhoL_def (p : SelectionParams) : p.rhoL = p.alphaL + p.betaL := rfl
theorem SelectionParams.rB_pos (p : SelectionParams) : 0 < p.rB := by linarith [p.rB_ge_one]
theorem SelectionParams.rD_pos (p : SelectionParams) : 0 < p.rD := by linarith [p.rD_ge_one]
theorem SelectionParams.one_sub_betaH_pos (p : SelectionParams) : 0 < 1 - p.betaH := by
  linarith [p.betaH_lt_one]
theorem SelectionParams.one_sub_betaL_pos (p : SelectionParams) : 0 < 1 - p.betaL := by
  linarith [p.betaL_lt_one]
theorem SelectionParams.rhoH_nonneg (p : SelectionParams) : 0 ≤ p.rhoH := by
  rw [SelectionParams.rhoH_def]; linarith [p.alphaH_nonneg, p.betaH_pos]
theorem SelectionParams.rhoL_nonneg (p : SelectionParams) : 0 ≤ p.rhoL := by
  rw [SelectionParams.rhoL_def]; linarith [p.alphaL_nonneg, p.betaL_pos]
theorem SelectionParams.rhoH_pos (p : SelectionParams) : 0 < p.rhoH := by
  rw [SelectionParams.rhoH_def]; linarith [p.alphaH_nonneg, p.betaH_pos]
theorem SelectionParams.rhoL_pos (p : SelectionParams) : 0 < p.rhoL := by
  rw [SelectionParams.rhoL_def]; linarith [p.alphaL_nonneg, p.betaL_pos]
theorem SelectionParams.one_sub_rhoH_nonneg (p : SelectionParams) : 0 ≤ 1 - p.rhoH := by
  rw [SelectionParams.rhoH_def]; linarith [p.rhoH_le_one]
theorem SelectionParams.one_sub_rhoL_nonneg (p : SelectionParams) : 0 ≤ 1 - p.rhoL := by
  rw [SelectionParams.rhoL_def]; linarith [p.rhoL_le_one]

/-- Construct `SelectionParams` from total mutation rates `(\rho_H, \rho_L)` and affinity-switching
probabilities `(\eta_H, \eta_L)` via `\alpha_X = \rho_X (1 - \eta_X)` and
`\beta_X = \rho_X \eta_X`. -/
@[expose] def SelectionParams.ofMutationRates {rhoH etaH rhoL etaL rB rD : ℝ}
    (hrhoH0 : 0 < rhoH) (hrhoH1 : rhoH ≤ 1) (hrhoL0 : 0 < rhoL) (hrhoL1 : rhoL ≤ 1)
    (hetaH0 : 0 < etaH) (hetaH1 : etaH < 1) (hetaL0 : 0 < etaL) (hetaL1 : etaL < 1)
    (hrB : 1 ≤ rB) (hrD : 1 ≤ rD) : SelectionParams where
  alphaH := rhoH * (1 - etaH)
  alphaL := rhoL * (1 - etaL)
  betaH := rhoH * etaH
  betaL := rhoL * etaL
  rB := rB
  rD := rD
  alphaH_nonneg := mul_nonneg (le_of_lt hrhoH0) (by linarith)
  alphaL_nonneg := mul_nonneg (le_of_lt hrhoL0) (by linarith)
  betaH_pos := mul_pos hrhoH0 hetaH0
  betaL_pos := mul_pos hrhoL0 hetaL0
  betaH_lt_one := by nlinarith
  betaL_lt_one := by nlinarith
  rhoH_le_one := by linarith [show rhoH * (1 - etaH) + rhoH * etaH = rhoH by ring]
  rhoL_le_one := by linarith [show rhoL * (1 - etaL) + rhoL * etaL = rhoL by ring]
  rB_ge_one := hrB
  rD_ge_one := hrD

theorem SelectionParams.rhoH_ofMutationRates {rhoH etaH rhoL etaL rB rD : ℝ}
    (hrhoH0 : 0 < rhoH) (hrhoH1 : rhoH ≤ 1) (hrhoL0 : 0 < rhoL) (hrhoL1 : rhoL ≤ 1)
    (hetaH0 : 0 < etaH) (hetaH1 : etaH < 1) (hetaL0 : 0 < etaL) (hetaL1 : etaL < 1)
    (hrB : 1 ≤ rB) (hrD : 1 ≤ rD) :
    (SelectionParams.ofMutationRates hrhoH0 hrhoH1 hrhoL0 hrhoL1
      hetaH0 hetaH1 hetaL0 hetaL1 hrB hrD).rhoH = rhoH := by
  simp [SelectionParams.rhoH_def, SelectionParams.ofMutationRates]; ring

theorem SelectionParams.rhoL_ofMutationRates {rhoH etaH rhoL etaL rB rD : ℝ}
    (hrhoH0 : 0 < rhoH) (hrhoH1 : rhoH ≤ 1) (hrhoL0 : 0 < rhoL) (hrhoL1 : rhoL ≤ 1)
    (hetaH0 : 0 < etaH) (hetaH1 : etaH < 1) (hetaL0 : 0 < etaL) (hetaL1 : etaL < 1)
    (hrB : 1 ≤ rB) (hrD : 1 ≤ rD) :
    (SelectionParams.ofMutationRates hrhoH0 hrhoH1 hrhoL0 hrhoL1
      hetaH0 hetaH1 hetaL0 hetaL1 hrB hrD).rhoL = rhoL := by
  simp [SelectionParams.rhoL_def, SelectionParams.ofMutationRates]; ring

/-- Swap birth fitness `rB` and death fitness `rD` while keeping mutation rates fixed. -/
@[expose] def SelectionParams.swapFitness (p : SelectionParams) : SelectionParams where
  alphaH := p.alphaH
  alphaL := p.alphaL
  betaH := p.betaH
  betaL := p.betaL
  rB := p.rD
  rD := p.rB
  alphaH_nonneg := p.alphaH_nonneg
  alphaL_nonneg := p.alphaL_nonneg
  betaH_pos := p.betaH_pos
  betaL_pos := p.betaL_pos
  betaH_lt_one := p.betaH_lt_one
  betaL_lt_one := p.betaL_lt_one
  rhoH_le_one := p.rhoH_le_one
  rhoL_le_one := p.rhoL_le_one
  rB_ge_one := p.rD_ge_one
  rD_ge_one := p.rB_ge_one

@[simp] theorem SelectionParams.swapFitness_alphaH (p : SelectionParams) :
    p.swapFitness.alphaH = p.alphaH := rfl
@[simp] theorem SelectionParams.swapFitness_alphaL (p : SelectionParams) :
    p.swapFitness.alphaL = p.alphaL := rfl
@[simp] theorem SelectionParams.swapFitness_betaH (p : SelectionParams) :
    p.swapFitness.betaH = p.betaH := rfl
@[simp] theorem SelectionParams.swapFitness_betaL (p : SelectionParams) :
    p.swapFitness.betaL = p.betaL := rfl
@[simp] theorem SelectionParams.swapFitness_rB (p : SelectionParams) :
    p.swapFitness.rB = p.rD := rfl
@[simp] theorem SelectionParams.swapFitness_rD (p : SelectionParams) :
    p.swapFitness.rD = p.rB := rfl

/-! ## Section III: Net Selection -/

/-- Probability `P_B = 1 / (1 + n / N)` that a step is a birth event. -/
@[expose] def probBirth (n N : ℝ) : ℝ := 1 / (1 + n / N)

/-- Probability `P_D = (n / N) / (1 + n / N)` that a step is a death event. -/
@[expose] def probDeath (n N : ℝ) : ℝ := (n / N) / (1 + n / N)

/-- Birth normalization factor `Z_B = P_B / (r_B h + (1 - h))`. -/
@[expose] def normBirth (rB h n N : ℝ) : ℝ := probBirth n N / (rB * h + (1 - h))

/-- Probability `P_{BH} = r_B h Z_B` that an `H` cell divides. -/
@[expose] def probBH (rB h n N : ℝ) : ℝ := rB * h * normBirth rB h n N

/-- Probability `P_{BL} = (1 - h) Z_B` that an `L` cell divides. -/
@[expose] def probBL (rB h n N : ℝ) : ℝ := (1 - h) * normBirth rB h n N

/-- Death normalization factor `Z_D = P_D / (h / r_D + (1 - h))`. -/
@[expose] def normDeath (rD h n N : ℝ) : ℝ := probDeath n N / (h / rD + (1 - h))

/-- Probability `P_{DH} = (h / r_D) Z_D` that an `H` cell dies. -/
@[expose] def probDH (rD h n N : ℝ) : ℝ := (h / rD) * normDeath rD h n N

/-- Probability `P_{DL} = (1 - h) Z_D` that an `L` cell dies. -/
@[expose] def probDL (rD h n N : ℝ) : ℝ := (1 - h) * normDeath rD h n N

theorem probBirth_def (n N : ℝ) : probBirth n N = 1 / (1 + n / N) := rfl
theorem probDeath_def (n N : ℝ) : probDeath n N = (n / N) / (1 + n / N) := rfl
theorem normBirth_def (rB h n N : ℝ) :
    normBirth rB h n N = probBirth n N / (rB * h + (1 - h)) := rfl
theorem probBH_def (rB h n N : ℝ) : probBH rB h n N = rB * h * normBirth rB h n N := rfl
theorem probBL_def (rB h n N : ℝ) : probBL rB h n N = (1 - h) * normBirth rB h n N := rfl
theorem normDeath_def (rD h n N : ℝ) :
    normDeath rD h n N = probDeath n N / (h / rD + (1 - h)) := rfl
theorem probDH_def (rD h n N : ℝ) : probDH rD h n N = (h / rD) * normDeath rD h n N := rfl
theorem probDL_def (rD h n N : ℝ) : probDL rD h n N = (1 - h) * normDeath rD h n N := rfl

theorem rB_mul_h_add_one_sub_h_pos {rB h : ℝ} (hrB : 0 < rB) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 < rB * h + (1 - h) := by
  by_cases h0 : h = 0
  · subst h0; simp
  · have hmul : 0 < rB * h := mul_pos hrB (lt_of_le_of_ne hh0 (Ne.symm h0)); linarith

theorem h_div_rD_add_one_sub_h_pos {rD h : ℝ} (hrD : 0 < rD) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 < h / rD + (1 - h) := by
  by_cases h0 : h = 0
  · subst h0; simp
  · have hdiv : 0 < h / rD := div_pos (lt_of_le_of_ne hh0 (Ne.symm h0)) hrD; linarith

theorem probBirth_add_probDeath {n N : ℝ} (hden : 1 + n / N ≠ 0) :
    probBirth n N + probDeath n N = 1 := by rw [probBirth_def, probDeath_def]; field_simp

theorem probBH_add_probBL {rB h : ℝ} (n N : ℝ) (hden : rB * h + (1 - h) ≠ 0) :
    probBH rB h n N + probBL rB h n N = probBirth n N := by
  rw [probBH_def, probBL_def, normBirth_def]; field_simp

theorem probDH_add_probDL {rD h : ℝ} (n N : ℝ) (hden : h / rD + (1 - h) ≠ 0) :
    probDH rD h n N + probDL rD h n N = probDeath n N := by
  rw [probDH_def, probDL_def, normDeath_def]; field_simp

theorem probBirth_at_cap {N : ℝ} (hN : 0 < N) : probBirth N N = 1 / 2 := by
  rw [probBirth_def, div_self (ne_of_gt hN)]; norm_num

theorem probDeath_at_cap {N : ℝ} (hN : 0 < N) : probDeath N N = 1 / 2 := by
  rw [probDeath_def, div_self (ne_of_gt hN)]; norm_num

theorem normBirth_at_cap {N : ℝ} (hN : 0 < N) (rB h : ℝ) :
    normBirth rB h N N = (1 / 2) / (rB * h + (1 - h)) := by
  rw [normBirth_def, probBirth_at_cap hN]

theorem normDeath_at_cap {N : ℝ} (hN : 0 < N) (rD h : ℝ) :
    normDeath rD h N N = (1 / 2) / (h / rD + (1 - h)) := by
  rw [normDeath_def, probDeath_at_cap hN]

/-- Deterministic ODE `\partial_t h` for the high-affinity cell fraction. -/
@[expose] def hDot (p : SelectionParams) (h n N : ℝ) : ℝ :=
  p.rB * h * normBirth p.rB h n N * (1 - p.betaH) +
    (1 - h) * normBirth p.rB h n N * p.betaL - (h / p.rD) * normDeath p.rD h n N

theorem hDot_def (p : SelectionParams) (h n N : ℝ) :
    hDot p h n N =
      p.rB * h * normBirth p.rB h n N * (1 - p.betaH) +
        (1 - h) * normBirth p.rB h n N * p.betaL - (h / p.rD) * normDeath p.rD h n N := rfl

/-- Equivalence between `hDot` and event-level birth/death accounting. -/
theorem hDot_eq_prob_accounting (p : SelectionParams) (h n N : ℝ) :
    hDot p h n N =
      probBH p.rB h n N * (1 - p.rhoH) + probBH p.rB h n N * p.alphaH +
        probBL p.rB h n N * p.betaL - probDH p.rD h n N := by
  rw [hDot_def, probBH_def, probBL_def, probDH_def, SelectionParams.rhoH_def]; ring

/-- Deterministic ODE `\partial_t h` evaluated at carrying capacity `n = N = 1`. -/
@[expose] def hDotAtCap (p : SelectionParams) (h : ℝ) : ℝ := hDot p h 1 1

theorem hDotAtCap_def (p : SelectionParams) (h : ℝ) : hDotAtCap p h = hDot p h 1 1 := rfl

theorem hDot_at_cap_eq (p : SelectionParams) (h : ℝ) {N : ℝ} (hN : 0 < N) :
    hDot p h N N = hDotAtCap p h := by
  rw [hDotAtCap_def, hDot_def, hDot_def, normBirth_at_cap hN, normBirth_at_cap zero_lt_one,
    normDeath_at_cap hN, normDeath_at_cap zero_lt_one]

/-- Discriminant polynomial `\hat g(x)` appearing in the steady-state ratio `g(r_B r_D)`. -/
@[expose] def gHat (betaH betaL x : ℝ) : ℝ :=
  1 + betaL ^ 2 + x ^ 2 * (1 + betaH ^ 2) + 2 * x * betaH * (1 - x) +
    2 * betaL * (-1 + x) - 2 * x * (1 - betaH * betaL)

theorem gHat_def (betaH betaL x : ℝ) :
    gHat betaH betaL x =
      1 + betaL ^ 2 + x ^ 2 * (1 + betaH ^ 2) + 2 * x * betaH * (1 - x) +
        2 * betaL * (-1 + x) - 2 * x * (1 - betaH * betaL) := rfl

theorem gHat_eq_sq_add (betaH betaL x : ℝ) :
    gHat betaH betaL x = (1 - betaL + x * (betaH - 1)) ^ 2 + 4 * betaL * betaH * x := by
  rw [gHat_def]; ring

theorem gHat_pos {betaH betaL x : ℝ} (hH : 0 < betaH) (hL : 0 < betaL) (hx : 0 < x) :
    0 < gHat betaH betaL x := by
  rw [gHat_eq_sq_add]
  have hsq : 0 ≤ (1 - betaL + x * (betaH - 1)) ^ 2 := sq_nonneg _
  have hprod : 0 < 4 * betaL * betaH * x := by positivity
  linarith

/-- Positive steady-state odds ratio `g(x) = (1 - h) / (r_B h)` at `x = r_B r_D`. -/
@[expose] def gRatio (betaH betaL x : ℝ) : ℝ :=
  (1 - betaL + x * (betaH - 1) + Real.sqrt (gHat betaH betaL x)) / (2 * betaL * x)

theorem gRatio_def (betaH betaL x : ℝ) :
    gRatio betaH betaL x =
      (1 - betaL + x * (betaH - 1) + Real.sqrt (gHat betaH betaL x)) / (2 * betaL * x) := rfl

theorem gRatio_pos {betaH betaL x : ℝ} (hH0 : 0 < betaH) (hL : 0 < betaL) (hx : 0 < x) :
    0 < gRatio betaH betaL x := by
  rw [gRatio_def]
  set b := 1 - betaL + x * (betaH - 1)
  have hsq_lt : b ^ 2 < gHat betaH betaL x := by
    rw [gHat_eq_sq_add]; linarith [show 0 < 4 * betaL * betaH * x by positivity]
  have hsqrt_gt : |b| < Real.sqrt (gHat betaH betaL x) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) hsq_lt
  have hnum : 0 < b + Real.sqrt (gHat betaH betaL x) := by linarith [neg_abs_le b]
  have hden : 0 < 2 * betaL * x := by positivity
  exact div_pos hnum hden

/-- `gRatio betaH betaL x` solves the steady-state quadratic equation. -/
theorem gRatio_quad {betaH betaL x : ℝ} (hH0 : 0 < betaH) (hL : 0 < betaL) (hx : 0 < x) :
    (betaL * x) * (gRatio betaH betaL x) ^ 2 +
      (x * (1 - betaH) + betaL - 1) * gRatio betaH betaL x - betaH = 0 := by
  have hgHat : 0 ≤ gHat betaH betaL x := le_of_lt (gHat_pos hH0 hL hx)
  have hL_ne : betaL ≠ 0 := ne_of_gt hL; have hx_ne : x ≠ 0 := ne_of_gt hx
  rw [gRatio_def]
  set s := Real.sqrt (gHat betaH betaL x)
  have hsq : s ^ 2 = gHat betaH betaL x := Real.sq_sqrt hgHat
  rw [gHat_def] at hsq
  field_simp
  linarith [show (1 - betaL + x * (betaH - 1) + s) *
      (1 - betaL + x * (betaH - 1) + s + 2 * (x * (1 - betaH) + betaL - 1)) -
      betaL * x * betaH * 2 ^ 2 =
      s ^ 2 - (1 + betaL ^ 2 + x ^ 2 * (1 + betaH ^ 2) + 2 * x * betaH * (1 - x) +
        2 * betaL * (-1 + x) - 2 * x * (1 - betaH * betaL)) by ring]

/-- Neutral value `g(1) = \beta_H / \beta_L`. -/
theorem gRatio_one {betaH betaL : ℝ} (hH0 : 0 < betaH) (hL : 0 < betaL) :
    gRatio betaH betaL 1 = betaH / betaL := by
  rw [gRatio_def, gHat_eq_sq_add]
  have hsq : (1 - betaL + 1 * (betaH - 1)) ^ 2 + 4 * betaL * betaH * 1 =
      (betaH + betaL) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith)]
  have hL_ne : betaL ≠ 0 := ne_of_gt hL
  field_simp; ring

/-- `x ↦ gRatio betaH betaL x` is strictly decreasing on `(0, \infty)`. -/
theorem gRatio_strictAnti {betaH betaL : ℝ}
    (hH0 : 0 < betaH) (hH1 : betaH < 1) (hL : 0 < betaL) :
    StrictAntiOn (gRatio betaH betaL) (Set.Ioi (0 : ℝ)) := by
  intro x₁ hx₁ x₂ hx₂ hxlt
  change 0 < x₁ at hx₁; change 0 < x₂ at hx₂
  set g₁ := gRatio betaH betaL x₁; set g₂ := gRatio betaH betaL x₂
  have hg₁ : 0 < g₁ := gRatio_pos hH0 hL hx₁; have hg₂ : 0 < g₂ := gRatio_pos hH0 hL hx₂
  have hq₁ := gRatio_quad hH0 hL hx₁; have hq₂ := gRatio_quad hH0 hL hx₂
  have h1mH : 0 < 1 - betaH := by linarith
  have hdx : 0 < x₂ - x₁ := by linarith
  have hinc_x : 0 < (x₂ - x₁) * (betaL * g₁ ^ 2 + (1 - betaH) * g₁) := by positivity
  have hdiff :
      (g₂ - g₁) * (betaL * x₂ * (g₂ + g₁) + x₂ * (1 - betaH) + betaL - 1) =
        -((x₂ - x₁) * (betaL * g₁ ^ 2 + (1 - betaH) * g₁)) := by
    linarith [show (betaL * x₂ * g₂ ^ 2 + (x₂ * (1 - betaH) + betaL - 1) * g₂ - betaH) -
        (betaL * x₁ * g₁ ^ 2 + (x₁ * (1 - betaH) + betaL - 1) * g₁ - betaH) =
        (g₂ - g₁) * (betaL * x₂ * (g₂ + g₁) + x₂ * (1 - betaH) + betaL - 1) +
          (x₂ - x₁) * (betaL * g₁ ^ 2 + (1 - betaH) * g₁) by ring]
  have hpos_f1 : 0 < betaL * x₂ * g₁ + x₂ * (1 - betaH) + betaL - 1 := by
    have hpos_x1 : 0 < (betaL * x₁ * g₁ + x₁ * (1 - betaH) + betaL - 1) * g₁ := by linarith
    have hpos_inner : 0 < betaL * x₁ * g₁ + x₁ * (1 - betaH) + betaL - 1 :=
      pos_of_mul_pos_left hpos_x1 (le_of_lt hg₁)
    have hstep : 0 < (x₂ - x₁) * (betaL * g₁ + (1 - betaH)) := by positivity
    linarith [show betaL * x₂ * g₁ + x₂ * (1 - betaH) + betaL - 1 =
        (betaL * x₁ * g₁ + x₁ * (1 - betaH) + betaL - 1) +
          (x₂ - x₁) * (betaL * g₁ + (1 - betaH)) by ring]
  have hpos_fac : 0 < betaL * x₂ * (g₂ + g₁) + x₂ * (1 - betaH) + betaL - 1 := by
    have hmul : 0 < betaL * x₂ * g₂ := by positivity
    linarith [show betaL * x₂ * (g₂ + g₁) + x₂ * (1 - betaH) + betaL - 1 =
        betaL * x₂ * g₂ + (betaL * x₂ * g₁ + x₂ * (1 - betaH) + betaL - 1) by ring]
  nlinarith

theorem gRatio_lt_of_one_lt {betaH betaL x : ℝ}
    (hH0 : 0 < betaH) (hH1 : betaH < 1) (hL : 0 < betaL) (hx : 1 < x) :
    gRatio betaH betaL x < betaH / betaL := by
  have h := gRatio_strictAnti hH0 hH1 hL zero_lt_one (lt_trans zero_lt_one hx) hx
  rwa [gRatio_one hH0 hL] at h

/-- Strict lower bound `g(x) > \beta_H / (x (1 - \beta_H))` in the sub-threshold regime
`\beta_H + \beta_L < 1`. -/
theorem gRatio_gt_asymp {betaH betaL x : ℝ}
    (hH0 : 0 < betaH) (hH1 : betaH < 1) (hL : 0 < betaL) (hSum : betaH + betaL < 1) (hx : 0 < x) :
    betaH / (x * (1 - betaH)) < gRatio betaH betaL x := by
  set g := gRatio betaH betaL x; set g₀ := betaH / (x * (1 - betaH))
  have h1mH : 0 < 1 - betaH := by linarith
  have hg : 0 < g := gRatio_pos hH0 hL hx; have hg₀ : 0 < g₀ := by positivity
  have hq := gRatio_quad hH0 hL hx
  have hx1mH_ne : x * (1 - betaH) ≠ 0 := by positivity
  have hq₀ :
      (betaL * x) * g₀ ^ 2 + (x * (1 - betaH) + betaL - 1) * g₀ - betaH =
        g₀ * (betaH + betaL - 1) / (1 - betaH) := by dsimp [g₀]; field_simp; ring
  have hq₀_neg : (betaL * x) * g₀ ^ 2 + (x * (1 - betaH) + betaL - 1) * g₀ - betaH < 0 := by
    rw [hq₀]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hg₀ (by linarith)) h1mH
  have hdiff :
      (g - g₀) * (betaL * x * (g + g₀) + x * (1 - betaH) + betaL - 1) =
        -((betaL * x) * g₀ ^ 2 + (x * (1 - betaH) + betaL - 1) * g₀ - betaH) := by
    linarith [show (betaL * x * g ^ 2 + (x * (1 - betaH) + betaL - 1) * g - betaH) -
        (betaL * x * g₀ ^ 2 + (x * (1 - betaH) + betaL - 1) * g₀ - betaH) =
        (g - g₀) * (betaL * x * (g + g₀) + x * (1 - betaH) + betaL - 1) by ring]
  have hpos_g : 0 < betaL * x * g + x * (1 - betaH) + betaL - 1 := by
    have hmul : 0 < (betaL * x * g + x * (1 - betaH) + betaL - 1) * g := by linarith
    exact pos_of_mul_pos_left hmul (le_of_lt hg)
  have hpos_fac : 0 < betaL * x * (g + g₀) + x * (1 - betaH) + betaL - 1 := by
    have hmul : 0 < betaL * x * g₀ := by positivity
    linarith [show betaL * x * (g + g₀) + x * (1 - betaH) + betaL - 1 =
        (betaL * x * g + x * (1 - betaH) + betaL - 1) + betaL * x * g₀ by ring]
  nlinarith

/-- Steady-state high-affinity fraction `h(r_B, r_D) = 1 / (1 + r_B g(r_B r_D))`
(`\eqref{eq_h}`). -/
@[expose] def steadyStateH (p : SelectionParams) : ℝ :=
  1 / (1 + p.rB * gRatio p.betaH p.betaL (p.rB * p.rD))

theorem steadyStateH_def (p : SelectionParams) :
    steadyStateH p = 1 / (1 + p.rB * gRatio p.betaH p.betaL (p.rB * p.rD)) := rfl

theorem steadyStateH_mem_Ioo (p : SelectionParams) :
    0 < steadyStateH p ∧ steadyStateH p < 1 := by
  rw [steadyStateH_def]
  have hg : 0 < gRatio p.betaH p.betaL (p.rB * p.rD) :=
    gRatio_pos p.betaH_pos p.betaL_pos (mul_pos p.rB_pos p.rD_pos)
  have hprod : 0 < p.rB * gRatio p.betaH p.betaL (p.rB * p.rD) := mul_pos p.rB_pos hg
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

/-- `steadyStateH p` is an equilibrium of the carrying-capacity ODE `hDotAtCap p`. -/
theorem steadyStateH_is_steadyState (p : SelectionParams) :
    hDotAtCap p (steadyStateH p) = 0 := by
  set g := gRatio p.betaH p.betaL (p.rB * p.rD)
  have hg : 0 < g := gRatio_pos p.betaH_pos p.betaL_pos (mul_pos p.rB_pos p.rD_pos)
  have hrB : 0 < p.rB := p.rB_pos; have hrD : 0 < p.rD := p.rD_pos
  have hrB_ne : p.rB ≠ 0 := ne_of_gt hrB; have hrD_ne : p.rD ≠ 0 := ne_of_gt hrD
  have h1 : 1 + p.rB * g ≠ 0 := by positivity
  have h2 : 1 + g ≠ 0 := by positivity
  have h3 : 1 + p.rB * p.rD * g ≠ 0 := by positivity
  have hq := gRatio_quad p.betaH_pos p.betaL_pos (mul_pos hrB hrD)
  change (p.betaL * (p.rB * p.rD)) * g ^ 2 +
      ((p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1) * g - p.betaH = 0 at hq
  rw [hDotAtCap_def, hDot_def, normBirth_at_cap zero_lt_one, normDeath_at_cap zero_lt_one,
    steadyStateH_def]
  set h := 1 / (1 + p.rB * g)
  have h1mh : 1 - h = p.rB * g / (1 + p.rB * g) := by dsimp [h]; field_simp; ring
  have hdenB_eq : p.rB * h + (1 - h) = p.rB * (1 + g) / (1 + p.rB * g) := by
    rw [h1mh]; dsimp [h]; field_simp
  have hdenD_eq : h / p.rD + (1 - h) = (1 + p.rB * p.rD * g) / (p.rD * (1 + p.rB * g)) := by
    rw [h1mh]; dsimp [h]; field_simp
  rw [hdenB_eq, hdenD_eq, h1mh]; dsimp [h]; field_simp
  linarith [show (p.rB * (1 - p.betaH) + p.rB * g * p.betaL) * (1 + p.rB * p.rD * g) -
      p.rB * (1 + g) =
      p.rB * ((p.betaL * (p.rB * p.rD)) * g ^ 2 +
        ((p.rB * p.rD) * (1 - p.betaH) + p.betaL - 1) * g - p.betaH) by ring]

/-- Neutral selection limit `h(1, 1) = \beta_L / (\beta_H + \beta_L)` (`\eqref{eq_h1}`). -/
theorem steadyStateH_neutral (p : SelectionParams) (hrB : p.rB = 1) (hrD : p.rD = 1) :
    steadyStateH p = p.betaL / (p.betaH + p.betaL) := by
  rw [steadyStateH_def, hrB, hrD, one_mul, one_mul, gRatio_one p.betaH_pos p.betaL_pos]
  have hL_ne : p.betaL ≠ 0 := ne_of_gt p.betaL_pos
  have hsum_ne : p.betaH + p.betaL ≠ 0 := by linarith [p.betaH_pos, p.betaL_pos]
  field_simp
  rw [add_comm p.betaL p.betaH, div_self hsum_ne]

private lemma tendsto_mul_gRatio_atTop_aux {betaH betaL rD : ℝ}
    (hH0 : 0 < betaH) (hH1 : betaH < 1) (hL : 0 < betaL) (hrD : 0 < rD) :
    Filter.Tendsto (fun rB ↦ rB * gRatio betaH betaL (rB * rD))
      Filter.atTop (nhds (betaH / (rD * (1 - betaH)))) := by
  have h1mH : 0 < 1 - betaH := by linarith
  have hL_ne : betaL ≠ 0 := ne_of_gt hL; have hrD_ne : rD ≠ 0 := ne_of_gt hrD
  have h_inv_x : Filter.Tendsto (fun rB : ℝ ↦ (rB * rD)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_id.atTop_mul_const hrD)
  have h_rad :
      Filter.Tendsto (fun rB : ℝ ↦ ((1 - betaL) * (rB * rD)⁻¹ + (betaH - 1)) ^ 2 +
          4 * betaL * betaH * (rB * rD)⁻¹)
        Filter.atTop (nhds ((betaH - 1) ^ 2)) := by
    have h1 : Filter.Tendsto (fun rB : ℝ ↦ (1 - betaL) * (rB * rD)⁻¹ + (betaH - 1))
        Filter.atTop (nhds (betaH - 1)) := by
      simpa using (((tendsto_const_nhds (x := 1 - betaL)).mul h_inv_x).add tendsto_const_nhds)
    have h2 : Filter.Tendsto (fun rB : ℝ ↦ 4 * betaL * betaH * (rB * rD)⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := 4 * betaL * betaH)).mul h_inv_x)
    simpa using (h1.pow 2).add h2
  have h_sqrt :
      Filter.Tendsto
        (fun rB : ℝ ↦ Real.sqrt (((1 - betaL) * (rB * rD)⁻¹ + (betaH - 1)) ^ 2 +
          4 * betaL * betaH * (rB * rD)⁻¹))
        Filter.atTop (nhds (1 - betaH)) := by
    have h0 := h_rad.sqrt
    rw [Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)] at h0
    simpa [neg_sub] using h0
  have h_den :
      Filter.Tendsto
        (fun rB : ℝ ↦ Real.sqrt (((1 - betaL) * (rB * rD)⁻¹ + (betaH - 1)) ^ 2 +
          4 * betaL * betaH * (rB * rD)⁻¹) - (1 - betaL) * (rB * rD)⁻¹ + (1 - betaH))
        Filter.atTop (nhds (2 * (1 - betaH))) := by
    have h0 := (h_sqrt.sub ((tendsto_const_nhds (x := 1 - betaL)).mul h_inv_x)).add
      (tendsto_const_nhds (x := 1 - betaH))
    simpa [two_mul] using h0
  have h_quot :
      Filter.Tendsto
        (fun rB : ℝ ↦ (2 * betaH / rD) /
          (Real.sqrt (((1 - betaL) * (rB * rD)⁻¹ + (betaH - 1)) ^ 2 +
            4 * betaL * betaH * (rB * rD)⁻¹) - (1 - betaL) * (rB * rD)⁻¹ + (1 - betaH)))
        Filter.atTop (nhds ((2 * betaH / rD) / (2 * (1 - betaH)))) :=
    tendsto_const_nhds.div h_den (by positivity)
  have h_lim_eq : (2 * betaH / rD) / (2 * (1 - betaH)) = betaH / (rD * (1 - betaH)) := by
    field_simp
  rw [h_lim_eq] at h_quot
  refine h_quot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with rB hrB
  have hrB_ne : rB ≠ 0 := ne_of_gt hrB
  set x := rB * rD
  have hx : 0 < x := mul_pos hrB hrD; have hx_ne : x ≠ 0 := ne_of_gt hx
  set b := 1 - betaL + x * (betaH - 1)
  have hgHat_pos : 0 < gHat betaH betaL x := gHat_pos hH0 hL hx
  have h_rad_eq :
      ((1 - betaL) * x⁻¹ + (betaH - 1)) ^ 2 + 4 * betaL * betaH * x⁻¹ =
        gHat betaH betaL x / x ^ 2 := by rw [gHat_eq_sq_add]; field_simp
  rw [h_rad_eq, Real.sqrt_div (le_of_lt hgHat_pos), Real.sqrt_sq (le_of_lt hx), gRatio_def]
  change (2 * betaH / rD) /
      (Real.sqrt (gHat betaH betaL x) / x - (1 - betaL) * x⁻¹ + (1 - betaH)) =
    rB * ((b + Real.sqrt (gHat betaH betaL x)) / (2 * betaL * x))
  have h_conj_ne : Real.sqrt (gHat betaH betaL x) - b ≠ 0 := by
    have hsq_lt : b ^ 2 < gHat betaH betaL x := by
      rw [gHat_eq_sq_add]; dsimp [b]; linarith [show 0 < 4 * betaL * betaH * x by positivity]
    have habs : |b| < Real.sqrt (gHat betaH betaL x) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) hsq_lt
    linarith [le_abs_self b]
  have h_den_eq :
      Real.sqrt (gHat betaH betaL x) / x - (1 - betaL) * x⁻¹ + (1 - betaH) =
        (Real.sqrt (gHat betaH betaL x) - b) / x := by dsimp [b]; field_simp; ring
  rw [h_den_eq]
  set s := Real.sqrt (gHat betaH betaL x)
  have hsq : s ^ 2 = gHat betaH betaL x := Real.sq_sqrt (le_of_lt hgHat_pos)
  dsimp [x] at s hsq ⊢
  rw [gHat_eq_sq_add] at hsq
  field_simp
  linarith [show 4 * betaH * betaL * (rB * rD) = s ^ 2 - b ^ 2 by linarith,
    show s ^ 2 - b ^ 2 = (b + s) * (s - b) by ring]

/-- Positive-selection ceiling limit as `r_B \to \infty`:
`\lim_{r_B \to \infty} h(r_B, r_D) = (1 + \beta_H / (r_D (1 - \beta_H)))^{-1}`. -/
theorem tendsto_steadyStateH_atTop_rB {betaH betaL rD : ℝ}
    (hH0 : 0 < betaH) (hH1 : betaH < 1) (hL : 0 < betaL) (hrD : 0 < rD) :
    Filter.Tendsto (fun rB ↦ 1 / (1 + rB * gRatio betaH betaL (rB * rD)))
      Filter.atTop (nhds (1 + betaH / (rD * (1 - betaH)))⁻¹) := by
  have h1mH : 0 < 1 - betaH := by linarith
  have hden : Filter.Tendsto (fun rB ↦ 1 + rB * gRatio betaH betaL (rB * rD))
      Filter.atTop (nhds (1 + betaH / (rD * (1 - betaH)))) :=
    tendsto_const_nhds.add (tendsto_mul_gRatio_atTop_aux hH0 hH1 hL hrD)
  simpa [one_div] using hden.inv₀ (by positivity)

/-- Without negative selection (`r_D = 1`), steady-state selection lies strictly below the
ceiling `1 - \beta_H` in the sub-threshold mutation regime `\beta_H + \beta_L < 1`. -/
theorem steadyStateH_lt_ceiling (p : SelectionParams) (hrD : p.rD = 1)
    (hSum : p.betaH + p.betaL < 1) :
    steadyStateH p < 1 - p.betaH := by
  rw [steadyStateH_def, hrD, mul_one]
  have h1mH : 0 < 1 - p.betaH := p.one_sub_betaH_pos
  have hrB : 0 < p.rB := p.rB_pos; have hrB_ne : p.rB ≠ 0 := ne_of_gt hrB
  have hg := gRatio_gt_asymp p.betaH_pos p.betaH_lt_one p.betaL_pos hSum hrB
  have hmul : p.betaH / (1 - p.betaH) < p.rB * gRatio p.betaH p.betaL p.rB := by
    have h1 := mul_lt_mul_of_pos_left hg hrB
    have heq : p.rB * (p.betaH / (p.rB * (1 - p.betaH))) = p.betaH / (1 - p.betaH) := by
      field_simp
    rwa [heq] at h1
  have hden_pos : 0 < 1 + p.rB * gRatio p.betaH p.betaL p.rB := by
    have : 0 < p.betaH / (1 - p.betaH) := div_pos p.betaH_pos h1mH; linarith
  rw [div_lt_iff₀ hden_pos]
  have h1mH_ne : 1 - p.betaH ≠ 0 := ne_of_gt h1mH
  have hprod : p.betaH < (1 - p.betaH) * (p.rB * gRatio p.betaH p.betaL p.rB) := by
    have h2 := mul_lt_mul_of_pos_left hmul h1mH
    have heq : (1 - p.betaH) * (p.betaH / (1 - p.betaH)) = p.betaH := by field_simp
    rwa [heq] at h2
  linarith [show (1 - p.betaH) * (1 + p.rB * gRatio p.betaH p.betaL p.rB) =
      1 - p.betaH + (1 - p.betaH) * (p.rB * gRatio p.betaH p.betaL p.rB) by ring]

/-- Necessity of negative selection (`r_D > 1`) whenever `steadyStateH p > 1 - \beta_H`
(under `\beta_H + \beta_L < 1`). -/
theorem negative_selection_necessary_of_gt_ceiling (p : SelectionParams)
    (hSum : p.betaH + p.betaL < 1) (hgt : 1 - p.betaH < steadyStateH p) :
    1 < p.rD := by
  by_contra hle
  have hrD1 : p.rD = 1 := le_antisymm (not_lt.mp hle) p.rD_ge_one
  linarith [steadyStateH_lt_ceiling p hrD1 hSum]

/-- Unbounded negative selection limit as `r_D \to \infty`:
`\lim_{r_D \to \infty} h(r_B, r_D) = 1`. -/
theorem tendsto_steadyStateH_atTop_rD {betaH betaL rB : ℝ}
    (hH0 : 0 < betaH) (hH1 : betaH < 1) (hL : 0 < betaL) (hrB : 0 < rB) :
    Filter.Tendsto (fun rD ↦ 1 / (1 + rB * gRatio betaH betaL (rB * rD)))
      Filter.atTop (nhds 1) := by
  have hlim1 := tendsto_mul_gRatio_atTop_aux hH0 hH1 hL hrB
  have hlim2 : Filter.Tendsto (fun rD ↦ rB * gRatio betaH betaL (rB * rD))
      Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun rD : ℝ ↦ rB * ((rD * gRatio betaH betaL (rD * rB)) / rD))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := rB)).mul (hlim1.div_atTop Filter.tendsto_id)
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with rD hrD
    have hrD_ne : rD ≠ 0 := ne_of_gt hrD
    rw [mul_comm rB rD]; field_simp
  have hden : Filter.Tendsto (fun rD ↦ 1 + rB * gRatio betaH betaL (rB * rD))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlim2
  simpa [one_div] using hden.inv₀ one_ne_zero

/-! ## Section IV: The Ancestry Hypothesis -/

/-- Steady-state fraction `F_H` of high-affinity cells with a high-affinity ancestor
(`\eqref{eq_fH}`). -/
@[expose] def ancestryRatioH (p : SelectionParams) : ℝ :=
  p.alphaH / (p.alphaH + p.betaL * gRatio p.betaH p.betaL (p.rB * p.rD))

/-- Steady-state fraction `F_L` of low-affinity cells with a high-affinity ancestor
(`\eqref{eq_fL}`). -/
@[expose] def ancestryRatioL (p : SelectionParams) : ℝ :=
  p.betaH / (p.betaH + p.alphaL * gRatio p.betaH p.betaL (p.rB * p.rD))

theorem ancestryRatioH_def (p : SelectionParams) :
    ancestryRatioH p =
      p.alphaH / (p.alphaH + p.betaL * gRatio p.betaH p.betaL (p.rB * p.rD)) := rfl

theorem ancestryRatioL_def (p : SelectionParams) :
    ancestryRatioL p =
      p.betaH / (p.betaH + p.alphaL * gRatio p.betaH p.betaL (p.rB * p.rD)) := rfl

theorem probBL_div_probBH_steadyState (p : SelectionParams) :
    probBL p.rB (steadyStateH p) 1 1 / probBH p.rB (steadyStateH p) 1 1 =
      gRatio p.betaH p.betaL (p.rB * p.rD) := by
  set g := gRatio p.betaH p.betaL (p.rB * p.rD)
  have hg : 0 < g := gRatio_pos p.betaH_pos p.betaL_pos (mul_pos p.rB_pos p.rD_pos)
  have hrB : 0 < p.rB := p.rB_pos; have hh_mem := steadyStateH_mem_Ioo p
  rw [probBL_def, probBH_def, normBirth_at_cap zero_lt_one, steadyStateH_def]
  change (1 - 1 / (1 + p.rB * g)) *
      ((1 / 2) / (p.rB * (1 / (1 + p.rB * g)) + (1 - 1 / (1 + p.rB * g)))) /
    (p.rB * (1 / (1 + p.rB * g)) *
      ((1 / 2) / (p.rB * (1 / (1 + p.rB * g)) + (1 - 1 / (1 + p.rB * g))))) = g
  have h1 : 1 + p.rB * g ≠ 0 := by positivity
  have h4 : p.rB + p.rB * g ≠ 0 := by positivity
  have hrB_ne : p.rB ≠ 0 := ne_of_gt hrB
  have hden : p.rB * (1 / (1 + p.rB * g)) + (1 - 1 / (1 + p.rB * g)) ≠ 0 :=
    ne_of_gt (rB_mul_h_add_one_sub_h_pos hrB (le_of_lt hh_mem.1) (le_of_lt hh_mem.2))
  field_simp [h4]; ring

private lemma probBH_at_steadyState_pos (p : SelectionParams) :
    0 < probBH p.rB (steadyStateH p) 1 1 := by
  have hh_mem := steadyStateH_mem_Ioo p
  rw [probBH_def, normBirth_at_cap zero_lt_one]
  have := rB_mul_h_add_one_sub_h_pos p.rB_pos (le_of_lt hh_mem.1) (le_of_lt hh_mem.2)
  have := p.rB_pos; have := hh_mem.1; positivity

private lemma probBL_eq_mul_gRatio (p : SelectionParams) :
    probBL p.rB (steadyStateH p) 1 1 =
      probBH p.rB (steadyStateH p) 1 1 * gRatio p.betaH p.betaL (p.rB * p.rD) := by
  have hdiv := probBL_div_probBH_steadyState p
  rw [div_eq_iff (ne_of_gt (probBH_at_steadyState_pos p))] at hdiv
  exact hdiv.trans (mul_comm _ _)

/-- Steady-state balance equation for `F_H` (Section IV, eq. 330) at `h = steadyStateH p`. -/
theorem ancestryRatioH_balance (p : SelectionParams) :
    let h := steadyStateH p
    let pBH := probBH p.rB h 1 1
    let pBL := probBL p.rB h 1 1
    ancestryRatioH p =
      (ancestryRatioH p * pBH * (1 - p.rhoH) + pBH * p.alphaH) /
        (pBH * (1 - p.rhoH) + pBH * p.alphaH + pBL * p.betaL) := by
  intro h pBH pBL
  set g := gRatio p.betaH p.betaL (p.rB * p.rD)
  have hg : 0 < g := gRatio_pos p.betaH_pos p.betaL_pos (mul_pos p.rB_pos p.rD_pos)
  have hpBH_pos : 0 < pBH := probBH_at_steadyState_pos p
  have hpBL_eq : pBL = pBH * g := probBL_eq_mul_gRatio p
  rw [ancestryRatioH_def]
  change p.alphaH / (p.alphaH + p.betaL * g) =
    (p.alphaH / (p.alphaH + p.betaL * g) * pBH * (1 - p.rhoH) + pBH * p.alphaH) /
      (pBH * (1 - p.rhoH) + pBH * p.alphaH + pBL * p.betaL)
  rw [hpBL_eq, SelectionParams.rhoH_def]
  have hden1 : p.alphaH + p.betaL * g ≠ 0 := by
    have := p.alphaH_nonneg; have := p.betaL_pos; positivity
  have hden3 : 1 - p.betaH + p.betaL * g ≠ 0 := by
    have := p.one_sub_betaH_pos; have := p.betaL_pos; positivity
  have hden2 : pBH * (1 - p.alphaH - p.betaH) + pBH * p.alphaH + pBH * g * p.betaL ≠ 0 := by
    have heq : pBH * (1 - p.alphaH - p.betaH) + pBH * p.alphaH + pBH * g * p.betaL =
        pBH * (1 - p.betaH + p.betaL * g) := by ring
    rw [heq]; exact mul_ne_zero (ne_of_gt hpBH_pos) hden3
  field_simp [hden1, hden2]
  have hden4 : 1 - (p.alphaH + p.betaH) + p.alphaH + p.betaL * g ≠ 0 := by
    convert hden3 using 1; ring
  have hnum : 1 - (p.alphaH + p.betaH) + (p.alphaH + p.betaL * g) =
      1 - (p.alphaH + p.betaH) + p.alphaH + p.betaL * g := by ring
  rw [hnum, mul_div_cancel_right₀ _ hden4]

/-- Steady-state balance equation for `F_L` (Section IV) at `h = steadyStateH p`. -/
theorem ancestryRatioL_balance (p : SelectionParams) :
    let h := steadyStateH p
    let pBH := probBH p.rB h 1 1
    let pBL := probBL p.rB h 1 1
    ancestryRatioL p =
      (ancestryRatioL p * pBL * (1 - p.rhoL) + pBH * p.betaH) /
        (pBL * (1 - p.rhoL) + pBL * p.alphaL + pBH * p.betaH) := by
  intro h pBH pBL
  set g := gRatio p.betaH p.betaL (p.rB * p.rD)
  have hg : 0 < g := gRatio_pos p.betaH_pos p.betaL_pos (mul_pos p.rB_pos p.rD_pos)
  have hpBH_pos : 0 < pBH := probBH_at_steadyState_pos p
  have hpBL_eq : pBL = pBH * g := probBL_eq_mul_gRatio p
  rw [ancestryRatioL_def]
  change p.betaH / (p.betaH + p.alphaL * g) =
    (p.betaH / (p.betaH + p.alphaL * g) * pBL * (1 - p.rhoL) + pBH * p.betaH) /
      (pBL * (1 - p.rhoL) + pBL * p.alphaL + pBH * p.betaH)
  rw [hpBL_eq, SelectionParams.rhoL_def]
  have hden1 : p.betaH + p.alphaL * g ≠ 0 := by
    have := p.betaH_pos; have := p.alphaL_nonneg; positivity
  have hden3 : p.betaH + g - g * p.betaL ≠ 0 := by
    have := p.betaH_pos; have := p.one_sub_betaL_pos; nlinarith
  have hden2 :
      pBH * g * (1 - p.alphaL - p.betaL) + pBH * g * p.alphaL + pBH * p.betaH ≠ 0 := by
    have heq : pBH * g * (1 - p.alphaL - p.betaL) + pBH * g * p.alphaL + pBH * p.betaH =
        pBH * (p.betaH + g - g * p.betaL) := by ring
    rw [heq]; exact mul_ne_zero (ne_of_gt hpBH_pos) hden3
  field_simp [hden1, hden2]
  have hden4 : g * (1 - (p.alphaL + p.betaL) + p.alphaL) + p.betaH ≠ 0 := by
    convert hden3 using 1; ring
  have hnum : g * (1 - (p.alphaL + p.betaL)) + (p.betaH + p.alphaL * g) =
      g * (1 - (p.alphaL + p.betaL) + p.alphaL) + p.betaH := by ring
  rw [hnum, mul_div_cancel_right₀ _ hden4]

/-- `F_H` is invariant under swapping `r_B \leftrightarrow r_D`. -/
theorem ancestryRatioH_swapFitness (p : SelectionParams) :
    ancestryRatioH p.swapFitness = ancestryRatioH p := by
  simp [ancestryRatioH_def, mul_comm p.rD p.rB]

/-- `F_L` is invariant under swapping `r_B \leftrightarrow r_D`. -/
theorem ancestryRatioL_swapFitness (p : SelectionParams) :
    ancestryRatioL p.swapFitness = ancestryRatioL p := by
  simp [ancestryRatioL_def, mul_comm p.rD p.rB]

theorem ancestryRatioH_symm {p q : SelectionParams}
    (haH : p.alphaH = q.alphaH) (hbH : p.betaH = q.betaH) (hbL : p.betaL = q.betaL)
    (hrB : p.rB = q.rD) (hrD : p.rD = q.rB) :
    ancestryRatioH p = ancestryRatioH q := by
  simp [ancestryRatioH_def, haH, hbH, hbL, hrB, hrD, mul_comm q.rD q.rB]

theorem ancestryRatioL_symm {p q : SelectionParams}
    (haL : p.alphaL = q.alphaL) (hbH : p.betaH = q.betaH) (hbL : p.betaL = q.betaL)
    (hrB : p.rB = q.rD) (hrD : p.rD = q.rB) :
    ancestryRatioL p = ancestryRatioL q := by
  simp [ancestryRatioL_def, haL, hbH, hbL, hrB, hrD, mul_comm q.rD q.rB]

/-! ## Appendix A: Asymmetric Mutation Rates -/

/-- Parameters when both daughter cells may mutate independently with asymmetric rates
`(\alpha_{X1}, \beta_{X1})` and `(\alpha_{X2}, \beta_{X2})`. -/
@[ext]
structure TwoDaughterParams where
  /-- Neutral `H → H` mutation rate for the first daughter cell. -/
  alphaH1 : ℝ
  /-- Affinity-switching `H → L` mutation rate for the first daughter cell. -/
  betaH1 : ℝ
  /-- Neutral `H → H` mutation rate for the second daughter cell. -/
  alphaH2 : ℝ
  /-- Affinity-switching `H → L` mutation rate for the second daughter cell. -/
  betaH2 : ℝ
  /-- Neutral `L → L` mutation rate for the first daughter cell. -/
  alphaL1 : ℝ
  /-- Affinity-switching `L → H` mutation rate for the first daughter cell. -/
  betaL1 : ℝ
  /-- Neutral `L → L` mutation rate for the second daughter cell. -/
  alphaL2 : ℝ
  /-- Affinity-switching `L → H` mutation rate for the second daughter cell. -/
  betaL2 : ℝ
  /-- Relative birth fitness of `H` cells (`1` for `L` cells). -/
  rB : ℝ
  /-- Relative death fitness of `H` cells (`1` for `L` cells). -/
  rD : ℝ
  alphaH1_nonneg : 0 ≤ alphaH1
  alphaH2_nonneg : 0 ≤ alphaH2
  alphaL1_nonneg : 0 ≤ alphaL1
  alphaL2_nonneg : 0 ≤ alphaL2
  betaH1_nonneg : 0 ≤ betaH1
  betaH2_nonneg : 0 ≤ betaH2
  betaL1_nonneg : 0 ≤ betaL1
  betaL2_nonneg : 0 ≤ betaL2
  rhoH1_le_one : alphaH1 + betaH1 ≤ 1
  rhoH2_le_one : alphaH2 + betaH2 ≤ 1
  rhoL1_le_one : alphaL1 + betaL1 ≤ 1
  rhoL2_le_one : alphaL2 + betaL2 ≤ 1
  barBetaH_pos : 0 < betaH1 + betaH2
  barBetaL_pos : 0 < betaL1 + betaL2
  barBetaH_lt_one : betaH1 + betaH2 < 1
  barBetaL_lt_one : betaL1 + betaL2 < 1
  barRhoH_le_one : (alphaH1 + alphaH2) + (betaH1 + betaH2) ≤ 1
  barRhoL_le_one : (alphaL1 + alphaL2) + (betaL1 + betaL2) ≤ 1
  rB_ge_one : 1 ≤ rB
  rD_ge_one : 1 ≤ rD

/-- Total neutral `H → H` mutation rate `\bar\alpha_H = \alpha_{H1} + \alpha_{H2}`. -/
@[expose] def TwoDaughterParams.barAlphaH (q : TwoDaughterParams) : ℝ := q.alphaH1 + q.alphaH2
/-- Total switching `H → L` mutation rate `\bar\beta_H = \beta_{H1} + \beta_{H2}`. -/
@[expose] def TwoDaughterParams.barBetaH (q : TwoDaughterParams) : ℝ := q.betaH1 + q.betaH2
/-- Total neutral `L → L` mutation rate `\bar\alpha_L = \alpha_{L1} + \alpha_{L2}`. -/
@[expose] def TwoDaughterParams.barAlphaL (q : TwoDaughterParams) : ℝ := q.alphaL1 + q.alphaL2
/-- Total switching `L → H` mutation rate `\bar\beta_L = \beta_{L1} + \beta_{L2}`. -/
@[expose] def TwoDaughterParams.barBetaL (q : TwoDaughterParams) : ℝ := q.betaL1 + q.betaL2
/-- First-daughter `H` mutation rate `\rho_{H1} = \alpha_{H1} + \beta_{H1}`. -/
@[expose] def TwoDaughterParams.rhoH1 (q : TwoDaughterParams) : ℝ := q.alphaH1 + q.betaH1
/-- Second-daughter `H` mutation rate `\rho_{H2} = \alpha_{H2} + \beta_{H2}`. -/
@[expose] def TwoDaughterParams.rhoH2 (q : TwoDaughterParams) : ℝ := q.alphaH2 + q.betaH2
/-- First-daughter `L` mutation rate `\rho_{L1} = \alpha_{L1} + \beta_{L1}`. -/
@[expose] def TwoDaughterParams.rhoL1 (q : TwoDaughterParams) : ℝ := q.alphaL1 + q.betaL1
/-- Second-daughter `L` mutation rate `\rho_{L2} = \alpha_{L2} + \beta_{L2}`. -/
@[expose] def TwoDaughterParams.rhoL2 (q : TwoDaughterParams) : ℝ := q.alphaL2 + q.betaL2
/-- Total `H` mutation rate `\bar\rho_H = \bar\alpha_H + \bar\beta_H`. -/
@[expose] def TwoDaughterParams.barRhoH (q : TwoDaughterParams) : ℝ := q.barAlphaH + q.barBetaH
/-- Total `L` mutation rate `\bar\rho_L = \bar\alpha_L + \bar\beta_L`. -/
@[expose] def TwoDaughterParams.barRhoL (q : TwoDaughterParams) : ℝ := q.barAlphaL + q.barBetaL

theorem TwoDaughterParams.barAlphaH_def (q : TwoDaughterParams) :
    q.barAlphaH = q.alphaH1 + q.alphaH2 := rfl
theorem TwoDaughterParams.barBetaH_def (q : TwoDaughterParams) :
    q.barBetaH = q.betaH1 + q.betaH2 := rfl
theorem TwoDaughterParams.barAlphaL_def (q : TwoDaughterParams) :
    q.barAlphaL = q.alphaL1 + q.alphaL2 := rfl
theorem TwoDaughterParams.barBetaL_def (q : TwoDaughterParams) :
    q.barBetaL = q.betaL1 + q.betaL2 := rfl
theorem TwoDaughterParams.rhoH1_def (q : TwoDaughterParams) :
    q.rhoH1 = q.alphaH1 + q.betaH1 := rfl
theorem TwoDaughterParams.rhoH2_def (q : TwoDaughterParams) :
    q.rhoH2 = q.alphaH2 + q.betaH2 := rfl
theorem TwoDaughterParams.rhoL1_def (q : TwoDaughterParams) :
    q.rhoL1 = q.alphaL1 + q.betaL1 := rfl
theorem TwoDaughterParams.rhoL2_def (q : TwoDaughterParams) :
    q.rhoL2 = q.alphaL2 + q.betaL2 := rfl
theorem TwoDaughterParams.barRhoH_def (q : TwoDaughterParams) :
    q.barRhoH = q.barAlphaH + q.barBetaH := rfl
theorem TwoDaughterParams.barRhoL_def (q : TwoDaughterParams) :
    q.barRhoL = q.barAlphaL + q.barBetaL := rfl

/-- Reduction of `TwoDaughterParams` to effective single-mutant `SelectionParams`
via `\bar\alpha_X = \alpha_{X1} + \alpha_{X2}` and `\bar\beta_X = \beta_{X1} + \beta_{X2}`. -/
@[expose] def TwoDaughterParams.toSelectionParams (q : TwoDaughterParams) : SelectionParams where
  alphaH := q.barAlphaH
  alphaL := q.barAlphaL
  betaH := q.barBetaH
  betaL := q.barBetaL
  rB := q.rB
  rD := q.rD
  alphaH_nonneg := add_nonneg q.alphaH1_nonneg q.alphaH2_nonneg
  alphaL_nonneg := add_nonneg q.alphaL1_nonneg q.alphaL2_nonneg
  betaH_pos := q.barBetaH_pos
  betaL_pos := q.barBetaL_pos
  betaH_lt_one := q.barBetaH_lt_one
  betaL_lt_one := q.barBetaL_lt_one
  rhoH_le_one := q.barRhoH_le_one
  rhoL_le_one := q.barRhoL_le_one
  rB_ge_one := q.rB_ge_one
  rD_ge_one := q.rD_ge_one

/-- Probability `P_{+2} = (L \to H^* H^*)` of gaining two `H` cells in one step. -/
@[expose] def twoDaughterProbPlus2 (q : TwoDaughterParams) (h n N : ℝ) : ℝ :=
  probBL q.rB h n N * (q.betaL1 * q.betaL2)

/-- Probability `P_{+1}` of gaining a net `+1` `H` cell in one step (Appendix A). -/
@[expose] def twoDaughterProbPlus1 (q : TwoDaughterParams) (h n N : ℝ) : ℝ :=
  probBH q.rB h n N *
      ((1 - q.rhoH1) * (1 - q.rhoH2) + q.alphaH1 * (1 - q.rhoH2) +
        (1 - q.rhoH1) * q.alphaH2 + q.alphaH1 * q.alphaH2) +
    probBL q.rB h n N *
      (q.betaL1 * (1 - q.rhoL2) + (1 - q.rhoL1) * q.betaL2 +
        q.alphaL1 * q.betaL2 + q.betaL1 * q.alphaL2)

/-- Probability `P_{-1} = (H \to L^* L^*) + (H \to \mathrm{Death})` of losing one `H` cell. -/
@[expose] def twoDaughterProbMinus1 (q : TwoDaughterParams) (h n N : ℝ) : ℝ :=
  probBH q.rB h n N * (q.betaH1 * q.betaH2) + probDH q.rD h n N

theorem twoDaughterProbPlus2_def (q : TwoDaughterParams) (h n N : ℝ) :
    twoDaughterProbPlus2 q h n N = probBL q.rB h n N * (q.betaL1 * q.betaL2) := rfl

theorem twoDaughterProbPlus1_def (q : TwoDaughterParams) (h n N : ℝ) :
    twoDaughterProbPlus1 q h n N =
      probBH q.rB h n N *
          ((1 - q.rhoH1) * (1 - q.rhoH2) + q.alphaH1 * (1 - q.rhoH2) +
            (1 - q.rhoH1) * q.alphaH2 + q.alphaH1 * q.alphaH2) +
        probBL q.rB h n N *
          (q.betaL1 * (1 - q.rhoL2) + (1 - q.rhoL1) * q.betaL2 +
            q.alphaL1 * q.betaL2 + q.betaL1 * q.alphaL2) := rfl

theorem twoDaughterProbMinus1_def (q : TwoDaughterParams) (h n N : ℝ) :
    twoDaughterProbMinus1 q h n N =
      probBH q.rB h n N * (q.betaH1 * q.betaH2) + probDH q.rD h n N := rfl

/-- Appendix A reduction: `2 P_{+2} + P_{+1} - P_{-1} = \partial_t h` with effective parameters
`q.toSelectionParams`. -/
theorem twoDaughter_hDot_eq (q : TwoDaughterParams) (h n N : ℝ) :
    2 * twoDaughterProbPlus2 q h n N + twoDaughterProbPlus1 q h n N -
      twoDaughterProbMinus1 q h n N = hDot q.toSelectionParams h n N := by
  rw [twoDaughterProbPlus2_def, twoDaughterProbPlus1_def, twoDaughterProbMinus1_def,
    TwoDaughterParams.rhoH1_def, TwoDaughterParams.rhoH2_def,
    TwoDaughterParams.rhoL1_def, TwoDaughterParams.rhoL2_def,
    hDot_def, probBH_def, probBL_def, probDH_def]
  change 2 * ((1 - h) * normBirth q.rB h n N * (q.betaL1 * q.betaL2)) +
      (q.rB * h * normBirth q.rB h n N *
          ((1 - (q.alphaH1 + q.betaH1)) * (1 - (q.alphaH2 + q.betaH2)) +
            q.alphaH1 * (1 - (q.alphaH2 + q.betaH2)) +
            (1 - (q.alphaH1 + q.betaH1)) * q.alphaH2 + q.alphaH1 * q.alphaH2) +
        (1 - h) * normBirth q.rB h n N *
          (q.betaL1 * (1 - (q.alphaL2 + q.betaL2)) +
            (1 - (q.alphaL1 + q.betaL1)) * q.betaL2 +
            q.alphaL1 * q.betaL2 + q.betaL1 * q.alphaL2)) -
      (q.rB * h * normBirth q.rB h n N * (q.betaH1 * q.betaH2) +
        h / q.rD * normDeath q.rD h n N) =
    q.rB * h * normBirth q.rB h n N * (1 - q.barBetaH) +
      (1 - h) * normBirth q.rB h n N * q.barBetaL - h / q.rD * normDeath q.rD h n N
  rw [TwoDaughterParams.barBetaH_def, TwoDaughterParams.barBetaL_def]; ring

theorem twoDaughter_ancestryRatioH_eq (q : TwoDaughterParams) :
    ancestryRatioH q.toSelectionParams =
      q.barAlphaH / (q.barAlphaH + q.barBetaL * gRatio q.barBetaH q.barBetaL (q.rB * q.rD)) := rfl

theorem twoDaughter_ancestryRatioL_eq (q : TwoDaughterParams) :
    ancestryRatioL q.toSelectionParams =
      q.barBetaH / (q.barBetaH + q.barAlphaL * gRatio q.barBetaH q.barBetaL (q.rB * q.rD)) := rfl

/-- Two-daughter mutant `H`-population ODE `\partial_t h_m` (Appendix A, line 752). -/
@[expose] def twoDaughterMutantHDot (q : TwoDaughterParams) (h h_m h_prev l_prev n N : ℝ) : ℝ :=
  (1 - q.barRhoH) * (h_m * q.rB * normBirth q.rB h n N) +
    q.barAlphaH * (h_prev * q.rB * normBirth q.rB h n N) +
    q.barBetaL * (l_prev * normBirth q.rB h n N) -
    (h_m / q.rD) * normDeath q.rD h n N

/-- Two-daughter mutant `L`-population ODE `\partial_t \ell_m` (Appendix A, line 753). -/
@[expose] def twoDaughterMutantLDot (q : TwoDaughterParams) (h l_m l_prev h_prev n N : ℝ) : ℝ :=
  (1 - q.barRhoL) * (l_m * normBirth q.rB h n N) +
    q.barAlphaL * (l_prev * normBirth q.rB h n N) +
    q.barBetaH * (h_prev * q.rB * normBirth q.rB h n N) -
    l_m * normDeath q.rD h n N

theorem twoDaughterMutantHDot_def (q : TwoDaughterParams) (h h_m h_prev l_prev n N : ℝ) :
    twoDaughterMutantHDot q h h_m h_prev l_prev n N =
      (1 - q.barRhoH) * (h_m * q.rB * normBirth q.rB h n N) +
        q.barAlphaH * (h_prev * q.rB * normBirth q.rB h n N) +
        q.barBetaL * (l_prev * normBirth q.rB h n N) -
        (h_m / q.rD) * normDeath q.rD h n N := rfl

theorem twoDaughterMutantLDot_def (q : TwoDaughterParams) (h l_m l_prev h_prev n N : ℝ) :
    twoDaughterMutantLDot q h l_m l_prev h_prev n N =
      (1 - q.barRhoL) * (l_m * normBirth q.rB h n N) +
        q.barAlphaL * (l_prev * normBirth q.rB h n N) +
        q.barBetaH * (h_prev * q.rB * normBirth q.rB h n N) -
        l_m * normDeath q.rD h n N := rfl

theorem twoDaughter_mutantHDot_eq (q : TwoDaughterParams) (h h_m h_prev l_prev n N : ℝ) :
    let p := q.toSelectionParams
    twoDaughterMutantHDot q h h_m h_prev l_prev n N =
      (1 - p.rhoH) * (h_m * p.rB * normBirth p.rB h n N) +
        p.alphaH * (h_prev * p.rB * normBirth p.rB h n N) +
        p.betaL * (l_prev * normBirth p.rB h n N) -
        (h_m / p.rD) * normDeath p.rD h n N := by
  dsimp only
  rw [twoDaughterMutantHDot_def, TwoDaughterParams.barRhoH_def, SelectionParams.rhoH_def]; rfl

theorem twoDaughter_mutantLDot_eq (q : TwoDaughterParams) (h l_m l_prev h_prev n N : ℝ) :
    let p := q.toSelectionParams
    twoDaughterMutantLDot q h l_m l_prev h_prev n N =
      (1 - p.rhoL) * (l_m * normBirth p.rB h n N) +
        p.alphaL * (l_prev * normBirth p.rB h n N) +
        p.betaH * (h_prev * p.rB * normBirth p.rB h n N) -
        l_m * normDeath p.rD h n N := by
  dsimp only
  rw [twoDaughterMutantLDot_def, TwoDaughterParams.barRhoL_def, SelectionParams.rhoL_def]; rfl

/-! ## Appendix B.1: Limit of Large Positive Selection -/

/-- Limiting high-affinity fraction `h(\infty, r_D) = r_D (1 - \bar\beta_H) /
(r_D (1 - \bar\beta_H) + \bar\beta_H)` in the infinite birth fitness edge case (line 782). -/
@[expose] def infBirthSteadyStateH (barBetaH rD : ℝ) : ℝ :=
  rD * (1 - barBetaH) / (rD * (1 - barBetaH) + barBetaH)

theorem infBirthSteadyStateH_def (barBetaH rD : ℝ) :
    infBirthSteadyStateH barBetaH rD =
      rD * (1 - barBetaH) / (rD * (1 - barBetaH) + barBetaH) := rfl

theorem infBirthSteadyStateH_mem_Ioo {barBetaH rD : ℝ}
    (hH0 : 0 < barBetaH) (hH1 : barBetaH < 1) (hrD : 0 < rD) :
    0 < infBirthSteadyStateH barBetaH rD ∧ infBirthSteadyStateH barBetaH rD < 1 := by
  rw [infBirthSteadyStateH_def]
  have h1mH : 0 < 1 - barBetaH := by linarith
  have hnum : 0 < rD * (1 - barBetaH) := mul_pos hrD h1mH
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

theorem infBirthSteadyStateH_eq_inv {barBetaH rD : ℝ}
    (hH1 : barBetaH < 1) (hrD : 0 < rD) :
    infBirthSteadyStateH barBetaH rD = (1 + barBetaH / (rD * (1 - barBetaH)))⁻¹ := by
  rw [infBirthSteadyStateH_def]
  have h1mH : 0 < 1 - barBetaH := by linarith
  have hprod_ne : rD * (1 - barBetaH) ≠ 0 := by positivity
  field_simp

/-- `infBirthSteadyStateH barBetaH rD` solves the infinite-`r_B` steady-state balance
`(1 / 2)(1 - \bar\beta_H) - (h / r_D) Z_D = 0` (line 778). -/
theorem infBirthSteadyStateH_is_steadyState {barBetaH rD : ℝ}
    (hH0 : 0 < barBetaH) (hH1 : barBetaH < 1) (hrD : 0 < rD) :
    let h := infBirthSteadyStateH barBetaH rD
    (1 / 2) * (1 - barBetaH) - (h / rD) * normDeath rD h 1 1 = 0 := by
  intro h
  rw [normDeath_at_cap zero_lt_one]; dsimp [h]; rw [infBirthSteadyStateH_def]
  have h1mH : 0 < 1 - barBetaH := by linarith
  have hrD_ne : rD ≠ 0 := ne_of_gt hrD
  have hden1 : rD * (1 - barBetaH) + barBetaH ≠ 0 := by positivity
  have hden2 :
      rD * (1 - barBetaH) / (rD * (1 - barBetaH) + barBetaH) / rD +
        (1 - rD * (1 - barBetaH) / (rD * (1 - barBetaH) + barBetaH)) ≠ 0 := by
    have heq :
        rD * (1 - barBetaH) / (rD * (1 - barBetaH) + barBetaH) / rD +
          (1 - rD * (1 - barBetaH) / (rD * (1 - barBetaH) + barBetaH)) =
          1 / (rD * (1 - barBetaH) + barBetaH) := by field_simp; ring
    rw [heq]; positivity
  field_simp; ring

/-- Two-daughter infinite-`r_B` step balance `P_{+1} - P_{-1} = (1 / 2)(1 - \bar\beta_H) -
(h / r_D) Z_D` when `P_{BH} = 1 / 2` and `P_{BL} = 0` (lines 772–778). -/
theorem twoDaughter_infBirth_hDot_eq (q : TwoDaughterParams) (h : ℝ) :
    (1 / 2) * (1 - q.barBetaH + q.betaH1 * q.betaH2) -
      ((1 / 2) * (q.betaH1 * q.betaH2) + (h / q.rD) * normDeath q.rD h 1 1) =
      (1 / 2) * (1 - q.barBetaH) - (h / q.rD) * normDeath q.rD h 1 1 := by ring

/-- Limit `\lim_{r_B \to \infty} r_B g(r_B r_D) = \beta_H / (r_D (1 - \beta_H))` (line 793). -/
theorem tendsto_mul_gRatio_atTop_rB {betaH betaL rD : ℝ}
    (hH0 : 0 < betaH) (hH1 : betaH < 1) (hL : 0 < betaL) (hrD : 0 < rD) :
    Filter.Tendsto (fun rB ↦ rB * gRatio betaH betaL (rB * rD))
      Filter.atTop (nhds (betaH / (rD * (1 - betaH)))) :=
  tendsto_mul_gRatio_atTop_aux hH0 hH1 hL hrD

/-- Limit `\lim_{r_B \to \infty} Z_B = 0` at steady state (line 792). -/
theorem tendsto_normBirth_atTop_rB {betaH betaL rD : ℝ}
    (hH0 : 0 < betaH) (hH1 : betaH < 1) (hL : 0 < betaL) (hrD : 0 < rD) :
    Filter.Tendsto
      (fun rB ↦ normBirth rB (1 / (1 + rB * gRatio betaH betaL (rB * rD))) 1 1)
      Filter.atTop (nhds 0) := by
  have hh_lim := tendsto_steadyStateH_atTop_rB hH0 hH1 hL hrD
  rw [← infBirthSteadyStateH_eq_inv hH1 hrD] at hh_lim
  have hh_pos := (infBirthSteadyStateH_mem_Ioo hH0 hH1 hrD).1
  have hmul := Filter.tendsto_id.atTop_mul_pos hh_pos hh_lim
  have hden := hmul.atTop_add ((tendsto_const_nhds (x := (1 : ℝ))).sub hh_lim)
  have hquot : Filter.Tendsto
      (fun rB : ℝ ↦ (1 / 2 : ℝ) /
        (rB * (1 / (1 + rB * gRatio betaH betaL (rB * rD))) +
          (1 - 1 / (1 + rB * gRatio betaH betaL (rB * rD)))))
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hden
  refine hquot.congr (fun rB ↦ ?_)
  rw [normBirth_at_cap zero_lt_one]

/-- Limit `\lim_{r_B \to \infty} r_B Z_B = 1 / (2 h(\infty, r_D))` at steady state (line 795). -/
theorem tendsto_mul_normBirth_atTop_rB {betaH betaL rD : ℝ}
    (hH0 : 0 < betaH) (hH1 : betaH < 1) (hL : 0 < betaL) (hrD : 0 < rD) :
    Filter.Tendsto
      (fun rB ↦ rB * normBirth rB (1 / (1 + rB * gRatio betaH betaL (rB * rD))) 1 1)
      Filter.atTop (nhds (1 / (2 * infBirthSteadyStateH betaH rD))) := by
  have hh_lim := tendsto_steadyStateH_atTop_rB hH0 hH1 hL hrD
  rw [← infBirthSteadyStateH_eq_inv hH1 hrD] at hh_lim
  have hh_pos := (infBirthSteadyStateH_mem_Ioo hH0 hH1 hrD).1
  have h_sub_div := ((tendsto_const_nhds (x := (1 : ℝ))).sub hh_lim).div_atTop Filter.tendsto_id
  have hden : Filter.Tendsto
      (fun rB : ℝ ↦ 1 / (1 + rB * gRatio betaH betaL (rB * rD)) +
        (1 - 1 / (1 + rB * gRatio betaH betaL (rB * rD))) / rB)
      Filter.atTop (nhds (infBirthSteadyStateH betaH rD)) := by simpa using hh_lim.add h_sub_div
  have hquot : Filter.Tendsto
      (fun rB : ℝ ↦ (1 / 2 : ℝ) /
        (1 / (1 + rB * gRatio betaH betaL (rB * rD)) +
          (1 - 1 / (1 + rB * gRatio betaH betaL (rB * rD))) / rB))
      Filter.atTop (nhds ((1 / 2 : ℝ) / infBirthSteadyStateH betaH rD)) :=
    tendsto_const_nhds.div hden (ne_of_gt hh_pos)
  have hlim_eq : (1 / 2 : ℝ) / infBirthSteadyStateH betaH rD =
      1 / (2 * infBirthSteadyStateH betaH rD) := by ring
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with rB hrB
  have hrB_ne : rB ≠ 0 := ne_of_gt hrB
  rw [normBirth_at_cap zero_lt_one]
  set h := 1 / (1 + rB * gRatio betaH betaL (rB * rD)); field_simp

/-- Limit `\lim_{r_B \to \infty} Z_B / g(r_B r_D) = r_D (1 - \beta_H) /
(2 h(\infty, r_D) \beta_H)` at steady state (Appendix B.1, line 794). -/
theorem tendsto_normBirth_div_gRatio_atTop_rB {betaH betaL rD : ℝ}
    (hH0 : 0 < betaH) (hH1 : betaH < 1) (hL : 0 < betaL) (hrD : 0 < rD) :
    Filter.Tendsto
      (fun rB ↦ normBirth rB (1 / (1 + rB * gRatio betaH betaL (rB * rD))) 1 1 /
        gRatio betaH betaL (rB * rD))
      Filter.atTop (nhds (rD * (1 - betaH) / (2 * infBirthSteadyStateH betaH rD * betaH))) := by
  have h1mH : 0 < 1 - betaH := by linarith
  have hh_pos := (infBirthSteadyStateH_mem_Ioo hH0 hH1 hrD).1
  have hquot := (tendsto_mul_normBirth_atTop_rB hH0 hH1 hL hrD).div
    (tendsto_mul_gRatio_atTop_rB hH0 hH1 hL hrD) (by positivity)
  have hlim_eq :
      (1 / (2 * infBirthSteadyStateH betaH rD)) / (betaH / (rD * (1 - betaH))) =
        rD * (1 - betaH) / (2 * infBirthSteadyStateH betaH rD * betaH) := by
    have hh_ne : infBirthSteadyStateH betaH rD ≠ 0 := ne_of_gt hh_pos
    have hH_ne : betaH ≠ 0 := ne_of_gt hH0
    field_simp
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with rB hrB
  rw [Pi.div_apply]
  have hrB_ne : rB ≠ 0 := ne_of_gt hrB
  set z := normBirth rB (1 / (1 + rB * gRatio betaH betaL (rB * rD))) 1 1
  set g := gRatio betaH betaL (rB * rD)
  have hg_ne : g ≠ 0 := ne_of_gt (gRatio_pos hH0 hL (mul_pos hrB hrD))
  field_simp

end Papers.arxiv_2312_05785
