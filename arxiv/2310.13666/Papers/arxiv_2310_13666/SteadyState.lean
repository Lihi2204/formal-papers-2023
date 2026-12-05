module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna C Nelson, Melissa M Rolls,
Maria-Veronica Ciocanel, and Scott A McKinley, "Minimal Mechanisms of Microtubule Length
Regulation in Living Cells", arXiv:2310.13666 (v3), https://arxiv.org/abs/2310.13666v3.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2310_13666.DeterministicModel

import Mathlib.Topology.Order.IntermediateValue

/-!
# Steady-State Existence, Uniqueness, and Comparative Statics

Formalizes the steady-state existence, uniqueness, and parameter-splitting comparative statics
for the nondimensional microtubule length-regulation ODE system from Section 3.2 of
`arXiv:2310.13666v3` (Proposition `prop:ode-well-posed` steady-state part, Eqs. `eq:g_star`,
`eq:ell-star-balance`, `eq:ell-star-parts`, `eq:defn-H`, and Figure `fig:H-L-star`).

## Main declarations

- `Papers.arxiv_2310_13666.gPlusStar`, `Papers.arxiv_2310_13666.gMinusStar`:
  steady-state growth-phase fraction curves in `(0, 1)`, their continuity and antitonicity on
  `[0, ∞)`, and their slope-independent values at `ell0`.
- `Papers.arxiv_2310_13666.steadyBalancePlus`, `Papers.arxiv_2310_13666.steadyBalanceMinus`,
  `Papers.arxiv_2310_13666.steadyBalance`, `Papers.arxiv_2310_13666.steadyRatioPlus`,
  `Papers.arxiv_2310_13666.steadyRatioMinus`:
  steady-state flux-balance and decoupled ratio functions, plus
  `Papers.arxiv_2310_13666.nondimVectorField_eq_zero_iff` characterizing all ODE equilibria.
- `Papers.arxiv_2310_13666.existsUnique_steadyStateLength`,
  `Papers.arxiv_2310_13666.steadyStateLength`, `Papers.arxiv_2310_13666.steadyStateVec`,
  `Papers.arxiv_2310_13666.existsUnique_steadyState_odeDomain`:
  strict monotonicity, endpoint signs, intermediate-value existence, and global uniqueness of the
  steady-state solution in `odeDomain` and `odeDomainClosure`.
- `Papers.arxiv_2310_13666.steadyRatioPlus_lt_of_Tnd_lt`,
  `Papers.arxiv_2310_13666.steadyStateLength_lt_of_Tnd_lt`,
  `Papers.arxiv_2310_13666.steadyRatioMinus_ell0`,
  `Papers.arxiv_2310_13666.steadyStateLength_with_eta_eq_ell0`:
  comparative statics under perturbations of total tubulin `Tnd` and catastrophe slopes `eta±`.

## Source correspondence

- Proposition 3.3, Eq. `(13)`, Eq. `(14)`, and Eq. `(15)` (`\label{eq:ell-star-parts}`,
  `arXiv:2310.13666v3`, Section 3.2, lines 532–559): `gPlusStar`, `gMinusStar`,
  `steadyBalancePlus`, `steadyBalanceMinus`, `steadyBalance`, `existsUnique_steadyStateLength`,
  `steadyStateLength`, `steadyStateVec`, `existsUnique_steadyState_odeDomain`.
- Eq. `(16)` and Figure 5 (`\label{fig:H-L-star}`, `arXiv:2310.13666v3`,
  Section 3.2, lines 561–576): `steadyRatioPlus`, `steadyRatioMinus`,
  `steadyBalance_eq_zero_iff_steadyRatio_eq`, `steadyStateLength_lt_of_Tnd_lt`,
  `steadyRatioMinus_ell0`, `steadyStateLength_with_eta_eq_ell0`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_13666

open Filter Set
open scoped NNReal Topology

/-! ### Steady-state growth-fraction curves -/

/-- Steady-state plus-end growth-phase fraction at nondimensional microtubule length `ℓ`. -/
def gPlusStar (p : NondimParams) (φ : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  1 / (1 + max p.ndLamMin ((1 + p.etaPlus * φ (ℓ / p.ell0)) * p.lamPlus))

/-- Steady-state minus-end growth-phase fraction at nondimensional microtubule length `ℓ`. -/
def gMinusStar (p : NondimParams) (φ : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  1 / (1 + max p.ndLamMin ((1 + p.etaMinus * φ (ℓ / p.ell0)) * p.lamMinus))

/-- Definitional unfolding of `gPlusStar`. -/
theorem gPlusStar_def (p : NondimParams) (φ : ℝ → ℝ) (ℓ : ℝ) : gPlusStar p φ ℓ =
    1 / (1 + max p.ndLamMin ((1 + p.etaPlus * φ (ℓ / p.ell0)) * p.lamPlus)) := by rfl
/-- Definitional unfolding of `gMinusStar`. -/
theorem gMinusStar_def (p : NondimParams) (φ : ℝ → ℝ) (ℓ : ℝ) : gMinusStar p φ ℓ =
    1 / (1 + max p.ndLamMin ((1 + p.etaMinus * φ (ℓ / p.ell0)) * p.lamMinus)) := by rfl

private lemma gStarAux_mem_Ioo {ndLamMin r : ℝ} (hmin : 0 < ndLamMin) :
    1 / (1 + max ndLamMin r) ∈ Ioo (0 : ℝ) 1 := by
  have hden : 1 < 1 + max ndLamMin r := by linarith [le_max_left ndLamMin r]
  have hpos : 0 < 1 + max ndLamMin r := zero_lt_one.trans hden
  exact ⟨one_div_pos.mpr hpos, (div_lt_one hpos).mpr hden⟩

/-- Whenever `0 < p.ndLamMin`, `gPlusStar p φ ℓ` lies strictly between `0` and `1`. -/
theorem gPlusStar_mem_Ioo {p : NondimParams} (hmin : 0 < p.ndLamMin) (φ : ℝ → ℝ) (ℓ : ℝ) :
    gPlusStar p φ ℓ ∈ Ioo 0 1 := gPlusStar_def p φ ℓ ▸ gStarAux_mem_Ioo hmin
/-- Whenever `0 < p.ndLamMin`, `gMinusStar p φ ℓ` lies strictly between `0` and `1`. -/
theorem gMinusStar_mem_Ioo {p : NondimParams} (hmin : 0 < p.ndLamMin) (φ : ℝ → ℝ) (ℓ : ℝ) :
    gMinusStar p φ ℓ ∈ Ioo 0 1 := gMinusStar_def p φ ℓ ▸ gStarAux_mem_Ioo hmin
/-- Positivity of `gPlusStar p φ ℓ` when `0 < p.ndLamMin`. -/
theorem gPlusStar_pos {p : NondimParams} (hmin : 0 < p.ndLamMin) (φ : ℝ → ℝ) (ℓ : ℝ) :
    0 < gPlusStar p φ ℓ := (gPlusStar_mem_Ioo hmin φ ℓ).1
/-- Strict upper bound `gPlusStar p φ ℓ < 1` when `0 < p.ndLamMin`. -/
theorem gPlusStar_lt_one {p : NondimParams} (hmin : 0 < p.ndLamMin) (φ : ℝ → ℝ) (ℓ : ℝ) :
    gPlusStar p φ ℓ < 1 := (gPlusStar_mem_Ioo hmin φ ℓ).2
/-- Positivity of `gMinusStar p φ ℓ` when `0 < p.ndLamMin`. -/
theorem gMinusStar_pos {p : NondimParams} (hmin : 0 < p.ndLamMin) (φ : ℝ → ℝ) (ℓ : ℝ) :
    0 < gMinusStar p φ ℓ := (gMinusStar_mem_Ioo hmin φ ℓ).1
/-- Strict upper bound `gMinusStar p φ ℓ < 1` when `0 < p.ndLamMin`. -/
theorem gMinusStar_lt_one {p : NondimParams} (hmin : 0 < p.ndLamMin) (φ : ℝ → ℝ) (ℓ : ℝ) :
    gMinusStar p φ ℓ < 1 := (gMinusStar_mem_Ioo hmin φ ℓ).2

private lemma continuousOn_gStarAux {ndLamMin eta ell0 lam : ℝ} {φ : ℝ → ℝ}
    (hmin : 0 < ndLamMin) (hell0 : 0 < ell0) (hφ : ContinuousOn φ (Ici 0)) :
    ContinuousOn
      (fun ℓ ↦ 1 / (1 + max ndLamMin ((1 + eta * φ (ℓ / ell0)) * lam))) (Ici 0) := by
  have hcomp : ContinuousOn (fun ℓ ↦ φ (ℓ / ell0)) (Ici 0) :=
    hφ.comp (continuous_id.div_const ell0).continuousOn fun _ hℓ ↦ div_nonneg hℓ hell0.le
  have hinner : ContinuousOn (fun ℓ ↦ (1 + eta * φ (ℓ / ell0)) * lam) (Ici 0) :=
    (continuousOn_const.add (continuousOn_const.mul hcomp)).mul continuousOn_const
  have hmax : ContinuousOn (fun ℓ ↦ max ndLamMin ((1 + eta * φ (ℓ / ell0)) * lam)) (Ici 0) :=
    continuous_max.comp_continuousOn (continuousOn_const.prodMk hinner)
  exact continuousOn_const.div (continuousOn_const.add hmax) fun ℓ _ ↦ by
    linarith [le_max_left ndLamMin ((1 + eta * φ (ℓ / ell0)) * lam)]

/-- Continuity of `gPlusStar p φ` on `[0, ∞)` for valid parameters and admissible shape `φ`. -/
theorem continuousOn_gPlusStar {p : NondimParams} {φ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) : ContinuousOn (gPlusStar p φ) (Ici 0) :=
  funext (gPlusStar_def p φ) ▸ continuousOn_gStarAux hp.ndLamMin_pos hp.ell0_pos hφ.continuousOn
/-- Continuity of `gMinusStar p φ` on `[0, ∞)` for valid parameters and admissible shape `φ`. -/
theorem continuousOn_gMinusStar {p : NondimParams} {φ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) : ContinuousOn (gMinusStar p φ) (Ici 0) :=
  funext (gMinusStar_def p φ) ▸ continuousOn_gStarAux hp.ndLamMin_pos hp.ell0_pos hφ.continuousOn

private lemma antitoneOn_gStarAux {ndLamMin eta ell0 lam : ℝ} {φ : ℝ → ℝ}
    (hmin : 0 < ndLamMin) (heta : 0 ≤ eta) (hell0 : 0 < ell0) (hlam : 0 ≤ lam)
    (hφ : MonotoneOn φ (Ici 0)) :
    AntitoneOn
      (fun ℓ ↦ 1 / (1 + max ndLamMin ((1 + eta * φ (ℓ / ell0)) * lam))) (Ici 0) := by
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ h12
  have hφ_le := hφ (div_nonneg hℓ₁ hell0.le) (div_nonneg hℓ₂ hell0.le)
    (div_le_div_of_nonneg_right h12 hell0.le)
  have hmul_le : (1 + eta * φ (ℓ₁ / ell0)) * lam ≤ (1 + eta * φ (ℓ₂ / ell0)) * lam :=
    mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hφ_le heta]) hlam
  have hmax_le := max_le_max_left ndLamMin hmul_le
  have hpos₁ : 0 < 1 + max ndLamMin ((1 + eta * φ (ℓ₁ / ell0)) * lam) := by
    linarith [le_max_left ndLamMin ((1 + eta * φ (ℓ₁ / ell0)) * lam)]
  exact one_div_le_one_div_of_le hpos₁ (by linarith)

/-- Antitonicity of `gPlusStar p φ` on `[0, ∞)` for valid parameters and admissible shape `φ`. -/
theorem antitoneOn_gPlusStar {p : NondimParams} {φ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) : AntitoneOn (gPlusStar p φ) (Ici 0) :=
  funext (gPlusStar_def p φ) ▸ antitoneOn_gStarAux hp.ndLamMin_pos hp.etaPlus_nonneg hp.ell0_pos
    hp.lamPlus_pos.le hφ.monotoneOn
/-- Antitonicity of `gMinusStar p φ` on `[0, ∞)` for valid parameters and admissible shape `φ`. -/
theorem antitoneOn_gMinusStar {p : NondimParams} {φ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) : AntitoneOn (gMinusStar p φ) (Ici 0) :=
  funext (gMinusStar_def p φ) ▸ antitoneOn_gStarAux hp.ndLamMin_pos hp.etaMinus_nonneg hp.ell0_pos
    hp.lamMinus_pos.le hφ.monotoneOn

/-- At `p.ell0 ≠ 0` when `φ 1 = 0`, `gPlusStar` equals `1 / (1 + max p.ndLamMin p.lamPlus)`. -/
theorem gPlusStar_ell0 {p : NondimParams} {φ : ℝ → ℝ} (hell0 : p.ell0 ≠ 0) (hφ1 : φ 1 = 0) :
    gPlusStar p φ p.ell0 = 1 / (1 + max p.ndLamMin p.lamPlus) := by
  rw [gPlusStar_def, div_self hell0, hφ1, mul_zero, add_zero, one_mul]
/-- At `p.ell0 ≠ 0` when `φ 1 = 0`, `gMinusStar` equals `1 / (1 + max p.ndLamMin p.lamMinus)`. -/
theorem gMinusStar_ell0 {p : NondimParams} {φ : ℝ → ℝ} (hell0 : p.ell0 ≠ 0) (hφ1 : φ 1 = 0) :
    gMinusStar p φ p.ell0 = 1 / (1 + max p.ndLamMin p.lamMinus) := by
  rw [gMinusStar_def, div_self hell0, hφ1, mul_zero, add_zero, one_mul]

/-! ### Steady-state balance and decoupled ratio functions -/

/-- Nondimensional steady-state polymerization flux `h₁(ℓ)` along `gPlusStar` and `gMinusStar`. -/
def steadyBalancePlus (p : NondimParams) (φ : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  p.vPlus * (gPlusStar p φ ℓ + gMinusStar p φ ℓ / p.vg) *
    ((p.Tnd - p.N * ℓ) / (p.fHalf + p.Tnd - p.N * ℓ))

/-- Nondimensional steady-state depolymerization flux `h₀(ℓ)` along `gPlusStar`, `gMinusStar`,
and active microtubule proportion `ψ`. -/
def steadyBalanceMinus (p : NondimParams) (φ ψ : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  ((1 - gPlusStar p φ ℓ) + (1 / p.vs) * (1 - gMinusStar p φ ℓ)) * ψ (ℓ / p.ellCrit)

/-- Net nondimensional steady-state length-flux balance `h(ℓ) = h₁(ℓ) - h₀(ℓ)`. -/
def steadyBalance (p : NondimParams) (φ ψ : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  steadyBalancePlus p φ ℓ - steadyBalanceMinus p φ ψ ℓ

/-- Tubulin-dependent steady-state polymerization ratio `H₁(ℓ)`. -/
def steadyRatioPlus (p : NondimParams) (ℓ : ℝ) : ℝ :=
  p.vPlus * ((p.Tnd - p.N * ℓ) / (p.fHalf + p.Tnd - p.N * ℓ))

/-- Catastrophe-dependent steady-state depolymerization ratio `H₀(ℓ)`. -/
def steadyRatioMinus (p : NondimParams) (φ ψ : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  ((1 - gPlusStar p φ ℓ) + (1 / p.vs) * (1 - gMinusStar p φ ℓ)) /
    (gPlusStar p φ ℓ + gMinusStar p φ ℓ / p.vg) * ψ (ℓ / p.ellCrit)

/-- Definitional unfolding of `steadyBalancePlus`. -/
theorem steadyBalancePlus_def (p : NondimParams) (φ : ℝ → ℝ) (ℓ : ℝ) :
    steadyBalancePlus p φ ℓ = p.vPlus * (gPlusStar p φ ℓ + gMinusStar p φ ℓ / p.vg) *
      ((p.Tnd - p.N * ℓ) / (p.fHalf + p.Tnd - p.N * ℓ)) := by rfl
/-- Definitional unfolding of `steadyBalanceMinus`. -/
theorem steadyBalanceMinus_def (p : NondimParams) (φ ψ : ℝ → ℝ) (ℓ : ℝ) :
    steadyBalanceMinus p φ ψ ℓ =
      ((1 - gPlusStar p φ ℓ) + (1 / p.vs) * (1 - gMinusStar p φ ℓ)) * ψ (ℓ / p.ellCrit) := by rfl
/-- Definitional unfolding of `steadyBalance`. -/
theorem steadyBalance_def (p : NondimParams) (φ ψ : ℝ → ℝ) (ℓ : ℝ) :
    steadyBalance p φ ψ ℓ = steadyBalancePlus p φ ℓ - steadyBalanceMinus p φ ψ ℓ := by rfl
/-- Definitional unfolding of `steadyRatioPlus`. -/
theorem steadyRatioPlus_def (p : NondimParams) (ℓ : ℝ) :
    steadyRatioPlus p ℓ = p.vPlus * ((p.Tnd - p.N * ℓ) / (p.fHalf + p.Tnd - p.N * ℓ)) := by rfl
/-- Definitional unfolding of `steadyRatioMinus`. -/
theorem steadyRatioMinus_def (p : NondimParams) (φ ψ : ℝ → ℝ) (ℓ : ℝ) :
    steadyRatioMinus p φ ψ ℓ = ((1 - gPlusStar p φ ℓ) + (1 / p.vs) * (1 - gMinusStar p φ ℓ)) /
      (gPlusStar p φ ℓ + gMinusStar p φ ℓ / p.vg) * ψ (ℓ / p.ellCrit) := by rfl

/-- Positivity of the weighted growth-phase population `gPlusStar + gMinusStar / vg`. -/
theorem gPlusStar_add_div_vg_pos {p : NondimParams} (hp : p.IsValid) (φ : ℝ → ℝ) (ℓ : ℝ) :
    0 < gPlusStar p φ ℓ + gMinusStar p φ ℓ / p.vg :=
  add_pos (gPlusStar_pos hp.ndLamMin_pos φ ℓ)
    (div_pos (gMinusStar_pos hp.ndLamMin_pos φ ℓ) hp.vg_pos)

/-- Positivity of `(1 - gPlusStar) + (1 / vs) * (1 - gMinusStar)`. -/
theorem one_sub_gStar_weight_pos {p : NondimParams} (hp : p.IsValid) (φ : ℝ → ℝ) (ℓ : ℝ) :
    0 < (1 - gPlusStar p φ ℓ) + (1 / p.vs) * (1 - gMinusStar p φ ℓ) :=
  add_pos (sub_pos.mpr (gPlusStar_lt_one hp.ndLamMin_pos φ ℓ))
    (mul_pos (one_div_pos.mpr hp.vs_pos) (sub_pos.mpr (gMinusStar_lt_one hp.ndLamMin_pos φ ℓ)))

/-- Factorization of `steadyBalance` as `(gPlusStar + gMinusStar / vg) * (H₁ - H₀)`. -/
theorem steadyBalance_eq_mul_sub_steadyRatio {p : NondimParams} (hp : p.IsValid)
    (φ ψ : ℝ → ℝ) (ℓ : ℝ) : steadyBalance p φ ψ ℓ =
      (gPlusStar p φ ℓ + gMinusStar p φ ℓ / p.vg) *
        (steadyRatioPlus p ℓ - steadyRatioMinus p φ ψ ℓ) := by
  have h1 : (gPlusStar p φ ℓ + gMinusStar p φ ℓ / p.vg) * steadyRatioPlus p ℓ =
      steadyBalancePlus p φ ℓ := by rw [steadyBalancePlus_def, steadyRatioPlus_def]; ring
  have h2 : (gPlusStar p φ ℓ + gMinusStar p φ ℓ / p.vg) * steadyRatioMinus p φ ψ ℓ =
      steadyBalanceMinus p φ ψ ℓ := by
    rw [steadyBalanceMinus_def, steadyRatioMinus_def, ← mul_assoc,
      mul_div_cancel₀ _ (gPlusStar_add_div_vg_pos hp φ ℓ).ne']
  rw [steadyBalance_def, mul_sub, h1, h2]

/-- `steadyBalance p φ ψ ℓ = 0` iff `steadyRatioPlus p ℓ = steadyRatioMinus p φ ψ ℓ`. -/
theorem steadyBalance_eq_zero_iff_steadyRatio_eq {p : NondimParams} (hp : p.IsValid)
    (φ ψ : ℝ → ℝ) (ℓ : ℝ) :
    steadyBalance p φ ψ ℓ = 0 ↔ steadyRatioPlus p ℓ = steadyRatioMinus p φ ψ ℓ := by
  rw [steadyBalance_eq_mul_sub_steadyRatio hp, mul_eq_zero,
    or_iff_right (gPlusStar_add_div_vg_pos hp φ ℓ).ne', sub_eq_zero]

private lemma balance_fraction_eq_zero_iff {g r : ℝ} (hr : 0 < 1 + r) :
    (1 - g) - g * r = 0 ↔ g = 1 / (1 + r) := by
  rw [show (1 - g) - g * r = 1 - g * (1 + r) by ring, sub_eq_zero, eq_comm, ← eq_div_iff hr.ne']

/-- Coordinate `1` of `nondimVectorField` vanishes iff `x 1 = gPlusStar p φ (x 0)`. -/
theorem nondimVectorField_one_eq_zero_iff {p : NondimParams} (hmin : 0 < p.ndLamMin)
    (φ ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    nondimVectorField p φ ψ x 1 = 0 ↔ x 1 = gPlusStar p φ (x 0) := by
  rw [nondimVectorField_apply_one, gPlusStar_def]
  exact balance_fraction_eq_zero_iff (by
    linarith [le_max_left p.ndLamMin ((1 + p.etaPlus * φ (x 0 / p.ell0)) * p.lamPlus)])

/-- Coordinate `2` of `nondimVectorField` vanishes iff `x 2 = gMinusStar p φ (x 0)`. -/
theorem nondimVectorField_two_eq_zero_iff {p : NondimParams} (hp : p.IsValid)
    (φ ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    nondimVectorField p φ ψ x 2 = 0 ↔ x 2 = gMinusStar p φ (x 0) := by
  rw [nondimVectorField_apply_two, mul_eq_zero,
    or_iff_right (one_div_ne_zero hp.lamSg_pos.ne'), gMinusStar_def]
  exact balance_fraction_eq_zero_iff (by
    linarith [hp.ndLamMin_pos,
      le_max_left p.ndLamMin ((1 + p.etaMinus * φ (x 0 / p.ell0)) * p.lamMinus)])

private lemma vec_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x = 0 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) = stateVec 0 0 0 := by
    simpa using (stateVec_eta 0).symm
  conv_lhs => rw [← stateVec_eta x, h0]
  exact stateVec_inj

/-- Equilibria of `nondimVectorField p φ ψ`: `nondimVectorField p φ ψ x = 0` iff
`x 1 = gPlusStar p φ (x 0)`, `x 2 = gMinusStar p φ (x 0)`, and `steadyBalance p φ ψ (x 0) = 0`. -/
theorem nondimVectorField_eq_zero_iff {p : NondimParams} (hp : p.IsValid)
    (φ ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    nondimVectorField p φ ψ x = 0 ↔ x 1 = gPlusStar p φ (x 0) ∧
      x 2 = gMinusStar p φ (x 0) ∧ steadyBalance p φ ψ (x 0) = 0 := by
  rw [vec_eq_zero_iff, nondimVectorField_one_eq_zero_iff hp.ndLamMin_pos,
    nondimVectorField_two_eq_zero_iff hp]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h1, h2, ?_⟩, fun ⟨h1, h2, hbal⟩ ↦ ⟨?_, h1, h2⟩⟩
  · rw [nondimVectorField_apply_zero, h1, h2, mul_eq_zero,
      or_iff_right hp.deltaSPlus_pos.ne'] at h0
    simpa only [steadyBalance_def, steadyBalancePlus_def, steadyBalanceMinus_def] using h0
  · rw [nondimVectorField_apply_zero, h1, h2]
    simpa only [steadyBalance_def, steadyBalancePlus_def, steadyBalanceMinus_def,
      mul_eq_zero, or_iff_right hp.deltaSPlus_pos.ne'] using hbal

/-! ### Monotonicity, boundary signs, and unique steady state -/

/-- Strict antitonicity of the tubulin-dependent ratio `steadyRatioPlus p` on `[0, Tnd / N]`. -/
theorem strictAntiOn_steadyRatioPlus {p : NondimParams} (hp : p.IsValid) :
    StrictAntiOn (steadyRatioPlus p) (Icc 0 (p.Tnd / p.N)) := by
  intro ℓ₁ _ ℓ₂ hℓ₂ h12
  have hu₂_nonneg : 0 ≤ p.Tnd - p.N * ℓ₂ := sub_nonneg.mpr ((le_div_iff₀' hp.N_cast_pos).mp hℓ₂.2)
  have hu_lt := sub_lt_sub_left (mul_lt_mul_of_pos_left h12 hp.N_cast_pos) p.Tnd
  have hd₂ : 0 < p.fHalf + p.Tnd - p.N * ℓ₂ := by linarith [hp.fHalf_pos]
  have hd₁ : 0 < p.fHalf + p.Tnd - p.N * ℓ₁ := by linarith
  rw [steadyRatioPlus_def, steadyRatioPlus_def]
  refine mul_lt_mul_of_pos_left ((div_lt_div_iff₀ hd₂ hd₁).mpr ?_) hp.vPlus_pos
  have hdiff : (p.Tnd - p.N * ℓ₁) * (p.fHalf + p.Tnd - p.N * ℓ₂) -
      (p.Tnd - p.N * ℓ₂) * (p.fHalf + p.Tnd - p.N * ℓ₁) =
      p.fHalf * ((p.Tnd - p.N * ℓ₁) - (p.Tnd - p.N * ℓ₂)) := by ring
  linarith [mul_pos hp.fHalf_pos (sub_pos.mpr hu_lt)]

/-- Nonnegativity of `steadyRatioPlus p ℓ` on `[0, Tnd / N]` for valid parameters. -/
theorem steadyRatioPlus_nonneg {p : NondimParams} (hp : p.IsValid) {ℓ : ℝ}
    (hℓ : ℓ ∈ Icc 0 (p.Tnd / p.N)) : 0 ≤ steadyRatioPlus p ℓ := by
  have hu : 0 ≤ p.Tnd - p.N * ℓ := sub_nonneg.mpr ((le_div_iff₀' hp.N_cast_pos).mp hℓ.2)
  rw [steadyRatioPlus_def]
  exact mul_nonneg hp.vPlus_pos.le (div_nonneg hu (by linarith [hp.fHalf_pos]))

/-- Strict antitonicity of `steadyBalancePlus p φ` on `[0, Tnd / N]`. -/
theorem strictAntiOn_steadyBalancePlus {p : NondimParams} {φ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) :
    StrictAntiOn (steadyBalancePlus p φ) (Icc 0 (p.Tnd / p.N)) := by
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ h12
  have hA_le := add_le_add (antitoneOn_gPlusStar hp hφ hℓ₁.1 hℓ₂.1 h12.le)
    (div_le_div_of_nonneg_right (antitoneOn_gMinusStar hp hφ hℓ₁.1 hℓ₂.1 h12.le) hp.vg_pos.le)
  have hB_lt := strictAntiOn_steadyRatioPlus hp hℓ₁ hℓ₂ h12
  have hprod := (mul_lt_mul_of_pos_left hB_lt (gPlusStar_add_div_vg_pos hp φ ℓ₂)).trans_le
    (mul_le_mul_of_nonneg_right hA_le ((steadyRatioPlus_nonneg hp hℓ₂).trans hB_lt.le))
  simpa only [steadyBalancePlus_def, steadyRatioPlus_def, mul_assoc,
    mul_left_comm p.vPlus] using hprod

/-- Strict monotonicity of `steadyBalanceMinus p φ ψ` on `[0, ∞)`. -/
theorem strictMonoOn_steadyBalanceMinus {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    StrictMonoOn (steadyBalanceMinus p φ ψ) (Ici 0) := by
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ h12
  have hC_le := add_le_add (sub_le_sub_left (antitoneOn_gPlusStar hp hφ hℓ₁ hℓ₂ h12.le) 1)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (antitoneOn_gMinusStar hp hφ hℓ₁ hℓ₂ h12.le) 1)
      (one_div_nonneg.mpr hp.vs_pos.le))
  have hψ_lt := hψ.strictMonoOn (div_nonneg hℓ₁ hp.ellCrit_pos.le)
    (div_nonneg hℓ₂ hp.ellCrit_pos.le) (div_lt_div_of_pos_right h12 hp.ellCrit_pos)
  rw [steadyBalanceMinus_def, steadyBalanceMinus_def]
  exact (mul_lt_mul_of_pos_left hψ_lt (one_sub_gStar_weight_pos hp φ ℓ₁)).trans_le
    (mul_le_mul_of_nonneg_right hC_le
      ((hψ.nonneg (div_nonneg hℓ₁ hp.ellCrit_pos.le)).trans hψ_lt.le))

/-- Strict monotonicity of `steadyRatioMinus p φ ψ` on `[0, ∞)`. -/
theorem strictMonoOn_steadyRatioMinus {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    StrictMonoOn (steadyRatioMinus p φ ψ) (Ici 0) := by
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ h12
  have hC_le := add_le_add (sub_le_sub_left (antitoneOn_gPlusStar hp hφ hℓ₁ hℓ₂ h12.le) 1)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (antitoneOn_gMinusStar hp hφ hℓ₁ hℓ₂ h12.le) 1)
      (one_div_nonneg.mpr hp.vs_pos.le))
  have hA_le := add_le_add (antitoneOn_gPlusStar hp hφ hℓ₁ hℓ₂ h12.le)
    (div_le_div_of_nonneg_right (antitoneOn_gMinusStar hp hφ hℓ₁ hℓ₂ h12.le) hp.vg_pos.le)
  have hC₁_pos := one_sub_gStar_weight_pos hp φ ℓ₁
  have hQ_pos := div_pos hC₁_pos (gPlusStar_add_div_vg_pos hp φ ℓ₁)
  have hQ_le := div_le_div₀ (hC₁_pos.le.trans hC_le) hC_le
    (gPlusStar_add_div_vg_pos hp φ ℓ₂) hA_le
  have hψ_lt := hψ.strictMonoOn (div_nonneg hℓ₁ hp.ellCrit_pos.le)
    (div_nonneg hℓ₂ hp.ellCrit_pos.le) (div_lt_div_of_pos_right h12 hp.ellCrit_pos)
  rw [steadyRatioMinus_def, steadyRatioMinus_def]
  exact (mul_lt_mul_of_pos_left hψ_lt hQ_pos).trans_le
    (mul_le_mul_of_nonneg_right hQ_le
      ((hψ.nonneg (div_nonneg hℓ₁ hp.ellCrit_pos.le)).trans hψ_lt.le))

/-- Strict antitonicity of `steadyBalance p φ ψ` on `[0, Tnd / N]`. -/
theorem strictAntiOn_steadyBalance {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    StrictAntiOn (steadyBalance p φ ψ) (Icc 0 (p.Tnd / p.N)) :=
  fun _ hℓ₁ _ hℓ₂ h12 ↦ sub_lt_sub (strictAntiOn_steadyBalancePlus hp hφ hℓ₁ hℓ₂ h12)
    (strictMonoOn_steadyBalanceMinus hp hφ hψ hℓ₁.1 hℓ₂.1 h12)

/-- Continuity of `steadyBalance p φ ψ` on `[0, Tnd / N]`. -/
theorem continuousOn_steadyBalance {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    ContinuousOn (steadyBalance p φ ψ) (Icc 0 (p.Tnd / p.N)) := by
  have hgP : ContinuousOn (gPlusStar p φ) (Icc 0 (p.Tnd / p.N)) :=
    (continuousOn_gPlusStar hp hφ).mono Icc_subset_Ici_self
  have hgM : ContinuousOn (gMinusStar p φ) (Icc 0 (p.Tnd / p.N)) :=
    (continuousOn_gMinusStar hp hφ).mono Icc_subset_Ici_self
  have hmm : ContinuousOn
      (fun ℓ : ℝ ↦ (p.Tnd - p.N * ℓ) / (p.fHalf + p.Tnd - p.N * ℓ)) (Icc 0 (p.Tnd / p.N)) :=
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun ℓ hℓ ↦ by
      linarith [hp.fHalf_pos, sub_nonneg.mpr ((le_div_iff₀' hp.N_cast_pos).mp hℓ.2)]
  have hplus : ContinuousOn (steadyBalancePlus p φ) (Icc 0 (p.Tnd / p.N)) :=
    funext (steadyBalancePlus_def p φ) ▸
      (continuousOn_const.mul (hgP.add (hgM.div_const p.vg))).mul hmm
  have hψc : ContinuousOn (fun ℓ : ℝ ↦ ψ (ℓ / p.ellCrit)) (Icc 0 (p.Tnd / p.N)) :=
    hψ.continuousOn.comp (continuous_id.div_const p.ellCrit).continuousOn
      fun _ hℓ ↦ div_nonneg hℓ.1 hp.ellCrit_pos.le
  have hminus : ContinuousOn (steadyBalanceMinus p φ ψ) (Icc 0 (p.Tnd / p.N)) :=
    funext (steadyBalanceMinus_def p φ ψ) ▸ ((continuousOn_const.sub hgP).add
      (continuousOn_const.mul (continuousOn_const.sub hgM))).mul hψc
  exact funext (steadyBalance_def p φ ψ) ▸ hplus.sub hminus

/-- At zero length `ℓ = 0`, `steadyBalanceMinus` vanishes whenever `ψ 0 = 0`. -/
theorem steadyBalanceMinus_zero {p : NondimParams} {ψ : ℝ → ℝ}
    (hψ : IsActiveMTProp ψ) (φ : ℝ → ℝ) : steadyBalanceMinus p φ ψ 0 = 0 := by
  rw [steadyBalanceMinus_def, zero_div, hψ.eval_zero, mul_zero]
/-- At the maximal length `ℓ = p.Tnd / p.N` (when `p.N ≠ 0`), `steadyRatioPlus` vanishes. -/
@[simp, grind =] theorem steadyRatioPlus_top {p : NondimParams} (hN : p.N ≠ 0) :
    steadyRatioPlus p (p.Tnd / p.N) = 0 := by
  rw [steadyRatioPlus_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN), sub_self, zero_div,
    mul_zero]
/-- At the maximal length `ℓ = p.Tnd / p.N` (when `p.N ≠ 0`), `steadyBalancePlus` vanishes. -/
@[simp, grind =] theorem steadyBalancePlus_top {p : NondimParams} (hN : p.N ≠ 0) (φ : ℝ → ℝ) :
    steadyBalancePlus p φ (p.Tnd / p.N) = 0 := by
  rw [steadyBalancePlus_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN), sub_self, zero_div,
    mul_zero]

/-- At `ℓ = 0`, the net steady-state balance `steadyBalance p φ ψ 0` is strictly positive. -/
theorem steadyBalance_zero_pos {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hψ : IsActiveMTProp ψ) : 0 < steadyBalance p φ ψ 0 := by
  rw [steadyBalance_def, steadyBalanceMinus_zero hψ, sub_zero, steadyBalancePlus_def,
    mul_zero, sub_zero, sub_zero]
  exact mul_pos (mul_pos hp.vPlus_pos (gPlusStar_add_div_vg_pos hp φ 0))
    (div_pos hp.Tnd_pos (add_pos hp.fHalf_pos hp.Tnd_pos))
/-- At `ℓ = p.Tnd / p.N`, `steadyBalance p φ ψ (p.Tnd / p.N)` is strictly negative. -/
theorem steadyBalance_top_neg {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hψ : IsActiveMTProp ψ) : steadyBalance p φ ψ (p.Tnd / p.N) < 0 := by
  rw [steadyBalance_def, steadyBalancePlus_top hp.N_ne_zero, zero_sub, neg_lt_zero,
    steadyBalanceMinus_def]
  exact mul_pos (one_sub_gStar_weight_pos hp φ (p.Tnd / p.N))
    (hψ.pos (div_pos hp.Tnd_div_N_pos hp.ellCrit_pos))

/-- Existence and uniqueness of `ℓStar ∈ (0, Tnd / N)` solving `steadyBalance p φ ψ ℓStar = 0`. -/
theorem existsUnique_steadyStateLength {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    ∃! ℓStar, ℓStar ∈ Ioo 0 (p.Tnd / p.N) ∧ steadyBalance p φ ψ ℓStar = 0 := by
  have h0 := steadyBalance_zero_pos hp (φ := φ) hψ
  have htop := steadyBalance_top_neg hp (φ := φ) hψ
  rcases intermediate_value_Icc' hp.Tnd_div_N_pos.le (continuousOn_steadyBalance hp hφ hψ)
    ⟨htop.le, h0.le⟩ with ⟨ℓStar, hℓ_Icc, hbal⟩
  have hne0 : ℓStar ≠ 0 := fun h ↦ h0.ne' (h ▸ hbal)
  have hnetop : ℓStar ≠ p.Tnd / p.N := fun h ↦ htop.ne (h ▸ hbal)
  refine ⟨ℓStar, ⟨⟨lt_of_le_of_ne hℓ_Icc.1 hne0.symm, lt_of_le_of_ne hℓ_Icc.2 hnetop⟩, hbal⟩,
    fun y ⟨hy_Ioo, hy_bal⟩ ↦ (strictAntiOn_steadyBalance hp hφ hψ).injOn
      (Ioo_subset_Icc_self hy_Ioo) hℓ_Icc (hy_bal.trans hbal.symm)⟩

/-- Steady-state nondimensional microtubule length `ℓ_*`, defined as the root of
`steadyBalance p φ ψ` in `(0, Tnd / N)` when one exists (and `0` otherwise). -/
def steadyStateLength (p : NondimParams) (φ ψ : ℝ → ℝ) : ℝ :=
  @dite ℝ (∃ ℓ ∈ Ioo 0 (p.Tnd / p.N), steadyBalance p φ ψ ℓ = 0)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Steady-state vector `(ℓ_*, g^+_*(ℓ_*), g^-_*(ℓ_*))` in `EuclideanSpace ℝ (Fin 3)`. -/
def steadyStateVec (p : NondimParams) (φ ψ : ℝ → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  stateVec (steadyStateLength p φ ψ) (gPlusStar p φ (steadyStateLength p φ ψ))
    (gMinusStar p φ (steadyStateLength p φ ψ))

/-- Definitional unfolding of `steadyStateLength`. -/
theorem steadyStateLength_def (p : NondimParams) (φ ψ : ℝ → ℝ) :
    steadyStateLength p φ ψ = @dite ℝ (∃ ℓ ∈ Ioo 0 (p.Tnd / p.N), steadyBalance p φ ψ ℓ = 0)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl
/-- Definitional unfolding of `steadyStateVec`. -/
theorem steadyStateVec_def (p : NondimParams) (φ ψ : ℝ → ℝ) :
    steadyStateVec p φ ψ = stateVec (steadyStateLength p φ ψ)
      (gPlusStar p φ (steadyStateLength p φ ψ))
      (gMinusStar p φ (steadyStateLength p φ ψ)) := by rfl
/-- Zeroth coordinate (`ℓ_*`) of `steadyStateVec`. -/
@[simp, grind =] theorem steadyStateVec_apply_zero (p : NondimParams) (φ ψ : ℝ → ℝ) :
    steadyStateVec p φ ψ 0 = steadyStateLength p φ ψ := by
  rw [steadyStateVec_def, stateVec_apply_zero]
/-- First coordinate (`g^+_*(ℓ_*)`) of `steadyStateVec`. -/
@[simp, grind =] theorem steadyStateVec_apply_one (p : NondimParams) (φ ψ : ℝ → ℝ) :
    steadyStateVec p φ ψ 1 = gPlusStar p φ (steadyStateLength p φ ψ) := by
  rw [steadyStateVec_def, stateVec_apply_one]
/-- Second coordinate (`g^-_*(ℓ_*)`) of `steadyStateVec`. -/
@[simp, grind =] theorem steadyStateVec_apply_two (p : NondimParams) (φ ψ : ℝ → ℝ) :
    steadyStateVec p φ ψ 2 = gMinusStar p φ (steadyStateLength p φ ψ) := by
  rw [steadyStateVec_def, stateVec_apply_two]

private lemma steadyStateLength_spec {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    steadyStateLength p φ ψ ∈ Ioo 0 (p.Tnd / p.N) ∧
      steadyBalance p φ ψ (steadyStateLength p φ ψ) = 0 := by
  classical
  obtain ⟨ℓ, hℓ, -⟩ := existsUnique_steadyStateLength hp hφ hψ
  have hex : ∃ ℓ' ∈ Ioo 0 (p.Tnd / p.N), steadyBalance p φ ψ ℓ' = 0 := ⟨ℓ, hℓ.1, hℓ.2⟩
  have heq : steadyStateLength p φ ψ = hex.choose := by
    simp only [steadyStateLength_def, hex, ↓reduceDIte]
  exact heq ▸ hex.choose_spec

/-- `steadyStateLength p φ ψ` lies strictly in `(0, Tnd / N)`. -/
theorem steadyStateLength_mem_Ioo {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    steadyStateLength p φ ψ ∈ Ioo 0 (p.Tnd / p.N) := (steadyStateLength_spec hp hφ hψ).1
/-- Strict positivity of `steadyStateLength p φ ψ`. -/
theorem steadyStateLength_pos {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    0 < steadyStateLength p φ ψ := (steadyStateLength_mem_Ioo hp hφ hψ).1
/-- Strict upper bound `steadyStateLength p φ ψ < p.Tnd / p.N`. -/
theorem steadyStateLength_lt_top {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    steadyStateLength p φ ψ < p.Tnd / p.N := (steadyStateLength_mem_Ioo hp hφ hψ).2
/-- `steadyStateLength p φ ψ` solves `steadyBalance p φ ψ (steadyStateLength p φ ψ) = 0`. -/
theorem steadyBalance_steadyStateLength {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    steadyBalance p φ ψ (steadyStateLength p φ ψ) = 0 := (steadyStateLength_spec hp hφ hψ).2
/-- At `steadyStateLength p φ ψ`, `steadyRatioPlus` and `steadyRatioMinus` coincide. -/
theorem steadyRatio_steadyStateLength {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    steadyRatioPlus p (steadyStateLength p φ ψ) =
      steadyRatioMinus p φ ψ (steadyStateLength p φ ψ) :=
  (steadyBalance_eq_zero_iff_steadyRatio_eq hp φ ψ _).mp
    (steadyBalance_steadyStateLength hp hφ hψ)

/-- Any `ℓ ∈ [0, Tnd / N]` with `steadyBalance p φ ψ ℓ = 0` equals `steadyStateLength p φ ψ`. -/
theorem eq_steadyStateLength_of_steadyBalance_eq_zero {p : NondimParams} {φ ψ : ℝ → ℝ} {ℓ : ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ)
    (hℓ : ℓ ∈ Icc 0 (p.Tnd / p.N)) (hbal : steadyBalance p φ ψ ℓ = 0) :
    ℓ = steadyStateLength p φ ψ :=
  (strictAntiOn_steadyBalance hp hφ hψ).injOn hℓ
    (Ioo_subset_Icc_self (steadyStateLength_mem_Ioo hp hφ hψ))
    (hbal.trans (steadyBalance_steadyStateLength hp hφ hψ).symm)

/-- Equivalence characterizing `steadyStateLength p φ ψ` on `(0, Tnd / N)`. -/
theorem steadyStateLength_eq_iff {p : NondimParams} {φ ψ : ℝ → ℝ} {ℓ : ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    steadyStateLength p φ ψ = ℓ ↔
      ℓ ∈ Ioo 0 (p.Tnd / p.N) ∧ steadyBalance p φ ψ ℓ = 0 :=
  ⟨fun h ↦ h ▸ ⟨steadyStateLength_mem_Ioo hp hφ hψ, steadyBalance_steadyStateLength hp hφ hψ⟩,
    fun ⟨hℓ, hbal⟩ ↦
      (eq_steadyStateLength_of_steadyBalance_eq_zero hp hφ hψ (Ioo_subset_Icc_self hℓ) hbal).symm⟩

/-- `steadyStateVec p φ ψ` belongs to the open phase-space domain `odeDomain p`. -/
theorem steadyStateVec_mem_odeDomain {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    steadyStateVec p φ ψ ∈ odeDomain p := by
  rw [mem_odeDomain_iff, steadyStateVec_apply_zero, steadyStateVec_apply_one,
    steadyStateVec_apply_two]
  exact ⟨steadyStateLength_mem_Ioo hp hφ hψ,
    gPlusStar_mem_Ioo hp.ndLamMin_pos φ (steadyStateLength p φ ψ),
    gMinusStar_mem_Ioo hp.ndLamMin_pos φ (steadyStateLength p φ ψ)⟩

/-- `steadyStateVec p φ ψ` is an equilibrium of `nondimVectorField p φ ψ`. -/
theorem nondimVectorField_steadyStateVec {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    nondimVectorField p φ ψ (steadyStateVec p φ ψ) = 0 := by
  rw [nondimVectorField_eq_zero_iff hp, steadyStateVec_apply_zero, steadyStateVec_apply_one,
    steadyStateVec_apply_two]
  exact ⟨rfl, rfl, steadyBalance_steadyStateLength hp hφ hψ⟩

/-- Every equilibrium of `nondimVectorField p φ ψ` in `odeDomainClosure p` equals
`steadyStateVec p φ ψ`. -/
theorem eq_steadyStateVec_of_nondimVectorField_eq_zero {p : NondimParams} {φ ψ : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hp : p.IsValid) (hφ : IsCatastropheShape φ)
    (hψ : IsActiveMTProp ψ) (hx : x ∈ odeDomainClosure p)
    (hzero : nondimVectorField p φ ψ x = 0) : x = steadyStateVec p φ ψ := by
  rcases (nondimVectorField_eq_zero_iff hp φ ψ x).mp hzero with ⟨hx1, hx2, hbal⟩
  have hx0 := eq_steadyStateLength_of_steadyBalance_eq_zero hp hφ hψ
    (mem_odeDomainClosure_iff.mp hx).1 hbal
  rw [← stateVec_eta x, steadyStateVec_def, stateVec_inj]
  exact ⟨hx0, hx0 ▸ hx1, hx0 ▸ hx2⟩

/-- Existence and uniqueness of a steady-state solution `xStar ∈ odeDomain p` satisfying
`nondimVectorField p φ ψ xStar = 0`. -/
theorem existsUnique_steadyState_odeDomain {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    ∃! xStar, xStar ∈ odeDomain p ∧ nondimVectorField p φ ψ xStar = 0 :=
  ⟨steadyStateVec p φ ψ,
    ⟨steadyStateVec_mem_odeDomain hp hφ hψ, nondimVectorField_steadyStateVec hp hφ hψ⟩,
    fun _ ⟨hy_dom, hy_zero⟩ ↦ eq_steadyStateVec_of_nondimVectorField_eq_zero hp hφ hψ
      (odeDomain_subset_odeDomainClosure p hy_dom) hy_zero⟩

/-! ### Comparative statics under tubulin and catastrophe-slope perturbations -/

/-- Increasing nondimensional total tubulin `Tnd` preserves `NondimParams.IsValid`. -/
theorem isValid_with_Tnd {p : NondimParams} (hp : p.IsValid) {Tnd₂ : ℝ} (hT : p.Tnd ≤ Tnd₂) :
    { p with Tnd := Tnd₂ }.IsValid := by
  rw [NondimParams.isValid_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1.trans_le hT, hp.2.2.2⟩
/-- Updating `etaPlus` and `etaMinus` to nonnegative values preserves `NondimParams.IsValid`. -/
theorem isValid_with_eta {p : NondimParams} (hp : p.IsValid) {ηP ηM : ℝ}
    (hηP : 0 ≤ ηP) (hηM : 0 ≤ ηM) : { p with etaPlus := ηP, etaMinus := ηM }.IsValid := by
  rw [NondimParams.isValid_iff] at hp ⊢
  exact ⟨hηP, hηM, hp.2.2⟩

/-- Increasing `p.Tnd` to `Tnd₂` strictly increases `steadyRatioPlus` on `[0, p.Tnd / p.N)`. -/
theorem steadyRatioPlus_lt_of_Tnd_lt {p : NondimParams} (hp : p.IsValid) {Tnd₂ ℓ : ℝ}
    (hT : p.Tnd < Tnd₂) (hℓ : ℓ ∈ Ico 0 (p.Tnd / p.N)) :
    steadyRatioPlus p ℓ < steadyRatioPlus { p with Tnd := Tnd₂ } ℓ := by
  have hu₁ : 0 < p.Tnd - p.N * ℓ := sub_pos.mpr ((lt_div_iff₀' hp.N_cast_pos).mp hℓ.2)
  have hd₁ : 0 < p.fHalf + p.Tnd - p.N * ℓ := by linarith [hp.fHalf_pos]
  have hd₂ : 0 < p.fHalf + Tnd₂ - p.N * ℓ := by linarith
  rw [steadyRatioPlus_def, steadyRatioPlus_def]
  refine mul_lt_mul_of_pos_left ((div_lt_div_iff₀ hd₁ hd₂).mpr ?_) hp.vPlus_pos
  have hdiff : (Tnd₂ - p.N * ℓ) * (p.fHalf + p.Tnd - p.N * ℓ) -
      (p.Tnd - p.N * ℓ) * (p.fHalf + Tnd₂ - p.N * ℓ) = p.fHalf * (Tnd₂ - p.Tnd) := by ring
  linarith [mul_pos hp.fHalf_pos (sub_pos.mpr hT)]

/-- Increasing `p.Tnd` to `Tnd₂` strictly increases `steadyStateLength`. -/
theorem steadyStateLength_lt_of_Tnd_lt {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) {Tnd₂ : ℝ}
    (hT : p.Tnd < Tnd₂) :
    steadyStateLength p φ ψ < steadyStateLength { p with Tnd := Tnd₂ } φ ψ := by
  let p₂ : NondimParams := { p with Tnd := Tnd₂ }
  have hp₂ : p₂.IsValid := isValid_with_Tnd hp hT.le
  let ℓ₁ := steadyStateLength p φ ψ
  let ℓ₂ := steadyStateLength p₂ φ ψ
  have hℓ₁ := steadyStateLength_mem_Ioo hp hφ hψ
  have hℓ₂ := steadyStateLength_mem_Ioo hp₂ hφ hψ
  have hℓ₁_p₂ : ℓ₁ ∈ Icc 0 (p₂.Tnd / p₂.N) :=
    ⟨hℓ₁.1.le, (hℓ₁.2.trans (div_lt_div_of_pos_right hT hp.N_cast_pos)).le⟩
  have hrat_lt : steadyRatioMinus p₂ φ ψ ℓ₁ < steadyRatioPlus p₂ ℓ₁ :=
    (steadyRatio_steadyStateLength hp hφ hψ).symm.trans_lt
      (steadyRatioPlus_lt_of_Tnd_lt hp hT ⟨hℓ₁.1.le, hℓ₁.2⟩)
  have hbal_pos : 0 < steadyBalance p₂ φ ψ ℓ₁ := by
    rw [steadyBalance_eq_mul_sub_steadyRatio hp₂]
    exact mul_pos (gPlusStar_add_div_vg_pos hp₂ φ ℓ₁) (sub_pos.mpr hrat_lt)
  have hbal_lt : steadyBalance p₂ φ ψ ℓ₂ < steadyBalance p₂ φ ψ ℓ₁ := by
    simpa only [ℓ₂, steadyBalance_steadyStateLength hp₂ hφ hψ] using hbal_pos
  by_contra! hle
  exact not_le_of_gt hbal_lt
    ((strictAntiOn_steadyBalance hp₂ hφ hψ).antitoneOn (Ioo_subset_Icc_self hℓ₂) hℓ₁_p₂ hle)

/-- At `p.ell0` when `φ 1 = 0`, `steadyRatioMinus p φ ψ p.ell0` depends on `p` only through
`ndLamMin`, `lamPlus`, `lamMinus`, `vg`, `vs`, `ell0`, and `ellCrit` (independent of `etaPlus`,
`etaMinus`, and `Tnd`). -/
theorem steadyRatioMinus_ell0 {p : NondimParams} {φ : ℝ → ℝ} (hp : p.IsValid)
    (hφ1 : φ 1 = 0) (ψ : ℝ → ℝ) : steadyRatioMinus p φ ψ p.ell0 =
      ((1 - 1 / (1 + max p.ndLamMin p.lamPlus)) +
          (1 / p.vs) * (1 - 1 / (1 + max p.ndLamMin p.lamMinus))) /
        (1 / (1 + max p.ndLamMin p.lamPlus) +
          (1 / (1 + max p.ndLamMin p.lamMinus)) / p.vg) * ψ (p.ell0 / p.ellCrit) := by
  rw [steadyRatioMinus_def, gPlusStar_ell0 hp.ell0_pos.ne' hφ1,
    gMinusStar_ell0 hp.ell0_pos.ne' hφ1]

/-- Perturbing `etaPlus`, `etaMinus`, and `Tnd` leaves `steadyRatioMinus` at `p.ell0` invariant
whenever `φ 1 = 0`. -/
theorem steadyRatioMinus_ell0_with_eta_Tnd {p : NondimParams} {φ : ℝ → ℝ} (hp : p.IsValid)
    (hφ1 : φ 1 = 0) (ψ : ℝ → ℝ) (ηP ηM Tnd₂ : ℝ) :
    steadyRatioMinus { p with etaPlus := ηP, etaMinus := ηM, Tnd := Tnd₂ } φ ψ p.ell0 =
      steadyRatioMinus p φ ψ p.ell0 := by
  rw [steadyRatioMinus_def, steadyRatioMinus_def,
    gPlusStar_ell0 hp.ell0_pos.ne' hφ1, gMinusStar_ell0 hp.ell0_pos.ne' hφ1,
    show ({ p with etaPlus := ηP, etaMinus := ηM, Tnd := Tnd₂ } : NondimParams).ell0 = p.ell0
      from rfl,
    gPlusStar_ell0 (p := { p with etaPlus := ηP, etaMinus := ηM, Tnd := Tnd₂ })
      hp.ell0_pos.ne' hφ1,
    gMinusStar_ell0 (p := { p with etaPlus := ηP, etaMinus := ηM, Tnd := Tnd₂ })
      hp.ell0_pos.ne' hφ1]

/-- If `steadyStateLength p φ ψ = p.ell0`, varying `etaPlus` and `etaMinus` over nonnegative
values preserves the steady-state length `p.ell0`. -/
theorem steadyStateLength_with_eta_eq_ell0 {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ)
    (hss : steadyStateLength p φ ψ = p.ell0) {ηP ηM : ℝ} (hηP : 0 ≤ ηP) (hηM : 0 ≤ ηM) :
    steadyStateLength { p with etaPlus := ηP, etaMinus := ηM } φ ψ = p.ell0 := by
  let p' : NondimParams := { p with etaPlus := ηP, etaMinus := ηM }
  have hp' : p'.IsValid := isValid_with_eta hp hηP hηM
  have hell0_mem : p.ell0 ∈ Icc 0 (p'.Tnd / p'.N) := ⟨hp.ell0_pos.le, hp.ell0_lt_Tnd_div_N.le⟩
  have hrat_p : steadyRatioPlus p p.ell0 = steadyRatioMinus p φ ψ p.ell0 := by
    simpa only [hss] using steadyRatio_steadyStateLength hp hφ hψ
  have hrat_p' : steadyRatioPlus p' p.ell0 = steadyRatioMinus p' φ ψ p.ell0 :=
    hrat_p.trans (steadyRatioMinus_ell0_with_eta_Tnd hp hφ.eval_one ψ ηP ηM p.Tnd).symm
  exact (eq_steadyStateLength_of_steadyBalance_eq_zero hp' hφ hψ hell0_mem
    ((steadyBalance_eq_zero_iff_steadyRatio_eq hp' φ ψ p.ell0).mpr hrat_p')).symm

end Papers.arxiv_2310_13666
