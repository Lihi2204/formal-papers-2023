module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga,
   Josep Sardanyés, Daniel Pérez-Palau, "Dispersal-enhanced resilience in two-patch
   metapopulations: origin's instability type matters", arXiv:2308.01364 (v1),
   https://arxiv.org/abs/2308.01364, DOI: https://doi.org/10.1007/s12064-023-00411-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01364.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Equilibrium Ellipse and Coexistence Curve Regularity (`arXiv:2308.01364v1`, Section 4)

This module formalizes the equilibrium ellipse geometry, continuity, `C^∞` smoothness,
explicit derivative formulas, and perfect-mixing limit `D → +∞` of the coexistence equilibrium
curve `P₃(D)` and total metapopulation `Ω(D) = x̄₁(D) + x̄₂(D)` from Section 4 (`lem:rh`,
`lem:equieli`, `lem:eliequi`, `rmk:lc`) of Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga, Josep
Sardanyés, and Daniel Pérez-Palau, *Optimal dispersal and diffusion-enhanced robustness in
two-patch metapopulations: origin's saddle-source nature matters* (`arXiv:2308.01364v1`). All
results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_01364.onEquilibriumEllipse_of_mem_equilibriumSet`,
  `ellipse_dispersal_identity`, `mem_equilibriumSet_ellipseDispersal`,
  `eq_ellipseDispersal_of_mem_equilibriumSet`, `coexistenceEq_of_k_eq_one`: every equilibrium
  lies on the ellipse centered at `(1/2, k/2)`, every off-diagonal ellipse point is an equilibrium
  for `ellipseDispersal p`, and `k = 1` fixes `(1, 1)` for all `D ≥ 0`.
- `Papers.arxiv_2308_01364.coexistenceEq_lt_of_one_lt_k`, `coexistenceEq_lt_of_k_lt_one`,
  `coexistenceEq_mem_Icc`, `coexistenceJacDet`, `coexistenceJacDet_pos`: strict coordinate
  ordering and uniform enclosure of `P₃(D)` in `[min 1 k, max 1 k]²`, plus positivity of `-J(P₃)`.
- `Papers.arxiv_2308_01364.continuousOn_coexistenceEq`, `continuousOn_totalPop`,
  `hasDerivWithinAt_coexistenceEq`, `hasDerivWithinAt_totalPop`, `hasDerivAt_totalPop`,
  `deriv_totalPop`, `hasDerivWithinAt_totalPop_zero`, `derivWithin_totalPop_zero`,
  `contDiffAt_coexistenceEq`, `contDiffAt_totalPop`: continuity on `[0, ∞)`, `C^∞` smoothness on
  `(0, ∞)` via the implicit function theorem, the derivative `(1/r - 1)(1 - k)` at `D = 0`, and
  explicit positive-dispersal derivative formulas.
- `Papers.arxiv_2308_01364.tendsto_coexistenceEq_atTop`, `tendsto_totalPop_atTop`,
  `limitTotalPop_eq_arditi`, `one_add_lt_limitTotalPop_iff`: perfect-mixing limit `D → +∞` and
  Arditi et al. (2015) decomposition.

## Source correspondence

- `lem:rh`, `rmk:lc` (`def_arXive.tex:728-741`): `hasDerivWithinAt_totalPop_zero`,
  `derivWithin_totalPop_zero`, `tendsto_coexistenceEq_atTop`, `tendsto_totalPop_atTop`,
  `limitTotalPop_eq_arditi`, `one_add_lt_limitTotalPop_iff`
- `lem:equieli`, `eq:eli` (`def_arXive.tex:753-775`): `eqSemiAxisSqA_pos`, `eqSemiAxisSqB_pos`,
  `onEquilibriumEllipse_iff_sum_eq_zero`, `onEquilibriumEllipse_of_mem_equilibriumSet`
- `lem:eliequi`, `eq:D2BE` (`def_arXive.tex:779-814`): `eqSemiAxisSqA_div_eqSemiAxisSqB`,
  `ellipse_dispersal_identity`, `mem_equilibriumSet_ellipseDispersal`,
  `onEquilibriumEllipse_originEq`, `coexistenceEq_of_k_eq_one`

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2308_01364

/-! ### 1. Equilibrium Ellipse Geometry -/

/-- Squared horizontal semi-axis `a = (1 + r k) / 4` is strictly positive for `r, k > 0`. -/
theorem eqSemiAxisSqA_pos {r k : ℝ} (hr : 0 < r) (hk : 0 < k) : 0 < eqSemiAxisSqA r k := by
  rw [eqSemiAxisSqA_def]; positivity

/-- Squared vertical semi-axis `b = (k² + k / r) / 4` is strictly positive for `r, k > 0`. -/
theorem eqSemiAxisSqB_pos {r k : ℝ} (hr : 0 < r) (hk : 0 < k) : 0 < eqSemiAxisSqB r k := by
  rw [eqSemiAxisSqB_def]; positivity

/-- Ratio `a / b = r / k` of the squared semi-axes of the equilibrium ellipse. -/
theorem eqSemiAxisSqA_div_eqSemiAxisSqB {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    eqSemiAxisSqA r k / eqSemiAxisSqB r k = r / k := by
  have hb : eqSemiAxisSqB r k ≠ 0 := (eqSemiAxisSqB_pos hr hk).ne'
  rw [eqSemiAxisSqB_def] at hb
  rw [eqSemiAxisSqA_def, eqSemiAxisSqB_def]
  field_simp [hr.ne', hk.ne', hb]
  ring

/-- Sum `a + b` of the squared semi-axes expressed in terms of `r` and `k`. -/
theorem eqSemiAxisSqA_add_eqSemiAxisSqB {r : ℝ} (hr : 0 < r) (k : ℝ) :
    eqSemiAxisSqA r k + eqSemiAxisSqB r k = (1 + (r ^ 2 + 1) / r * k + k ^ 2) / 4 := by
  rw [eqSemiAxisSqA_def, eqSemiAxisSqB_def]
  field_simp [hr.ne']
  ring

/-- Completing the square equates the equilibrium ellipse equation to vanishing of the sum of
the two patch reaction terms `x₁ (1 - x₁) + r x₂ (1 - x₂ / k) = 0`. -/
theorem onEquilibriumEllipse_iff_sum_eq_zero {r k : ℝ} (hr : 0 < r) (hk : 0 < k) {p : ℝ × ℝ} :
    onEquilibriumEllipse r k p ↔ p.1 * (1 - p.1) + r * p.2 * (1 - p.2 / k) = 0 := by
  have ha : 0 < eqSemiAxisSqA r k := eqSemiAxisSqA_pos hr hk
  have hb : 0 < eqSemiAxisSqB r k := eqSemiAxisSqB_pos hr hk
  rw [onEquilibriumEllipse_iff]
  have hid : (p.1 - 1 / 2) ^ 2 / eqSemiAxisSqA r k + (p.2 - k / 2) ^ 2 / eqSemiAxisSqB r k - 1 =
      -(p.1 * (1 - p.1) + r * p.2 * (1 - p.2 / k)) / eqSemiAxisSqA r k := by
    have ha' := ha.ne'; have hb' := hb.ne'
    rw [eqSemiAxisSqA_def] at ha'
    rw [eqSemiAxisSqB_def] at hb'
    rw [eqSemiAxisSqA_def, eqSemiAxisSqB_def]
    field_simp [hr.ne', hk.ne', ha', hb']
    ring
  constructor <;> intro h
  · have h0 : -(p.1 * (1 - p.1) + r * p.2 * (1 - p.2 / k)) / eqSemiAxisSqA r k = 0 := by
      linarith [hid]
    rw [div_eq_zero_iff] at h0
    linarith [h0.resolve_right ha.ne']
  · linarith [hid, show -(p.1 * (1 - p.1) + r * p.2 * (1 - p.2 / k)) / eqSemiAxisSqA r k = 0
      by rw [h, neg_zero, zero_div]]

/-- Every equilibrium of `metapopField r k D` lies on the equilibrium ellipse `eq:eli`. -/
theorem onEquilibriumEllipse_of_mem_equilibriumSet {r k D : ℝ} {p : ℝ × ℝ}
    (hr : 0 < r) (hk : 0 < k) (hp : p ∈ equilibriumSet r k D) :
    onEquilibriumEllipse r k p := by
  rw [mem_equilibriumSet_iff] at hp
  have h1 := congr_arg Prod.fst hp
  have h2 := congr_arg Prod.snd hp
  simp only [metapopField_fst, metapopField_snd] at h1 h2
  rw [onEquilibriumEllipse_iff_sum_eq_zero hr hk]
  linarith

/-- Un-divided numerator identity `x₁² - x₁ = -((r / k) x₂² - r x₂)` on the equilibrium
ellipse. -/
theorem ellipse_numerator_identity {r k : ℝ} {p : ℝ × ℝ}
    (hr : 0 < r) (hk : 0 < k) (hp : onEquilibriumEllipse r k p) :
    p.1 ^ 2 - p.1 = -((r / k) * p.2 ^ 2 - r * p.2) := by
  have hsum := (onEquilibriumEllipse_iff_sum_eq_zero hr hk).mp hp
  have hrew : r * p.2 * (1 - p.2 / k) = r * p.2 - (r / k) * p.2 ^ 2 := by
    field_simp [hk.ne']
  linarith

/-- Divided dispersal identity `(x₁² - x₁) / (x₂ - x₁) = ((r / k) x₂² - r x₂) / (x₁ - x₂)` at
any off-diagonal point of the equilibrium ellipse. -/
theorem ellipse_dispersal_identity {r k : ℝ} {p : ℝ × ℝ}
    (hr : 0 < r) (hk : 0 < k) (hp : onEquilibriumEllipse r k p) (hne : p.1 ≠ p.2) :
    (p.1 ^ 2 - p.1) / (p.2 - p.1) = ((r / k) * p.2 ^ 2 - r * p.2) / (p.1 - p.2) := by
  rw [div_eq_div_iff (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr hne)]
  have hnum := ellipse_numerator_identity hr hk hp
  linear_combination (p.1 - p.2) * hnum

/-- Every off-diagonal point `p` (`p.1 ≠ p.2`) on the equilibrium ellipse is an equilibrium of
`metapopField r k (ellipseDispersal p)`. -/
theorem mem_equilibriumSet_ellipseDispersal {r k : ℝ} {p : ℝ × ℝ}
    (hr : 0 < r) (hk : 0 < k) (hp : onEquilibriumEllipse r k p) (hne : p.1 ≠ p.2) :
    p ∈ equilibriumSet r k (ellipseDispersal p) := by
  rw [mem_equilibriumSet_iff]
  ext
  · simp only [metapopField_fst, ellipseDispersal_apply]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
    ring
  · simp only [metapopField_snd, ellipseDispersal_apply]
    rw [ellipse_dispersal_identity hr hk hp hne, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
    field_simp [hk.ne']
    ring

/-- Any off-diagonal equilibrium `p ∈ equilibriumSet r k D` uniquely determines `D` via
`D = ellipseDispersal p`. -/
theorem eq_ellipseDispersal_of_mem_equilibriumSet {r k D : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ equilibriumSet r k D) (hne : p.1 ≠ p.2) :
    D = ellipseDispersal p := by
  have h1 := congr_arg Prod.fst (mem_equilibriumSet_iff.mp hp)
  simp only [metapopField_fst] at h1
  rw [ellipseDispersal_apply, eq_div_iff (sub_ne_zero.mpr hne.symm)]
  linarith

/-- The extinction equilibrium `originEq = (0, 0)` lies on the equilibrium ellipse and belongs
to `equilibriumSet r k D` for every `D`, with equal coordinates `0 = 0`. -/
theorem onEquilibriumEllipse_originEq {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    onEquilibriumEllipse r k originEq ∧
      ∀ D : ℝ, originEq ∈ equilibriumSet r k D ∧ originEq.1 = originEq.2 :=
  ⟨onEquilibriumEllipse_of_mem_equilibriumSet hr hk (originEq_mem_equilibriumSet r k 0),
   fun D ↦ ⟨originEq_mem_equilibriumSet r k D, by rw [originEq_fst, originEq_snd]⟩⟩

/-- When `k = 1`, `(1, 1)` is the unique coexistence equilibrium for every `r > 0` and `D ≥ 0`,
demonstrating `D`-independence along the diagonal `x₁ = x₂` (including `r = 1, k = 1`). -/
theorem coexistenceEq_of_k_eq_one {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) :
    (1, 1) ∈ coexistenceSet r 1 D ∧ coexistenceEq r 1 D = (1, 1) := by
  have hmem : (1, 1) ∈ coexistenceSet r 1 D := by
    rw [mem_coexistenceSet_iff]
    refine ⟨Prod.ext ?_ ?_, zero_lt_one, zero_lt_one⟩ <;>
      simp [metapopField_fst, metapopField_snd]
  exact ⟨hmem, ((coexistenceEq_eq_iff hr zero_lt_one hD).mpr hmem).symm⟩

/-! ### 2. Smoothness of `coexistenceEq`, Derivative at `D = 0`, and `D → ∞` Limit -/

/-- Strict ordering `1 < x̄₁(D) < x̄₂(D) < k` of the coexistence equilibrium coordinates when
`1 < k` and `D > 0`. -/
theorem coexistenceEq_lt_of_one_lt_k {r k D : ℝ} (hr : 0 < r) (hk : 1 < k) (hD : 0 < D) :
    1 < (coexistenceEq r k D).1 ∧
      (coexistenceEq r k D).1 < (coexistenceEq r k D).2 ∧
      (coexistenceEq r k D).2 < k := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  set p := coexistenceEq r k D
  have hp1_pos : 0 < p.1 := coexistenceEq_fst_pos hr hk0 hD.le
  have hp2_pos : 0 < p.2 := coexistenceEq_snd_pos hr hk0 hD.le
  have h0 := metapopField_coexistenceEq hr hk0 hD.le
  have hf1 : p.1 * (1 - p.1) + D * (p.2 - p.1) = 0 := by
    simpa [metapopField_fst] using congr_arg Prod.fst h0
  have hf2 : r * p.2 * (1 - p.2 / k) + D * (p.1 - p.2) = 0 := by
    simpa [metapopField_snd] using congr_arg Prod.snd h0
  have hp1_gt : 1 < p.1 := by
    by_contra hle
    push Not at hle
    have hquad : 0 ≤ p.1 * (1 - p.1) := mul_nonneg hp1_pos.le (sub_nonneg.mpr hle)
    have hdiff : p.2 ≤ p.1 := by
      have : D * (p.2 - p.1) ≤ 0 := by linarith
      nlinarith
    have hp2_lt_k : p.2 < k := lt_of_le_of_lt (hdiff.trans hle) hk
    have h1mk : 0 < 1 - p.2 / k := sub_pos.mpr ((div_lt_one hk0).mpr hp2_lt_k)
    have : 0 < r * p.2 * (1 - p.2 / k) + D * (p.1 - p.2) :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos hr hp2_pos) h1mk)
        (mul_nonneg hD.le (sub_nonneg.mpr hdiff))
    linarith
  have hp12 : p.1 < p.2 := by
    have hneg : p.1 * (1 - p.1) < 0 := mul_neg_of_pos_of_neg hp1_pos (sub_neg.mpr hp1_gt)
    have : 0 < D * (p.2 - p.1) := by linarith
    nlinarith
  have hp2_lt : p.2 < k := by
    have : 0 < r * p.2 * (1 - p.2 / k) := by nlinarith
    have h1mk : 0 < 1 - p.2 / k := by nlinarith [mul_pos hr hp2_pos]
    exact (div_lt_one hk0).mp (sub_pos.mp h1mk)
  exact ⟨hp1_gt, hp12, hp2_lt⟩

/-- Strict ordering `k < x̄₂(D) < x̄₁(D) < 1` of the coexistence equilibrium coordinates when
`0 < k < 1` and `D > 0`. -/
theorem coexistenceEq_lt_of_k_lt_one {r k D : ℝ} (hr : 0 < r) (hk0 : 0 < k) (hk : k < 1)
    (hD : 0 < D) :
    k < (coexistenceEq r k D).2 ∧
      (coexistenceEq r k D).2 < (coexistenceEq r k D).1 ∧
      (coexistenceEq r k D).1 < 1 := by
  set p := coexistenceEq r k D
  have hp1_pos : 0 < p.1 := coexistenceEq_fst_pos hr hk0 hD.le
  have hp2_pos : 0 < p.2 := coexistenceEq_snd_pos hr hk0 hD.le
  have h0 := metapopField_coexistenceEq hr hk0 hD.le
  have hf1 : p.1 * (1 - p.1) + D * (p.2 - p.1) = 0 := by
    simpa [metapopField_fst] using congr_arg Prod.fst h0
  have hf2 : r * p.2 * (1 - p.2 / k) + D * (p.1 - p.2) = 0 := by
    simpa [metapopField_snd] using congr_arg Prod.snd h0
  have hp1_lt : p.1 < 1 := by
    by_contra hge
    push Not at hge
    have hquad : p.1 * (1 - p.1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp1_pos.le (by linarith)
    have hdiff : p.1 ≤ p.2 := by nlinarith
    have hp2_gt_k : k < p.2 := lt_of_lt_of_le hk (hge.trans hdiff)
    have h1mk : 1 - p.2 / k < 0 := sub_neg.mpr ((one_lt_div hk0).mpr hp2_gt_k)
    have : r * p.2 * (1 - p.2 / k) + D * (p.1 - p.2) < 0 :=
      add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (mul_pos hr hp2_pos) h1mk)
        (mul_nonpos_of_nonneg_of_nonpos hD.le (by linarith))
    linarith
  have hp21 : p.2 < p.1 := by
    have hpos : 0 < p.1 * (1 - p.1) := mul_pos hp1_pos (sub_pos.mpr hp1_lt)
    nlinarith
  have hp2_gt : k < p.2 := by
    have : r * p.2 * (1 - p.2 / k) < 0 := by nlinarith
    have h1mk : 1 - p.2 / k < 0 := by nlinarith [mul_pos hr hp2_pos]
    exact (one_lt_div hk0).mp (sub_neg.mp h1mk)
  exact ⟨hp2_gt, hp21, hp1_lt⟩

/-- Uniform enclosure `P₃(D) ∈ [min 1 k, max 1 k]²` for all `r, k > 0` and `D ≥ 0`. -/
theorem coexistenceEq_mem_Icc {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D) :
    min 1 k ≤ (coexistenceEq r k D).1 ∧ (coexistenceEq r k D).1 ≤ max 1 k ∧
      min 1 k ≤ (coexistenceEq r k D).2 ∧ (coexistenceEq r k D).2 ≤ max 1 k := by
  rcases hD.eq_or_lt with rfl | hDpos
  · rw [coexistenceEq_zero_disp hr hk]
    exact ⟨min_le_left 1 k, le_max_left 1 k, min_le_right 1 k, le_max_right 1 k⟩
  · rcases lt_trichotomy k 1 with hk1 | rfl | hk1
    · obtain ⟨h1, h2, h3⟩ := coexistenceEq_lt_of_k_lt_one hr hk hk1 hDpos
      rw [min_eq_right hk1.le, max_eq_left hk1.le]
      exact ⟨by linarith, h3.le, h1.le, by linarith⟩
    · rw [(coexistenceEq_of_k_eq_one hr hDpos.le).2]
      simp
    · obtain ⟨h1, h2, h3⟩ := coexistenceEq_lt_of_one_lt_k hr hk1 hDpos
      rw [min_eq_left hk1.le, max_eq_right hk1.le]
      exact ⟨h1.le, by linarith, by linarith, h3.le⟩

/-- Determinant `(2 x̄₁(D) + D - 1) (2 (r / k) x̄₂(D) + D - r) - D²` of the negated linearization
matrix `-J(P₃(D))` at the coexistence equilibrium. -/
noncomputable def coexistenceJacDet (r k D : ℝ) : ℝ :=
  (2 * (coexistenceEq r k D).1 + D - 1) *
    (2 * (r / k) * (coexistenceEq r k D).2 + D - r) - D ^ 2

theorem coexistenceJacDet_def (r k D : ℝ) :
    coexistenceJacDet r k D =
      (2 * (coexistenceEq r k D).1 + D - 1) *
        (2 * (r / k) * (coexistenceEq r k D).2 + D - r) - D ^ 2 := by rfl

@[simp] theorem coexistenceJacDet_apply (r k D : ℝ) :
    coexistenceJacDet r k D =
      (2 * (coexistenceEq r k D).1 + D - 1) *
        (2 * (r / k) * (coexistenceEq r k D).2 + D - r) - D ^ 2 := by rfl

/-- Exact algebraic secant-determinant and difference-quotient formulas between
`coexistenceEq r k D` and `coexistenceEq r k D₀` for `D, D₀ ≥ 0`. -/
private lemma coexistenceEq_secant_identities {r k D₀ D : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hD₀ : 0 ≤ D₀) (hD : 0 ≤ D) :
    let p₀ := coexistenceEq r k D₀
    let p := coexistenceEq r k D
    let B₁ := p.1 + p₀.1 + D - 1
    let B₂ := (r / k) * (p.2 + p₀.2) + D - r
    let Δdet := B₁ * B₂ - D ^ 2
    (r / k) * p₀.1 * p₀.2 ≤ Δdet ∧
      Δdet * (p.1 - p₀.1) = (D - D₀) * (p₀.2 - p₀.1) * (B₂ - D) ∧
      Δdet * (p.2 - p₀.2) = (D - D₀) * (p₀.1 - p₀.2) * (B₁ - D) := by
  intro p₀ p B₁ B₂ Δdet
  have hp₀1 : 0 < p₀.1 := coexistenceEq_fst_pos hr hk hD₀
  have hp₀2 : 0 < p₀.2 := coexistenceEq_snd_pos hr hk hD₀
  have hp1 : 0 < p.1 := coexistenceEq_fst_pos hr hk hD
  have hp2 : 0 < p.2 := coexistenceEq_snd_pos hr hk hD
  have hf₀ := metapopField_coexistenceEq hr hk hD₀
  have hf := metapopField_coexistenceEq hr hk hD
  have hf₀1 : p₀.1 * (1 - p₀.1) + D₀ * (p₀.2 - p₀.1) = 0 := by
    simpa [metapopField_fst] using congr_arg Prod.fst hf₀
  have hf₀2 : r * p₀.2 * (1 - p₀.2 / k) + D₀ * (p₀.1 - p₀.2) = 0 := by
    simpa [metapopField_snd] using congr_arg Prod.snd hf₀
  have hf1 : p.1 * (1 - p.1) + D * (p.2 - p.1) = 0 := by
    simpa [metapopField_fst] using congr_arg Prod.fst hf
  have hf2 : r * p.2 * (1 - p.2 / k) + D * (p.1 - p.2) = 0 := by
    simpa [metapopField_snd] using congr_arg Prod.snd hf
  have hB₁_eq : B₁ = p₀.1 + D * p.2 / p.1 := by
    dsimp only [B₁]; field_simp [hp1.ne']; linarith
  have hB₂_eq : B₂ = (r / k) * p₀.2 + D * p.1 / p.2 := by
    dsimp only [B₂]
    have hid2 : (r / k * (p.2 + p₀.2) + D - r) - ((r / k) * p₀.2 + D * p.1 / p.2) =
        -(r * p.2 * (1 - p.2 / k) + D * (p.1 - p.2)) / p.2 := by
      field_simp [hp2.ne', hk.ne']; ring
    rw [hf2, neg_zero, zero_div, sub_eq_zero] at hid2
    exact hid2
  have hdet_lb : (r / k) * p₀.1 * p₀.2 ≤ Δdet := by
    have hdet_exp : Δdet = (r / k) * p₀.1 * p₀.2 + D * p₀.1 * p.1 / p.2 +
        D * (r / k) * p₀.2 * p.2 / p.1 := by
      dsimp only [Δdet]; rw [hB₁_eq, hB₂_eq]; field_simp [hp1.ne', hp2.ne', hk.ne']; ring
    rw [hdet_exp]
    have hterm1 : 0 ≤ D * p₀.1 * p.1 / p.2 := by positivity
    have hterm2 : 0 ≤ D * (r / k) * p₀.2 * p.2 / p.1 := by positivity
    linarith
  have hlin1 : B₁ * (p.1 - p₀.1) - D * (p.2 - p₀.2) = (D - D₀) * (p₀.2 - p₀.1) := by
    dsimp only [B₁]; linarith
  have hlin2 : -D * (p.1 - p₀.1) + B₂ * (p.2 - p₀.2) = (D - D₀) * (p₀.1 - p₀.2) := by
    have : -D * (p.1 - p₀.1) + ((r / k) * (p.2 + p₀.2) + D - r) * (p.2 - p₀.2) -
        (D - D₀) * (p₀.1 - p₀.2) =
        (r * p₀.2 * (1 - p₀.2 / k) + D₀ * (p₀.1 - p₀.2)) -
          (r * p.2 * (1 - p.2 / k) + D * (p.1 - p.2)) := by
      field_simp [hk.ne']; ring
    dsimp only [B₂]; linarith
  refine ⟨hdet_lb, ?_, ?_⟩
  · dsimp only [Δdet]; linear_combination B₂ * hlin1 + D * hlin2
  · dsimp only [Δdet]; linear_combination D * hlin1 + B₁ * hlin2

/-- The Jacobian determinant `coexistenceJacDet r k D` is strictly positive for all `r, k > 0`
and `D ≥ 0`. -/
theorem coexistenceJacDet_pos {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D) :
    0 < coexistenceJacDet r k D := by
  have hsec := (coexistenceEq_secant_identities hr hk hD hD).1
  have hp1 : 0 < (coexistenceEq r k D).1 := coexistenceEq_fst_pos hr hk hD
  have hp2 : 0 < (coexistenceEq r k D).2 := coexistenceEq_snd_pos hr hk hD
  have hpos : 0 < (r / k) * (coexistenceEq r k D).1 * (coexistenceEq r k D).2 := by positivity
  refine hpos.trans_le (hsec.trans_eq ?_)
  rw [coexistenceJacDet_def]; ring

/-- The coexistence equilibrium curve `D ↦ coexistenceEq r k D` is continuous on `[0, ∞)`. -/
theorem continuousOn_coexistenceEq {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    ContinuousOn (coexistenceEq r k) (Ici 0) := by
  intro D₀ hD₀
  rw [mem_Ici] at hD₀
  set p₀ := coexistenceEq r k D₀
  have hp₀1 : 0 < p₀.1 := coexistenceEq_fst_pos hr hk hD₀
  have hp₀2 : 0 < p₀.2 := coexistenceEq_snd_pos hr hk hD₀
  have hlow : 0 < (r / k) * p₀.1 * p₀.2 := by positivity
  let M := max 1 k
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  let C₁ := |p₀.2 - p₀.1| * ((r / k) * (2 * M) + r) / ((r / k) * p₀.1 * p₀.2)
  let C₂ := |p₀.1 - p₀.2| * (2 * M + 1) / ((r / k) * p₀.1 * p₀.2)
  have hlip : ∀ D ∈ Ici (0 : ℝ),
      |(coexistenceEq r k D).1 - p₀.1| ≤ C₁ * |D - D₀| ∧
        |(coexistenceEq r k D).2 - p₀.2| ≤ C₂ * |D - D₀| := by
    intro D hD
    rw [mem_Ici] at hD
    obtain ⟨hdet_lb, h1, h2⟩ := coexistenceEq_secant_identities hr hk hD₀ hD
    have hdet_pos : 0 < ((coexistenceEq r k D).1 + p₀.1 + D - 1) *
        ((r / k) * ((coexistenceEq r k D).2 + p₀.2) + D - r) - D ^ 2 :=
      hlow.trans_le hdet_lb
    have hb₀ := coexistenceEq_mem_Icc hr hk hD₀
    have hb := coexistenceEq_mem_Icc hr hk hD
    have hB₂_bound : |(r / k) * ((coexistenceEq r k D).2 + p₀.2) + D - r - D| ≤
        (r / k) * (2 * M) + r := by
      have hp2 := coexistenceEq_snd_pos hr hk hD
      have hsum : 0 ≤ (coexistenceEq r k D).2 + p₀.2 := add_nonneg hp2.le hp₀2.le
      have hsum_le : (coexistenceEq r k D).2 + p₀.2 ≤ 2 * M := by dsimp [M]; linarith
      have hrk : 0 < r / k := div_pos hr hk
      rw [show (r / k) * ((coexistenceEq r k D).2 + p₀.2) + D - r - D =
        (r / k) * ((coexistenceEq r k D).2 + p₀.2) - r by ring, abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
    have hB₁_bound : |(coexistenceEq r k D).1 + p₀.1 + D - 1 - D| ≤ 2 * M + 1 := by
      have hp1 := coexistenceEq_fst_pos hr hk hD
      have hsum_le : (coexistenceEq r k D).1 + p₀.1 ≤ 2 * M := by dsimp [M]; linarith
      rw [show (coexistenceEq r k D).1 + p₀.1 + D - 1 - D =
        (coexistenceEq r k D).1 + p₀.1 - 1 by ring, abs_le]
      exact ⟨by linarith, by linarith⟩
    constructor
    · have heq : (coexistenceEq r k D).1 - p₀.1 =
          (D - D₀) * (p₀.2 - p₀.1) *
            ((r / k) * ((coexistenceEq r k D).2 + p₀.2) + D - r - D) /
            (((coexistenceEq r k D).1 + p₀.1 + D - 1) *
              ((r / k) * ((coexistenceEq r k D).2 + p₀.2) + D - r) - D ^ 2) := by
        rw [eq_div_iff hdet_pos.ne']; linarith [h1]
      rw [heq, abs_div, abs_mul, abs_mul, abs_of_pos hdet_pos]
      calc |D - D₀| * |p₀.2 - p₀.1| *
              |(r / k) * ((coexistenceEq r k D).2 + p₀.2) + D - r - D| /
              (((coexistenceEq r k D).1 + p₀.1 + D - 1) *
                ((r / k) * ((coexistenceEq r k D).2 + p₀.2) + D - r) - D ^ 2)
        _ ≤ |D - D₀| * |p₀.2 - p₀.1| * ((r / k) * (2 * M) + r) /
              ((r / k) * p₀.1 * p₀.2) := by
            gcongr
        _ = C₁ * |D - D₀| := by dsimp [C₁]; ring
    · have heq : (coexistenceEq r k D).2 - p₀.2 =
          (D - D₀) * (p₀.1 - p₀.2) *
            ((coexistenceEq r k D).1 + p₀.1 + D - 1 - D) /
            (((coexistenceEq r k D).1 + p₀.1 + D - 1) *
              ((r / k) * ((coexistenceEq r k D).2 + p₀.2) + D - r) - D ^ 2) := by
        rw [eq_div_iff hdet_pos.ne']; linarith [h2]
      rw [heq, abs_div, abs_mul, abs_mul, abs_of_pos hdet_pos]
      calc |D - D₀| * |p₀.1 - p₀.2| * |(coexistenceEq r k D).1 + p₀.1 + D - 1 - D| /
              (((coexistenceEq r k D).1 + p₀.1 + D - 1) *
                ((r / k) * ((coexistenceEq r k D).2 + p₀.2) + D - r) - D ^ 2)
        _ ≤ |D - D₀| * |p₀.1 - p₀.2| * (2 * M + 1) / ((r / k) * p₀.1 * p₀.2) := by
            gcongr
        _ = C₂ * |D - D₀| := by dsimp [C₂]; ring
  rw [ContinuousWithinAt, Prod.tendsto_iff]
  have hnorm : Tendsto (fun D : ℝ ↦ |D - D₀|) (𝓝[Ici 0] D₀) (𝓝 0) := by
    have hsub : Tendsto (fun D : ℝ ↦ D - D₀) (𝓝[Ici 0] D₀) (𝓝 (D₀ - D₀)) :=
      (tendsto_id.sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    simpa using hsub.abs
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by simpa using hnorm.const_mul C₁)
    filter_upwards [self_mem_nhdsWithin] with D hD
    simpa [Real.norm_eq_abs] using (hlip D hD).1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by simpa using hnorm.const_mul C₂)
    filter_upwards [self_mem_nhdsWithin] with D hD
    simpa [Real.norm_eq_abs] using (hlip D hD).2

/-- Total metapopulation `D ↦ totalPop r k D` is continuous on `[0, ∞)`. -/
theorem continuousOn_totalPop {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    ContinuousOn (totalPop r k) (Ici 0) := by
  have hsum : ((fun x ↦ (coexistenceEq r k x).1) + fun x ↦ (coexistenceEq r k x).2) =
      totalPop r k := by
    ext D; exact (totalPop_apply r k D).symm
  rw [← hsum]
  exact (continuousOn_coexistenceEq hr hk).fst.add (continuousOn_coexistenceEq hr hk).snd

/-- Right-hand derivative of `coexistenceEq r k` on `[0, ∞)` at any `D₀ ≥ 0`. -/
theorem hasDerivWithinAt_coexistenceEq {r k D₀ : ℝ} (hr : 0 < r) (hk : 0 < k) (hD₀ : 0 ≤ D₀) :
    HasDerivWithinAt (coexistenceEq r k)
      (((coexistenceEq r k D₀).2 - (coexistenceEq r k D₀).1) *
          (2 * (r / k) * (coexistenceEq r k D₀).2 - r) / coexistenceJacDet r k D₀,
       ((coexistenceEq r k D₀).1 - (coexistenceEq r k D₀).2) *
          (2 * (coexistenceEq r k D₀).1 - 1) / coexistenceJacDet r k D₀)
      (Ici 0) D₀ := by
  set p₀ := coexistenceEq r k D₀
  have hcont : Tendsto (coexistenceEq r k) (𝓝[Ici 0 \ {D₀}] D₀) (𝓝 p₀) :=
    ((continuousOn_coexistenceEq hr hk D₀ hD₀).mono sdiff_subset)
  have hD_tend : Tendsto (fun D : ℝ ↦ D) (𝓝[Ici 0 \ {D₀}] D₀) (𝓝 D₀) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let B₁ : ℝ → ℝ := fun D ↦ (coexistenceEq r k D).1 + p₀.1 + D - 1
  let B₂ : ℝ → ℝ := fun D ↦ (r / k) * ((coexistenceEq r k D).2 + p₀.2) + D - r
  let Δdet : ℝ → ℝ := fun D ↦ B₁ D * B₂ D - D ^ 2
  have hB₁ : Tendsto B₁ (𝓝[Ici 0 \ {D₀}] D₀) (𝓝 (2 * p₀.1 + D₀ - 1)) := by
    have hfst := (continuous_fst.tendsto p₀).comp hcont
    have h1 : Tendsto (fun D : ℝ ↦ (Prod.fst ∘ coexistenceEq r k) D + p₀.1 + D - 1)
        (𝓝[Ici 0 \ {D₀}] D₀) (𝓝 (p₀.1 + p₀.1 + D₀ - 1)) :=
      ((hfst.add (tendsto_const_nhds (x := p₀.1))).add hD_tend).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
    rw [show 2 * p₀.1 + D₀ - 1 = p₀.1 + p₀.1 + D₀ - 1 by ring]
    exact h1
  have hB₂ : Tendsto B₂ (𝓝[Ici 0 \ {D₀}] D₀) (𝓝 (2 * (r / k) * p₀.2 + D₀ - r)) := by
    have hsnd := (continuous_snd.tendsto p₀).comp hcont
    have h2 : Tendsto (fun D : ℝ ↦ (r / k) * ((Prod.snd ∘ coexistenceEq r k) D + p₀.2) + D - r)
        (𝓝[Ici 0 \ {D₀}] D₀) (𝓝 ((r / k) * (p₀.2 + p₀.2) + D₀ - r)) :=
      (((hsnd.add (tendsto_const_nhds (x := p₀.2))).const_mul (r / k)).add hD_tend).sub
        (tendsto_const_nhds (x := r))
    rw [show 2 * (r / k) * p₀.2 + D₀ - r = r / k * (p₀.2 + p₀.2) + D₀ - r by ring]
    exact h2
  have hΔdet : Tendsto Δdet (𝓝[Ici 0 \ {D₀}] D₀) (𝓝 (coexistenceJacDet r k D₀)) := by
    simpa [Δdet, coexistenceJacDet_def] using (hB₁.mul hB₂).sub (hD_tend.pow 2)
  have hdet0 : coexistenceJacDet r k D₀ ≠ 0 := (coexistenceJacDet_pos hr hk hD₀).ne'
  refine HasDerivWithinAt.prodMk ?_ ?_
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    have hlim : Tendsto (fun D ↦ (p₀.2 - p₀.1) * (B₂ D - D) / Δdet D)
        (𝓝[Ici 0 \ {D₀}] D₀)
        (𝓝 ((p₀.2 - p₀.1) * (2 * (r / k) * p₀.2 - r) / coexistenceJacDet r k D₀)) := by
      refine Tendsto.div (tendsto_const_nhds.mul ?_) hΔdet hdet0
      convert hB₂.sub hD_tend using 2; ring
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with D ⟨hD_ge, hD_ne⟩
    rw [mem_Ici] at hD_ge
    rw [mem_singleton_iff] at hD_ne
    obtain ⟨hdet_lb, h1, _⟩ := coexistenceEq_secant_identities hr hk hD₀ hD_ge
    have hp₀1 := coexistenceEq_fst_pos hr hk hD₀
    have hp₀2 := coexistenceEq_snd_pos hr hk hD₀
    have hdet_pos : 0 < Δdet D := (by positivity : 0 < (r / k) * p₀.1 * p₀.2).trans_le hdet_lb
    rw [slope_def_field, div_eq_div_iff hdet_pos.ne' (sub_ne_zero.mpr hD_ne)]
    dsimp only [Δdet, B₁, B₂] at h1 ⊢
    linear_combination -h1
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    have hlim : Tendsto (fun D ↦ (p₀.1 - p₀.2) * (B₁ D - D) / Δdet D)
        (𝓝[Ici 0 \ {D₀}] D₀)
        (𝓝 ((p₀.1 - p₀.2) * (2 * p₀.1 - 1) / coexistenceJacDet r k D₀)) := by
      refine Tendsto.div (tendsto_const_nhds.mul ?_) hΔdet hdet0
      convert hB₁.sub hD_tend using 2; ring
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with D ⟨hD_ge, hD_ne⟩
    rw [mem_Ici] at hD_ge
    rw [mem_singleton_iff] at hD_ne
    obtain ⟨hdet_lb, _, h2⟩ := coexistenceEq_secant_identities hr hk hD₀ hD_ge
    have hp₀1 := coexistenceEq_fst_pos hr hk hD₀
    have hp₀2 := coexistenceEq_snd_pos hr hk hD₀
    have hdet_pos : 0 < Δdet D := (by positivity : 0 < (r / k) * p₀.1 * p₀.2).trans_le hdet_lb
    rw [slope_def_field, div_eq_div_iff hdet_pos.ne' (sub_ne_zero.mpr hD_ne)]
    dsimp only [Δdet, B₁, B₂] at h2 ⊢
    linear_combination -h2

/-- Right-hand derivative of `totalPop r k` on `[0, ∞)` at any `D₀ ≥ 0`. -/
theorem hasDerivWithinAt_totalPop {r k D₀ : ℝ} (hr : 0 < r) (hk : 0 < k) (hD₀ : 0 ≤ D₀) :
    HasDerivWithinAt (totalPop r k)
      (2 * ((coexistenceEq r k D₀).1 - (coexistenceEq r k D₀).2) *
        (((coexistenceEq r k D₀).1 - 1 / 2) -
          (r / k) * ((coexistenceEq r k D₀).2 - k / 2)) /
        coexistenceJacDet r k D₀)
      (Ici 0) D₀ := by
  have hd := hasDerivWithinAt_coexistenceEq hr hk hD₀
  have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt D₀ hd
  have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt D₀ hd
  have hsum_fn : (fun x ↦ (coexistenceEq r k x).1 + (coexistenceEq r k x).2) = totalPop r k := by
    ext D; exact (totalPop_apply r k D).symm
  have hsum : HasDerivWithinAt (totalPop r k)
      (((coexistenceEq r k D₀).2 - (coexistenceEq r k D₀).1) *
          (2 * (r / k) * (coexistenceEq r k D₀).2 - r) / coexistenceJacDet r k D₀ +
        ((coexistenceEq r k D₀).1 - (coexistenceEq r k D₀).2) *
          (2 * (coexistenceEq r k D₀).1 - 1) / coexistenceJacDet r k D₀)
      (Ici 0) D₀ := hsum_fn ▸ hd1.add hd2
  refine hsum.congr_deriv ?_
  have hdet0 := (coexistenceJacDet_pos hr hk hD₀).ne'
  field_simp [hk.ne', hdet0]
  ring

/-- Explicit derivative formula for `totalPop r k` at every positive dispersal rate `D > 0`. -/
theorem hasDerivAt_totalPop {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 < D) :
    HasDerivAt (totalPop r k)
      (2 * ((coexistenceEq r k D).1 - (coexistenceEq r k D).2) *
        (((coexistenceEq r k D).1 - 1 / 2) -
          (r / k) * ((coexistenceEq r k D).2 - k / 2)) /
        coexistenceJacDet r k D) D :=
  (hasDerivWithinAt_totalPop hr hk hD.le).hasDerivAt (Ici_mem_nhds hD)

/-- Explicit value of `deriv (totalPop r k) D` for `D > 0`. -/
theorem deriv_totalPop {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 < D) :
    deriv (totalPop r k) D =
      2 * ((coexistenceEq r k D).1 - (coexistenceEq r k D).2) *
        (((coexistenceEq r k D).1 - 1 / 2) -
          (r / k) * ((coexistenceEq r k D).2 - k / 2)) /
        coexistenceJacDet r k D :=
  (hasDerivAt_totalPop hr hk hD).deriv

/-- Right-hand derivative `Ω'(0) = (1 / r - 1) (1 - k)` of total equilibrium population at zero
dispersal (Ruiz-Herrera & Torres 2018). -/
theorem hasDerivWithinAt_totalPop_zero {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    HasDerivWithinAt (totalPop r k) ((1 / r - 1) * (1 - k)) (Ici 0) 0 := by
  refine (hasDerivWithinAt_totalPop hr hk le_rfl).congr_deriv ?_
  rw [coexistenceJacDet_def, coexistenceEq_zero_disp hr hk]
  have hden : (2 * (1 : ℝ) + 0 - 1) * (2 * (r / k) * k + 0 - r) - 0 ^ 2 = r := by
    field_simp [hk.ne']; ring
  rw [hden]
  field_simp [hr.ne']
  ring

/-- Value of `derivWithin (totalPop r k) (Ici 0) 0 = (1 / r - 1) (1 - k)`. -/
theorem derivWithin_totalPop_zero {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    derivWithin (totalPop r k) (Ici 0) 0 = (1 / r - 1) * (1 - k) :=
  (hasDerivWithinAt_totalPop_zero hr hk).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- The coexistence equilibrium branch `D ↦ coexistenceEq r k D` is `C^∞` smooth at every
`D > 0` via the implicit function theorem (`ContDiffAt.implicitFunction`). -/
theorem contDiffAt_coexistenceEq {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 < D) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coexistenceEq r k) D := by
  let F : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun u ↦ metapopField r k u.1 u.2
  set p := coexistenceEq r k D
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
    have hF_eq : F = fun u : ℝ × (ℝ × ℝ) ↦
        (u.2.1 * (1 - u.2.1) + u.1 * (u.2.2 - u.2.1),
         r * u.2.2 * (1 - u.2.2 / k) + u.1 * (u.2.1 - u.2.2)) := by
      ext u <;> simp [F, metapopField_fst, metapopField_snd]
    rw [hF_eq]; fun_prop
  have cdf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (D, p) := hF_smooth.contDiffAt
  have pn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let J : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![1 - 2 * p.1 - D, D], ![D, r - 2 * (r / k) * p.2 - D]]
  have hJ_det : J.det = coexistenceJacDet r k D := by
    rw [Matrix.det_fin_two, coexistenceJacDet_def]
    dsimp [J]; ring
  have hdet0 : J.det ≠ 0 := by rw [hJ_det]; exact (coexistenceJacDet_pos hr hk hD.le).ne'
  have hfderiv_inr : fderiv ℝ F (D, p) ∘L .inr ℝ ℝ (ℝ × ℝ) = ODE.prodMatrixCLM J := by
    have hcomp : HasFDerivAt (fun q : ℝ × ℝ ↦ F (D, q))
        (fderiv ℝ F (D, p) ∘L .inr ℝ ℝ (ℝ × ℝ)) p :=
      (cdf.differentiableAt pn).hasFDerivAt.comp p (hasFDerivAt_prodMk_right D p)
    exact hcomp.unique (hasFDerivAt_metapopField r k D p)
  let Jinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![J 1 1 / J.det, -J 0 1 / J.det], ![-J 1 0 / J.det, J 0 0 / J.det]]
  have if₂ : (fderiv ℝ F (D, p) ∘L .inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
    rw [hfderiv_inr]
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := ODE.prodMatrixCLM Jinv) ?_ ?_
    · refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      ext <;> simp [ODE.prodMatrixCLM_apply, Jinv] <;>
        field_simp [hdet0] <;> rw [Matrix.det_fin_two] <;> ring
    · refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      ext <;> simp [ODE.prodMatrixCLM_apply, Jinv] <;>
        field_simp [hdet0] <;> rw [Matrix.det_fin_two] <;> ring
  have hψ_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (cdf.implicitFunction pn if₂) D :=
    cdf.contDiffAt_implicitFunction pn if₂
  refine hψ_smooth.congr_of_eventuallyEq ?_
  have hcont_at : ContinuousAt (coexistenceEq r k) D :=
    (continuousOn_coexistenceEq hr hk D hD.le).continuousAt (Ici_mem_nhds hD)
  have hpair : Tendsto (fun D' : ℝ ↦ (D', coexistenceEq r k D')) (𝓝 D) (𝓝 (D, p)) :=
    tendsto_id.prodMk_nhds hcont_at
  have heq_iff := hpair.eventually (cdf.eventually_apply_eq_iff_implicitFunction pn if₂)
  filter_upwards [heq_iff, Ioi_mem_nhds hD] with D' hiff hD'
  symm
  exact hiff.mp (by simp [F, p, metapopField_coexistenceEq hr hk hD'.le,
    metapopField_coexistenceEq hr hk hD.le])

/-- Total metapopulation `D ↦ totalPop r k D` is `C^∞` smooth at every `D > 0`. -/
theorem contDiffAt_totalPop {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 < D) :
    ContDiffAt ℝ (⊤ : ℕ∞) (totalPop r k) D := by
  have hsum : ((fun x ↦ (coexistenceEq r k x).1) + fun x ↦ (coexistenceEq r k x).2) =
      totalPop r k := by
    ext x; exact (totalPop_apply r k x).symm
  rw [← hsum]
  exact (contDiffAt_coexistenceEq hr hk hD).fst.add (contDiffAt_coexistenceEq hr hk hD).snd

/-- Convergence of `coexistenceEq r k D` to `(limitCoexistenceCoord r k, limitCoexistenceCoord r k)`
in the perfect-mixing limit `D → +∞`. -/
theorem tendsto_coexistenceEq_atTop {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    Tendsto (coexistenceEq r k) atTop
      (𝓝 (limitCoexistenceCoord r k, limitCoexistenceCoord r k)) := by
  let m := min 1 k
  let M := max 1 k
  have hm_pos : 0 < m := lt_min zero_lt_one hk
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  let δ : ℝ → ℝ := fun D ↦ (coexistenceEq r k D).2 - (coexistenceEq r k D).1
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    have hinv : Tendsto (fun D : ℝ ↦ M * (M + 1) / D) atTop (𝓝 0) := by
      have h0 : Tendsto (fun D : ℝ ↦ D⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := M * (M + 1))).mul h0
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
    obtain ⟨hm1, hM1, _, _⟩ := coexistenceEq_mem_Icc hr hk hD.le
    have hp1_pos : 0 < (coexistenceEq r k D).1 := coexistenceEq_fst_pos hr hk hD.le
    have hf1 := congr_arg Prod.fst (metapopField_coexistenceEq hr hk hD.le)
    simp only [metapopField_fst] at hf1
    have hδ_eq : δ D = (coexistenceEq r k D).1 * ((coexistenceEq r k D).1 - 1) / D := by
      dsimp [δ]; rw [eq_div_iff hD.ne']; linarith
    rw [Real.norm_eq_abs, hδ_eq, abs_div, abs_mul, abs_of_pos hD, abs_of_pos hp1_pos]
    have hsub : |(coexistenceEq r k D).1 - 1| ≤ M + 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    gcongr
  have h1_lim : Tendsto (fun D ↦ (coexistenceEq r k D).1) atTop
      (𝓝 (limitCoexistenceCoord r k)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    let C := k / (r + k) * (r * (1 + (3 * M + 1) / k)) / m
    have hC_zero : Tendsto (fun D ↦ C * |δ D|) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hδ_zero).const_mul C
    refine squeeze_zero_norm' ?_ hC_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
    set p := coexistenceEq r k D
    obtain ⟨hm1, hM1, hm2, hM2⟩ := coexistenceEq_mem_Icc hr hk hD.le
    have hp1_pos : 0 < p.1 := lt_of_lt_of_le hm_pos hm1
    have hp2_pos : 0 < p.2 := lt_of_lt_of_le hm_pos hm2
    have hsum := (onEquilibriumEllipse_iff_sum_eq_zero hr hk).mp
      (onEquilibriumEllipse_of_mem_equilibriumSet hr hk
        (mem_equilibriumSet_iff.mpr (metapopField_coexistenceEq hr hk hD.le)))
    have hid : p.1 - limitCoexistenceCoord r k =
        k / (r + k) * (r * δ D * (1 - (p.1 + p.2) / k)) / p.1 := by
      rw [limitCoexistenceCoord_def]
      have hrk : r + k ≠ 0 := by positivity
      have hsub : (p.1 * (r + k) - (k + k * r)) * p.1 -
          k * (r * (p.2 - p.1) * (1 - (p.1 + p.2) / k)) =
          -k * (p.1 * (1 - p.1) + r * p.2 * (1 - p.2 / k)) := by
        field_simp [hk.ne']; ring
      rw [hsum, mul_zero] at hsub
      dsimp [δ]
      field_simp [hrk, hp1_pos.ne', hk.ne'] at hsub ⊢
      linarith
    rw [Real.norm_eq_abs, hid, abs_div, abs_mul, abs_mul, abs_mul,
      abs_of_pos (div_pos hk (by positivity)), abs_of_pos hr, abs_of_pos hp1_pos]
    have hfac : |1 - (p.1 + p.2) / k| ≤ 1 + (3 * M + 1) / k := by
      have hsum_pos : 0 ≤ (p.1 + p.2) / k := by positivity
      have hsum_le : (p.1 + p.2) / k ≤ (3 * M + 1) / k :=
        div_le_div_of_nonneg_right (by dsimp [M] at *; linarith) hk.le
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    calc k / (r + k) * (r * |δ D| * |1 - (p.1 + p.2) / k|) / p.1
      _ ≤ k / (r + k) * (r * |δ D| * (1 + (3 * M + 1) / k)) / m := by gcongr
      _ = C * |δ D| := by dsimp [C]; ring
  rw [Prod.tendsto_iff]
  refine ⟨h1_lim, ?_⟩
  have h2_eq : (fun D ↦ (coexistenceEq r k D).2) = fun D ↦ (coexistenceEq r k D).1 + δ D := by
    ext D; dsimp [δ]; ring
  rw [h2_eq]
  simpa using h1_lim.add hδ_zero

/-- Convergence of `totalPop r k D` to `limitTotalPop r k` as `D → +∞`. -/
theorem tendsto_totalPop_atTop {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    Tendsto (totalPop r k) atTop (𝓝 (limitTotalPop r k)) := by
  have hc := tendsto_coexistenceEq_atTop hr hk
  have hfst := (continuous_fst.tendsto _).comp hc
  have hsnd := (continuous_snd.tendsto _).comp hc
  have hsum_fn : (fun x ↦ (Prod.fst ∘ coexistenceEq r k) x + (Prod.snd ∘ coexistenceEq r k) x) =
      totalPop r k := by
    ext D; exact (totalPop_apply r k D).symm
  have hsum : Tendsto (totalPop r k) atTop
      (𝓝 ((limitCoexistenceCoord r k, limitCoexistenceCoord r k).1 +
        (limitCoexistenceCoord r k, limitCoexistenceCoord r k).2)) :=
    hsum_fn ▸ hfst.add hsnd
  rw [show (limitCoexistenceCoord r k, limitCoexistenceCoord r k).1 +
      (limitCoexistenceCoord r k, limitCoexistenceCoord r k).2 = limitTotalPop r k by
    rw [limitTotalPop_def, limitCoexistenceCoord_def]; ring] at hsum
  exact hsum

/-- Arditi et al. (2015) decomposition `Ω(∞) = 1 + k + (1 - k) (k - r) / (k + r)` of the
perfect-mixing total metapopulation. -/
theorem limitTotalPop_eq_arditi {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    limitTotalPop r k = 1 + k + (1 - k) * ((k - r) / (k + r)) := by
  rw [limitTotalPop_def]
  have hrk : r + k ≠ 0 := by positivity
  have hkr : k + r ≠ 0 := by positivity
  field_simp [hrk, hkr]
  ring

/-- Perfect mixing exceeds the isolated carrying-capacity sum `1 + k` if and only if `k` lies
strictly between `1` and `r` (`r`-`k` positiveness). -/
theorem one_add_lt_limitTotalPop_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    1 + k < limitTotalPop r k ↔ (1 < k ∧ k < r) ∨ (r < k ∧ k < 1) := by
  rw [limitTotalPop_eq_arditi hr hk]
  have hkr : 0 < k + r := by positivity
  have hiff : 1 + k < 1 + k + (1 - k) * ((k - r) / (k + r)) ↔
      0 < (1 - k) * (k - r) / (k + r) := by
    rw [mul_div_assoc]; constructor <;> intro h <;> linarith
  rw [hiff, div_pos_iff_of_pos_right hkr, mul_pos_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

end Papers.arxiv_2308_01364
