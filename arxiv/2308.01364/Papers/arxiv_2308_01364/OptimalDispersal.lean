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

public import Papers.arxiv_2308_01364.EquilibriumEllipse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Dispersal Rate and Parameter Regimes (`arXiv:2308.01364v1`, Sections 4–5)

This module formalizes constrained maximization of `x₁ + x₂` on the equilibrium ellipse, the
sharp upper bound `Ω*` and critical-curve attainment analysis, parameter-space classification of
beneficial versus detrimental dispersal, and pullback to dimensional metapopulation parameters from
Sections 4 and 5 of Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga, Josep Sardanyés, and Daniel
Pérez-Palau, *Optimal dispersal and diffusion-enhanced robustness in two-patch metapopulations:
origin's saddle-source nature matters* (`arXiv:2308.01364v1`). All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_01364.optimalPoint_mem_openQuadrant`, `onEquilibriumEllipse_optimalPoint`,
  `optimalPoint_sum`, `sum_le_optimalTotalPop_of_onEquilibriumEllipse`,
  `sum_eq_optimalTotalPop_iff_of_onEquilibriumEllipse`, `totalPop_le_optimalTotalPop`,
  `one_add_le_optimalTotalPop`, `optimalTotalPop_eq_one_add_iff`: sharp upper bound `Ω*`,
  uniqueness of `optimalPoint`, and characterization of `Ω* = 1 + k`.
- `Papers.arxiv_2308_01364.optimalPoint_sq_sub_pos_iff`, `optimalPoint_sq_sub_neg_iff`,
  `optimalPoint_sq_sub_eq_zero_iff`, `optimalPoint_snd_sub_fst_pos_iff`,
  `optimalPoint_snd_sub_fst_neg_iff`, `optimalPoint_fst_eq_snd_iff`,
  `optimalPoint_critCarryingCap`, `optimalTotalPop_critCarryingCap`,
  `exists_equilibrium_eq_optimalTotalPop_iff`, `thm_odr_attainment_counterexample`: finite-dispersal
  attainment iff `r = 1 ∨ k ≠ critCarryingCap r`, and counterexample along `k = critCarryingCap r`
  (`r ≠ 1`).
- `Papers.arxiv_2308_01364.optimalDispersal_pos_iff`, `exists_pos_disp_eq_optimalTotalPop_iff`,
  `exists_pos_totalPop_eq_optimalTotalPop_iff`, `deriv_totalPop_pos_of_grey_region`,
  `totalPop_eq_two_of_k_eq_one`, `totalPop_lt_one_add_of_detrimental`,
  `tendsto_totalPop_critCarryingCap`, `cor_btp_upper_grey_counterexample`,
  `cor_btp_k_eq_one_counterexample`: complete classification of `Ω(D)` across `(r, k) ∈ (0, ∞)²`
  together with counterexamples to the unrepaired residual clauses.
- `Papers.arxiv_2308_01364.dimensionalOptimalTotalPop_eq_mul`, `dimensional_equilibrium_sum_le`,
  `dimensionalOptimalDispersal_achieves_optimum`, `sec_con_dimensional_dispersal_counterexample`:
  dimensional pullback identities and verification that `r₁ D*` (rather than `D* / r₁`) attains
  the dimensional optimum.

## Source correspondence

- `thm:odr`, `eq:OTP`, `eq:ODR` (`def_arXive.tex:824-865`, `905-913`):
  `sum_le_optimalTotalPop_of_onEquilibriumEllipse`, `totalPop_le_optimalTotalPop`,
  `one_add_le_optimalTotalPop`, `exists_equilibrium_eq_optimalTotalPop_iff`
- `cor:btp`, Remark 5 (`def_arXive.tex:919-950`): `exists_pos_disp_eq_optimalTotalPop_iff`,
  `deriv_totalPop_pos_of_grey_region`, `totalPop_eq_two_of_k_eq_one`,
  `totalPop_lt_one_add_of_detrimental`, `tendsto_totalPop_critCarryingCap`
- `sec:con` (`def_arXive.tex:1041-1043`): `dimensionalOptimalTotalPop_eq_mul`,
  `dimensional_equilibrium_sum_le`, `dimensionalOptimalDispersal_achieves_optimum`

## Formalization Notes

See `README.md#formalization-notes` §§3–5: (i) along `k = k*(r)` with `r ≠ 1`, `Ω*` is achieved
asymptotically as
`D → +∞` rather than at a finite `D*` (`thm_odr_attainment_counterexample`); (ii) in `cor:btp`,
strict monotonicity `Ω'(D) > 0` holds on both symmetric grey wedges including
`1 < r ∧ 1 < k ≤ k*(r)` (`cor_btp_upper_grey_counterexample`), while `Ω(D) = 2 = 1 + k` along
`k = 1` (`cor_btp_k_eq_one_counterexample`); (iii) dimensional optimal dispersal pulls back via
`D̄* = r₁ D*` rather than `D* / r₁` (`sec_con_dimensional_dispersal_counterexample`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2308_01364

/-! ### 3. Optimal Dispersal Rate and Critical-Curve Attainment -/

/-- The unique ellipse maximizer `optimalPoint r k` lies in the open first quadrant `(0, ∞)²`. -/
theorem optimalPoint_mem_openQuadrant {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    optimalPoint r k ∈ openQuadrant := by
  rw [mem_openQuadrant_iff, optimalPoint_fst, optimalPoint_snd]
  have ha := eqSemiAxisSqA_pos hr hk
  have hb := eqSemiAxisSqB_pos hr hk
  exact ⟨by positivity, by positivity⟩

/-- The point `optimalPoint r k` lies on the equilibrium ellipse `onEquilibriumEllipse r k`. -/
theorem onEquilibriumEllipse_optimalPoint {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    onEquilibriumEllipse r k (optimalPoint r k) := by
  have ha := eqSemiAxisSqA_pos hr hk
  have hb := eqSemiAxisSqB_pos hr hk
  have hab : 0 < eqSemiAxisSqA r k + eqSemiAxisSqB r k := add_pos ha hb
  rw [onEquilibriumEllipse_iff, optimalPoint_fst, optimalPoint_snd]
  simp only [add_sub_cancel_right]
  rw [div_pow, div_pow, Real.sq_sqrt hab.le]
  field_simp [ha.ne', hb.ne', hab.ne']

/-- Identity `√(a + b) + (1 + k) / 2 = optimalTotalPop r k` for `r, k > 0`. -/
private lemma sqrt_semiAxisSum_add_eq_optimalTotalPop {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) + (1 + k) / 2 =
      optimalTotalPop r k := by
  have hrad : 0 ≤ 1 + (r ^ 2 + 1) / r * k + k ^ 2 := by positivity
  rw [eqSemiAxisSqA_add_eqSemiAxisSqB hr k, Real.sqrt_div hrad,
    show Real.sqrt 4 = (2 : ℝ) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    optimalTotalPop_def]
  ring

/-- Coordinate sum `(optimalPoint r k).1 + (optimalPoint r k).2` equals `optimalTotalPop r k`. -/
theorem optimalPoint_sum {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    (optimalPoint r k).1 + (optimalPoint r k).2 = optimalTotalPop r k := by
  have hab : 0 < eqSemiAxisSqA r k + eqSemiAxisSqB r k :=
    add_pos (eqSemiAxisSqA_pos hr hk) (eqSemiAxisSqB_pos hr hk)
  have hsqrt_pos : 0 < Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) :=
    Real.sqrt_pos.mpr hab
  rw [optimalPoint_fst, optimalPoint_snd, ← sqrt_semiAxisSum_add_eq_optimalTotalPop hr hk]
  have hdiv : (eqSemiAxisSqA r k + eqSemiAxisSqB r k) /
      Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) =
      Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) := by
    rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hab.le]
  linarith [show eqSemiAxisSqA r k / Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) +
      eqSemiAxisSqB r k / Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) =
      (eqSemiAxisSqA r k + eqSemiAxisSqB r k) /
        Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) by ring]

/-- Every point `p` on the equilibrium ellipse satisfies `p.1 + p.2 ≤ optimalTotalPop r k`. -/
theorem sum_le_optimalTotalPop_of_onEquilibriumEllipse {r k : ℝ} {p : ℝ × ℝ}
    (hr : 0 < r) (hk : 0 < k) (hp : onEquilibriumEllipse r k p) :
    p.1 + p.2 ≤ optimalTotalPop r k := by
  have ha := eqSemiAxisSqA_pos hr hk
  have hb := eqSemiAxisSqB_pos hr hk
  have hab : 0 < eqSemiAxisSqA r k + eqSemiAxisSqB r k := add_pos ha hb
  rw [onEquilibriumEllipse_iff] at hp
  set X₁ := p.1 - 1 / 2
  set X₂ := p.2 - k / 2
  have hcs : (eqSemiAxisSqA r k + eqSemiAxisSqB r k) - (X₁ + X₂) ^ 2 =
      (eqSemiAxisSqB r k * X₁ - eqSemiAxisSqA r k * X₂) ^ 2 /
        (eqSemiAxisSqA r k * eqSemiAxisSqB r k) := by
    calc (eqSemiAxisSqA r k + eqSemiAxisSqB r k) - (X₁ + X₂) ^ 2
      _ = (X₁ ^ 2 / eqSemiAxisSqA r k + X₂ ^ 2 / eqSemiAxisSqB r k) *
            (eqSemiAxisSqA r k + eqSemiAxisSqB r k) - (X₁ + X₂) ^ 2 := by rw [hp, one_mul]
      _ = (eqSemiAxisSqB r k * X₁ - eqSemiAxisSqA r k * X₂) ^ 2 /
            (eqSemiAxisSqA r k * eqSemiAxisSqB r k) := by
          field_simp [ha.ne', hb.ne']; ring
  have hsq_le : (X₁ + X₂) ^ 2 ≤ eqSemiAxisSqA r k + eqSemiAxisSqB r k := by
    have hnonneg : 0 ≤ (eqSemiAxisSqB r k * X₁ - eqSemiAxisSqA r k * X₂) ^ 2 /
        (eqSemiAxisSqA r k * eqSemiAxisSqB r k) := by positivity
    linarith
  have hle_sqrt : X₁ + X₂ ≤ Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) :=
    (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le)
  rw [← sqrt_semiAxisSum_add_eq_optimalTotalPop hr hk]
  dsimp [X₁, X₂] at hle_sqrt; linarith

/-- On the equilibrium ellipse, `p.1 + p.2 = optimalTotalPop r k` holds if and only if
`p = optimalPoint r k`. -/
theorem sum_eq_optimalTotalPop_iff_of_onEquilibriumEllipse {r k : ℝ} {p : ℝ × ℝ}
    (hr : 0 < r) (hk : 0 < k) (hp : onEquilibriumEllipse r k p) :
    p.1 + p.2 = optimalTotalPop r k ↔ p = optimalPoint r k := by
  refine ⟨fun hsum ↦ ?_, fun h ↦ h ▸ optimalPoint_sum hr hk⟩
  have ha := eqSemiAxisSqA_pos hr hk
  have hb := eqSemiAxisSqB_pos hr hk
  have hab : 0 < eqSemiAxisSqA r k + eqSemiAxisSqB r k := add_pos ha hb
  set S := Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hab
  rw [onEquilibriumEllipse_iff] at hp
  set X₁ := p.1 - 1 / 2
  set X₂ := p.2 - k / 2
  have hX_sum : X₁ + X₂ = S := by
    have := sqrt_semiAxisSum_add_eq_optimalTotalPop hr hk
    dsimp [X₁, X₂, S] at *; linarith
  have hX_sq : (X₁ + X₂) ^ 2 = eqSemiAxisSqA r k + eqSemiAxisSqB r k := by
    rw [hX_sum]; exact Real.sq_sqrt hab.le
  have hcs : (eqSemiAxisSqB r k * X₁ - eqSemiAxisSqA r k * X₂) ^ 2 /
      (eqSemiAxisSqA r k * eqSemiAxisSqB r k) = 0 := by
    have : (X₁ ^ 2 / eqSemiAxisSqA r k + X₂ ^ 2 / eqSemiAxisSqB r k) *
        (eqSemiAxisSqA r k + eqSemiAxisSqB r k) - (X₁ + X₂) ^ 2 =
        (eqSemiAxisSqB r k * X₁ - eqSemiAxisSqA r k * X₂) ^ 2 /
          (eqSemiAxisSqA r k * eqSemiAxisSqB r k) := by
      field_simp [ha.ne', hb.ne']; ring
    rw [hp, one_mul, hX_sq, sub_self] at this
    exact this.symm
  have hrel : eqSemiAxisSqB r k * X₁ = eqSemiAxisSqA r k * X₂ := by
    rw [div_eq_zero_iff] at hcs
    have h0 := sq_eq_zero_iff.mp (hcs.resolve_right (mul_pos ha hb).ne')
    linarith
  have hS_sq : S ^ 2 = eqSemiAxisSqA r k + eqSemiAxisSqB r k := Real.sq_sqrt hab.le
  have hX₁ : X₁ = eqSemiAxisSqA r k / S := by
    rw [eq_div_iff hS_pos.ne']
    have : (eqSemiAxisSqA r k + eqSemiAxisSqB r k) * (X₁ * S) =
        (eqSemiAxisSqA r k + eqSemiAxisSqB r k) * eqSemiAxisSqA r k := by
      calc (eqSemiAxisSqA r k + eqSemiAxisSqB r k) * (X₁ * S)
        _ = (eqSemiAxisSqA r k * X₁ + eqSemiAxisSqA r k * X₂) * S := by
            linear_combination S * hrel
        _ = eqSemiAxisSqA r k * (X₁ + X₂) * S := by ring
        _ = eqSemiAxisSqA r k * S ^ 2 := by rw [hX_sum]; ring
        _ = (eqSemiAxisSqA r k + eqSemiAxisSqB r k) * eqSemiAxisSqA r k := by rw [hS_sq]; ring
    exact mul_left_cancel₀ hab.ne' this
  have hX₂ : X₂ = eqSemiAxisSqB r k / S := by
    rw [eq_div_iff hS_pos.ne']
    have : (eqSemiAxisSqA r k + eqSemiAxisSqB r k) * (X₂ * S) =
        (eqSemiAxisSqA r k + eqSemiAxisSqB r k) * eqSemiAxisSqB r k := by
      calc (eqSemiAxisSqA r k + eqSemiAxisSqB r k) * (X₂ * S)
        _ = (eqSemiAxisSqB r k * X₁ + eqSemiAxisSqB r k * X₂) * S := by
            linear_combination -S * hrel
        _ = eqSemiAxisSqB r k * (X₁ + X₂) * S := by ring
        _ = eqSemiAxisSqB r k * S ^ 2 := by rw [hX_sum]; ring
        _ = (eqSemiAxisSqA r k + eqSemiAxisSqB r k) * eqSemiAxisSqB r k := by rw [hS_sq]; ring
    exact mul_left_cancel₀ hab.ne' this
  ext
  · rw [optimalPoint_fst]; dsimp [X₁, S] at hX₁; linarith
  · rw [optimalPoint_snd]; dsimp [X₂, S] at hX₂; linarith

/-- Upper bound `Ω(D) ≤ Ω*` on total equilibrium metapopulation across all `D ≥ 0`. -/
theorem totalPop_le_optimalTotalPop {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D) :
    totalPop r k D ≤ optimalTotalPop r k := by
  rw [totalPop_def]
  exact sum_le_optimalTotalPop_of_onEquilibriumEllipse hr hk
    (onEquilibriumEllipse_of_mem_equilibriumSet hr hk
      (mem_equilibriumSet_iff.mpr (metapopField_coexistenceEq hr hk hD)))

/-- The optimal total population bound `Ω*` always satisfies `1 + k ≤ Ω*`. -/
theorem one_add_le_optimalTotalPop {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    1 + k ≤ optimalTotalPop r k := by
  calc 1 + k = totalPop r k 0 := (totalPop_zero_disp hr hk).symm
    _ ≤ optimalTotalPop r k := totalPop_le_optimalTotalPop hr hk le_rfl

/-- Equality `optimalTotalPop r k = 1 + k` holds if and only if the patches have equal intrinsic
growth rates (`r = 1`). -/
theorem optimalTotalPop_eq_one_add_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    optimalTotalPop r k = 1 + k ↔ r = 1 := by
  rw [optimalTotalPop_def]
  have hdiff : (1 + (r ^ 2 + 1) / r * k + k ^ 2) - (1 + k) ^ 2 = (r - 1) ^ 2 / r * k := by
    field_simp [hr.ne']; ring
  constructor
  · intro h
    have hsqrt : Real.sqrt (1 + (r ^ 2 + 1) / r * k + k ^ 2) = 1 + k := by linarith
    have hrad : 0 ≤ 1 + (r ^ 2 + 1) / r * k + k ^ 2 := by positivity
    have hsq : 1 + (r ^ 2 + 1) / r * k + k ^ 2 = (1 + k) ^ 2 := by
      rw [← hsqrt, Real.sq_sqrt hrad]
    have h0 : (r - 1) ^ 2 / r * k = 0 := by linarith
    rw [mul_eq_zero, div_eq_zero_iff] at h0
    have hsq0 := ((h0.resolve_right hk.ne').resolve_right hr.ne')
    linarith [sq_eq_zero_iff.mp hsq0]
  · rintro rfl
    have : 1 + ((1 : ℝ) ^ 2 + 1) / 1 * k + k ^ 2 = (1 + k) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]; ring

/-- Algebraic factorization `4 a² - (a + b) = k (1 + r k) (r + 1) (r - 1) / (4 r)`. -/
private lemma four_mul_eqSemiAxisSqA_sq_sub {r : ℝ} (hr : 0 < r) (k : ℝ) :
    4 * eqSemiAxisSqA r k ^ 2 - (eqSemiAxisSqA r k + eqSemiAxisSqB r k) =
      k * (1 + r * k) * (r + 1) * (r - 1) / (4 * r) := by
  rw [eqSemiAxisSqA_def, eqSemiAxisSqB_def]
  field_simp [hr.ne']; ring

/-- Numerator `(optimalPoint r k).1² - (optimalPoint r k).1` of `optimalDispersal r k` is
strictly positive if and only if `1 < r`. -/
theorem optimalPoint_sq_sub_pos_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    0 < (optimalPoint r k).1 ^ 2 - (optimalPoint r k).1 ↔ 1 < r := by
  have ha := eqSemiAxisSqA_pos hr hk
  have hab : 0 < eqSemiAxisSqA r k + eqSemiAxisSqB r k := add_pos ha (eqSemiAxisSqB_pos hr hk)
  set S := Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k)
  have hS : 0 < S := Real.sqrt_pos.mpr hab
  have hp1_pos : 0 < (optimalPoint r k).1 :=
    (mem_openQuadrant_iff.mp (optimalPoint_mem_openQuadrant hr hk)).1
  have hsum_pos : 0 < 2 * eqSemiAxisSqA r k / S + 1 := by positivity
  have hid : (optimalPoint r k).1 ^ 2 - (optimalPoint r k).1 =
      (optimalPoint r k).1 *
        ((4 * eqSemiAxisSqA r k ^ 2 - (eqSemiAxisSqA r k + eqSemiAxisSqB r k)) /
          (2 * S ^ 2 * (2 * eqSemiAxisSqA r k / S + 1))) := by
    have hS2 : S ^ 2 = eqSemiAxisSqA r k + eqSemiAxisSqB r k := Real.sq_sqrt hab.le
    have h1 : (optimalPoint r k).1 - 1 = (2 * eqSemiAxisSqA r k / S - 1) / 2 := by
      rw [optimalPoint_fst]; dsimp [S]; ring
    have h2 : (2 * eqSemiAxisSqA r k / S - 1) * (2 * eqSemiAxisSqA r k / S + 1) =
        (4 * eqSemiAxisSqA r k ^ 2 - (eqSemiAxisSqA r k + eqSemiAxisSqB r k)) / S ^ 2 := by
      rw [← hS2]; field_simp [hS.ne']; ring
    calc (optimalPoint r k).1 ^ 2 - (optimalPoint r k).1
      _ = (optimalPoint r k).1 * ((optimalPoint r k).1 - 1) := by ring
      _ = (optimalPoint r k).1 * ((2 * eqSemiAxisSqA r k / S - 1) / 2) := by rw [h1]
      _ = (optimalPoint r k).1 *
            (((2 * eqSemiAxisSqA r k / S - 1) * (2 * eqSemiAxisSqA r k / S + 1)) /
              (2 * (2 * eqSemiAxisSqA r k / S + 1))) := by
            field_simp [hsum_pos.ne']
      _ = _ := by rw [h2]; field_simp [hS.ne', hsum_pos.ne']
  rw [hid, four_mul_eqSemiAxisSqA_sq_sub hr k]
  have hden : 0 < 2 * S ^ 2 * (2 * eqSemiAxisSqA r k / S + 1) := by positivity
  have hpref : 0 < k * (1 + r * k) * (r + 1) := by positivity
  have h4r : 0 < 4 * r := by positivity
  rw [mul_pos_iff_of_pos_left hp1_pos, div_pos_iff_of_pos_right hden,
    div_pos_iff_of_pos_right h4r, mul_pos_iff_of_pos_left hpref, sub_pos]

/-- Numerator `(optimalPoint r k).1² - (optimalPoint r k).1` is strictly negative iff `r < 1`. -/
theorem optimalPoint_sq_sub_neg_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    (optimalPoint r k).1 ^ 2 - (optimalPoint r k).1 < 0 ↔ r < 1 := by
  have ha := eqSemiAxisSqA_pos hr hk
  have hab : 0 < eqSemiAxisSqA r k + eqSemiAxisSqB r k := add_pos ha (eqSemiAxisSqB_pos hr hk)
  set S := Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k)
  have hS : 0 < S := Real.sqrt_pos.mpr hab
  have hp1_pos : 0 < (optimalPoint r k).1 :=
    (mem_openQuadrant_iff.mp (optimalPoint_mem_openQuadrant hr hk)).1
  have hsum_pos : 0 < 2 * eqSemiAxisSqA r k / S + 1 := by positivity
  have hS2 : S ^ 2 = eqSemiAxisSqA r k + eqSemiAxisSqB r k := Real.sq_sqrt hab.le
  have hid : (optimalPoint r k).1 ^ 2 - (optimalPoint r k).1 =
      (optimalPoint r k).1 *
        (k * (1 + r * k) * (r + 1) * (r - 1) /
          (8 * r * S ^ 2 * (2 * eqSemiAxisSqA r k / S + 1))) := by
    have h1 : (optimalPoint r k).1 - 1 = (2 * eqSemiAxisSqA r k / S - 1) / 2 := by
      rw [optimalPoint_fst]; dsimp [S]; ring
    have h2 : (2 * eqSemiAxisSqA r k / S - 1) * (2 * eqSemiAxisSqA r k / S + 1) =
        (4 * eqSemiAxisSqA r k ^ 2 - (eqSemiAxisSqA r k + eqSemiAxisSqB r k)) / S ^ 2 := by
      rw [← hS2]; field_simp [hS.ne']; ring
    calc (optimalPoint r k).1 ^ 2 - (optimalPoint r k).1
      _ = (optimalPoint r k).1 * ((optimalPoint r k).1 - 1) := by ring
      _ = (optimalPoint r k).1 * ((2 * eqSemiAxisSqA r k / S - 1) / 2) := by rw [h1]
      _ = (optimalPoint r k).1 *
            (((2 * eqSemiAxisSqA r k / S - 1) * (2 * eqSemiAxisSqA r k / S + 1)) /
              (2 * (2 * eqSemiAxisSqA r k / S + 1))) := by
            field_simp [hsum_pos.ne']
      _ = (optimalPoint r k).1 *
            ((4 * eqSemiAxisSqA r k ^ 2 - (eqSemiAxisSqA r k + eqSemiAxisSqB r k)) /
              (2 * S ^ 2 * (2 * eqSemiAxisSqA r k / S + 1))) := by
            rw [h2]; field_simp [hS.ne', hsum_pos.ne']
      _ = _ := by
            rw [four_mul_eqSemiAxisSqA_sq_sub hr k]
            field_simp [hr.ne', hS.ne', hsum_pos.ne']
            ring
  rw [hid]
  have hden : 0 < 8 * r * S ^ 2 * (2 * eqSemiAxisSqA r k / S + 1) := by positivity
  have hpref : 0 < k * (1 + r * k) * (r + 1) := by positivity
  constructor <;> intro h
  · by_contra hge
    push Not at hge
    have hnn : 0 ≤ (optimalPoint r k).1 *
        (k * (1 + r * k) * (r + 1) * (r - 1) /
          (8 * r * S ^ 2 * (2 * eqSemiAxisSqA r k / S + 1))) :=
      mul_nonneg hp1_pos.le (div_nonneg (mul_nonneg hpref.le (sub_nonneg.mpr hge)) hden.le)
    linarith
  · exact mul_neg_of_pos_of_neg hp1_pos
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpref (sub_neg.mpr h)) hden)

/-- Numerator `(optimalPoint r k).1² - (optimalPoint r k).1` vanishes iff `r = 1`. -/
theorem optimalPoint_sq_sub_eq_zero_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    (optimalPoint r k).1 ^ 2 - (optimalPoint r k).1 = 0 ↔ r = 1 := by
  have hpos := optimalPoint_sq_sub_pos_iff hr hk
  have hneg := optimalPoint_sq_sub_neg_iff hr hk
  rcases lt_trichotomy ((optimalPoint r k).1 ^ 2 - (optimalPoint r k).1) 0 with h | h | h <;>
    rcases lt_trichotomy r 1 with hr1 | rfl | hr1
  · exact ⟨fun h0 ↦ absurd h0 h.ne, fun h0 ↦ absurd h0 hr1.ne⟩
  · exfalso; exact lt_irrefl (1 : ℝ) (hneg.mp h)
  · exfalso; linarith [hneg.mp h]
  · exfalso; exact h.not_lt (hneg.mpr hr1)
  · exact ⟨fun _ ↦ rfl, fun _ ↦ h⟩
  · exfalso; exact h.symm.not_lt (hpos.mpr hr1)
  · exfalso; linarith [hpos.mp h]
  · exfalso; exact lt_irrefl (1 : ℝ) (hpos.mp h)
  · exact ⟨fun h0 ↦ absurd h0 h.ne', fun h0 ↦ absurd h0 hr1.ne'⟩

/-- Exact difference-of-squares factorization governing the sign of
`(optimalPoint r k).2 - (optimalPoint r k).1`. -/
private lemma optimalPoint_diff_sq_identity {r : ℝ} (hr : 0 < r) (k : ℝ) :
    (k - 1) ^ 2 * (eqSemiAxisSqA r k + eqSemiAxisSqB r k) -
      4 * (eqSemiAxisSqA r k - eqSemiAxisSqB r k) ^ 2 =
      (1 + r * k) * k * (r - 1) * ((1 + 3 * r) * k - r * (3 + r)) / (4 * r ^ 2) := by
  rw [eqSemiAxisSqA_def, eqSemiAxisSqB_def]
  field_simp [hr.ne']; ring

/-- Denominator `(optimalPoint r k).2 - (optimalPoint r k).1` of `optimalDispersal r k` is
strictly positive if and only if `critCarryingCap r < k`. -/
theorem optimalPoint_snd_sub_fst_pos_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    0 < (optimalPoint r k).2 - (optimalPoint r k).1 ↔ critCarryingCap r < k := by
  have hab : 0 < eqSemiAxisSqA r k + eqSemiAxisSqB r k :=
    add_pos (eqSemiAxisSqA_pos hr hk) (eqSemiAxisSqB_pos hr hk)
  set S := Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k)
  have hS : 0 < S := Real.sqrt_pos.mpr hab
  set U := (k - 1) * S
  set V := 2 * (eqSemiAxisSqA r k - eqSemiAxisSqB r k)
  have hdiff : (optimalPoint r k).2 - (optimalPoint r k).1 = (U - V) / (2 * S) := by
    rw [optimalPoint_fst, optimalPoint_snd]; dsimp [U, V, S]
    field_simp [hS.ne']; ring
  have hV : V = (r - k) * (1 + r * k) / (2 * r) := by
    dsimp [V]; rw [eqSemiAxisSqA_def, eqSemiAxisSqB_def]; field_simp [hr.ne']; ring
  have hUV2 : U ^ 2 - V ^ 2 =
      (1 + r * k) * k * (r - 1) * ((1 + 3 * r) * k - r * (3 + r)) / (4 * r ^ 2) := by
    have hS2 : S ^ 2 = eqSemiAxisSqA r k + eqSemiAxisSqB r k := Real.sq_sqrt hab.le
    calc U ^ 2 - V ^ 2
      _ = (k - 1) ^ 2 * S ^ 2 - 4 * (eqSemiAxisSqA r k - eqSemiAxisSqB r k) ^ 2 := by
          dsimp [U, V]; ring
      _ = _ := by rw [hS2]; exact optimalPoint_diff_sq_identity hr k
  have h13r : 0 < 1 + 3 * r := by positivity
  rw [hdiff, div_pos_iff_of_pos_right (by positivity : 0 < 2 * S), critCarryingCap_def,
    div_lt_iff₀ h13r]
  rcases lt_trichotomy r 1 with hr1 | rfl | hr1
  · have hcrit_gt_r : r * (1 + 3 * r) < r * (3 + r) := by nlinarith
    have hcrit_lt_1 : r * (3 + r) < 1 * (1 + 3 * r) := by nlinarith
    by_cases hkr : k ≤ r
    · have hU_neg : U < 0 := mul_neg_of_neg_of_pos (by linarith) hS
      have hV_nonneg : 0 ≤ V := by rw [hV]; exact div_nonneg (by positivity) (by positivity)
      exact ⟨fun h ↦ by exfalso; linarith, fun h ↦ by exfalso; nlinarith⟩
    · push Not at hkr
      by_cases hk1 : 1 ≤ k
      · have hU_nonneg : 0 ≤ U := mul_nonneg (by linarith) hS.le
        have hV_neg : V < 0 := by
          rw [hV]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith)
            (by positivity)) (by positivity)
        exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by linarith⟩
      · push Not at hk1
        have hU_neg : U < 0 := mul_neg_of_neg_of_pos (by linarith) hS
        have hV_neg : V < 0 := by
          rw [hV]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith)
            (by positivity)) (by positivity)
        have hUV_sum : U + V < 0 := add_neg hU_neg hV_neg
        have hsign : 0 < U - V ↔ U ^ 2 - V ^ 2 < 0 := by
          rw [show U ^ 2 - V ^ 2 = (U - V) * (U + V) by ring]
          exact ⟨fun h ↦ mul_neg_of_pos_of_neg h hUV_sum,
            fun h ↦ by nlinarith⟩
        have h4r2 : 0 < 4 * r ^ 2 := by positivity
        have hpref : 0 < (1 + r * k) * k := by positivity
        have hrm1 : r - 1 < 0 := by linarith
        have hpref_neg : (1 + r * k) * k * (r - 1) < 0 := mul_neg_of_pos_of_neg hpref hrm1
        rw [hsign, hUV2]
        constructor <;> intro h
        · have hnum : (1 + r * k) * k * (r - 1) * ((1 + 3 * r) * k - r * (3 + r)) < 0 := by
            by_contra hge
            push Not at hge
            have hnn : 0 ≤ (1 + r * k) * k * (r - 1) * ((1 + 3 * r) * k - r * (3 + r)) /
                (4 * r ^ 2) := div_nonneg hge h4r2.le
            linarith
          nlinarith
        · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hpref_neg (by linarith)) h4r2
  · have hS1 : S = (1 + k) / 2 := by
      dsimp [S]
      have : eqSemiAxisSqA 1 k + eqSemiAxisSqB 1 k = ((1 + k) / 2) ^ 2 := by
        rw [eqSemiAxisSqA_def, eqSemiAxisSqB_def]; ring
      rw [this, Real.sqrt_sq (by positivity)]
    have hUV1 : U - V = k ^ 2 - 1 := by
      dsimp [U]; rw [hS1, hV]; norm_num; ring
    rw [hUV1]
    constructor <;> intro h <;> nlinarith
  · have hcrit_gt_1 : 1 * (1 + 3 * r) < r * (3 + r) := by nlinarith
    have hcrit_lt_r : r * (3 + r) < r * (1 + 3 * r) := by nlinarith
    by_cases hk1 : k ≤ 1
    · have hU_nonpos : U ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hS.le
      have hV_pos : 0 < V := by
        rw [hV]; exact div_pos (mul_pos (by linarith) (by positivity)) (by positivity)
      exact ⟨fun h ↦ by exfalso; linarith, fun h ↦ by exfalso; nlinarith⟩
    · push Not at hk1
      by_cases hkr : r ≤ k
      · have hU_pos : 0 < U := mul_pos (by linarith) hS
        have hV_nonpos : V ≤ 0 := by
          rw [hV]; exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity)
        exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by linarith⟩
      · push Not at hkr
        have hU_pos : 0 < U := mul_pos (by linarith) hS
        have hV_pos : 0 < V := by
          rw [hV]; exact div_pos (mul_pos (by linarith) (by positivity)) (by positivity)
        have hUV_sum : 0 < U + V := add_pos hU_pos hV_pos
        have hsign : 0 < U - V ↔ 0 < U ^ 2 - V ^ 2 := by
          rw [show U ^ 2 - V ^ 2 = (U - V) * (U + V) by ring]
          exact ⟨fun h ↦ mul_pos h hUV_sum, fun h ↦ by nlinarith⟩
        rw [hsign, hUV2, div_pos_iff_of_pos_right (by positivity : 0 < 4 * r ^ 2)]
        have hpref : 0 < (1 + r * k) * k * (r - 1) :=
          mul_pos (by positivity) (sub_pos.mpr hr1)
        rw [mul_pos_iff_of_pos_left hpref]
        constructor <;> intro h <;> linarith

/-- Critical carrying-capacity threshold `critCarryingCap r` is strictly positive for `r > 0`. -/
theorem critCarryingCap_pos {r : ℝ} (hr : 0 < r) : 0 < critCarryingCap r := by
  rw [critCarryingCap_def]; positivity

/-- Explicit evaluation `optimalPoint r (critCarryingCap r) = ((3 + r) / 4, (3 + r) / 4)` along
the critical curve `k = k*(r)`. -/
theorem optimalPoint_critCarryingCap {r : ℝ} (hr : 0 < r) :
    optimalPoint r (critCarryingCap r) = ((3 + r) / 4, (3 + r) / 4) := by
  have h13r : 0 < 1 + 3 * r := by positivity
  have hsum_sq : eqSemiAxisSqA r (critCarryingCap r) + eqSemiAxisSqB r (critCarryingCap r) =
      ((1 + r) ^ 2 / (1 + 3 * r)) ^ 2 := by
    rw [eqSemiAxisSqA_def, eqSemiAxisSqB_def, critCarryingCap_def]
    field_simp [hr.ne', h13r.ne']; ring
  have hsqrt : Real.sqrt
      (eqSemiAxisSqA r (critCarryingCap r) + eqSemiAxisSqB r (critCarryingCap r)) =
      (1 + r) ^ 2 / (1 + 3 * r) := by
    rw [hsum_sq, Real.sqrt_sq (by positivity)]
  have h1r : 1 + r ≠ 0 := by positivity
  ext
  · rw [optimalPoint_fst, hsqrt, eqSemiAxisSqA_def, critCarryingCap_def]
    field_simp [h13r.ne', h1r]; ring
  · rw [optimalPoint_snd, hsqrt, eqSemiAxisSqB_def, critCarryingCap_def]
    field_simp [hr.ne', h13r.ne', h1r]; ring

/-- Explicit evaluation `optimalTotalPop r (critCarryingCap r) = (3 + r) / 2` along
`k = k*(r)`. -/
theorem optimalTotalPop_critCarryingCap {r : ℝ} (hr : 0 < r) :
    optimalTotalPop r (critCarryingCap r) = (3 + r) / 2 := by
  rw [← optimalPoint_sum hr (critCarryingCap_pos hr), optimalPoint_critCarryingCap hr]
  ring

/-- Denominator `(optimalPoint r k).2 - (optimalPoint r k).1` is strictly negative iff
`k < critCarryingCap r`. -/
theorem optimalPoint_snd_sub_fst_neg_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    (optimalPoint r k).2 - (optimalPoint r k).1 < 0 ↔ k < critCarryingCap r := by
  constructor
  · intro h
    by_contra hge
    push Not at hge
    rcases hge.eq_or_lt with rfl | hgt
    · rw [optimalPoint_critCarryingCap hr, sub_self] at h
      exact lt_irrefl 0 h
    · exact not_lt_of_gt h ((optimalPoint_snd_sub_fst_pos_iff hr hk).mpr hgt)
  · intro hlt
    have hnot_pos : ¬ 0 < (optimalPoint r k).2 - (optimalPoint r k).1 := by
      rw [optimalPoint_snd_sub_fst_pos_iff hr hk]; linarith
    rcases lt_trichotomy ((optimalPoint r k).2 - (optimalPoint r k).1) 0 with h | heq | h
    · exact h
    · exfalso
      have hab : 0 < eqSemiAxisSqA r k + eqSemiAxisSqB r k :=
        add_pos (eqSemiAxisSqA_pos hr hk) (eqSemiAxisSqB_pos hr hk)
      set S := Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k)
      have hS : 0 < S := Real.sqrt_pos.mpr hab
      have hUV : (k - 1) * S = 2 * (eqSemiAxisSqA r k - eqSemiAxisSqB r k) := by
        rw [optimalPoint_fst, optimalPoint_snd] at heq
        have h0 : eqSemiAxisSqB r k - eqSemiAxisSqA r k + (k - 1) / 2 * S = 0 := by
          dsimp [S]; field_simp [hS.ne'] at heq ⊢; linarith
        linarith
      have hsq0 : (k - 1) ^ 2 * (eqSemiAxisSqA r k + eqSemiAxisSqB r k) -
          4 * (eqSemiAxisSqA r k - eqSemiAxisSqB r k) ^ 2 = 0 := by
        rw [← Real.sq_sqrt hab.le]
        dsimp [S] at hUV
        linear_combination ((k - 1) * S + 2 * (eqSemiAxisSqA r k - eqSemiAxisSqB r k)) * hUV
      rw [optimalPoint_diff_sq_identity hr k, div_eq_zero_iff] at hsq0
      have hprod := hsq0.resolve_right (by positivity : 4 * r ^ 2 ≠ 0)
      rcases mul_eq_zero.mp hprod with hrm1 | hlin
      · have hr_eq : r = 1 := by
          have := (mul_eq_zero.mp hrm1).resolve_left (by positivity : (1 + r * k) * k ≠ 0)
          linarith
        subst hr_eq
        rw [optimalPoint_fst, optimalPoint_snd] at heq
        have hS1 : Real.sqrt (eqSemiAxisSqA 1 k + eqSemiAxisSqB 1 k) = (1 + k) / 2 := by
          have : eqSemiAxisSqA 1 k + eqSemiAxisSqB 1 k = ((1 + k) / 2) ^ 2 := by
            rw [eqSemiAxisSqA_def, eqSemiAxisSqB_def]; ring
          rw [this, Real.sqrt_sq (by positivity)]
        rw [hS1, eqSemiAxisSqA_def, eqSemiAxisSqB_def] at heq
        have hk_eq : k = 1 := by field_simp [(by positivity : 1 + k ≠ 0)] at heq; nlinarith
        rw [hk_eq, critCarryingCap_def] at hlt
        norm_num at hlt
      · rw [critCarryingCap_def, lt_div_iff₀ (by positivity)] at hlt
        linarith
    · exact False.elim (hnot_pos h)

/-- Coordinates of `optimalPoint r k` coincide if and only if `k = critCarryingCap r`. -/
theorem optimalPoint_fst_eq_snd_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    (optimalPoint r k).1 = (optimalPoint r k).2 ↔ k = critCarryingCap r := by
  constructor
  · intro heq
    rcases lt_trichotomy k (critCarryingCap r) with hlt | h | hgt
    · have := (optimalPoint_snd_sub_fst_neg_iff hr hk).mpr hlt; linarith
    · exact h
    · have := (optimalPoint_snd_sub_fst_pos_iff hr hk).mpr hgt; linarith
  · rintro rfl
    rw [optimalPoint_critCarryingCap hr]

/-- When `k ≠ critCarryingCap r`, `optimalPoint r k` is an equilibrium in `(0, ∞)²` at
`optimalDispersal r k` with coordinate sum `optimalTotalPop r k`. -/
theorem optimalPoint_mem_equilibriumSet_optimalDispersal {r k : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hk_crit : k ≠ critCarryingCap r) :
    optimalPoint r k ∈ equilibriumSet r k (optimalDispersal r k) ∩ openQuadrant ∧
      (optimalPoint r k).1 + (optimalPoint r k).2 = optimalTotalPop r k := by
  have hne : (optimalPoint r k).1 ≠ (optimalPoint r k).2 :=
    mt (optimalPoint_fst_eq_snd_iff hr hk).mp hk_crit
  rw [optimalDispersal_def]
  exact ⟨⟨mem_equilibriumSet_ellipseDispersal hr hk (onEquilibriumEllipse_optimalPoint hr hk) hne,
    optimalPoint_mem_openQuadrant hr hk⟩, optimalPoint_sum hr hk⟩

/-- Repaired finite-dispersal attainment characterization: there exists a real dispersal rate `D`
and an equilibrium `p ∈ equilibriumSet r k D` summing to `optimalTotalPop r k` if and only if
`r = 1 ∨ k ≠ critCarryingCap r`. -/
theorem exists_equilibrium_eq_optimalTotalPop_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    (∃ (D : ℝ) (p : ℝ × ℝ), p ∈ equilibriumSet r k D ∧ p.1 + p.2 = optimalTotalPop r k) ↔
      r = 1 ∨ k ≠ critCarryingCap r := by
  constructor
  · rintro ⟨D, p, hp_eq, hp_sum⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hr_ne, rfl⟩ := hnot
    have hp_ell := onEquilibriumEllipse_of_mem_equilibriumSet hr (critCarryingCap_pos hr) hp_eq
    have hp_opt := (sum_eq_optimalTotalPop_iff_of_onEquilibriumEllipse hr
      (critCarryingCap_pos hr) hp_ell).mp hp_sum
    rw [hp_opt, optimalPoint_critCarryingCap hr, mem_equilibriumSet_iff] at hp_eq
    have h1 := congr_arg Prod.fst hp_eq
    simp only [metapopField_fst, sub_self, mul_zero, add_zero] at h1
    have h3r : (3 + r) / 4 ≠ 0 := by positivity
    have h1mr : 1 - (3 + r) / 4 = 0 := (mul_eq_zero.mp h1).resolve_left h3r
    exact hr_ne (by linarith)
  · rintro (rfl | hk_crit)
    · refine ⟨0, (1, k), ?_, ?_⟩
      · exact (coexistenceEq_zero_disp zero_lt_one hk) ▸
          (mem_equilibriumSet_iff.mpr (metapopField_coexistenceEq zero_lt_one hk le_rfl))
      · simp [(optimalTotalPop_eq_one_add_iff zero_lt_one hk).mpr rfl]
    · exact ⟨optimalDispersal r k, optimalPoint r k,
        (optimalPoint_mem_equilibriumSet_optimalDispersal hr hk hk_crit).1.1,
        optimalPoint_sum hr hk⟩

/-- At `r = 1, k = 1`, `totalPop 1 1 D = optimalTotalPop 1 1 = 2` for every `D ≥ 0`. -/
theorem totalPop_one_one_eq_optimalTotalPop {D : ℝ} (hD : 0 ≤ D) :
    totalPop 1 1 D = optimalTotalPop 1 1 ∧ optimalTotalPop 1 1 = 2 := by
  have hopt : optimalTotalPop 1 1 = 2 := by
    simpa [one_add_one_eq_two] using
      (optimalTotalPop_eq_one_add_iff zero_lt_one zero_lt_one).mpr rfl
  rw [totalPop_def, (coexistenceEq_of_k_eq_one zero_lt_one hD).2, hopt]
  norm_num

/-- When `r ≠ 1` and `k = critCarryingCap r`, `totalPop r k D < optimalTotalPop r k` strictly
for every `D ≥ 0`. -/
theorem totalPop_lt_optimalTotalPop_of_critCarryingCap {r D : ℝ}
    (hr : 0 < r) (hr1 : r ≠ 1) (hD : 0 ≤ D) :
    totalPop r (critCarryingCap r) D < optimalTotalPop r (critCarryingCap r) := by
  have hk := critCarryingCap_pos hr
  refine lt_of_le_of_ne (totalPop_le_optimalTotalPop hr hk hD) fun heq ↦ ?_
  have hex : ∃ (D' : ℝ) (p : ℝ × ℝ), p ∈ equilibriumSet r (critCarryingCap r) D' ∧
      p.1 + p.2 = optimalTotalPop r (critCarryingCap r) :=
    ⟨D, coexistenceEq r (critCarryingCap r) D,
      mem_equilibriumSet_iff.mpr (metapopField_coexistenceEq hr hk hD),
      ((totalPop_apply r (critCarryingCap r) D).symm.trans heq)⟩
  rcases (exists_equilibrium_eq_optimalTotalPop_iff hr hk).mp hex with rfl | hne
  · exact hr1 rfl
  · exact hne rfl

/-- Counterexample for `README.md#formalization-notes` §3 at `(r, k) = (3 / 2, 27 / 22)`:
`k = critCarryingCap (3/2)`
with `r ≠ 1`, so `optimalPoint = (9/8, 9/8)` and `optimalTotalPop = 9/4` is never attained at
any finite `D ∈ ℝ`. -/
theorem thm_odr_attainment_counterexample :
    critCarryingCap (3 / 2) = 27 / 22 ∧
      optimalPoint (3 / 2) (27 / 22) = (9 / 8, 9 / 8) ∧
      optimalTotalPop (3 / 2) (27 / 22) = 9 / 4 ∧
      (¬ ∃ (D : ℝ) (p : ℝ × ℝ), p ∈ equilibriumSet (3 / 2) (27 / 22) D ∧
        p.1 + p.2 = optimalTotalPop (3 / 2) (27 / 22)) ∧
      ∀ D ≥ 0, totalPop (3 / 2) (27 / 22) D < optimalTotalPop (3 / 2) (27 / 22) := by
  have hcrit : critCarryingCap (3 / 2) = 27 / 22 := by rw [critCarryingCap_def]; norm_num
  have hr : (0 : ℝ) < 3 / 2 := by norm_num
  have hk : (0 : ℝ) < 27 / 22 := by norm_num
  refine ⟨hcrit, ?_, ?_, ?_, ?_⟩
  · rw [← hcrit, optimalPoint_critCarryingCap hr]; norm_num
  · rw [← hcrit, optimalTotalPop_critCarryingCap hr]; norm_num
  · rw [exists_equilibrium_eq_optimalTotalPop_iff hr hk]
    push Not; exact ⟨by norm_num, hcrit.symm⟩
  · intro D hD
    rw [← hcrit]
    exact totalPop_lt_optimalTotalPop_of_critCarryingCap hr (by norm_num) hD

/-! ### 4. Parameter-Space Regimes of `totalPop`, Remark 5, and Dimensional Pullback -/

/-- Positive sign characterization `optimalDispersal r k > 0` iff
`(1 < r ∧ critCarryingCap r < k) ∨ (r < 1 ∧ k < critCarryingCap r)`. -/
theorem optimalDispersal_pos_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    0 < optimalDispersal r k ↔
      (1 < r ∧ critCarryingCap r < k) ∨ (r < 1 ∧ k < critCarryingCap r) := by
  rw [optimalDispersal_def, ellipseDispersal_apply, div_pos_iff,
    optimalPoint_sq_sub_pos_iff hr hk, optimalPoint_sq_sub_neg_iff hr hk,
    optimalPoint_snd_sub_fst_pos_iff hr hk, optimalPoint_snd_sub_fst_neg_iff hr hk]

/-- Characterization of positive finite optimal dispersal `D* = optimalDispersal r k` achieving
`optimalTotalPop r k`. -/
theorem exists_pos_disp_eq_optimalTotalPop_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    (0 < optimalDispersal r k ∧
        totalPop r k (optimalDispersal r k) = optimalTotalPop r k) ↔
      (1 < r ∧ critCarryingCap r < k) ∨ (r < 1 ∧ k < critCarryingCap r) := by
  refine ⟨fun h ↦ (optimalDispersal_pos_iff hr hk).mp h.1, fun hreg ↦ ?_⟩
  have hk_crit : k ≠ critCarryingCap r := by
    rcases hreg with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h.ne'; exact h.ne]
  have hD_pos : 0 < optimalDispersal r k := (optimalDispersal_pos_iff hr hk).mpr hreg
  have hmem := (optimalPoint_mem_equilibriumSet_optimalDispersal hr hk hk_crit).1
  rw [← coexistenceSet_def] at hmem
  have hcoex : coexistenceEq r k (optimalDispersal r k) = optimalPoint r k :=
    ((coexistenceEq_eq_iff hr hk hD_pos.le).mpr hmem).symm
  exact ⟨hD_pos, by rw [totalPop_def, hcoex, optimalPoint_sum hr hk]⟩

/-- Full characterization of existence of `D > 0` with `totalPop r k D = optimalTotalPop r k`. -/
theorem exists_pos_totalPop_eq_optimalTotalPop_iff {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    (∃ D > 0, totalPop r k D = optimalTotalPop r k) ↔
      (r = 1 ∧ k = 1) ∨ (1 < r ∧ critCarryingCap r < k) ∨ (r < 1 ∧ k < critCarryingCap r) := by
  constructor
  · rintro ⟨D, hD, hsum⟩
    set p := coexistenceEq r k D
    have hp_coex := coexistenceEq_mem hr hk hD.le
    have hp_eq_set : p ∈ equilibriumSet r k D :=
      mem_equilibriumSet_iff.mpr (metapopField_coexistenceEq hr hk hD.le)
    have hp_opt : p = optimalPoint r k :=
      (sum_eq_optimalTotalPop_iff_of_onEquilibriumEllipse hr hk
        (onEquilibriumEllipse_of_mem_equilibriumSet hr hk hp_eq_set)).mp
        ((totalPop_apply r k D).symm.trans hsum)
    by_cases hk1 : k = 1
    · subst hk1
      have hp11 : p = (1, 1) := (coexistenceEq_of_k_eq_one hr hD.le).2
      have hopt1 : (optimalPoint r 1).1 = 1 := by rw [← hp_opt, hp11]
      have h0 : (optimalPoint r 1).1 ^ 2 - (optimalPoint r 1).1 = 0 := by rw [hopt1]; ring
      exact Or.inl ⟨(optimalPoint_sq_sub_eq_zero_iff hr zero_lt_one).mp h0, rfl⟩
    · have hp_ne : p.1 ≠ p.2 := by
        rcases lt_or_gt_of_ne hk1 with hlt | hgt
        · exact ((coexistenceEq_lt_of_k_lt_one hr hk hlt hD).2.1).ne'
        · exact ((coexistenceEq_lt_of_one_lt_k hr hgt hD).2.1).ne
      have hD_eq : D = optimalDispersal r k := by
        rw [optimalDispersal_def, ← hp_opt]
        exact eq_ellipseDispersal_of_mem_equilibriumSet hp_eq_set hp_ne
      rw [hD_eq] at hD
      exact Or.inr ((optimalDispersal_pos_iff hr hk).mp hD)
  · rintro (⟨rfl, rfl⟩ | hreg)
    · exact ⟨1, zero_lt_one, (totalPop_one_one_eq_optimalTotalPop zero_le_one).1⟩
    · obtain ⟨hD_pos, htot⟩ := (exists_pos_disp_eq_optimalTotalPop_iff hr hk).mpr hreg
      exact ⟨optimalDispersal r k, hD_pos, htot⟩

/-- For `D > 0` and `k ≠ 1`, `deriv (totalPop r k) D = 0` holds only if
`coexistenceEq r k D = optimalPoint r k`. -/
private lemma coexistenceEq_eq_optimalPoint_of_deriv_eq_zero {r k D : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hk1 : k ≠ 1) (hD : 0 < D)
    (hderiv : deriv (totalPop r k) D = 0) :
    coexistenceEq r k D = optimalPoint r k := by
  set p := coexistenceEq r k D
  have hp_ne : p.1 ≠ p.2 := by
    rcases lt_or_gt_of_ne hk1 with hlt | hgt
    · exact ((coexistenceEq_lt_of_k_lt_one hr hk hlt hD).2.1).ne'
    · exact ((coexistenceEq_lt_of_one_lt_k hr hgt hD).2.1).ne
  rw [deriv_totalPop hr hk hD, div_eq_zero_iff] at hderiv
  have hnum := hderiv.resolve_right (coexistenceJacDet_pos hr hk hD.le).ne'
  have hlag : (p.1 - 1 / 2) - (r / k) * (p.2 - k / 2) = 0 := by
    have h2ne : 2 * (p.1 - p.2) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hp_ne)
    exact (mul_eq_zero.mp hnum).resolve_left h2ne
  have ha := eqSemiAxisSqA_pos hr hk
  have hb := eqSemiAxisSqB_pos hr hk
  have hab : 0 < eqSemiAxisSqA r k + eqSemiAxisSqB r k := add_pos ha hb
  have hrel : eqSemiAxisSqB r k * (p.1 - 1 / 2) = eqSemiAxisSqA r k * (p.2 - k / 2) := by
    have hrk := eqSemiAxisSqA_div_eqSemiAxisSqB hr hk
    rw [← hrk] at hlag
    field_simp [hb.ne'] at hlag
    linarith
  have hp_ell := onEquilibriumEllipse_iff.mp
    (onEquilibriumEllipse_of_mem_equilibriumSet hr hk
      (mem_equilibriumSet_iff.mpr (metapopField_coexistenceEq hr hk hD.le)))
  have hcs : ((p.1 - 1 / 2) + (p.2 - k / 2)) ^ 2 = eqSemiAxisSqA r k + eqSemiAxisSqB r k := by
    have : (eqSemiAxisSqA r k + eqSemiAxisSqB r k) - ((p.1 - 1 / 2) + (p.2 - k / 2)) ^ 2 =
        (eqSemiAxisSqB r k * (p.1 - 1 / 2) - eqSemiAxisSqA r k * (p.2 - k / 2)) ^ 2 /
          (eqSemiAxisSqA r k * eqSemiAxisSqB r k) := by
      calc (eqSemiAxisSqA r k + eqSemiAxisSqB r k) - ((p.1 - 1 / 2) + (p.2 - k / 2)) ^ 2
        _ = ((p.1 - 1 / 2) ^ 2 / eqSemiAxisSqA r k + (p.2 - k / 2) ^ 2 / eqSemiAxisSqB r k) *
              (eqSemiAxisSqA r k + eqSemiAxisSqB r k) -
              ((p.1 - 1 / 2) + (p.2 - k / 2)) ^ 2 := by rw [hp_ell, one_mul]
        _ = _ := by field_simp [ha.ne', hb.ne']; ring
    rw [hrel, sub_self] at this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at this
    linarith
  have hp_pos_sum : 0 < p.1 + p.2 :=
    add_pos (coexistenceEq_fst_pos hr hk hD.le) (coexistenceEq_snd_pos hr hk hD.le)
  have hS_ge : (1 + k) / 2 ≤ Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) := by
    have := one_add_le_optimalTotalPop hr hk
    have := sqrt_semiAxisSum_add_eq_optimalTotalPop hr hk
    linarith
  have hX_nonneg : 0 < (p.1 - 1 / 2) + (p.2 - k / 2) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (hcs.trans (Real.sq_sqrt hab.le).symm) with hpos | hneg
    · rw [hpos]; exact Real.sqrt_pos.mpr hab
    · exfalso; linarith
  have hX_eq : (p.1 - 1 / 2) + (p.2 - k / 2) =
      Real.sqrt (eqSemiAxisSqA r k + eqSemiAxisSqB r k) := by
    rw [← abs_of_pos hX_nonneg, ← Real.sqrt_sq_eq_abs, hcs]
  have hsum_opt : p.1 + p.2 = optimalTotalPop r k := by
    rw [← sqrt_semiAxisSum_add_eq_optimalTotalPop hr hk]; linarith
  exact (sum_eq_optimalTotalPop_iff_of_onEquilibriumEllipse hr hk
    (onEquilibriumEllipse_iff.mpr hp_ell)).mp hsum_opt

/-- Continuity of the derivative expression of `totalPop r k` on `[0, ∞)` (agreeing with
`derivWithin (totalPop r k) (Ici 0) 0` at `0` and `deriv (totalPop r k) D` on `(0, ∞)`). -/
private lemma continuousOn_derivFormula {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    ContinuousOn (fun D ↦
      2 * ((coexistenceEq r k D).1 - (coexistenceEq r k D).2) *
        (((coexistenceEq r k D).1 - 1 / 2) -
          (r / k) * ((coexistenceEq r k D).2 - k / 2)) /
        coexistenceJacDet r k D) (Ici 0) := by
  have hc := continuousOn_coexistenceEq hr hk
  have hnum : ContinuousOn (fun D ↦
      2 * ((coexistenceEq r k D).1 - (coexistenceEq r k D).2) *
        (((coexistenceEq r k D).1 - 1 / 2) -
          (r / k) * ((coexistenceEq r k D).2 - k / 2))) (Ici 0) :=
    (continuousOn_const.mul (hc.fst.sub hc.snd)).mul
      ((hc.fst.sub continuousOn_const).sub
        (continuousOn_const.mul (hc.snd.sub continuousOn_const)))
  have hden : ContinuousOn (coexistenceJacDet r k) (Ici 0) := by
    rw [funext (coexistenceJacDet_def r k)]
    exact (((continuousOn_const.mul hc.fst).add continuousOn_id).sub continuousOn_const).mul
      (((continuousOn_const.mul hc.snd).add continuousOn_id).sub continuousOn_const) |>.sub
      (continuousOn_id.pow 2)
  exact hnum.div hden fun D hD ↦ (coexistenceJacDet_pos hr hk hD).ne'

/-- In both symmetric grey parameter wedges `(r < 1 ∧ critCarryingCap r ≤ k < 1)` and
`(1 < r ∧ 1 < k ≤ critCarryingCap r)`, `deriv (totalPop r k) D > 0` and `1 + k < totalPop r k D`
for all `D > 0`. -/
theorem deriv_totalPop_pos_of_grey_region {r k D : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hgrey : (r < 1 ∧ critCarryingCap r ≤ k ∧ k < 1) ∨
      (1 < r ∧ 1 < k ∧ k ≤ critCarryingCap r))
    (hD : 0 < D) :
    0 < deriv (totalPop r k) D ∧ 1 + k < totalPop r k D := by
  have hk1 : k ≠ 1 := by
    rcases hgrey with ⟨_, _, h⟩ | ⟨_, h, _⟩
    · exact h.ne
    · exact h.ne'
  have hno_zero : ∀ s > 0, deriv (totalPop r k) s ≠ 0 := by
    intro s hs h0
    have hp_opt := coexistenceEq_eq_optimalPoint_of_deriv_eq_zero hr hk hk1 hs h0
    have hex : ∃ D' > 0, totalPop r k D' = optimalTotalPop r k :=
      ⟨s, hs, by rw [totalPop_def, hp_opt, optimalPoint_sum hr hk]⟩
    rcases (exists_pos_totalPop_eq_optimalTotalPop_iff hr hk).mp hex with
        ⟨_, rfl⟩ | ⟨hr1, hkc⟩ | ⟨hr1, hkc⟩
    · exact hk1 rfl
    · rcases hgrey with ⟨h, _, _⟩ | ⟨_, _, h⟩ <;> linarith
    · rcases hgrey with ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> linarith
  have hpos_all : ∀ s > 0, 0 < deriv (totalPop r k) s := by
    intro s hs
    let g : ℝ → ℝ := fun t ↦
      2 * ((coexistenceEq r k t).1 - (coexistenceEq r k t).2) *
        (((coexistenceEq r k t).1 - 1 / 2) -
          (r / k) * ((coexistenceEq r k t).2 - k / 2)) /
        coexistenceJacDet r k t
    have hg0 : 0 < g 0 := by
      have hg0_eq : g 0 = (1 / r - 1) * (1 - k) := by
        dsimp [g]
        rw [coexistenceJacDet_def, coexistenceEq_zero_disp hr hk]
        have hden : (2 * (1 : ℝ) + 0 - 1) * (2 * (r / k) * k + 0 - r) - 0 ^ 2 = r := by
          field_simp [hk.ne']; ring
        rw [hden]; field_simp [hr.ne']; ring
      rw [hg0_eq]
      rcases hgrey with ⟨hr1, _, hklt⟩ | ⟨hr1, hkgt, _⟩
      · exact mul_pos (sub_pos.mpr ((one_lt_div hr).mpr hr1)) (sub_pos.mpr hklt)
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr ((div_lt_one hr).mpr hr1)) (sub_neg.mpr hkgt)
    have hgs_eq : g s = deriv (totalPop r k) s := (deriv_totalPop hr hk hs).symm
    by_contra hle
    push Not at hle
    have hgs_lt : g s < 0 := lt_of_le_of_ne (hgs_eq.trans_le hle) (hgs_eq ▸ hno_zero s hs)
    have hg_cont : ContinuousOn g (Icc 0 s) :=
      (continuousOn_derivFormula hr hk).mono Icc_subset_Ici_self
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hs.le hg_cont ⟨hgs_lt.le, hg0.le⟩
    have hc_pos : 0 < c := lt_of_le_of_ne hc_mem.1 (by rintro rfl; linarith)
    exact hno_zero c hc_pos ((deriv_totalPop hr hk hc_pos).trans hc0)
  have hmono : StrictMonoOn (totalPop r k) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) (continuousOn_totalPop hr hk) ?_
    rw [interior_Ici]
    exact fun s hs ↦ hpos_all s hs
  refine ⟨hpos_all D hD, ?_⟩
  rw [← totalPop_zero_disp hr hk]
  exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hD.le) hD

/-- Along the carrying-capacity symmetry line `k = 1`, `totalPop r 1 D = 2` is constant for all
`r > 0` and `D ≥ 0`. -/
theorem totalPop_eq_two_of_k_eq_one {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) :
    totalPop r 1 D = 2 := by
  rw [totalPop_def, (coexistenceEq_of_k_eq_one hr hD).2]; norm_num

/-- In all detrimental dispersal regimes `(r < 1 ∧ 1 < k) ∨ (1 < r ∧ k < 1) ∨ (r = 1 ∧ k ≠ 1)`,
`deriv (totalPop r k) D < 0` and `totalPop r k D < 1 + k` for every `D > 0`. -/
theorem totalPop_lt_one_add_of_detrimental {r k D : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hdet : (r < 1 ∧ 1 < k) ∨ (1 < r ∧ k < 1) ∨ (r = 1 ∧ k ≠ 1)) (hD : 0 < D) :
    deriv (totalPop r k) D < 0 ∧ totalPop r k D < 1 + k := by
  have hneg_all : ∀ s > 0, deriv (totalPop r k) s < 0 := by
    intro s hs
    rcases hdet with hskew | hskew | ⟨rfl, hk1⟩
    · have hk1 : k ≠ 1 := hskew.2.ne'
      have hcrit_lt_1 : critCarryingCap r < 1 := by
        rw [critCarryingCap_def, div_lt_one (by positivity)]; nlinarith [hskew.1]
      have hno_zero : ∀ t > 0, deriv (totalPop r k) t ≠ 0 := by
        intro t ht h0
        have hp_opt := coexistenceEq_eq_optimalPoint_of_deriv_eq_zero hr hk hk1 ht h0
        have hex : ∃ D' > 0, totalPop r k D' = optimalTotalPop r k :=
          ⟨t, ht, by rw [totalPop_def, hp_opt, optimalPoint_sum hr hk]⟩
        rcases (exists_pos_totalPop_eq_optimalTotalPop_iff hr hk).mp hex with
            ⟨_, rfl⟩ | ⟨hr1, _⟩ | ⟨_, hkc⟩
        · exact hk1 rfl
        · linarith [hskew.1]
        · linarith [hskew.2]
      let g : ℝ → ℝ := fun t ↦
        2 * ((coexistenceEq r k t).1 - (coexistenceEq r k t).2) *
          (((coexistenceEq r k t).1 - 1 / 2) -
            (r / k) * ((coexistenceEq r k t).2 - k / 2)) /
          coexistenceJacDet r k t
      have hg0 : g 0 < 0 := by
        have hg0_eq : g 0 = (1 / r - 1) * (1 - k) := by
          dsimp [g]; rw [coexistenceJacDet_def, coexistenceEq_zero_disp hr hk]
          have hden : (2 * (1 : ℝ) + 0 - 1) * (2 * (r / k) * k + 0 - r) - 0 ^ 2 = r := by
            field_simp [hk.ne']; ring
          rw [hden]; field_simp [hr.ne']; ring
        rw [hg0_eq]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr ((one_lt_div hr).mpr hskew.1))
          (sub_neg.mpr hskew.2)
      have hgs_eq : g s = deriv (totalPop r k) s := (deriv_totalPop hr hk hs).symm
      by_contra hge
      push Not at hge
      have hgs_gt : 0 < g s := lt_of_lt_of_le
        (lt_of_le_of_ne hge (Ne.symm (hno_zero s hs))) hgs_eq.symm.le
      have hg_cont : ContinuousOn g (Icc 0 s) :=
        (continuousOn_derivFormula hr hk).mono Icc_subset_Ici_self
      obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hs.le hg_cont ⟨hg0.le, hgs_gt.le⟩
      have hc_pos : 0 < c := lt_of_le_of_ne hc_mem.1 (by rintro rfl; linarith)
      exact hno_zero c hc_pos ((deriv_totalPop hr hk hc_pos).trans hc0)
    · have hk1 : k ≠ 1 := hskew.2.ne
      have h1_lt_crit : 1 < critCarryingCap r := by
        rw [critCarryingCap_def, one_lt_div (by positivity)]; nlinarith [hskew.1]
      have hno_zero : ∀ t > 0, deriv (totalPop r k) t ≠ 0 := by
        intro t ht h0
        have hp_opt := coexistenceEq_eq_optimalPoint_of_deriv_eq_zero hr hk hk1 ht h0
        have hex : ∃ D' > 0, totalPop r k D' = optimalTotalPop r k :=
          ⟨t, ht, by rw [totalPop_def, hp_opt, optimalPoint_sum hr hk]⟩
        rcases (exists_pos_totalPop_eq_optimalTotalPop_iff hr hk).mp hex with
            ⟨_, rfl⟩ | ⟨_, hkc⟩ | ⟨hr1, _⟩
        · exact hk1 rfl
        · linarith [hskew.2]
        · linarith [hskew.1]
      let g : ℝ → ℝ := fun t ↦
        2 * ((coexistenceEq r k t).1 - (coexistenceEq r k t).2) *
          (((coexistenceEq r k t).1 - 1 / 2) -
            (r / k) * ((coexistenceEq r k t).2 - k / 2)) /
          coexistenceJacDet r k t
      have hg0 : g 0 < 0 := by
        have hg0_eq : g 0 = (1 / r - 1) * (1 - k) := by
          dsimp [g]; rw [coexistenceJacDet_def, coexistenceEq_zero_disp hr hk]
          have hden : (2 * (1 : ℝ) + 0 - 1) * (2 * (r / k) * k + 0 - r) - 0 ^ 2 = r := by
            field_simp [hk.ne']; ring
          rw [hden]; field_simp [hr.ne']; ring
        rw [hg0_eq]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr ((div_lt_one hr).mpr hskew.1))
          (sub_pos.mpr hskew.2)
      have hgs_eq : g s = deriv (totalPop r k) s := (deriv_totalPop hr hk hs).symm
      by_contra hge
      push Not at hge
      have hgs_gt : 0 < g s := lt_of_lt_of_le
        (lt_of_le_of_ne hge (Ne.symm (hno_zero s hs))) hgs_eq.symm.le
      have hg_cont : ContinuousOn g (Icc 0 s) :=
        (continuousOn_derivFormula hr hk).mono Icc_subset_Ici_self
      obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hs.le hg_cont ⟨hg0.le, hgs_gt.le⟩
      have hc_pos : 0 < c := lt_of_le_of_ne hc_mem.1 (by rintro rfl; linarith)
      exact hno_zero c hc_pos ((deriv_totalPop hr hk hc_pos).trans hc0)
    · rw [deriv_totalPop zero_lt_one hk hs]
      have hdet_pos := coexistenceJacDet_pos zero_lt_one hk hs.le
      refine div_neg_of_neg_of_pos ?_ hdet_pos
      set p := coexistenceEq 1 k s
      have hsimp : 2 * (p.1 - p.2) * ((p.1 - 1 / 2) - (1 / k) * (p.2 - k / 2)) =
          2 * (p.1 - p.2) * (p.1 - p.2 / k) := by
        field_simp [hk.ne']; ring
      rw [hsimp]
      rcases lt_or_gt_of_ne hk1 with hlt | hgt
      · obtain ⟨hp2k, hp21, hp11⟩ := coexistenceEq_lt_of_k_lt_one zero_lt_one hk hlt hs
        have h1 : 0 < 2 * (p.1 - p.2) := by linarith
        have h2 : p.1 - p.2 / k < 0 := by
          have : 1 < p.2 / k := (one_lt_div hk).mpr hp2k
          linarith
        exact mul_neg_of_pos_of_neg h1 h2
      · obtain ⟨hp11, hp12, hp2k⟩ := coexistenceEq_lt_of_one_lt_k zero_lt_one hgt hs
        have h1 : 2 * (p.1 - p.2) < 0 := by linarith
        have h2 : 0 < p.1 - p.2 / k := by
          have : p.2 / k < 1 := (div_lt_one hk).mpr hp2k
          linarith
        exact mul_neg_of_neg_of_pos h1 h2
  have hanti : StrictAntiOn (totalPop r k) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici (0 : ℝ)) (continuousOn_totalPop hr hk) ?_
    rw [interior_Ici]
    exact fun s hs ↦ hneg_all s hs
  refine ⟨hneg_all D hD, ?_⟩
  rw [← totalPop_zero_disp hr hk]
  exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hD.le) hD

/-- Along `k = critCarryingCap r`, the perfect-mixing limit `limitTotalPop r k` coincides with
`optimalTotalPop r k` and `totalPop r k D → optimalTotalPop r k` as `D → +∞`. -/
theorem tendsto_totalPop_critCarryingCap {r : ℝ} (hr : 0 < r) :
    limitTotalPop r (critCarryingCap r) = optimalTotalPop r (critCarryingCap r) ∧
      Tendsto (totalPop r (critCarryingCap r)) atTop
        (𝓝 (optimalTotalPop r (critCarryingCap r))) := by
  have hk := critCarryingCap_pos hr
  have heq : limitTotalPop r (critCarryingCap r) = optimalTotalPop r (critCarryingCap r) := by
    rw [optimalTotalPop_critCarryingCap hr, limitTotalPop_def, critCarryingCap_def]
    have h13r : 1 + 3 * r ≠ 0 := by positivity
    have hsum : r + r * (3 + r) / (1 + 3 * r) ≠ 0 := by positivity
    field_simp [hr.ne', h13r, hsum]; ring
  exact ⟨heq, heq ▸ tendsto_totalPop_atTop hr hk⟩

/-- Counterexample for `README.md#formalization-notes` §4 at `(r, k) = (2, 6 / 5)` in the symmetric
upper grey
wedge `1 < r` and `1 < k < critCarryingCap 2 = 10 / 7`: `deriv (totalPop 2 (6/5)) D > 0` and
`totalPop 2 (6/5) D > 1 + 6/5` for all `D > 0`. -/
theorem cor_btp_upper_grey_counterexample :
    critCarryingCap 2 = 10 / 7 ∧
      (∀ D > 0, 0 < deriv (totalPop 2 (6 / 5)) D) ∧
      ∀ D > 0, 1 + 6 / 5 < totalPop 2 (6 / 5) D := by
  have hcrit : critCarryingCap 2 = 10 / 7 := by rw [critCarryingCap_def]; norm_num
  have hgrey : (2 < (1 : ℝ) ∧ critCarryingCap 2 ≤ 6 / 5 ∧ (6 / 5 : ℝ) < 1) ∨
      ((1 : ℝ) < 2 ∧ (1 : ℝ) < 6 / 5 ∧ 6 / 5 ≤ critCarryingCap 2) := by
    rw [hcrit]; right; norm_num
  refine ⟨hcrit, fun D hD ↦ ?_, fun D hD ↦ ?_⟩
  · exact (deriv_totalPop_pos_of_grey_region (by norm_num) (by norm_num) hgrey hD).1
  · exact (deriv_totalPop_pos_of_grey_region (by norm_num) (by norm_num) hgrey hD).2

/-- Counterexample for `README.md#formalization-notes` §4 along `k = 1` at `(r, k, D) = (2, 1, 1)`:
`coexistenceEq 2 1 1 = (1, 1)` and `totalPop 2 1 1 = 1 + 1` rather than `< 1 + k`. -/
theorem cor_btp_k_eq_one_counterexample :
    coexistenceEq 2 1 1 = (1, 1) ∧ totalPop 2 1 1 = 1 + 1 :=
  ⟨(coexistenceEq_of_k_eq_one (by norm_num) zero_le_one).2,
   by simpa [one_add_one_eq_two] using totalPop_eq_two_of_k_eq_one (by norm_num) zero_le_one⟩

/-! ### 5. Pullback to Dimensional Metapopulation Parameters -/

/-- Dimensional optimal total population `dimensionalOptimalTotalPop r₁ r₂ k₁ k₂` equals
`k₁ * optimalTotalPop (r₂ / r₁) (k₂ / k₁)` for `r₁, r₂, k₁, k₂ > 0`. -/
theorem dimensionalOptimalTotalPop_eq_mul {r₁ r₂ k₁ k₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    dimensionalOptimalTotalPop r₁ r₂ k₁ k₂ =
      k₁ * optimalTotalPop (r₂ / r₁) (k₂ / k₁) := by
  rw [dimensionalOptimalTotalPop_def, optimalTotalPop_def]
  have hrad_pos : 0 ≤ 1 + ((r₂ / r₁) ^ 2 + 1) / (r₂ / r₁) * (k₂ / k₁) + (k₂ / k₁) ^ 2 :=
    add_nonneg (add_nonneg zero_le_one
      (mul_nonneg (div_nonneg (by positivity) (div_pos hr₂ hr₁).le) (div_pos hk₂ hk₁).le))
      (sq_nonneg _)
  have hrad_dim : (k₁ + k₂) ^ 2 + (r₁ - r₂) ^ 2 / (r₁ * r₂) * k₁ * k₂ =
      k₁ ^ 2 * (1 + ((r₂ / r₁) ^ 2 + 1) / (r₂ / r₁) * (k₂ / k₁) + (k₂ / k₁) ^ 2) := by
    field_simp [hr₁.ne', hr₂.ne', hk₁.ne']; ring
  rw [hrad_dim, Real.sqrt_mul' _ hrad_pos, Real.sqrt_sq hk₁.le]
  field_simp [hk₁.ne']; ring

/-- Every equilibrium `P` of `dimensionalField r₁ r₂ k₁ k₂ Dbar` satisfies
`P.1 + P.2 ≤ dimensionalOptimalTotalPop r₁ r₂ k₁ k₂`. -/
theorem dimensional_equilibrium_sum_le {r₁ r₂ k₁ k₂ Dbar : ℝ} {P : ℝ × ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hP : dimensionalField r₁ r₂ k₁ k₂ Dbar P = (0, 0)) :
    P.1 + P.2 ≤ dimensionalOptimalTotalPop r₁ r₂ k₁ k₂ := by
  let p : ℝ × ℝ := (P.1 / k₁, P.2 / k₁)
  have hresc := dimensionalField_rescaling hr₁.ne' hk₁.ne' r₂ k₂ Dbar p
  have hp_P : (k₁ * p.1, k₁ * p.2) = P := by
    ext <;> dsimp [p] <;> exact mul_div_cancel₀ _ hk₁.ne'
  rw [hp_P, hP] at hresc
  have hp_eq : p ∈ equilibriumSet (r₂ / r₁) (k₂ / k₁) (Dbar / r₁) := by
    rw [mem_equilibriumSet_iff]
    have hkr : k₁ * r₁ ≠ 0 := mul_ne_zero hk₁.ne' hr₁.ne'
    have h1 := congr_arg Prod.fst hresc.symm
    have h2 := congr_arg Prod.snd hresc.symm
    ext
    · exact (mul_eq_zero.mp h1).resolve_left hkr
    · exact (mul_eq_zero.mp h2).resolve_left hkr
  have hle := sum_le_optimalTotalPop_of_onEquilibriumEllipse (div_pos hr₂ hr₁) (div_pos hk₂ hk₁)
    (onEquilibriumEllipse_of_mem_equilibriumSet (div_pos hr₂ hr₁) (div_pos hk₂ hk₁) hp_eq)
  rw [dimensionalOptimalTotalPop_eq_mul hr₁ hr₂ hk₁ hk₂]
  have hsum_P : P.1 + P.2 = k₁ * (p.1 + p.2) := by
    dsimp [p]; field_simp [hk₁.ne']
  rw [hsum_P]
  exact mul_le_mul_of_nonneg_left hle hk₁.le

/-- In the finite-positive-optimum regimes, `dimensionalOptimalDispersal r₁ r₂ k₁ k₂ = r₁ D*` is
strictly positive and achieves `dimensionalOptimalTotalPop r₁ r₂ k₁ k₂` at a positive
dimensional coexistence equilibrium. -/
theorem dimensionalOptimalDispersal_achieves_optimum {r₁ r₂ k₁ k₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hreg : (r₁ < r₂ ∧ critCarryingCap (r₂ / r₁) < k₂ / k₁) ∨
      (r₂ < r₁ ∧ k₂ / k₁ < critCarryingCap (r₂ / r₁))) :
    let pStar := optimalPoint (r₂ / r₁) (k₂ / k₁)
    0 < dimensionalOptimalDispersal r₁ r₂ k₁ k₂ ∧
      (k₁ * pStar.1, k₁ * pStar.2) ∈ openQuadrant ∧
      dimensionalField r₁ r₂ k₁ k₂ (dimensionalOptimalDispersal r₁ r₂ k₁ k₂)
        (k₁ * pStar.1, k₁ * pStar.2) = (0, 0) ∧
      k₁ * pStar.1 + k₁ * pStar.2 = dimensionalOptimalTotalPop r₁ r₂ k₁ k₂ := by
  intro pStar
  have hr : 0 < r₂ / r₁ := div_pos hr₂ hr₁
  have hk : 0 < k₂ / k₁ := div_pos hk₂ hk₁
  have hreg' : (1 < r₂ / r₁ ∧ critCarryingCap (r₂ / r₁) < k₂ / k₁) ∨
      (r₂ / r₁ < 1 ∧ k₂ / k₁ < critCarryingCap (r₂ / r₁)) := by
    rcases hreg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(one_lt_div hr₁).mpr h1, h2⟩
    · exact Or.inr ⟨(div_lt_one hr₁).mpr h1, h2⟩
  have hk_crit : k₂ / k₁ ≠ critCarryingCap (r₂ / r₁) := by
    rcases hreg' with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h.ne'; exact h.ne]
  have hD_pos : 0 < optimalDispersal (r₂ / r₁) (k₂ / k₁) :=
    (optimalDispersal_pos_iff hr hk).mpr hreg'
  have hmem := (optimalPoint_mem_equilibriumSet_optimalDispersal hr hk hk_crit).1
  refine ⟨by rw [dimensionalOptimalDispersal_def]; exact mul_pos hr₁ hD_pos, ?_, ?_, ?_⟩
  · have hquad := mem_openQuadrant_iff.mp hmem.2
    rw [mem_openQuadrant_iff]
    exact ⟨mul_pos hk₁ hquad.1, mul_pos hk₁ hquad.2⟩
  · rw [dimensionalField_rescaling hr₁.ne' hk₁.ne', dimensionalOptimalDispersal_def,
      mul_div_cancel_left₀ _ hr₁.ne']
    have hf0 := mem_equilibriumSet_iff.mp hmem.1
    simp [pStar, hf0]
  · rw [dimensionalOptimalTotalPop_eq_mul hr₁ hr₂ hk₁ hk₂, ← mul_add, optimalPoint_sum hr hk]

/-- Counterexample for `README.md#formalization-notes` §5 at `(r₁, r₂, k₁, k₂) = (2, 3, 1, 2)`: the
printed formula
`D* / r₁` never achieves `dimensionalOptimalTotalPop 2 3 1 2` on any equilibrium of
`dimensionalField`, whereas `dimensionalOptimalDispersal 2 3 1 2 = r₁ D*` achieves it. -/
theorem sec_con_dimensional_dispersal_counterexample :
    0 < dimensionalOptimalDispersal 2 3 1 2 ∧
      (∃ P ∈ openQuadrant,
        dimensionalField 2 3 1 2 (dimensionalOptimalDispersal 2 3 1 2) P = (0, 0) ∧
        P.1 + P.2 = dimensionalOptimalTotalPop 2 3 1 2) ∧
      ∀ P : ℝ × ℝ,
        dimensionalField 2 3 1 2 (optimalDispersal (3 / 2) 2 / 2) P = (0, 0) →
        P.1 + P.2 < dimensionalOptimalTotalPop 2 3 1 2 := by
  have hreg : ((2 : ℝ) < 3 ∧ critCarryingCap (3 / 2) < 2 / 1) ∨
      ((3 : ℝ) < 2 ∧ 2 / 1 < critCarryingCap (3 / 2)) := by
    rw [critCarryingCap_def]; left; norm_num
  obtain ⟨hDbar_pos, hP_quad, hP_eq, hP_sum⟩ :=
    dimensionalOptimalDispersal_achieves_optimum (r₁ := 2) (r₂ := 3) (k₁ := 1) (k₂ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hreg
  refine ⟨hDbar_pos, ⟨_, hP_quad, hP_eq, hP_sum⟩, fun P hP ↦ ?_⟩
  refine lt_of_le_of_ne
    (dimensional_equilibrium_sum_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP)
    fun heq ↦ ?_
  have hresc := dimensionalField_rescaling (by norm_num : (2 : ℝ) ≠ 0)
    (by norm_num : (1 : ℝ) ≠ 0) 3 2 (optimalDispersal (3 / 2) 2 / 2) P
  simp only [one_mul, div_one] at hresc
  rw [hP] at hresc
  have hP_eq_set : P ∈ equilibriumSet (3 / 2) 2 ((optimalDispersal (3 / 2) 2 / 2) / 2) := by
    rw [mem_equilibriumSet_iff]
    ext
    · linarith [congr_arg Prod.fst hresc]
    · linarith [congr_arg Prod.snd hresc]
  have hsum_P : P.1 + P.2 = optimalTotalPop (3 / 2) 2 := by
    have hmul := dimensionalOptimalTotalPop_eq_mul (r₁ := 2) (r₂ := 3) (k₁ := 1) (k₂ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [one_mul, div_one] at hmul
    linarith
  have hP_opt : P = optimalPoint (3 / 2) 2 :=
    (sum_eq_optimalTotalPop_iff_of_onEquilibriumEllipse (by norm_num) (by norm_num)
      (onEquilibriumEllipse_of_mem_equilibriumSet (by norm_num) (by norm_num) hP_eq_set)).mp
      hsum_P
  have hk_crit : (2 : ℝ) ≠ critCarryingCap (3 / 2) := by rw [critCarryingCap_def]; norm_num
  have hP_ne : P.1 ≠ P.2 := by
    rw [hP_opt]
    exact mt (optimalPoint_fst_eq_snd_iff (by norm_num) (by norm_num)).mp hk_crit
  have hD_eq : (optimalDispersal (3 / 2) 2 / 2) / 2 = optimalDispersal (3 / 2) 2 := by
    calc (optimalDispersal (3 / 2) 2 / 2) / 2
      _ = ellipseDispersal P := eq_ellipseDispersal_of_mem_equilibriumSet hP_eq_set hP_ne
      _ = ellipseDispersal (optimalPoint (3 / 2) 2) := by rw [hP_opt]
      _ = optimalDispersal (3 / 2) 2 := (optimalDispersal_def (3 / 2) 2).symm
  have hD_pos : 0 < optimalDispersal (3 / 2) 2 := by
    rw [dimensionalOptimalDispersal_def] at hDbar_pos
    linarith
  linarith

end Papers.arxiv_2308_01364
