module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Carlo Morelli, Carmine Giordano, Riccardo Bonalli, Francesco Topputo,
"Characterization of Singular Arcs in Spacecraft Trajectory Optimization",
arXiv:2311.04123 (2023-11-07), https://arxiv.org/abs/2311.04123. Original paper copyright (c)
2023 the author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Root Counting and Branch Reduction for Singular Arcs

Formalization of the angular domain characterization, four-to-three branch reduction, and rigorous
root-counting theorem for the algebraic singular-arc surface $\Psi(e, \theta, \beta) = 0$ in
Morelli, Giordano, Bonalli, and Topputo, *Characterization of Singular Arcs in Spacecraft Trajectory
Optimization* (`03_strategy.tex` and `04_results.tex`,
`arXiv:2311.04123`).

## Main declarations

* `betaZero`, `betaIntervalOne`, `betaIntervalTwo`,
  `betaDomain1`, `betaDomain2`: threshold angle
  $\beta_0 = \arccos\sqrt{1/3}$, fundamental sub-intervals $I_\beta^1, I_\beta^2$, and
  $\mathbb{Z}$-shifted periodic domains, with
  `one_sub_three_cos_sq_nonneg_iff_Icc_two_pi` and
  `one_sub_three_cos_sq_nonneg_iff_exists_int`.
* `psiGeneral`, `psiParams`, `psiPos`,
  `psiNeg`, `psiOpp`: the four-sign algebraic singular-arc function and
  its three reduced branches, with `psiOpp_eq_neg_swap`,
  `psiGeneral_branch_reduction`, `psiGeneral_pi_shift`, exact endpoint
  evaluations (`psiGeneral_betaZero`, `psiGeneral_pi_sub_betaZero`), and
  the endpoint-expression counterexample `remark3_formula_pi_sub_betaZero_neg`.
* `existsUnique_psiOpp_eq_zero_betaIntervalOne`,
  `existsUnique_psiNeg_eq_zero_betaIntervalOne`,
  `ncard_zeros_psiPos_betaIntervalOne_bounds`: per-branch root counts on $I_\beta^1$.
* `corollary2_branch_count`, `corollary2_branch_count_elliptic`,
  `corollary2_distinct_angle_count`,
  `corollary2_distinct_angle_count_elliptic`,
  `coupled_distinct_angle_count`: unconditional root-count bounds on
  $I_\beta^1 \cup I_\beta^2$ (`6 ≤ ... ≤ 10`, and `4 ≤ ... ≤ 8` for same-sign branches).
* `circular_branch_and_distinct_count_witness`,
  `elliptic_ten_distinct_roots_witness`,
  `hyperbolic_two_distinct_roots_witness`: sharpness and attainment witnesses.

## Source correspondence

* `03_strategy.tex`:
  - Corollary 1, Remark 2: `betaZero`, `betaIntervalOne`, `betaIntervalTwo`,
    `betaDomain1`, `betaDomain2`, `one_sub_three_cos_sq_nonneg_iff_Icc_two_pi`,
    `one_sub_three_cos_sq_nonneg_iff_exists_int`.
  - Theorem 1 (Eq. (16)), Remark 3: `psiGeneral`, `psiPos`,
    `psiNeg`, `psiOpp`, `psiGeneral_pi_shift`, `psiGeneral_betaZero`,
    `psiGeneral_pi_sub_betaZero`, `remark3_formula_pi_sub_betaZero_neg`.
  - Corollary 2: `corollary2_branch_count`, `corollary2_distinct_angle_count`,
    `coupled_distinct_angle_count`, and branch-wise counts.
* `04_results.tex`:
  - Section 4.1: `psiOpp_eq_neg_swap`, `psiGeneral_branch_reduction`, and attainment witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2311_04123

section Domain

/-- Threshold thrust angle $\beta_0 = \arccos\sqrt{1/3}$ where $1 - 3\cos^2\beta_0 = 0$. -/
noncomputable def betaZero : ℝ := Real.arccos (Real.sqrt (1 / 3))

/-- Definitional unfolding of `betaZero`. -/
theorem betaZero_def : betaZero = Real.arccos (Real.sqrt (1 / 3)) := by rfl

/-- `betaZero` is strictly positive. -/
theorem betaZero_pos : 0 < betaZero := by
  rw [betaZero_def, Real.arccos_pos, Real.sqrt_lt' one_pos]; norm_num

/-- `betaZero` is strictly less than `π / 2`. -/
theorem betaZero_lt_pi_div_two : betaZero < Real.pi / 2 := by
  rw [betaZero_def, Real.arccos_lt_pi_div_two]; positivity

/-- Cosine of `betaZero`. -/
@[simp, grind =] theorem cos_betaZero : Real.cos betaZero = Real.sqrt (1 / 3) := by
  rw [betaZero_def, Real.cos_arccos (by linarith [Real.sqrt_nonneg (1 / 3 : ℝ)])
    (Real.sqrt_le_one.mpr (by norm_num))]

/-- Sine of `betaZero`. -/
@[simp, grind =] theorem sin_betaZero : Real.sin betaZero = Real.sqrt (2 / 3) := by
  rw [betaZero_def, Real.sin_arccos, Real.sq_sqrt (by norm_num)]; norm_num

/-- Squared cosine of `betaZero`. -/
@[grind =] theorem cos_sq_betaZero : (Real.cos betaZero) ^ 2 = 1 / 3 := by
  rw [cos_betaZero, Real.sq_sqrt (by norm_num)]

/-- Squared sine of `betaZero`. -/
@[grind =] theorem sin_sq_betaZero : (Real.sin betaZero) ^ 2 = 2 / 3 := by
  rw [sin_betaZero, Real.sq_sqrt (by norm_num)]

/-- Vanishing of `1 - 3 * cos^2 β` at `betaZero`. -/
@[grind =] theorem one_sub_three_cos_sq_betaZero : 1 - 3 * (Real.cos betaZero) ^ 2 = 0 := by
  rw [cos_sq_betaZero]; norm_num

/-- Cosine at the upper endpoint `π - betaZero`. -/
theorem cos_pi_sub_betaZero : Real.cos (Real.pi - betaZero) = -Real.sqrt (1 / 3) := by
  rw [Real.cos_pi_sub, cos_betaZero]

/-- Sine at the upper endpoint `π - betaZero`. -/
theorem sin_pi_sub_betaZero : Real.sin (Real.pi - betaZero) = Real.sqrt (2 / 3) := by
  rw [Real.sin_pi_sub, sin_betaZero]

/-- Vanishing of `1 - 3 * cos^2 β` at `π - betaZero`. -/
theorem one_sub_three_cos_sq_pi_sub_betaZero :
    1 - 3 * (Real.cos (Real.pi - betaZero)) ^ 2 = 0 := by
  rw [cos_pi_sub_betaZero, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num

/-- Primary sub-interval $I_\beta^1 = [\beta_0, \pi - \beta_0] \subseteq [0, \pi]$. -/
noncomputable def betaIntervalOne : Set ℝ := Set.Icc betaZero (Real.pi - betaZero)

/-- Secondary sub-interval $I_\beta^2 = [\pi + \beta_0, 2\pi - \beta_0] \subseteq [\pi, 2\pi]$. -/
noncomputable def betaIntervalTwo : Set ℝ := Set.Icc (Real.pi + betaZero) (2 * Real.pi - betaZero)

/-- Integer-shifted copy of `betaIntervalOne` by `2 * k * π`. -/
noncomputable def betaDomain1 (k : ℤ) : Set ℝ :=
  Set.Icc (betaZero + 2 * (k : ℝ) * Real.pi) (Real.pi - betaZero + 2 * (k : ℝ) * Real.pi)

/-- Integer-shifted copy of `betaIntervalTwo` by `2 * k * π`. -/
noncomputable def betaDomain2 (k : ℤ) : Set ℝ :=
  Set.Icc (betaZero + (2 * (k : ℝ) + 1) * Real.pi) (2 * ((k : ℝ) + 1) * Real.pi - betaZero)

theorem betaIntervalOne_def : betaIntervalOne = Set.Icc betaZero (Real.pi - betaZero) := rfl
theorem betaIntervalTwo_def :
    betaIntervalTwo = Set.Icc (Real.pi + betaZero) (2 * Real.pi - betaZero) := rfl
theorem betaDomain1_def (k : ℤ) : betaDomain1 k = Set.Icc (betaZero + 2 * (k : ℝ) * Real.pi)
    (Real.pi - betaZero + 2 * (k : ℝ) * Real.pi) := rfl
theorem betaDomain2_def (k : ℤ) : betaDomain2 k =
    Set.Icc (betaZero + (2 * (k : ℝ) + 1) * Real.pi)
      (2 * ((k : ℝ) + 1) * Real.pi - betaZero) := rfl

@[simp, grind =] theorem mem_betaIntervalOne_iff {β : ℝ} :
    β ∈ betaIntervalOne ↔ betaZero ≤ β ∧ β ≤ Real.pi - betaZero := Iff.rfl
@[simp, grind =] theorem mem_betaIntervalTwo_iff {β : ℝ} :
    β ∈ betaIntervalTwo ↔ Real.pi + betaZero ≤ β ∧ β ≤ 2 * Real.pi - betaZero := Iff.rfl
@[simp, grind =] theorem mem_betaDomain1_iff {k : ℤ} {β : ℝ} : β ∈ betaDomain1 k ↔
    betaZero + 2 * (k : ℝ) * Real.pi ≤ β ∧ β ≤ Real.pi - betaZero + 2 * (k : ℝ) * Real.pi :=
  Iff.rfl
@[simp, grind =] theorem mem_betaDomain2_iff {k : ℤ} {β : ℝ} : β ∈ betaDomain2 k ↔
    betaZero + (2 * (k : ℝ) + 1) * Real.pi ≤ β ∧ β ≤ 2 * ((k : ℝ) + 1) * Real.pi - betaZero :=
  Iff.rfl
@[simp, grind =] theorem betaDomain1_zero : betaDomain1 0 = betaIntervalOne := by ext; simp
@[simp, grind =] theorem betaDomain2_zero : betaDomain2 0 = betaIntervalTwo := by
  ext; simp [add_comm, two_mul]

/-- Shifting `β` by `π` lands in `betaIntervalTwo` iff `β ∈ betaIntervalOne`. -/
@[grind =] theorem add_pi_mem_betaIntervalTwo_iff {β : ℝ} :
    β + Real.pi ∈ betaIntervalTwo ↔ β ∈ betaIntervalOne := by
  simp only [mem_betaIntervalTwo_iff, mem_betaIntervalOne_iff]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- The intervals `betaIntervalOne` and `betaIntervalTwo` are disjoint. -/
theorem disjoint_betaIntervalOne_betaIntervalTwo : Disjoint betaIntervalOne betaIntervalTwo := by
  rw [Set.disjoint_left]; intro β h1 h2
  rw [mem_betaIntervalOne_iff] at h1; rw [mem_betaIntervalTwo_iff] at h2; linarith [betaZero_pos]

/-- Shifting by `π` gives a bijection from `betaIntervalOne` onto `betaIntervalTwo`. -/
theorem bijOn_add_pi_betaIntervalOne_betaIntervalTwo :
    Set.BijOn (· + Real.pi) betaIntervalOne betaIntervalTwo :=
  ⟨fun _ h ↦ add_pi_mem_betaIntervalTwo_iff.mpr h, fun _ _ _ _ h ↦ by linarith,
    fun β hβ ↦ ⟨β - Real.pi, add_pi_mem_betaIntervalTwo_iff.mp (by simpa using hβ), by ring⟩⟩

private lemma one_sub_three_cos_sq_nonneg_iff_cos_bounds {β : ℝ} :
    0 ≤ 1 - 3 * (Real.cos β) ^ 2 ↔
      -Real.sqrt (1 / 3) ≤ Real.cos β ∧ Real.cos β ≤ Real.sqrt (1 / 3) := by
  have hsq : (Real.cos β) ^ 2 ≤ (Real.sqrt (1 / 3)) ^ 2 ↔
      -Real.sqrt (1 / 3) ≤ Real.cos β ∧ Real.cos β ≤ Real.sqrt (1 / 3) := by
    rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  exact ⟨fun h ↦ hsq.mp (by linarith), fun h ↦ by linarith [hsq.mpr h]⟩

private lemma one_sub_three_cos_sq_nonneg_iff_of_mem_Icc_zero_pi {β : ℝ}
    (hβ : β ∈ Set.Icc 0 Real.pi) : 0 ≤ 1 - 3 * (Real.cos β) ^ 2 ↔ β ∈ betaIntervalOne := by
  rw [one_sub_three_cos_sq_nonneg_iff_cos_bounds, mem_betaIntervalOne_iff]
  have h0 : betaZero ∈ Set.Icc 0 Real.pi :=
    ⟨betaZero_pos.le, by linarith [betaZero_lt_pi_div_two, Real.pi_pos]⟩
  have h1 : Real.pi - betaZero ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [betaZero_lt_pi_div_two, Real.pi_pos], by linarith [betaZero_pos]⟩
  rw [← cos_pi_sub_betaZero, ← cos_betaZero, Real.strictAntiOn_cos.le_iff_ge h1 hβ,
    Real.strictAntiOn_cos.le_iff_ge hβ h0, and_comm]

private lemma one_sub_three_cos_sq_nonneg_iff_of_mem_Icc_pi_two_pi {β : ℝ}
    (hβ : β ∈ Set.Icc Real.pi (2 * Real.pi)) :
    0 ≤ 1 - 3 * (Real.cos β) ^ 2 ↔ β ∈ betaIntervalTwo := by
  have hshift : β - Real.pi ∈ Set.Icc 0 Real.pi := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have hcos : (Real.cos (β - Real.pi)) ^ 2 = (Real.cos β) ^ 2 := by rw [Real.cos_sub_pi, neg_sq]
  rw [← hcos, one_sub_three_cos_sq_nonneg_iff_of_mem_Icc_zero_pi hshift, mem_betaIntervalOne_iff,
    mem_betaIntervalTwo_iff]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- On `[0, 2π]`, the nonnegativity condition `1 - 3 * cos^2 β ≥ 0` holds if and only if
`β ∈ betaIntervalOne ∪ betaIntervalTwo`. -/
theorem one_sub_three_cos_sq_nonneg_iff_Icc_two_pi {β : ℝ} (hβ : β ∈ Set.Icc 0 (2 * Real.pi)) :
    0 ≤ 1 - 3 * (Real.cos β) ^ 2 ↔ β ∈ betaIntervalOne ∪ betaIntervalTwo := by
  rcases le_total β Real.pi with hle | hge
  · rw [one_sub_three_cos_sq_nonneg_iff_of_mem_Icc_zero_pi ⟨hβ.1, hle⟩]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h2 ↦ by exfalso; linarith [h2.1, betaZero_pos]⟩
  · rw [one_sub_three_cos_sq_nonneg_iff_of_mem_Icc_pi_two_pi ⟨hge, hβ.2⟩]
    exact ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦ by exfalso; linarith [h1.2, betaZero_pos]) id⟩

/-- For an arbitrary real angle `β`, `1 - 3 * cos^2 β ≥ 0` holds if and only if `β` belongs to
some integer shift `betaDomain1 k ∪ betaDomain2 k`. -/
theorem one_sub_three_cos_sq_nonneg_iff_exists_int (β : ℝ) :
    0 ≤ 1 - 3 * (Real.cos β) ^ 2 ↔ ∃ k : ℤ, β ∈ betaDomain1 k ∪ betaDomain2 k := by
  have hshift_iff (k : ℤ) : β ∈ betaDomain1 k ∪ betaDomain2 k ↔
      β - 2 * (k : ℝ) * Real.pi ∈ betaIntervalOne ∪ betaIntervalTwo := by
    simp only [Set.mem_union, mem_betaDomain1_iff, mem_betaDomain2_iff,
      mem_betaIntervalOne_iff, mem_betaIntervalTwo_iff]
    constructor <;> rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
      [exact Or.inl ⟨by linarith, by linarith⟩; exact Or.inr ⟨by linarith, by linarith⟩;
       exact Or.inl ⟨by linarith, by linarith⟩; exact Or.inr ⟨by linarith, by linarith⟩]
  have hcos_shift (k : ℤ) : Real.cos (β - 2 * (k : ℝ) * Real.pi) = Real.cos β := by
    simpa [sub_eq_add_neg, mul_comm, mul_assoc, mul_left_comm] using
      (Real.cos_periodic.int_mul (-k)) β
  constructor
  · intro h; let k : ℤ := ⌊β / (2 * Real.pi)⌋; have h2pi : 0 < 2 * Real.pi := by positivity
    have hr0 : 0 ≤ β - 2 * (k : ℝ) * Real.pi := by
      linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (β / (2 * Real.pi)))]
    have hr2 : β - 2 * (k : ℝ) * Real.pi ≤ 2 * Real.pi := by
      linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (β / (2 * Real.pi)))]
    refine ⟨k, (hshift_iff k).mpr ?_⟩
    rw [← one_sub_three_cos_sq_nonneg_iff_Icc_two_pi ⟨hr0, hr2⟩, hcos_shift k]; exact h
  · rintro ⟨k, hk⟩; have hk' := (hshift_iff k).mp hk
    have hIcc : β - 2 * (k : ℝ) * Real.pi ∈ Set.Icc 0 (2 * Real.pi) := by
      rcases hk' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        exact ⟨by linarith [betaZero_pos, Real.pi_pos], by linarith [betaZero_pos, Real.pi_pos]⟩
    have hres := (one_sub_three_cos_sq_nonneg_iff_Icc_two_pi hIcc).mpr hk'
    rwa [hcos_shift k] at hres

end Domain

section AlgebraicSurface

/-- General four-sign algebraic singular-arc surface $\Psi(e, \theta, \beta)$ parameterized by
independent signs `sRed sBlue : ℝ` (intended in `{-1, 1}`), eccentricity `e`, true anomaly `θ`,
and thrust angle `β`. -/
noncomputable def psiGeneral (sRed sBlue e θ β : ℝ) : ℝ :=
  2 * Real.cos β * Real.sin β *
    (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / (1 + e * Real.cos θ)) +
      sBlue * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / (1 + e * Real.cos θ))) -
    (1 - 3 * (Real.cos β) ^ 2) * (e * Real.sin θ / (1 + e * Real.cos θ))

/-- Parameterized singular-arc function in terms of `D = 1 + e * cos θ` and
`Γ = e * sin θ / D`. -/
noncomputable def psiParams (sRed sBlue D Γ β : ℝ) : ℝ :=
  2 * Real.cos β * Real.sin β *
    (-1 + (sRed + sBlue) * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / D)) -
    (1 - 3 * (Real.cos β) ^ 2) * Γ

/-- Both-positive branch $\Psi_1(e, \theta, \beta)$ (`sRed = 1`, `sBlue = 1`). -/
noncomputable def psiPos (e θ β : ℝ) : ℝ := psiGeneral 1 1 e θ β

/-- Both-negative branch $\Psi_3(e, \theta, \beta)$ (`sRed = -1`, `sBlue = -1`). -/
noncomputable def psiNeg (e θ β : ℝ) : ℝ := psiGeneral (-1) (-1) e θ β

/-- Opposite-signs branch $\Psi_2(e, \theta, \beta)$ (`sRed = 1`, `sBlue = -1`). -/
noncomputable def psiOpp (e θ β : ℝ) : ℝ := psiGeneral 1 (-1) e θ β

theorem psiGeneral_def (sRed sBlue e θ β : ℝ) :
    psiGeneral sRed sBlue e θ β = 2 * Real.cos β * Real.sin β *
      (-1 + sRed * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / (1 + e * Real.cos θ)) +
        sBlue * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / (1 + e * Real.cos θ))) -
      (1 - 3 * (Real.cos β) ^ 2) * (e * Real.sin θ / (1 + e * Real.cos θ)) := rfl

theorem psiParams_def (sRed sBlue D Γ β : ℝ) :
    psiParams sRed sBlue D Γ β = 2 * Real.cos β * Real.sin β *
      (-1 + (sRed + sBlue) * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / D)) -
      (1 - 3 * (Real.cos β) ^ 2) * Γ := rfl

theorem psiPos_def (e θ β : ℝ) : psiPos e θ β = psiGeneral 1 1 e θ β := rfl
theorem psiNeg_def (e θ β : ℝ) : psiNeg e θ β = psiGeneral (-1) (-1) e θ β := rfl
theorem psiOpp_def (e θ β : ℝ) : psiOpp e θ β = psiGeneral 1 (-1) e θ β := rfl

/-- Relating `psiGeneral` to `psiParams` with `D = 1 + e * cos θ` and `Γ = e * sin θ / D`. -/
theorem psiGeneral_eq_psiParams (sRed sBlue e θ β : ℝ) : psiGeneral sRed sBlue e θ β =
    psiParams sRed sBlue (1 + e * Real.cos θ) (e * Real.sin θ / (1 + e * Real.cos θ)) β := by
  rw [psiGeneral_def, psiParams_def]; ring

/-- Swapping the opposite signs `(-1, 1)` to `(1, -1)` yields the same branch `psiOpp`. -/
@[simp, grind =]
theorem psiOpp_eq_neg_swap (e θ β : ℝ) : psiGeneral (-1) 1 e θ β = psiOpp e θ β := by
  rw [psiOpp_def, psiGeneral_def, psiGeneral_def]; ring

/-- The four sign choices `(sRed, sBlue) ∈ {-1, 1} × {-1, 1}` reduce to three distinct
functions: `psiPos`, `psiNeg`, and `psiOpp`. -/
theorem psiGeneral_branch_reduction {sRed sBlue : ℝ}
    (hs1 : sRed ∈ ({-1, 1} : Set ℝ)) (hs2 : sBlue ∈ ({-1, 1} : Set ℝ)) (e θ β : ℝ) :
    psiGeneral sRed sBlue e θ β = psiPos e θ β ∨
      psiGeneral sRed sBlue e θ β = psiNeg e θ β ∨
      psiGeneral sRed sBlue e θ β = psiOpp e θ β := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
  · exact Or.inr (Or.inl (psiNeg_def e θ β).symm)
  · exact Or.inr (Or.inr (psiOpp_eq_neg_swap e θ β))
  · exact Or.inr (Or.inr (psiOpp_def e θ β).symm)
  · exact Or.inl (psiPos_def e θ β).symm

/-- Simplified algebraic formula for `psiOpp`. -/
theorem psiOpp_eq (e θ β : ℝ) : psiOpp e θ β = -2 * Real.cos β * Real.sin β -
    (1 - 3 * (Real.cos β) ^ 2) * (e * Real.sin θ / (1 + e * Real.cos θ)) := by
  rw [psiOpp_def, psiGeneral_def]; ring

/-- Simplified algebraic formula for `psiPos`. -/
theorem psiPos_eq (e θ β : ℝ) : psiPos e θ β = 2 * Real.cos β * Real.sin β *
      (-1 + 2 * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / (1 + e * Real.cos θ))) -
    (1 - 3 * (Real.cos β) ^ 2) * (e * Real.sin θ / (1 + e * Real.cos θ)) := by
  rw [psiPos_def, psiGeneral_def]; ring

/-- Simplified algebraic formula for `psiNeg`. -/
theorem psiNeg_eq (e θ β : ℝ) : psiNeg e θ β = 2 * Real.cos β * Real.sin β *
      (-1 - 2 * Real.sqrt ((1 - 3 * (Real.cos β) ^ 2) / (1 + e * Real.cos θ))) -
    (1 - 3 * (Real.cos β) ^ 2) * (e * Real.sin θ / (1 + e * Real.cos θ)) := by
  rw [psiNeg_def, psiGeneral_def]; ring

/-- `π`-periodicity of `psiParams`. -/
@[simp, grind =] theorem psiParams_pi_shift (sRed sBlue D Γ β : ℝ) :
    psiParams sRed sBlue D Γ (β + Real.pi) = psiParams sRed sBlue D Γ β := by
  simp only [psiParams_def, Real.cos_add_pi, Real.sin_add_pi]; ring_nf

/-- `π`-periodicity of `psiGeneral`. -/
@[simp, grind =] theorem psiGeneral_pi_shift (sRed sBlue e θ β : ℝ) :
    psiGeneral sRed sBlue e θ (β + Real.pi) = psiGeneral sRed sBlue e θ β := by
  rw [psiGeneral_eq_psiParams, psiGeneral_eq_psiParams, psiParams_pi_shift]

@[simp, grind =] theorem psiPos_pi_shift (e θ β : ℝ) : psiPos e θ (β + Real.pi) = psiPos e θ β :=
  by rw [psiPos_def, psiPos_def, psiGeneral_pi_shift]
@[simp, grind =] theorem psiNeg_pi_shift (e θ β : ℝ) : psiNeg e θ (β + Real.pi) = psiNeg e θ β :=
  by rw [psiNeg_def, psiNeg_def, psiGeneral_pi_shift]
@[simp, grind =] theorem psiOpp_pi_shift (e θ β : ℝ) : psiOpp e θ (β + Real.pi) = psiOpp e θ β :=
  by rw [psiOpp_def, psiOpp_def, psiGeneral_pi_shift]

private lemma two_mul_sqrt_one_third_mul_two_third :
    2 * Real.sqrt (1 / 3) * Real.sqrt (2 / 3) = 2 * Real.sqrt 2 / 3 := by
  rw [mul_assoc, ← Real.sqrt_mul (by norm_num), show (1 / 3 : ℝ) * (2 / 3) = 2 / 3 ^ 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]; ring

/-- Exact value of `psiParams` at the lower endpoint `betaZero`. -/
@[simp, grind =] theorem psiParams_betaZero (sRed sBlue D Γ : ℝ) :
    psiParams sRed sBlue D Γ betaZero = -2 * Real.sqrt 2 / 3 := by
  rw [psiParams_def, one_sub_three_cos_sq_betaZero, zero_div, Real.sqrt_zero, mul_zero,
    add_zero, cos_betaZero, sin_betaZero, zero_mul, sub_zero]
  linarith [two_mul_sqrt_one_third_mul_two_third]

/-- Exact value of `psiGeneral` at the lower endpoint `betaZero`. -/
@[simp, grind =] theorem psiGeneral_betaZero (sRed sBlue e θ : ℝ) :
    psiGeneral sRed sBlue e θ betaZero = -2 * Real.sqrt 2 / 3 := by
  rw [psiGeneral_eq_psiParams, psiParams_betaZero]

/-- Negativity of `psiGeneral` at `betaZero`. -/
theorem psiGeneral_betaZero_neg (sRed sBlue e θ : ℝ) : psiGeneral sRed sBlue e θ betaZero < 0 := by
  rw [psiGeneral_betaZero]; linarith [Real.sqrt_pos.mpr two_pos]

/-- Nonvanishing of `psiParams` at `betaZero`. -/
theorem psiParams_ne_zero_betaZero (sRed sBlue D Γ : ℝ) :
    psiParams sRed sBlue D Γ betaZero ≠ 0 := by
  rw [psiParams_betaZero]; linarith [Real.sqrt_pos.mpr two_pos]

/-- Nonvanishing of `psiGeneral` at `betaZero`. -/
theorem psiGeneral_ne_zero_betaZero (sRed sBlue e θ : ℝ) :
    psiGeneral sRed sBlue e θ betaZero ≠ 0 := (psiGeneral_betaZero_neg sRed sBlue e θ).ne

/-- Exact value of `psiParams` at the upper endpoint `π - betaZero`. -/
theorem psiParams_pi_sub_betaZero (sRed sBlue D Γ : ℝ) :
    psiParams sRed sBlue D Γ (Real.pi - betaZero) = 2 * Real.sqrt 2 / 3 := by
  rw [psiParams_def, one_sub_three_cos_sq_pi_sub_betaZero, zero_div, Real.sqrt_zero, mul_zero,
    add_zero, cos_pi_sub_betaZero, sin_pi_sub_betaZero, zero_mul, sub_zero]
  linarith [two_mul_sqrt_one_third_mul_two_third]

/-- Exact value of `psiGeneral` at the upper endpoint `π - betaZero`. -/
theorem psiGeneral_pi_sub_betaZero (sRed sBlue e θ : ℝ) :
    psiGeneral sRed sBlue e θ (Real.pi - betaZero) = 2 * Real.sqrt 2 / 3 := by
  rw [psiGeneral_eq_psiParams, psiParams_pi_sub_betaZero]

/-- Positivity of `psiGeneral` at `π - betaZero`. -/
theorem psiGeneral_pi_sub_betaZero_pos (sRed sBlue e θ : ℝ) :
    0 < psiGeneral sRed sBlue e θ (Real.pi - betaZero) := by
  rw [psiGeneral_pi_sub_betaZero]; positivity

/-- Nonvanishing of `psiParams` at `π - betaZero`. -/
theorem psiParams_ne_zero_pi_sub_betaZero (sRed sBlue D Γ : ℝ) :
    psiParams sRed sBlue D Γ (Real.pi - betaZero) ≠ 0 := by
  rw [psiParams_pi_sub_betaZero]; positivity

/-- Nonvanishing of `psiGeneral` at `π - betaZero`. -/
theorem psiGeneral_ne_zero_pi_sub_betaZero (sRed sBlue e θ : ℝ) :
    psiGeneral sRed sBlue e θ (Real.pi - betaZero) ≠ 0 :=
  (psiGeneral_pi_sub_betaZero_pos sRed sBlue e θ).ne'

/-- Exact value of `2 * (cos^2 (π - β₀) - sin^2 (π - β₀))` at the upper endpoint. -/
theorem remark3_formula_pi_sub_betaZero :
    2 * ((Real.cos (Real.pi - betaZero)) ^ 2 - (Real.sin (Real.pi - betaZero)) ^ 2) = -2 / 3 := by
  rw [cos_pi_sub_betaZero, sin_pi_sub_betaZero, neg_sq, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num)]; norm_num

/-- Counterexample showing that `2 * (cos^2 (π - β₀) - sin^2 (π - β₀))` is strictly negative,
whereas `psiGeneral sRed sBlue e θ (π - β₀) = 2√2 / 3 > 0`. -/
theorem remark3_formula_pi_sub_betaZero_neg :
    2 * ((Real.cos (Real.pi - betaZero)) ^ 2 - (Real.sin (Real.pi - betaZero)) ^ 2) < 0 := by
  rw [remark3_formula_pi_sub_betaZero]; norm_num

end AlgebraicSurface


end Papers.arxiv_2311_04123
