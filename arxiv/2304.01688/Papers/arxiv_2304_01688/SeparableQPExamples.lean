module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Adelhütte, Frauke Liers, "Gamma
   counterparts for robust nonlinear combinatorial and discrete optimization",
   arXiv:2304.01688 (v1), https://arxiv.org/abs/2304.01688v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2304_01688.ObjectiveReformulation

import Mathlib.Tactic.FinCases

/-!
# Separable Non-Concave Quadratic Programming under $\Gamma$-Uncertainty

Formalization of `\label{Prob:NomQuad}`, and
`\label{Ineq:ReformedQuad}` from Section 4 of `arXiv:2304.01688v1`
(`Non_Linear_Objective_Functions_OR.tex`, lines 1995--2030):

- `Papers.arxiv_2304_01688.nonConcaveQuadCompiledIneq`,
  `Papers.arxiv_2304_01688.erratum_nonConcaveQuad_compiled_counterexample`.
- `Papers.arxiv_2304_01688.nonConcaveQuadRepairedIneq`,
  `Papers.arxiv_2304_01688.nonConcaveQuad_ineq_iff_rotatedSOC`,
  `Papers.arxiv_2304_01688.nonConcaveQuad_ineq_iff_div`.
- `Papers.arxiv_2304_01688.nonConcaveQuadRepairedFeasible`,
  `Papers.arxiv_2304_01688.nonConcaveQuadRepairedCounterpart`,
  `Papers.arxiv_2304_01688.gammaCounterpart_nonConcaveQuad_eq_repaired`,
  `Papers.arxiv_2304_01688.sInf_gammaCounterpart_nonConcaveQuad_eq_repaired`,
  `Papers.arxiv_2304_01688.convexOn_nonConcaveQuadPerspective`,
  `Papers.arxiv_2304_01688.convex_nonConcaveQuadRepairedIneq`,
  `Papers.arxiv_2304_01688.convex_nonConcaveQuadRepairedFeasible`,
  `Papers.arxiv_2304_01688.fin1_nonConcaveQuad_witness`,
  `Papers.arxiv_2304_01688.fin2_nonConcaveQuad_witness`.

## Formalization Notes

- **Separable non-concave QP compiled inequality (`Non_Linear_Objective_Functions_OR.tex`,
  lines 2024--2026)**: the printed inequality includes the quadratic
  $-\overline{u}_i v_i \Delta u_i v_i$ term alongside $(1 + v_i)$,
  $+(2\overline{u}_i + \Delta u_i) v_i$, and $0 \le v_i$
  (`erratum_nonConcaveQuad_compiled_counterexample`), whereas the repaired rotated-SOC form
  uses $1 \le v_i$, $(v_i - 1)$, and $2 x_i - (2\overline{u}_i + \Delta u_i) v_i$
  (`nonConcaveQuad_ineq_iff_rotatedSOC`), whose perspective is jointly convex
  (`convexOn_nonConcaveQuadPerspective`).
-/

@[expose] public section

namespace Papers.arxiv_2304_01688

open PaperLib

/-! ### Private helpers -/

section Helpers

private lemma sq_sub_le_max_endpoints {x a b u : ℝ} (hu : u ∈ Set.Icc a b) :
    (x - u) ^ 2 ≤ max ((x - a) ^ 2) ((x - b) ^ 2) := by
  rcases le_or_gt (x - u) 0 with hle | hgt
  · refine le_max_of_le_right (sq_le_sq.mpr ?_)
    rw [abs_of_nonpos hle]
    exact (show -(x - u) ≤ -(x - b) by linarith [hu.2]).trans (neg_le_abs (x - b))
  · refine le_max_of_le_left (sq_le_sq.mpr ?_)
    rw [abs_of_pos hgt]
    exact (show x - u ≤ x - a by linarith [hu.1]).trans (le_abs_self (x - a))

private lemma rotated_soc_convex_comb {t₁ L₁ w₁ t₂ L₂ w₂ a b : ℝ}
    (ht₁ : 0 ≤ t₁) (hL₁ : 0 ≤ L₁) (hw₁ : w₁ ^ 2 ≤ 4 * t₁ * L₁)
    (ht₂ : 0 ≤ t₂) (hL₂ : 0 ≤ L₂) (hw₂ : w₂ ^ 2 ≤ 4 * t₂ * L₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * w₁ + b * w₂) ^ 2 ≤ 4 * (a * t₁ + b * t₂) * (a * L₁ + b * L₂) := by
  have hsq : (w₁ * w₂) ^ 2 ≤ (2 * (t₁ * L₂ + t₂ * L₁)) ^ 2 := by
    have hid : (2 * (t₁ * L₂ + t₂ * L₁)) ^ 2 - (w₁ * w₂) ^ 2 =
        4 * (t₁ * L₂ - t₂ * L₁) ^ 2 + (4 * t₁ * L₁ - w₁ ^ 2) * (4 * t₂ * L₂) +
          w₁ ^ 2 * (4 * t₂ * L₂ - w₂ ^ 2) := by ring
    have hnonneg : 0 ≤ 4 * (t₁ * L₂ - t₂ * L₁) ^ 2 + (4 * t₁ * L₁ - w₁ ^ 2) * (4 * t₂ * L₂) +
        w₁ ^ 2 * (4 * t₂ * L₂ - w₂ ^ 2) := by
      have h1 : 0 ≤ 4 * t₁ * L₁ - w₁ ^ 2 := sub_nonneg.mpr hw₁
      have h2 : 0 ≤ 4 * t₂ * L₂ - w₂ ^ 2 := sub_nonneg.mpr hw₂
      positivity
    linarith
  have hcross : w₁ * w₂ ≤ 2 * (t₁ * L₂ + t₂ * L₁) :=
    (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hmul : 2 * a * b * (w₁ * w₂) ≤ 4 * a * b * (t₁ * L₂ + t₂ * L₁) := by
    have h2ab : 0 ≤ 2 * a * b := by positivity
    nlinarith
  have hexp : (a * w₁ + b * w₂) ^ 2 =
      a ^ 2 * w₁ ^ 2 + 2 * a * b * (w₁ * w₂) + b ^ 2 * w₂ ^ 2 := by ring
  have hrhs : 4 * (a * t₁ + b * t₂) * (a * L₁ + b * L₂) =
      a ^ 2 * (4 * t₁ * L₁) + 4 * a * b * (t₁ * L₂ + t₂ * L₁) + b ^ 2 * (4 * t₂ * L₂) := by ring
  have ha2 : a ^ 2 * w₁ ^ 2 ≤ a ^ 2 * (4 * t₁ * L₁) :=
    mul_le_mul_of_nonneg_left hw₁ (sq_nonneg a)
  have hb2 : b ^ 2 * w₂ ^ 2 ≤ b ^ 2 * (4 * t₂ * L₂) :=
    mul_le_mul_of_nonneg_left hw₂ (sq_nonneg b)
  linarith

end Helpers

/-! ### Section 2: Separable non-concave QP -/

section NonConcaveQP

/-- Compiled inequality from `Non_Linear_Objective_Functions_OR.tex` (lines 2024--2026) with
the printed quadratic `- uBar ^ 2 * v - uBar * v * Δu * v` term and `0 ≤ v`. -/
def nonConcaveQuadCompiledIneq (uBar Δu p θ x v : ℝ) : Prop :=
  (1 + v) * (((2 * x + 2 * uBar * v + Δu * v) / (1 + v)) ^ 2 / 4) -
      uBar ^ 2 * v - uBar * v * Δu * v + 2 * x * uBar ≤ p + θ + uBar ^ 2 ∧
    0 ≤ 1 + v ∧ 0 ≤ v

lemma nonConcaveQuadCompiledIneq_def (uBar Δu p θ x v : ℝ) :
    nonConcaveQuadCompiledIneq uBar Δu p θ x v =
      ((1 + v) * (((2 * x + 2 * uBar * v + Δu * v) / (1 + v)) ^ 2 / 4) -
          uBar ^ 2 * v - uBar * v * Δu * v + 2 * x * uBar ≤ p + θ + uBar ^ 2 ∧
        0 ≤ 1 + v ∧ 0 ≤ v) := rfl

@[simp, grind =]
lemma nonConcaveQuadCompiledIneq_iff {uBar Δu p θ x v : ℝ} :
    nonConcaveQuadCompiledIneq uBar Δu p θ x v ↔
      (1 + v) * (((2 * x + 2 * uBar * v + Δu * v) / (1 + v)) ^ 2 / 4) -
          uBar ^ 2 * v - uBar * v * Δu * v + 2 * x * uBar ≤ p + θ + uBar ^ 2 ∧
        0 ≤ 1 + v ∧ 0 ≤ v := Iff.rfl

/-- **Counterexample (`Non_Linear_Objective_Functions_OR.tex`, L2024--2026)**:
1) At `uBar = 0, Δu = 2, x = 0, p = 0, θ = 0`, `v = 0` satisfies `nonConcaveQuadCompiledIneq`
   even though the robust constraint `∀ u ∈ [0, 2], (0 - u)^2 - 0 ≤ 0` fails at `u = 2`.
2) At `uBar = 1, Δu = 1, x = 0`, for every `p, θ : ℝ`, there exists `v : ℝ` satisfying
   `nonConcaveQuadCompiledIneq 1 1 p θ 0 v` because `- v^2` sends the LHS to `-∞`. -/
theorem erratum_nonConcaveQuad_compiled_counterexample :
    (nonConcaveQuadCompiledIneq 0 2 0 0 0 0 ∧
      ¬ (∀ u ∈ Set.Icc (0 : ℝ) 2, (0 - u) ^ 2 - (0 - 0) ^ 2 ≤ 0 + 0)) ∧
    (∀ p θ : ℝ, ∃ v : ℝ, nonConcaveQuadCompiledIneq 1 1 p θ 0 v) := by
  refine ⟨⟨by norm_num [nonConcaveQuadCompiledIneq], fun h ↦ ?_⟩, fun p θ ↦ ?_⟩
  · have h2 := h 2 (by norm_num)
    norm_num at h2
  · refine ⟨max 3 (-(p + θ)), ?_⟩
    set v : ℝ := max 3 (-(p + θ))
    have hv3 : 3 ≤ v := le_max_left 3 _
    have hv_neg : -(p + θ) ≤ v := le_max_right 3 _
    have hv1 : 0 < 1 + v := by linarith
    have hdiv : (1 + v) * (((2 * 0 + 2 * 1 * v + 1 * v) / (1 + v)) ^ 2 / 4) ≤ 9 * v / 4 := by
      have hsq : (1 + v) * (((2 * 0 + 2 * 1 * v + 1 * v) / (1 + v)) ^ 2 / 4) =
          9 * v ^ 2 / (4 * (1 + v)) := by
        field_simp [hv1.ne']
        ring
      rw [hsq, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    refine ⟨?_, hv1.le, by linarith⟩
    have hquad : 9 * v / 4 - 1 ^ 2 * v - 1 * v * 1 * v + 2 * 0 * 1 ≤ p + θ + 1 ^ 2 := by
      have hv_sq : v ≤ v * (v - 5 / 4) := by nlinarith
      linarith
    linarith

/-- Repaired rotated second-order cone (SOC) inequality for separable non-concave QP with
`1 ≤ v`. -/
def nonConcaveQuadRepairedIneq (uBar Δu p θ x v : ℝ) : Prop :=
  1 ≤ v ∧
    0 ≤ p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v ∧
    (2 * x - (2 * uBar + Δu) * v) ^ 2 ≤
      4 * (v - 1) * (p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v)

lemma nonConcaveQuadRepairedIneq_def (uBar Δu p θ x v : ℝ) :
    nonConcaveQuadRepairedIneq uBar Δu p θ x v =
      (1 ≤ v ∧
        0 ≤ p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v ∧
        (2 * x - (2 * uBar + Δu) * v) ^ 2 ≤
          4 * (v - 1) * (p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v)) := rfl

@[simp, grind =]
lemma nonConcaveQuadRepairedIneq_iff {uBar Δu p θ x v : ℝ} :
    nonConcaveQuadRepairedIneq uBar Δu p θ x v ↔
      1 ≤ v ∧
        0 ≤ p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v ∧
        (2 * x - (2 * uBar + Δu) * v) ^ 2 ≤
          4 * (v - 1) * (p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v) := Iff.rfl

/-- **Repaired rotated-SOC equivalence for separable non-concave QP**: for any `0 < Δu` and any
real `uBar, p, θ, x`, the interval robust inequality over `[uBar, uBar + Δu]` holds if and only
if `nonConcaveQuadRepairedIneq uBar Δu p θ x v` holds for some `v ≥ 1`. -/
theorem nonConcaveQuad_ineq_iff_rotatedSOC {uBar Δu p θ x : ℝ} (hΔu : 0 < Δu) :
    (∀ u ∈ Set.Icc uBar (uBar + Δu), (x - u) ^ 2 - (x - uBar) ^ 2 ≤ p + θ) ↔
      ∃ v : ℝ, nonConcaveQuadRepairedIneq uBar Δu p θ x v := by
  constructor
  · intro h
    have h0 : 0 ≤ p + θ := by
      simpa using h uBar ⟨le_rfl, le_add_of_nonneg_right hΔu.le⟩
    have h1 : Δu * (Δu - 2 * (x - uBar)) ≤ p + θ := by
      have := h (uBar + Δu) ⟨le_add_of_nonneg_right hΔu.le, le_rfl⟩
      linarith
    by_cases hmid : 2 * x = 2 * uBar + Δu
    · refine ⟨1, le_rfl, ?_, ?_⟩
      · have hceq : p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * 1 = p + θ := by
          linear_combination -uBar * hmid
        rw [hceq]; exact h0
      · have hbeq : 2 * x - (2 * uBar + Δu) * 1 = 0 := by linarith
        rw [hbeq]; simp
    · let q : ℝ := Δu - 2 * (x - uBar)
      have hq_ne : q ≠ 0 := fun hq0 ↦ hmid (by dsimp [q] at hq0; linarith)
      let s : ℝ := |q| / Δu
      have hs_pos : 0 < s := div_pos (abs_pos.mpr hq_ne) hΔu
      have hs_discr : (q + Δu * s) ^ 2 ≤ 4 * s * (p + θ) := by
        rcases le_or_gt 0 q with hqp | hqn
        · have hs_eq : Δu * s = q := by dsimp [s]; rw [abs_of_nonneg hqp]; field_simp [hΔu.ne']
          rw [hs_eq]
          have hmul : 4 * q * (Δu * q) ≤ 4 * q * (p + θ) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
          nlinarith [hs_eq]
        · have hs_eq : Δu * s = -q := by dsimp [s]; rw [abs_of_neg hqn]; field_simp [hΔu.ne']
          rw [hs_eq, add_neg_cancel, sq, zero_mul]
          exact mul_nonneg (mul_nonneg (by norm_num) hs_pos.le) h0
      have hdiscr_full : (2 * x - (2 * uBar + Δu) * (1 + s)) ^ 2 ≤
          4 * ((1 + s) - 1) *
            (p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * (1 + s)) := by
        have hid1 : 4 * ((1 + s) - 1) *
            (p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * (1 + s)) -
            (2 * x - (2 * uBar + Δu) * (1 + s)) ^ 2 =
            4 * s * (p + θ) - (q + Δu * s) ^ 2 := by
          dsimp [q]; ring
        linarith
      have hc_nonneg : 0 ≤ p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * (1 + s) := by
        nlinarith [sq_nonneg (2 * x - (2 * uBar + Δu) * (1 + s))]
      exact ⟨1 + s, by linarith, hc_nonneg, hdiscr_full⟩
  · rintro ⟨v, hv1, hc, hdiscr⟩ u hu
    have hquad_u : 0 ≤ (v - 1) * u ^ 2 + (2 * x - (2 * uBar + Δu) * v) * u +
        (p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v) := by
      rcases eq_or_lt_of_le hv1 with rfl | hv_gt
      · have hsq0 : (2 * x - (2 * uBar + Δu) * 1) ^ 2 ≤ 0 := by linarith
        have hb0 : 2 * x - (2 * uBar + Δu) * 1 = 0 :=
          sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
        rw [hb0, sub_self, zero_mul, zero_mul, zero_add, zero_add]
        exact hc
      · have h4 : 0 < 4 * (v - 1) := by linarith
        have hmul : 0 ≤ 4 * (v - 1) * ((v - 1) * u ^ 2 + (2 * x - (2 * uBar + Δu) * v) * u +
            (p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v)) := by
          have hid : 4 * (v - 1) * ((v - 1) * u ^ 2 + (2 * x - (2 * uBar + Δu) * v) * u +
              (p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v)) =
              (2 * (v - 1) * u + (2 * x - (2 * uBar + Δu) * v)) ^ 2 +
                (4 * (v - 1) * (p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v) -
                  (2 * x - (2 * uBar + Δu) * v) ^ 2) := by ring
          nlinarith [sq_nonneg (2 * (v - 1) * u + (2 * x - (2 * uBar + Δu) * v))]
        exact nonneg_of_mul_nonneg_right hmul h4
    have hg : u ^ 2 - (2 * uBar + Δu) * u + (uBar ^ 2 + uBar * Δu) ≤ 0 := by
      nlinarith [hu.1, hu.2]
    have hvg : v * (u ^ 2 - (2 * uBar + Δu) * u + (uBar ^ 2 + uBar * Δu)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hg
    have hid : (x - u) ^ 2 - (x - uBar) ^ 2 - (p + θ) =
        v * (u ^ 2 - (2 * uBar + Δu) * u + (uBar ^ 2 + uBar * Δu)) -
          ((v - 1) * u ^ 2 + (2 * x - (2 * uBar + Δu) * v) * u +
            (p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v)) := by ring
    linarith

/-- Strict `1 < v` division form of `nonConcaveQuad_ineq_iff_rotatedSOC` when
`2 * x ≠ 2 * uBar + Δu`. -/
theorem nonConcaveQuad_ineq_iff_div {uBar Δu p θ x : ℝ} (hΔu : 0 < Δu)
    (hneq : 2 * x ≠ 2 * uBar + Δu) :
    (∀ u ∈ Set.Icc uBar (uBar + Δu), (x - u) ^ 2 - (x - uBar) ^ 2 ≤ p + θ) ↔
      ∃ v : ℝ, 1 < v ∧
        (2 * x - (2 * uBar + Δu) * v) ^ 2 / (4 * (v - 1)) -
          (uBar ^ 2 + uBar * Δu) * v + 2 * x * uBar - uBar ^ 2 ≤ p + θ := by
  rw [nonConcaveQuad_ineq_iff_rotatedSOC hΔu]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv1, hc, hdiscr⟩
    rcases eq_or_lt_of_le hv1 with rfl | hv_gt
    · have h0 : (2 * x - (2 * uBar + Δu) * 1) ^ 2 ≤ 0 := by linarith
      exact absurd (by linarith [sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))]) hneq
    · refine ⟨v, hv_gt, ?_⟩
      have hdiv : (2 * x - (2 * uBar + Δu) * v) ^ 2 / (4 * (v - 1)) ≤
          p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v :=
        (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
  · rintro ⟨v, hv_gt, hdiv⟩
    have hmul : (2 * x - (2 * uBar + Δu) * v) ^ 2 ≤
        4 * (v - 1) * (p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v) := by
      have h1 := (div_le_iff₀ (show 0 < 4 * (v - 1) by linarith)).mp (by linarith :
        (2 * x - (2 * uBar + Δu) * v) ^ 2 / (4 * (v - 1)) ≤
          p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v)
      linarith
    have hc : 0 ≤ p + θ - 2 * x * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v := by
      nlinarith [sq_nonneg (2 * x - (2 * uBar + Δu) * v)]
    exact ⟨v, hv_gt.le, hc, hmul⟩

/-- Feasible set of the repaired rotated-SOC $\Gamma$-counterpart for separable non-concave QP. -/
def nonConcaveQuadRepairedFeasible {ι : Type*} (X : Set (ι → ℝ)) (uBar Δu : ι → ℝ) :
    Set ((ι → ℝ) × (ι → ℝ) × ℝ × (ι → ℝ)) :=
  {xpθv | xpθv.1 ∈ X ∧ (∀ i, 0 ≤ xpθv.2.1 i) ∧ 0 ≤ xpθv.2.2.1 ∧
    ∀ i, nonConcaveQuadRepairedIneq (uBar i) (Δu i) (xpθv.2.1 i) xpθv.2.2.1
      (xpθv.1 i) (xpθv.2.2.2 i)}

lemma nonConcaveQuadRepairedFeasible_def {ι : Type*} (X : Set (ι → ℝ)) (uBar Δu : ι → ℝ) :
    nonConcaveQuadRepairedFeasible X uBar Δu =
      {xpθv | xpθv.1 ∈ X ∧ (∀ i, 0 ≤ xpθv.2.1 i) ∧ 0 ≤ xpθv.2.2.1 ∧
        ∀ i, nonConcaveQuadRepairedIneq (uBar i) (Δu i) (xpθv.2.1 i) xpθv.2.2.1
          (xpθv.1 i) (xpθv.2.2.2 i)} := rfl

@[simp, grind =]
lemma mem_nonConcaveQuadRepairedFeasible_iff {ι : Type*} {X : Set (ι → ℝ)} {uBar Δu : ι → ℝ}
    {xpθv : (ι → ℝ) × (ι → ℝ) × ℝ × (ι → ℝ)} :
    xpθv ∈ nonConcaveQuadRepairedFeasible X uBar Δu ↔
      xpθv.1 ∈ X ∧ (∀ i, 0 ≤ xpθv.2.1 i) ∧ 0 ≤ xpθv.2.2.1 ∧
        ∀ i, nonConcaveQuadRepairedIneq (uBar i) (Δu i) (xpθv.2.1 i) xpθv.2.2.1
          (xpθv.1 i) (xpθv.2.2.2 i) := Iff.rfl

/-- Repaired rotated-SOC $\Gamma$-counterpart optimal value in `EReal` for separable non-concave
QP. -/
noncomputable def nonConcaveQuadRepairedCounterpart {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (uBar Δu : ι → ℝ) (Γ : ℕ) : EReal :=
  ⨅ xpθv ∈ nonConcaveQuadRepairedFeasible X uBar Δu,
    (((Γ : ℝ) * xpθv.2.2.1 + ∑ i : ι, ((xpθv.1 i - uBar i) ^ 2 + xpθv.2.1 i) : ℝ) : EReal)

lemma nonConcaveQuadRepairedCounterpart_def {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (uBar Δu : ι → ℝ) :
    nonConcaveQuadRepairedCounterpart X uBar Δu = fun (Γ : ℕ) ↦
      ⨅ xpθv ∈ nonConcaveQuadRepairedFeasible X uBar Δu,
        (((Γ : ℝ) * xpθv.2.2.1 + ∑ i : ι, ((xpθv.1 i - uBar i) ^ 2 + xpθv.2.1 i) : ℝ) :
          EReal) := rfl

@[grind =]
lemma nonConcaveQuadRepairedCounterpart_apply {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (uBar Δu : ι → ℝ) (Γ : ℕ) :
    nonConcaveQuadRepairedCounterpart X uBar Δu Γ =
      ⨅ xpθv ∈ nonConcaveQuadRepairedFeasible X uBar Δu,
        (((Γ : ℝ) * xpθv.2.2.1 + ∑ i : ι, ((xpθv.1 i - uBar i) ^ 2 + xpθv.2.1 i) : ℝ) :
          EReal) := rfl

private lemma mem_remodelFeasible_iff_exists_nonConcaveQuadRepaired {ι : Type*}
    {X : Set (ι → ℝ)} {uBar Δu : ι → ℝ} (hΔu : ∀ i, 0 < Δu i)
    {xpθ : (ι → ℝ) × (ι → ℝ) × ℝ} :
    xpθ ∈ remodelFeasible X (fun i (x : ι → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
        (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar ↔
      ∃ v : ι → ℝ, (xpθ.1, xpθ.2.1, xpθ.2.2, v) ∈ nonConcaveQuadRepairedFeasible X uBar Δu := by
  rw [mem_remodelFeasible_iff]
  simp only [mem_nonConcaveQuadRepairedFeasible_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx, hp, hθ, hdev⟩
    have hv_ex : ∀ i : ι, ∃ v_i : ℝ,
        nonConcaveQuadRepairedIneq (uBar i) (Δu i) (xpθ.2.1 i) xpθ.2.2 (xpθ.1 i) v_i := fun i ↦ by
      refine (nonConcaveQuad_ineq_iff_rotatedSOC (hΔu i)).mp fun u hu ↦ ?_
      have hle := hdev i
      rw [gammaDeviation_eq_iSup_sub] at hle
      exact EReal.coe_le_coe_iff.mp ((le_iSup₂ (f := fun u _ ↦
        (((xpθ.1 i - u) ^ 2 - (xpθ.1 i - uBar i) ^ 2 : ℝ) : EReal)) u hu).trans hle)
    choose v hv using hv_ex
    exact ⟨v, hx, hp, hθ, hv⟩
  · rintro ⟨v, hx, hp, hθ, hrep⟩
    refine ⟨hx, hp, hθ, fun i ↦ ?_⟩
    rw [gammaDeviation_eq_iSup_sub]
    refine iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr ?_
    exact (nonConcaveQuad_ineq_iff_rotatedSOC (hΔu i)).mpr ⟨v i, hrep i⟩ u hu

/-- **Separable non-concave QP rotated-SOC $\Gamma$-counterpart equivalence**: for `1 ≤ Γ` and
`∀ i, 0 < Δu i`, `gammaCounterpart` equals `nonConcaveQuadRepairedCounterpart` in `EReal`. -/
theorem gammaCounterpart_nonConcaveQuad_eq_repaired {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (uBar : ι → ℝ) {Δu : ι → ℝ} (hΔu : ∀ i, 0 < Δu i) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart X (fun i (x : ι → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
        (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ =
      nonConcaveQuadRepairedCounterpart X uBar Δu Γ := by
  have huBar : ∀ i, uBar i ∈ Set.Icc (uBar i) (uBar i + Δu i) :=
    fun i ↦ ⟨le_rfl, le_add_of_nonneg_right (hΔu i).le⟩
  refine (gammaCounterpart_eq_remodelCounterpart X _ _ uBar huBar hΓ).trans ?_
  rw [remodelCounterpart_apply, nonConcaveQuadRepairedCounterpart_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun xpθv hxpθv ↦ iInf₂_le (xpθv.1, xpθv.2.1, xpθv.2.2.1) ?_
    exact (mem_remodelFeasible_iff_exists_nonConcaveQuadRepaired hΔu).mpr ⟨xpθv.2.2.2, hxpθv⟩
  · refine le_iInf₂ fun xpθ hxpθ ↦ ?_
    obtain ⟨v, hv⟩ := (mem_remodelFeasible_iff_exists_nonConcaveQuadRepaired hΔu).mp hxpθ
    exact iInf₂_le (xpθ.1, xpθ.2.1, xpθ.2.2, v) hv

/-- Real-valued `sInf` corollary of `gammaCounterpart_nonConcaveQuad_eq_repaired` when `X` is
nonempty and `∀ i, 0 < Δu i`. -/
theorem sInf_gammaCounterpart_nonConcaveQuad_eq_repaired {ι : Type*} [Fintype ι]
    {X : Set (ι → ℝ)} (hXne : X.Nonempty) (uBar : ι → ℝ) {Δu : ι → ℝ} (hΔu : ∀ i, 0 < Δu i)
    (Γ : ℕ) :
    sInf ((fun x : ι → ℝ ↦ (∑ i : ι, (x i - uBar i) ^ 2) +
        Optimization.discreteBudgetMax Γ (fun i ↦
          sSup ((fun u : ℝ ↦ (x i - u) ^ 2) '' Set.Icc (uBar i) (uBar i + Δu i)) -
            (x i - uBar i) ^ 2)) '' X) =
      sInf ((fun xpθv : (ι → ℝ) × (ι → ℝ) × ℝ × (ι → ℝ) ↦
        (Γ : ℝ) * xpθv.2.2.1 + ∑ i : ι, ((xpθv.1 i - uBar i) ^ 2 + xpθv.2.1 i)) ''
        nonConcaveQuadRepairedFeasible X uBar Δu) := by
  have huBar : ∀ i, uBar i ∈ Set.Icc (uBar i) (uBar i + Δu i) :=
    fun i ↦ ⟨le_rfl, le_add_of_nonneg_right (hΔu i).le⟩
  have hU_bdd : ∀ x ∈ X, ∀ i : ι,
      BddAbove ((fun u : ℝ ↦ (x i - u) ^ 2) '' Set.Icc (uBar i) (uBar i + Δu i)) := by
    intro x _ i
    exact ⟨max ((x i - uBar i) ^ 2) ((x i - (uBar i + Δu i)) ^ 2),
      by rintro _ ⟨u, hu, rfl⟩; exact sq_sub_le_max_endpoints hu⟩
  have hbdd : BddBelow ((fun x : ι → ℝ ↦ (∑ i : ι, (x i - uBar i) ^ 2) +
      Optimization.discreteBudgetMax Γ (fun i ↦
        sSup ((fun u : ℝ ↦ (x i - u) ^ 2) '' Set.Icc (uBar i) (uBar i + Δu i)) -
          (x i - uBar i) ^ 2)) '' X) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      (le_trans ?_ (Optimization.sum_le_discreteBudgetMax (Γ := Γ) (S := ∅) (by simp)))
    simp
  refine (sInf_gammaCounterpart_eq_sInf_remodel hXne _ _ uBar huBar hU_bdd Γ hbdd).trans
    (congrArg sInf ?_)
  ext r
  constructor
  · rintro ⟨xpθ, hxpθ, rfl⟩
    obtain ⟨v, hv⟩ := (mem_remodelFeasible_iff_exists_nonConcaveQuadRepaired hΔu).mp hxpθ
    exact ⟨(xpθ.1, xpθ.2.1, xpθ.2.2, v), hv, rfl⟩
  · rintro ⟨xpθv, hxpθv, rfl⟩
    exact ⟨(xpθv.1, xpθv.2.1, xpθv.2.2.1),
      (mem_remodelFeasible_iff_exists_nonConcaveQuadRepaired hΔu).mpr ⟨xpθv.2.2.2, hxpθv⟩, rfl⟩

/-- **Unconditional joint convexity of the repaired perspective function**: the function
`(x, v) ↦ (2 * x - (2 * uBar + Δu) * v)^2 / (4 * (v - 1)) - (uBar^2 + uBar * Δu) * v +
2 * x * uBar - uBar^2` is jointly `ConvexOn ℝ` on `Set.univ ×ˢ Set.Ioi (1 : ℝ)` for all real
`uBar, Δu : ℝ`, without requiring `x ≥ 0` or `x ≥ uBar`. -/
theorem convexOn_nonConcaveQuadPerspective (uBar Δu : ℝ) :
    ConvexOn ℝ (Set.univ ×ˢ Set.Ioi (1 : ℝ))
      (fun xv : ℝ × ℝ ↦
        (2 * xv.1 - (2 * uBar + Δu) * xv.2) ^ 2 / (4 * (xv.2 - 1)) -
          (uBar ^ 2 + uBar * Δu) * xv.2 + 2 * xv.1 * uBar - uBar ^ 2) := by
  refine ⟨convex_univ.prod (convex_Ioi 1), ?_⟩
  rintro ⟨x₁, v₁⟩ ⟨_, hv₁⟩ ⟨x₂, v₂⟩ ⟨_, hv₂⟩ a b ha hb hab
  simp only [Set.mem_Ioi] at hv₁ hv₂
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have ht₁ : 0 < v₁ - 1 := sub_pos.mpr hv₁
  have ht₂ : 0 < v₂ - 1 := sub_pos.mpr hv₂
  have htab : 0 < a * (v₁ - 1) + b * (v₂ - 1) := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos ht₁) (mul_nonneg hb ht₂.le)
  let y₁ : ℝ := 2 * x₁ - (2 * uBar + Δu) * v₁
  let y₂ : ℝ := 2 * x₂ - (2 * uBar + Δu) * v₂
  have hpersp : (a * y₁ + b * y₂) ^ 2 / (4 * (a * (v₁ - 1) + b * (v₂ - 1))) ≤
      a * (y₁ ^ 2 / (4 * (v₁ - 1))) + b * (y₂ ^ 2 / (4 * (v₂ - 1))) := by
    have hmul : 0 < 4 * (v₁ - 1) * (v₂ - 1) * (a * (v₁ - 1) + b * (v₂ - 1)) := by positivity
    rw [show a * (y₁ ^ 2 / (4 * (v₁ - 1))) + b * (y₂ ^ 2 / (4 * (v₂ - 1))) =
        (a * y₁ ^ 2 * (v₂ - 1) + b * y₂ ^ 2 * (v₁ - 1)) / (4 * (v₁ - 1) * (v₂ - 1)) by
      field_simp [ht₁.ne', ht₂.ne']]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (a * y₁ ^ 2 * (v₂ - 1) + b * y₂ ^ 2 * (v₁ - 1)) *
        (4 * (a * (v₁ - 1) + b * (v₂ - 1))) -
        (a * y₁ + b * y₂) ^ 2 * (4 * (v₁ - 1) * (v₂ - 1)) =
        4 * a * b * (y₁ * (v₂ - 1) - y₂ * (v₁ - 1)) ^ 2 := by ring
    have hsq : 0 ≤ 4 * a * b * (y₁ * (v₂ - 1) - y₂ * (v₁ - 1)) ^ 2 := by positivity
    linarith
  have hv_comb : a * v₁ + b * v₂ - 1 = a * (v₁ - 1) + b * (v₂ - 1) := by
    calc a * v₁ + b * v₂ - 1 = a * v₁ + b * v₂ - (a + b) := by rw [hab]
      _ = a * (v₁ - 1) + b * (v₂ - 1) := by ring
  have hy_comb : 2 * (a * x₁ + b * x₂) - (2 * uBar + Δu) * (a * v₁ + b * v₂) =
      a * y₁ + b * y₂ := by
    dsimp [y₁, y₂]; ring
  rw [hv_comb, hy_comb]
  have haff : -(uBar ^ 2 + uBar * Δu) * (a * v₁ + b * v₂) + 2 * (a * x₁ + b * x₂) * uBar -
      uBar ^ 2 = a * (-(uBar ^ 2 + uBar * Δu) * v₁ + 2 * x₁ * uBar - uBar ^ 2) +
        b * (-(uBar ^ 2 + uBar * Δu) * v₂ + 2 * x₂ * uBar - uBar ^ 2) := by
    calc -(uBar ^ 2 + uBar * Δu) * (a * v₁ + b * v₂) + 2 * (a * x₁ + b * x₂) * uBar - uBar ^ 2
        = -(uBar ^ 2 + uBar * Δu) * (a * v₁ + b * v₂) + 2 * (a * x₁ + b * x₂) * uBar -
            (a + b) * uBar ^ 2 := by rw [hab, one_mul]
      _ = _ := by ring
  linarith

/-- Joint convexity of the repaired rotated-SOC constraint set
`nonConcaveQuadRepairedIneq uBar Δu p θ x v` in `(p, θ, x, v) : ℝ × ℝ × ℝ × ℝ`
(`Non_Linear_Objective_Functions_OR.tex`, line 2029), without requiring `x ≥ 0` or
dividing by `v - 1`. -/
theorem convex_nonConcaveQuadRepairedIneq (uBar Δu : ℝ) :
    Convex ℝ {pθxv : ℝ × ℝ × ℝ × ℝ |
      nonConcaveQuadRepairedIneq uBar Δu pθxv.1 pθxv.2.1 pθxv.2.2.1 pθxv.2.2.2} := by
  rintro ⟨p₁, θ₁, x₁, v₁⟩ h₁ ⟨p₂, θ₂, x₂, v₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, nonConcaveQuadRepairedIneq_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hv₁, hL₁, hw₁⟩
  rcases h₂ with ⟨hv₂, hL₂, hw₂⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  let t₁ : ℝ := v₁ - 1
  let t₂ : ℝ := v₂ - 1
  let L₁ : ℝ := p₁ + θ₁ - 2 * x₁ * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v₁
  let L₂ : ℝ := p₂ + θ₂ - 2 * x₂ * uBar + uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * v₂
  let w₁ : ℝ := 2 * x₁ - (2 * uBar + Δu) * v₁
  let w₂ : ℝ := 2 * x₂ - (2 * uBar + Δu) * v₂
  have ht₁ : 0 ≤ t₁ := sub_nonneg.mpr hv₁
  have ht₂ : 0 ≤ t₂ := sub_nonneg.mpr hv₂
  have hv_comb : a * v₁ + b * v₂ - 1 = a * t₁ + b * t₂ := by
    calc a * v₁ + b * v₂ - 1 = a * v₁ + b * v₂ - (a + b) := by rw [hab]
      _ = a * t₁ + b * t₂ := by dsimp [t₁, t₂]; ring
  have hL_comb : (a * p₁ + b * p₂) + (a * θ₁ + b * θ₂) - 2 * (a * x₁ + b * x₂) * uBar +
      uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * (a * v₁ + b * v₂) = a * L₁ + b * L₂ := by
    calc (a * p₁ + b * p₂) + (a * θ₁ + b * θ₂) - 2 * (a * x₁ + b * x₂) * uBar +
          uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * (a * v₁ + b * v₂)
        = (a * p₁ + b * p₂) + (a * θ₁ + b * θ₂) - 2 * (a * x₁ + b * x₂) * uBar +
            (a + b) * uBar ^ 2 + (uBar ^ 2 + uBar * Δu) * (a * v₁ + b * v₂) := by
          rw [hab, one_mul]
      _ = a * L₁ + b * L₂ := by dsimp [L₁, L₂]; ring
  have hw_comb : 2 * (a * x₁ + b * x₂) - (2 * uBar + Δu) * (a * v₁ + b * v₂) =
      a * w₁ + b * w₂ := by
    dsimp [w₁, w₂]; ring
  have hv_nonneg : 0 ≤ a * t₁ + b * t₂ := by positivity
  refine ⟨by linarith [hv_comb, hv_nonneg], by rw [hL_comb]; positivity, ?_⟩
  rw [hv_comb, hL_comb, hw_comb]
  exact rotated_soc_convex_comb ht₁ hL₁ hw₁ ht₂ hL₂ hw₂ ha hb

/-- Joint convexity of the repaired rotated-SOC $\Gamma$-counterpart feasible set
`nonConcaveQuadRepairedFeasible X uBar Δu` (`Non_Linear_Objective_Functions_OR.tex`,
line 2029) whenever `X : Set (ι → ℝ)` is convex, for arbitrary `uBar Δu : ι → ℝ`. -/
theorem convex_nonConcaveQuadRepairedFeasible {ι : Type*} {X : Set (ι → ℝ)}
    (hX : Convex ℝ X) (uBar Δu : ι → ℝ) :
    Convex ℝ (nonConcaveQuadRepairedFeasible X uBar Δu) := by
  rintro ⟨x₁, p₁, θ₁, v₁⟩ h₁ ⟨x₂, p₂, θ₂, v₂⟩ h₂ a b ha hb hab
  rw [mem_nonConcaveQuadRepairedFeasible_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hx₁, hp₁, hθ₁, hineq₁⟩
  rcases h₂ with ⟨hx₂, hp₂, hθ₂, hineq₂⟩
  refine ⟨hX hx₁ hx₂ ha hb hab, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hp₁ i)) (mul_nonneg hb (hp₂ i))
  · exact add_nonneg (mul_nonneg ha hθ₁) (mul_nonneg hb hθ₂)
  · exact convex_nonConcaveQuadRepairedIneq (uBar i) (Δu i)
      (x := (p₁ i, θ₁, x₁ i, v₁ i)) (y := (p₂ i, θ₂, x₂ i, v₂ i))
      (hineq₁ i) (hineq₂ i) ha hb hab

/-- Non-vacuity witness on `Fin 1` at budget `Γ = 1` with `X = Set.Icc (-2 : Fin 1 → ℝ) 2`
(containing negative points `x = ![-2]`), `uBar = ![1]`, and `Δu = ![2]`: both `gammaCounterpart`
and `nonConcaveQuadRepairedCounterpart` attain optimal value `1` (at `x = ![2]`). -/
theorem fin1_nonConcaveQuad_witness :
    let X : Set (Fin 1 → ℝ) := Set.Icc (-2 : Fin 1 → ℝ) 2
    let uBar : Fin 1 → ℝ := ![1]
    let Δu : Fin 1 → ℝ := ![2]
    ![(-2 : ℝ)] ∈ X ∧ (∀ i : Fin 1, 0 < Δu i) ∧
      gammaCounterpart X (fun i (x : Fin 1 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
        (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar 1 = 1 ∧
      nonConcaveQuadRepairedCounterpart X uBar Δu 1 = 1 := by
  intro X uBar Δu
  have hmem_neg : ![(-2 : ℝ)] ∈ X := ⟨fun i ↦ by fin_cases i; norm_num,
    fun i ↦ by fin_cases i; norm_num⟩
  have hΔu : ∀ i : Fin 1, 0 < Δu i := fun i ↦ by fin_cases i; norm_num [Δu]
  have hmem_2 : ![(2 : ℝ)] ∈ X := ⟨fun i ↦ by fin_cases i; norm_num,
    fun i ↦ by fin_cases i; norm_num⟩
  have hgamma : gammaCounterpart X (fun i (x : Fin 1 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
      (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar 1 = 1 := by
    rw [gammaCounterpart_apply]
    have hpt_ge : ∀ x ∈ X, (1 : EReal) ≤
        ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 1) ↦ S.card ≤ 1),
          gammaSubsetObj (fun i (x : Fin 1 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
            (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar S x := fun x hx ↦ by
      have hS1 : ({0} : Finset (Fin 1)) ∈ Finset.univ.powerset.filter
          (fun S : Finset (Fin 1) ↦ S.card ≤ 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp⟩
      refine le_trans ?_ (le_iSup₂ ({0} : Finset (Fin 1)) hS1)
      have hx_le : x 0 ≤ 2 := hx.2 0
      have h3 : (3 : ℝ) ∈ Set.Icc (uBar 0) (uBar 0 + Δu 0) := by norm_num [uBar, Δu]
      have hsub : gammaSubsetObj (fun i (x : Fin 1 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
          (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar {0} x =
          gammaTermSup (fun (x : Fin 1 → ℝ) (u : ℝ) ↦ (x 0 - u) ^ 2)
            (Set.Icc (uBar 0) (uBar 0 + Δu 0)) x := by
        rw [gammaSubsetObj_apply, Finset.sum_singleton]
        have hem : (Finset.univ \ ({0} : Finset (Fin 1))) = ∅ := by ext i; fin_cases i; simp
        rw [hem, Finset.sum_empty, add_zero]
      rw [hsub]
      refine le_trans ?_ (le_gammaTermSup (fun (x : Fin 1 → ℝ) (u : ℝ) ↦ (x 0 - u) ^ 2) h3 x)
      rw [← EReal.coe_one, EReal.coe_le_coe_iff]
      nlinarith
    have hpt_2 : (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 1) ↦ S.card ≤ 1),
        gammaSubsetObj (fun i (x : Fin 1 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
          (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar S ![(2 : ℝ)]) ≤ 1 := by
      refine iSup₂_le fun S _ ↦ ?_
      rw [gammaSubsetObj_eq_add_sum_deviation]
      have hnom2 : ((∑ i : Fin 1, ((![(2 : ℝ)] : Fin 1 → ℝ) i - uBar i) ^ 2 : ℝ) : EReal) = 1 :=
        congrArg Real.toEReal (by simp [uBar]; norm_num)
      have hdev2 : gammaDeviation (fun (x : Fin 1 → ℝ) (u : ℝ) ↦ (x 0 - u) ^ 2)
          (Set.Icc (uBar 0) (uBar 0 + Δu 0)) (uBar 0) ![(2 : ℝ)] = 0 := by
        rw [gammaDeviation_eq_iSup_sub]
        refine le_antisymm (iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
        · have hu1 : 1 ≤ u := hu.1
          have hu3 : u ≤ 1 + 2 := hu.2
          have hx0 : (![(2 : ℝ)] : Fin 1 → ℝ) 0 = 2 := rfl
          have hu0 : uBar 0 = 1 := rfl
          rw [hx0, hu0]; nlinarith
        · have h1mem : (1 : ℝ) ∈ Set.Icc (uBar 0) (uBar 0 + Δu 0) :=
            ⟨by norm_num [uBar], by norm_num [uBar, Δu]⟩
          have hle := le_iSup₂ (f := fun u (_ : u ∈ Set.Icc (uBar 0) (uBar 0 + Δu 0)) ↦
            ((((![(2 : ℝ)] : Fin 1 → ℝ) 0 - u) ^ 2 -
              ((![(2 : ℝ)] : Fin 1 → ℝ) 0 - uBar 0) ^ 2 : ℝ) : EReal)) (1 : ℝ) h1mem
          simpa [uBar] using hle
      have hsum0 : ∑ i ∈ S, gammaDeviation (fun (x : Fin 1 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
          (Set.Icc (uBar i) (uBar i + Δu i)) (uBar i) ![(2 : ℝ)] = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by fin_cases i; exact hdev2
      rw [hnom2, hsum0, add_zero]
    exact le_antisymm ((iInf₂_le ![(2 : ℝ)] hmem_2).trans hpt_2) (le_iInf₂ hpt_ge)
  exact ⟨hmem_neg, hΔu, hgamma,
    (gammaCounterpart_nonConcaveQuad_eq_repaired X uBar hΔu (le_refl 1)).symm.trans hgamma⟩

/-- Non-vacuity witness on `Fin 2` at non-trivial budget `Γ = 1 < 2` with
`X = Set.Icc (![-2, -2] : Fin 2 → ℝ) ![2, 2]` (containing negative points `x = ![-2, -2]`),
`uBar = ![1, 1]`, and `Δu = ![2, 2]`: `nonConcaveQuadRepairedFeasible X uBar Δu` is convex and
both `gammaCounterpart` and `nonConcaveQuadRepairedCounterpart` attain optimal value `2` (at
`x = ![2, 2]`). -/
theorem fin2_nonConcaveQuad_witness :
    let X : Set (Fin 2 → ℝ) := Set.Icc (![-2, -2] : Fin 2 → ℝ) ![2, 2]
    let uBar : Fin 2 → ℝ := ![1, 1]
    let Δu : Fin 2 → ℝ := ![2, 2]
    ![(-2 : ℝ), -2] ∈ X ∧ (∀ i : Fin 2, 0 < Δu i) ∧
      Convex ℝ (nonConcaveQuadRepairedFeasible X uBar Δu) ∧
      gammaCounterpart X (fun i (x : Fin 2 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
        (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar 1 = 2 ∧
      nonConcaveQuadRepairedCounterpart X uBar Δu 1 = 2 := by
  intro X uBar Δu
  have hmem_neg : ![(-2 : ℝ), -2] ∈ X := ⟨fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num⟩
  have hΔu : ∀ i : Fin 2, 0 < Δu i := fun i ↦ by fin_cases i <;> norm_num [Δu]
  have hXconv : Convex ℝ X := fun x hx y hy a b ha hb hab ↦
    ⟨fun i ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hx.1 i) ha
      have h2 := mul_le_mul_of_nonneg_left (hy.1 i) hb
      calc (![-2, -2] : Fin 2 → ℝ) i
          = a * (![-2, -2] : Fin 2 → ℝ) i + b * (![-2, -2] : Fin 2 → ℝ) i := by
            linear_combination -((![-2, -2] : Fin 2 → ℝ) i) * hab
        _ ≤ (a • x + b • y) i := add_le_add h1 h2,
     fun i ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hx.2 i) ha
      have h2 := mul_le_mul_of_nonneg_left (hy.2 i) hb
      calc (a • x + b • y) i
          ≤ a * (![2, 2] : Fin 2 → ℝ) i + b * (![2, 2] : Fin 2 → ℝ) i := add_le_add h1 h2
        _ = (![2, 2] : Fin 2 → ℝ) i := by
            linear_combination (![2, 2] : Fin 2 → ℝ) i * hab⟩
  have hconv : Convex ℝ (nonConcaveQuadRepairedFeasible X uBar Δu) :=
    convex_nonConcaveQuadRepairedFeasible hXconv uBar Δu
  have hmem_2 : (![2, 2] : Fin 2 → ℝ) ∈ X := ⟨fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num⟩
  have hgamma : gammaCounterpart X (fun i (x : Fin 2 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
      (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar 1 = 2 := by
    rw [gammaCounterpart_apply]
    have h2 : ((2 : ℝ) : EReal) = 2 := EReal.coe_natCast (n := 2)
    have hpt_ge : ∀ x ∈ X, (2 : EReal) ≤
        ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦ S.card ≤ 1),
          gammaSubsetObj (fun i (x : Fin 2 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
            (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar S x := fun x _ ↦ by
      have hS0 : ({0} : Finset (Fin 2)) ∈ Finset.univ.powerset.filter
          (fun S : Finset (Fin 2) ↦ S.card ≤ 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp⟩
      have hS1 : ({1} : Finset (Fin 2)) ∈ Finset.univ.powerset.filter
          (fun S : Finset (Fin 2) ↦ S.card ≤ 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp⟩
      have h3_0 : (3 : ℝ) ∈ Set.Icc (uBar 0) (uBar 0 + Δu 0) := by norm_num [uBar, Δu]
      have h3_1 : (3 : ℝ) ∈ Set.Icc (uBar 1) (uBar 1 + Δu 1) := by norm_num [uBar, Δu]
      have hsub0 : gammaSubsetObj (fun i (x : Fin 2 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
          (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar {0} x =
          gammaTermSup (fun (x : Fin 2 → ℝ) (u : ℝ) ↦ (x 0 - u) ^ 2)
            (Set.Icc (uBar 0) (uBar 0 + Δu 0)) x +
            (((x 1 - uBar 1) ^ 2 : ℝ) : EReal) := by
        rw [gammaSubsetObj_apply, Finset.sum_singleton]
        have hsdiff : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by
          ext i; fin_cases i <;> simp
        rw [hsdiff, Finset.sum_singleton]
      have hsub1 : gammaSubsetObj (fun i (x : Fin 2 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
          (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar {1} x =
          gammaTermSup (fun (x : Fin 2 → ℝ) (u : ℝ) ↦ (x 1 - u) ^ 2)
            (Set.Icc (uBar 1) (uBar 1 + Δu 1)) x +
            (((x 0 - uBar 0) ^ 2 : ℝ) : EReal) := by
        rw [gammaSubsetObj_apply, Finset.sum_singleton]
        have hsdiff : (Finset.univ \ ({1} : Finset (Fin 2))) = {0} := by
          ext i; fin_cases i <;> simp
        rw [hsdiff, Finset.sum_singleton]
      have h0_le : (((x 0 - 3) ^ 2 + (x 1 - 1) ^ 2 : ℝ) : EReal) ≤
          ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦ S.card ≤ 1),
            gammaSubsetObj (fun i (x : Fin 2 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
              (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar S x := by
        refine le_trans ?_ (le_iSup₂ ({0} : Finset (Fin 2)) hS0)
        rw [hsub0, EReal.coe_add]
        have hu1 : uBar 1 = 1 := rfl
        rw [hu1]
        exact add_le_add_left
          (le_gammaTermSup (fun (x : Fin 2 → ℝ) (u : ℝ) ↦ (x 0 - u) ^ 2) h3_0 x) _
      have h1_le : (((x 0 - 1) ^ 2 + (x 1 - 3) ^ 2 : ℝ) : EReal) ≤
          ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦ S.card ≤ 1),
            gammaSubsetObj (fun i (x : Fin 2 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
              (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar S x := by
        refine le_trans ?_ (le_iSup₂ ({1} : Finset (Fin 2)) hS1)
        rw [hsub1, EReal.coe_add, add_comm (((x 0 - 1) ^ 2 : ℝ) : EReal)]
        have hu0 : uBar 0 = 1 := rfl
        rw [hu0]
        exact add_le_add_left
          (le_gammaTermSup (fun (x : Fin 2 → ℝ) (u : ℝ) ↦ (x 1 - u) ^ 2) h3_1 x) _
      have hsum4 : 4 ≤ ((x 0 - 3) ^ 2 + (x 1 - 1) ^ 2) + ((x 0 - 1) ^ 2 + (x 1 - 3) ^ 2) := by
        nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1 - 2)]
      rcases le_total ((x 0 - 3) ^ 2 + (x 1 - 1) ^ 2) ((x 0 - 1) ^ 2 + (x 1 - 3) ^ 2) with hle | hle
      · refine le_trans ?_ h1_le
        rw [← h2, EReal.coe_le_coe_iff]
        linarith
      · refine le_trans ?_ h0_le
        rw [← h2, EReal.coe_le_coe_iff]
        linarith
    have hpt_2 : (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦ S.card ≤ 1),
        gammaSubsetObj (fun i (x : Fin 2 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
          (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar S ![2, 2]) ≤ 2 := by
      refine iSup₂_le fun S _ ↦ ?_
      rw [gammaSubsetObj_eq_add_sum_deviation]
      have hnom2 : ((∑ i : Fin 2, ((![2, 2] : Fin 2 → ℝ) i - uBar i) ^ 2 : ℝ) : EReal) = 2 := by
        rw [Fin.sum_univ_two, ← h2, EReal.coe_eq_coe_iff]
        norm_num [uBar]
      have hdev2 : ∀ i : Fin 2, gammaDeviation (fun (x : Fin 2 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
          (Set.Icc (uBar i) (uBar i + Δu i)) (uBar i) ![2, 2] = 0 := fun i ↦ by
        rw [gammaDeviation_eq_iSup_sub]
        have hx2 : (![2, 2] : Fin 2 → ℝ) i = 2 := by fin_cases i <;> rfl
        have hu1 : uBar i = 1 := by fin_cases i <;> rfl
        have hdu2 : Δu i = 2 := by fin_cases i <;> rfl
        refine le_antisymm (iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
        · have hlo : 1 ≤ u := by linarith [hu.1]
          have hhi : u ≤ 3 := by linarith [hu.2]
          rw [hx2, hu1]
          nlinarith
        · have h1mem : (1 : ℝ) ∈ Set.Icc (uBar i) (uBar i + Δu i) :=
            ⟨by rw [hu1], by rw [hu1, hdu2]; norm_num⟩
          have hle := le_iSup₂ (f := fun u (_ : u ∈ Set.Icc (uBar i) (uBar i + Δu i)) ↦
            ((((![2, 2] : Fin 2 → ℝ) i - u) ^ 2 -
              ((![2, 2] : Fin 2 → ℝ) i - uBar i) ^ 2 : ℝ) : EReal)) (1 : ℝ) h1mem
          simpa [hx2, hu1] using hle
      have hsum0 : ∑ i ∈ S, gammaDeviation (fun (x : Fin 2 → ℝ) (u : ℝ) ↦ (x i - u) ^ 2)
          (Set.Icc (uBar i) (uBar i + Δu i)) (uBar i) ![2, 2] = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hdev2 i
      rw [hnom2, hsum0, add_zero]
    exact le_antisymm ((iInf₂_le (![2, 2] : Fin 2 → ℝ) hmem_2).trans hpt_2) (le_iInf₂ hpt_ge)
  exact ⟨hmem_neg, hΔu, hconv, hgamma,
    (gammaCounterpart_nonConcaveQuad_eq_repaired X uBar hΔu (le_refl 1)).symm.trans hgamma⟩

end NonConcaveQP

end Papers.arxiv_2304_01688
