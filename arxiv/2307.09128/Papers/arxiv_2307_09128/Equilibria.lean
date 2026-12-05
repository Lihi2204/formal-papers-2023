module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indrajyoti Gaine, Swadesh Pal, Poulami
   Chatterjee, Malay Banerjee, "Structural sensitivity of chaotic dynamics in Hastings-Powell's
   model", arXiv:2307.09128, https://arxiv.org/abs/2307.09128. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2307.09128/README.md.
-/

public import Papers.arxiv_2307_09128.Defs
public import Papers.arxiv_2307_09128.Responses

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Equilibrium Classification, Nullcline Root Counting, and Saddle-Node Threshold

This module formalizes Section 3 (`\label{EqPtSt}`, lines 105-158) and Figures 1-2
(`fig:figinterior2`, `fig:figinterior`) of `arXiv:2307.09128`, including:
- Feasible equilibria `E₀`, `E₁`, absence of nontrivial `xz`/`yz` boundary equilibria, and the
  unique boundary equilibrium `E_b = (x_b, y_b, 0)` iff `d₁ < min (f₁ 1) f₁Inf`.
- Algebraic reformulation `re_algeb_equn` for interior equilibria `E_* = (x_*, y_*, z_*)`.
- Exact root counting for `1 - x - y_* f̃₁(x) = 0` via strict concavity of `preyNullclineGap`,
  existence and uniqueness of the saddle-node threshold `(x_*^S, y_*^S, d₂^S)`, and the derivative
  sign identity `1 - 2x - y f₁'(x) = -x (1 + y f̃₁'(x))`.
- Sharp repairs and explicit Holling II counterexamples for lines 139, 152 (`y_* β₁ = 1`), and
  line 155 (`d₂ < d₂^S` without `y_* β₁ > 1`).

## Main declarations

- `Papers.«arxiv-2307.09128».feasibleEquilibrium`, `E₀_isEquilibrium`, `E₁_isEquilibrium`
- `Papers.«arxiv-2307.09128».no_xz_boundary_equilibrium`, `no_yz_boundary_equilibrium`
- `Papers.«arxiv-2307.09128».existsUnique_boundaryEquilibrium_iff`,
  `feasibleEquilibrium_classification`
- `Papers.«arxiv-2307.09128».interiorEquilibrium_iff`, `preyNullclineGap`
- `Papers.«arxiv-2307.09128».existsUnique_pos_root_of_mul_lt_one`,
  `pos_root_iff_of_mul_eq_one`, `not_always_two_roots_when_yStar_mul_beta1_eq_one`
- `Papers.«arxiv-2307.09128».existsUnique_saddleNodeThreshold`,
  `no_root_of_gt_saddleNode`, `existsUnique_root_at_saddleNode`,
  `exists_two_pos_roots_of_lt_saddleNode`, `not_always_two_roots_for_all_d2_lt_d2S`
- `Papers.«arxiv-2307.09128».one_sub_two_mul_sub_mul_deriv_eq`

## Source correspondence

- `Arxiv_submission.tex` (`\label{EqPtSt}`, lines 105-158;
  Figures `fig:figinterior2` and `fig:figinterior`).

## Formalization notes

- Lines 139 and 152 claim `1 - x = y_* f̃₁(x)` always has two solutions for `x` when `y_* β₁ = 1`;
  disproved by `not_always_two_roots_when_yStar_mul_beta1_eq_one` and repaired in
  `pos_root_iff_of_mul_eq_one` (a positive root exists iff `y_* f̃₁'(0) < -1`).
- Line 155 claims `d₂ < d₂^S` unconditionally yields two positive solutions `x_⋆, x_•`; disproved by
  `not_always_two_roots_for_all_d2_lt_d2S` and repaired in `exists_two_pos_roots_of_lt_saddleNode`
  by adding `y_* β₁ > 1`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2307_09128

/-! ### 1. Feasible Equilibria and Boundary Classification -/

/-- A point `p ∈ feasibleOctant` is a feasible equilibrium of `hpField f₁ f₂ d₁ d₂` when
`hpField f₁ f₂ d₁ d₂ p = 0`. -/
def feasibleEquilibrium (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) : Prop :=
  p ∈ feasibleOctant ∧ hpField f₁ f₂ d₁ d₂ p = 0

/-- Definitional unfolding of `feasibleEquilibrium`. -/
lemma feasibleEquilibrium_def (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    feasibleEquilibrium f₁ f₂ d₁ d₂ p = (p ∈ feasibleOctant ∧ hpField f₁ f₂ d₁ d₂ p = 0) := by
  rfl

@[simp, grind =]
lemma feasibleEquilibrium_iff (f₁ f₂ : ℝ → ℝ) (d₁ d₂ : ℝ) (p : Fin 3 → ℝ) :
    feasibleEquilibrium f₁ f₂ d₁ d₂ p ↔ p ∈ feasibleOctant ∧ hpField f₁ f₂ d₁ d₂ p = 0 := by
  rfl

/-- The trivial point `E₀ = (0, 0, 0)` is always a feasible equilibrium when `f₁ 0 = 0` and
`f₂ 0 = 0`. -/
theorem E₀_isEquilibrium {f₁ f₂ : ℝ → ℝ} (hf₁ : f₁ 0 = 0) (hf₂ : f₂ 0 = 0) (d₁ d₂ : ℝ) :
    feasibleEquilibrium f₁ f₂ d₁ d₂ E₀ := by
  rw [feasibleEquilibrium_iff, hpField_eq_zero_iff]
  refine ⟨E₀_mem_feasibleOctant, ?_⟩
  simp [hf₁, hf₂]

/-- The prey-only point `E₁ = (1, 0, 0)` is always a feasible equilibrium when `f₂ 0 = 0`. -/
theorem E₁_isEquilibrium {f₁ f₂ : ℝ → ℝ} (hf₂ : f₂ 0 = 0) (d₁ d₂ : ℝ) :
    feasibleEquilibrium f₁ f₂ d₁ d₂ E₁ := by
  rw [feasibleEquilibrium_iff, hpField_eq_zero_iff]
  refine ⟨E₁_mem_feasibleOctant, ?_⟩
  simp [hf₂]

/-- No nontrivial equilibrium lies in the `xz`-plane (`y = 0, z > 0`): `p 1 = 0` forces `p 2 = 0`
and hence `p = E₀` or `p = E₁`. -/
theorem no_xz_boundary_equilibrium {f₁ f₂ : ℝ → ℝ} (hf₂ : f₂ 0 = 0) {d₁ d₂ : ℝ} (hd₂ : 0 < d₂)
    {p : Fin 3 → ℝ} (hp : feasibleEquilibrium f₁ f₂ d₁ d₂ p) (hy : p 1 = 0) :
    p 2 = 0 ∧ (p = E₀ ∨ p = E₁) := by
  rw [feasibleEquilibrium_iff, mem_feasibleOctant_iff, hpField_eq_zero_iff] at hp
  rcases hp with ⟨⟨_, _, _⟩, h0, _, h2⟩
  rw [hy, hf₂, zero_mul, zero_sub] at h2
  have hz : p 2 = 0 := by nlinarith
  rw [hy, mul_zero, sub_zero] at h0
  have hx : p 0 = 0 ∨ p 0 = 1 := by
    have hfac : p 0 * (1 - p 0) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hx0 | hx1
    · exact Or.inl hx0
    · exact Or.inr (by linarith)
  refine ⟨hz, ?_⟩
  rcases hx with hx0 | hx1
  · left; ext i; fin_cases i <;> simp [hx0, hy, hz]
  · right; ext i; fin_cases i <;> simp [hx1, hy, hz]

/-- No nontrivial equilibrium lies in the `yz`-plane (`x = 0`): `p 0 = 0` forces `p 1 = 0`,
`p 2 = 0`, and `p = E₀`. -/
theorem no_yz_boundary_equilibrium {f₁ f₂ : ℝ → ℝ} (hf₁ : f₁ 0 = 0) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) {p : Fin 3 → ℝ} (hp : feasibleEquilibrium f₁ f₂ d₁ d₂ p) (hx : p 0 = 0) :
    p 1 = 0 ∧ p 2 = 0 ∧ p = E₀ := by
  rw [feasibleEquilibrium_iff, mem_feasibleOctant_iff, hpField_eq_zero_iff] at hp
  rcases hp with ⟨⟨_, hy0, hz0⟩, _, h1, h2⟩
  rw [hx, hf₁, zero_mul, zero_sub] at h1
  have hsum : d₁ * p 1 + d₂ * p 2 = 0 := by linarith
  have hy : p 1 = 0 := by nlinarith
  have hz : p 2 = 0 := by nlinarith
  refine ⟨hy, hz, ?_⟩
  ext i
  fin_cases i <;> simp [hx, hy, hz]

/-- Under condition (II)-(III), `f₁ 1 < f₁Inf`, so `min (f₁ 1) f₁Inf = f₁ 1`. -/
lemma min_eval_one_asymptote {f₁ : ℝ → ℝ} {f₁Inf : ℝ} (hf₁ : FunctionalResponseHyp f₁ f₁Inf) :
    min (f₁ 1) f₁Inf = f₁ 1 :=
  min_eq_left (hf₁.lt_asymptote (u := 1) zero_le_one).le

/-- Coordinate characterization of any positive `xy`-boundary equilibrium `E_b = (x_b, y_b, 0)`. -/
theorem boundaryEquilibrium_coords {f₁ f₂ : ℝ → ℝ} {d₁ d₂ : ℝ} (hd₁ : 0 < d₁)
    {p : Fin 3 → ℝ} (hp : feasibleEquilibrium f₁ f₂ d₁ d₂ p)
    (hx : 0 < p 0) (hy : 0 < p 1) (hz : p 2 = 0) :
    p 0 ∈ Ioo 0 1 ∧ f₁ (p 0) = d₁ ∧ p 1 = p 0 * (1 - p 0) / d₁ ∧
      p = ![p 0, p 0 * (1 - p 0) / d₁, 0] := by
  rw [feasibleEquilibrium_iff, hpField_eq_zero_iff] at hp
  rcases hp with ⟨_, h0, h1, _⟩
  rw [hz, mul_zero, sub_zero] at h1
  have hf1_eq : f₁ (p 0) = d₁ := by
    have hfac : (f₁ (p 0) - d₁) * p 1 = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hy.ne')
  have hx_lt : p 0 < 1 := by
    have hprod : p 0 * (1 - p 0) = d₁ * p 1 := by rw [← hf1_eq]; linarith
    have hpos : 0 < p 0 * (1 - p 0) := by rw [hprod]; exact mul_pos hd₁ hy
    nlinarith
  have hy_eq : p 1 = p 0 * (1 - p 0) / d₁ := by
    rw [eq_div_iff hd₁.ne', ← hf1_eq]
    linarith
  refine ⟨⟨hx, hx_lt⟩, hf1_eq, hy_eq, ?_⟩
  ext i
  fin_cases i <;> simp [hy_eq, hz]

/-- Existence and uniqueness of the planar boundary equilibrium `E_b = (x_b, y_b, 0)` with
`x_b > 0, y_b > 0` holds iff `d₁ < min (f₁ 1) f₁Inf`. -/
theorem existsUnique_boundaryEquilibrium_iff {f₁ f₂ : ℝ → ℝ} {f₁Inf : ℝ}
    (hf₁ : FunctionalResponseHyp f₁ f₁Inf) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) :
    (∃! p : Fin 3 → ℝ, feasibleEquilibrium f₁ f₂ d₁ d₂ p ∧ 0 < p 0 ∧ 0 < p 1 ∧ p 2 = 0) ↔
      d₁ < min (f₁ 1) f₁Inf := by
  rw [min_eval_one_asymptote hf₁]
  constructor
  · rintro ⟨p, ⟨hp, hx, hy, hz⟩, _⟩
    obtain ⟨hxIoo, hf1_eq, _, _⟩ := boundaryEquilibrium_coords hd₁ hp hx hy hz
    rw [← hf1_eq]
    exact hf₁.strictMonoOn hxIoo.1.le zero_le_one hxIoo.2
  · intro hd1_lt
    have hd1_inf : d₁ < f₁Inf := hd1_lt.trans (hf₁.lt_asymptote (u := 1) zero_le_one)
    obtain ⟨xb, ⟨hxb_pos, hf1_xb⟩, hxb_uniq⟩ := hf₁.existsUnique_root hd₁ hd1_inf
    have hxb_lt : xb < 1 := by
      by_contra hge
      push Not at hge
      have hle : f₁ 1 ≤ f₁ xb :=
        hf₁.strictMonoOn.monotoneOn (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (by linarith)) hge
      linarith
    set yb : ℝ := xb * (1 - xb) / d₁
    have hyb_pos : 0 < yb := div_pos (mul_pos hxb_pos (by linarith)) hd₁
    let eb : Fin 3 → ℝ := ![xb, yb, 0]
    have heb_eq : feasibleEquilibrium f₁ f₂ d₁ d₂ eb := by
      rw [feasibleEquilibrium_iff, mem_feasibleOctant_iff, hpField_eq_zero_iff]
      refine ⟨⟨hxb_pos.le, hyb_pos.le, le_rfl⟩, ?_, ?_, ?_⟩
      · simp only [eb, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hf1_xb]
        dsimp only [yb]
        field_simp [hd₁.ne']
        ring
      · simp [eb, hf1_xb]
      · simp [eb]
    refine ⟨eb, ⟨heb_eq, hxb_pos, hyb_pos, rfl⟩, ?_⟩
    rintro q ⟨hq, hqx, hqy, hqz⟩
    obtain ⟨_, hfq, hqy_eq, hq_vec⟩ := boundaryEquilibrium_coords hd₁ hq hqx hqy hqz
    have hqx_eq : q 0 = xb := hxb_uniq (q 0) ⟨hqx, hfq⟩
    rw [hq_vec, hqx_eq]

/-- Every feasible equilibrium is `E₀`, `E₁`, a boundary equilibrium `(x_b, y_b, 0)` with
`x_b > 0, y_b > 0`, or an interior equilibrium in `interiorOctant`. -/
theorem feasibleEquilibrium_classification {f₁ f₂ : ℝ → ℝ} (hf₁ : f₁ 0 = 0) (hf₂ : f₂ 0 = 0)
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) {p : Fin 3 → ℝ}
    (hp : feasibleEquilibrium f₁ f₂ d₁ d₂ p) :
    p = E₀ ∨ p = E₁ ∨ (0 < p 0 ∧ 0 < p 1 ∧ p 2 = 0) ∨ p ∈ interiorOctant := by
  have hmem : p ∈ feasibleOctant := (feasibleEquilibrium_iff _ _ _ _ _).mp hp |>.1
  rw [mem_feasibleOctant_iff] at hmem
  rcases hmem with ⟨hx0, hy0, hz0⟩
  by_cases hz : p 2 = 0
  · by_cases hy : p 1 = 0
    · rcases (no_xz_boundary_equilibrium hf₂ hd₂ hp hy).2 with hE0 | hE1
      · exact Or.inl hE0
      · exact Or.inr (Or.inl hE1)
    · have hy_pos : 0 < p 1 := lt_of_le_of_ne hy0 (Ne.symm hy)
      by_cases hx : p 0 = 0
      · exfalso
        exact hy (no_yz_boundary_equilibrium hf₁ hd₁ hd₂ hp hx).1
      · have hx_pos : 0 < p 0 := lt_of_le_of_ne hx0 (Ne.symm hx)
        exact Or.inr (Or.inr (Or.inl ⟨hx_pos, hy_pos, hz⟩))
  · have hz_pos : 0 < p 2 := lt_of_le_of_ne hz0 (Ne.symm hz)
    have hy_pos : 0 < p 1 := by
      by_contra hny
      have hy : p 1 = 0 := le_antisymm (not_lt.mp hny) hy0
      exact hz (no_xz_boundary_equilibrium hf₂ hd₂ hp hy).1
    have hx_pos : 0 < p 0 := by
      by_contra hnx
      have hx : p 0 = 0 := le_antisymm (not_lt.mp hnx) hx0
      exact hz (no_yz_boundary_equilibrium hf₁ hd₁ hd₂ hp hx).2.1
    exact Or.inr (Or.inr (Or.inr ((mem_interiorOctant_iff p).mpr ⟨hx_pos, hy_pos, hz_pos⟩)))

/-! ### 2. Interior Equilibria (`re_algeb_equn`) -/

/-- Equivalent algebraic form `re_algeb_equn` (`Arxiv_submission.tex:121-127`) for any point in
`interiorOctant`. -/
theorem interiorEquilibrium_iff {f₁ f₂ : ℝ → ℝ} (hf₁ : f₁ 0 = 0) (hf₂ : f₂ 0 = 0)
    {d₁ d₂ : ℝ} {p : Fin 3 → ℝ} (hp : p ∈ interiorOctant) :
    hpField f₁ f₂ d₁ d₂ p = 0 ↔
      1 - p 0 = perCapita f₁ (p 0) * p 1 ∧
      f₁ (p 0) - d₁ = perCapita f₂ (p 1) * p 2 ∧
      f₂ (p 1) - d₂ = 0 := by
  rw [mem_interiorOctant_iff] at hp
  rcases hp with ⟨hx, hy, hz⟩
  rw [hpField_eq_zero_iff]
  have h1 : p 0 - p 0 ^ 2 - f₁ (p 0) * p 1 = 0 ↔ 1 - p 0 = perCapita f₁ (p 0) * p 1 := by
    rw [← mul_perCapita_eq f₁ hf₁ (p 0)]
    constructor <;> intro h
    · apply mul_left_cancel₀ hx.ne'
      linarith
    · nlinarith
  have h2 : f₁ (p 0) * p 1 - d₁ * p 1 - f₂ (p 1) * p 2 = 0 ↔
      f₁ (p 0) - d₁ = perCapita f₂ (p 1) * p 2 := by
    rw [← mul_perCapita_eq f₂ hf₂ (p 1)]
    constructor <;> intro h
    · apply mul_left_cancel₀ hy.ne'
      linarith
    · nlinarith
  have h3 : f₂ (p 1) * p 2 - d₂ * p 2 = 0 ↔ f₂ (p 1) - d₂ = 0 := by
    constructor <;> intro h
    · apply mul_right_cancel₀ hz.ne'
      linarith
    · nlinarith
  exact and_congr h1 (and_congr h2 h3)

/-- Any interior equilibrium satisfies `x_* < 1`. -/
theorem interiorEquilibrium_x_lt_one {f₁ f₂ : ℝ → ℝ} {f₁Inf : ℝ}
    (hf₁ : FunctionalResponseHyp f₁ f₁Inf) (hf₂ : f₂ 0 = 0) {d₁ d₂ : ℝ} {p : Fin 3 → ℝ}
    (hp : p ∈ interiorOctant) (heq : hpField f₁ f₂ d₁ d₂ p = 0) : p 0 < 1 := by
  have hp' := hp
  rw [mem_interiorOctant_iff] at hp'
  rw [interiorEquilibrium_iff hf₁.zero_at_zero hf₂ hp] at heq
  have hf1_pos : 0 < perCapita f₁ (p 0) := by
    rw [perCapita_of_ne_zero f₁ hp'.1.ne']
    exact div_pos (hf₁.pos_of_pos hp'.1) hp'.1
  have : 0 < 1 - p 0 := by rw [heq.1]; exact mul_pos hf1_pos hp'.2.1
  linarith

/-- Any interior equilibrium satisfies `f₁(x_*) > d₁` and
`z_* = (f₁(x_*) - d₁) / perCapita f₂ (y_*)`. -/
theorem interiorEquilibrium_f₁_gt {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ} (hf₁ : f₁ 0 = 0)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {d₁ d₂ : ℝ} {p : Fin 3 → ℝ} (hp : p ∈ interiorOctant)
    (heq : hpField f₁ f₂ d₁ d₂ p = 0) :
    d₁ < f₁ (p 0) ∧ p 2 = (f₁ (p 0) - d₁) / perCapita f₂ (p 1) := by
  have hp' := hp
  rw [mem_interiorOctant_iff] at hp'
  rw [interiorEquilibrium_iff hf₁ hf₂.zero_at_zero hp] at heq
  have hf2_pos : 0 < perCapita f₂ (p 1) := by
    rw [perCapita_of_ne_zero f₂ hp'.2.1.ne']
    exact div_pos (hf₂.pos_of_pos hp'.2.1) hp'.2.1
  have hz_eq : p 2 = (f₁ (p 0) - d₁) / perCapita f₂ (p 1) := by
    rw [eq_div_iff hf2_pos.ne', heq.2.1]
    ring
  have hd1_lt : 0 < f₁ (p 0) - d₁ := by rw [heq.2.1]; exact mul_pos hf2_pos hp'.2.2
  exact ⟨by linarith, hz_eq⟩

/-- No interior equilibrium exists when `d₂ ≥ f₂Inf`. -/
theorem no_interiorEquilibrium_of_ge_asymptote {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ} (hf₁ : f₁ 0 = 0)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {d₁ d₂ : ℝ} (hd₂ : f₂Inf ≤ d₂) :
    ¬ ∃ p ∈ interiorOctant, hpField f₁ f₂ d₁ d₂ p = 0 := by
  rintro ⟨p, hp, heq⟩
  have hp' := hp
  rw [mem_interiorOctant_iff] at hp'
  rw [interiorEquilibrium_iff hf₁ hf₂.zero_at_zero hp] at heq
  have hlt : f₂ (p 1) < f₂Inf := hf₂.lt_asymptote hp'.2.1.le
  linarith [heq.2.2]

/-! ### 3. Prey Nullcline Gap, Root Counting, and Saddle-Node Threshold -/

/-- Nullcline difference `g(x) = 1 - x - y_* f̃₁(x)` whose zeros in `(0, 1)` give interior
equilibrium prey coordinates. -/
noncomputable def preyNullclineGap (f₁ : ℝ → ℝ) (yStar x : ℝ) : ℝ :=
  1 - x - yStar * perCapita f₁ x

lemma preyNullclineGap_def (f₁ : ℝ → ℝ) (yStar x : ℝ) :
    preyNullclineGap f₁ yStar x = 1 - x - yStar * perCapita f₁ x := by
  rfl

@[simp]
lemma preyNullclineGap_apply (f₁ : ℝ → ℝ) (yStar x : ℝ) :
    preyNullclineGap f₁ yStar x = 1 - x - yStar * perCapita f₁ x := by
  rfl

lemma preyNullclineGap_zero (f₁ : ℝ → ℝ) (yStar : ℝ) :
    preyNullclineGap f₁ yStar 0 = 1 - yStar * perCapita f₁ 0 := by
  simp

lemma preyNullclineGap_one_neg {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {yStar : ℝ} (hy : 0 < yStar) :
    preyNullclineGap f₁ yStar 1 < 0 := by
  rw [preyNullclineGap_def]
  have hfpos : 0 < perCapita f₁ 1 := hp₁.pos_of_nonneg zero_le_one
  nlinarith

lemma hasDerivAt_preyNullclineGap {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) (yStar : ℝ) {x : ℝ}
    (hx : 0 ≤ x) :
    HasDerivAt (preyNullclineGap f₁ yStar) (-1 - yStar * deriv (perCapita f₁) x) x := by
  have hfun : preyNullclineGap f₁ yStar = fun t ↦ 1 - t - yStar * perCapita f₁ t :=
    funext (preyNullclineGap_def f₁ yStar)
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by simp)
  have hd2 : HasDerivAt (fun t : ℝ ↦ yStar * perCapita f₁ t) (yStar * deriv (perCapita f₁) x) x :=
    (hp₁.differentiableAt hx).hasDerivAt.const_mul yStar
  exact hd1.fun_sub hd2

lemma preyNullclineGap_continuousOn {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) (yStar : ℝ) :
    ContinuousOn (preyNullclineGap f₁ yStar) (Ici 0) :=
  fun _ hx ↦ (hasDerivAt_preyNullclineGap hp₁ yStar hx).continuousAt.continuousWithinAt

lemma deriv_preyNullclineGap_strictAntiOn {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {yStar : ℝ}
    (hy : 0 < yStar) : StrictAntiOn (deriv (preyNullclineGap f₁ yStar)) (Ici 0) := by
  intro a ha b hb hab
  rw [(hasDerivAt_preyNullclineGap hp₁ yStar ha).deriv,
    (hasDerivAt_preyNullclineGap hp₁ yStar hb).deriv]
  have hlt : deriv (perCapita f₁) a < deriv (perCapita f₁) b := hp₁.deriv_strictMonoOn ha hb hab
  nlinarith

/-- Because `deriv (preyNullclineGap f₁ yStar)` is strictly decreasing on `[0, ∞)`,
`preyNullclineGap` cannot vanish at three distinct nonnegative points. -/
private lemma not_three_roots_preyNullclineGap {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {yStar : ℝ}
    (hy : 0 < yStar) {a b c : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (ha : preyNullclineGap f₁ yStar a = 0) (hb : preyNullclineGap f₁ yStar b = 0)
    (hc : preyNullclineGap f₁ yStar c = 0) : False := by
  have hcont_ab : ContinuousOn (preyNullclineGap f₁ yStar) (Icc a b) :=
    (preyNullclineGap_continuousOn hp₁ yStar).mono fun x hx ↦ mem_Ici.mpr (ha0.trans hx.1)
  have hcont_bc : ContinuousOn (preyNullclineGap f₁ yStar) (Icc b c) :=
    (preyNullclineGap_continuousOn hp₁ yStar).mono fun x hx ↦
      mem_Ici.mpr (ha0.trans (hab.le.trans hx.1))
  obtain ⟨r₁, hr₁, hdr₁⟩ := exists_deriv_eq_zero hab hcont_ab (ha.trans hb.symm)
  obtain ⟨r₂, hr₂, hdr₂⟩ := exists_deriv_eq_zero hbc hcont_bc (hb.trans hc.symm)
  have hr₁_nonneg : (0 : ℝ) ≤ r₁ := ha0.trans hr₁.1.le
  have hr₂_nonneg : (0 : ℝ) ≤ r₂ := ha0.trans (hab.le.trans hr₂.1.le)
  have hanti := deriv_preyNullclineGap_strictAntiOn hp₁ hy hr₁_nonneg hr₂_nonneg (hr₁.2.trans hr₂.1)
  linarith

/-- Sign identity (`Arxiv_submission.tex:157`): at any root of `1 - x = y * perCapita f₁ x`,
`1 - 2x - y f₁'(x) = -x (1 + y f̃₁'(x))`. -/
theorem one_sub_two_mul_sub_mul_deriv_eq {f₁ : ℝ → ℝ} (hf₁ : f₁ 0 = 0) (hp₁ : PerCapitaHyp f₁)
    {x y : ℝ} (hx : 0 ≤ x) (hroot : 1 - x = y * perCapita f₁ x) :
    1 - 2 * x - y * deriv f₁ x = -x * (1 + y * deriv (perCapita f₁) x) := by
  rw [hp₁.deriv_eq hf₁ hx]
  linarith

/-- Case `y_* β₁ < 1` (`Fig. 1(a)`, lines 139, 152): there is a unique positive root `x_• ∈ (0, 1)`
of `1 - x - y_* f̃₁(x) = 0`, and it satisfies `y_* f̃₁'(x_•) > -1`. -/
theorem existsUnique_pos_root_of_mul_lt_one {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {yStar : ℝ}
    (hy : 0 < yStar) (hmul : yStar * perCapita f₁ 0 < 1) :
    ∃! x : ℝ, 0 < x ∧ preyNullclineGap f₁ yStar x = 0 := by
  have h0 : 0 < preyNullclineGap f₁ yStar 0 := by rw [preyNullclineGap_zero]; linarith
  have h1 : preyNullclineGap f₁ yStar 1 < 0 := preyNullclineGap_one_neg hp₁ hy
  have hcont : ContinuousOn (preyNullclineGap f₁ yStar) (Icc 0 1) :=
    (preyNullclineGap_continuousOn hp₁ yStar).mono Icc_subset_Ici_self
  have hmem : (0 : ℝ) ∈ Icc (preyNullclineGap f₁ yStar 1) (preyNullclineGap f₁ yStar 0) :=
    ⟨h1.le, h0.le⟩
  obtain ⟨x, hxIcc, hgx⟩ := intermediate_value_Icc' zero_le_one hcont hmem
  have hx0 : 0 < x := lt_of_le_of_ne hxIcc.1 fun h ↦ by rw [← h] at hgx; linarith
  have hslope : deriv (preyNullclineGap f₁ yStar) x < 0 := by
    have hcont0x : ContinuousOn (preyNullclineGap f₁ yStar) (Icc 0 x) :=
      (preyNullclineGap_continuousOn hp₁ yStar).mono Icc_subset_Ici_self
    have hdiff0x : DifferentiableOn ℝ (preyNullclineGap f₁ yStar) (Ioo 0 x) :=
      fun t ht ↦
        (hasDerivAt_preyNullclineGap hp₁ yStar ht.1.le).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (preyNullclineGap f₁ yStar) hx0 hcont0x hdiff0x
    have hdc_neg : deriv (preyNullclineGap f₁ yStar) c < 0 := by
      rw [hgx, zero_sub, sub_zero, eq_div_iff hx0.ne'] at hmv
      nlinarith
    have hdc_gt : deriv (preyNullclineGap f₁ yStar) x < deriv (preyNullclineGap f₁ yStar) c :=
      deriv_preyNullclineGap_strictAntiOn hp₁ hy hc.1.le hx0.le hc.2
    linarith
  refine ⟨x, ⟨hx0, hgx⟩, ?_⟩
  rintro x' ⟨hx'0, hgx'⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont_x'x : ContinuousOn (preyNullclineGap f₁ yStar) (Icc x' x) :=
      (preyNullclineGap_continuousOn hp₁ yStar).mono fun t ht ↦ mem_Ici.mpr (hx'0.le.trans ht.1)
    obtain ⟨c₂, hc₂, hdc₂⟩ := exists_deriv_eq_zero hlt hcont_x'x (hgx'.trans hgx.symm)
    have hcont_0x' : ContinuousOn (preyNullclineGap f₁ yStar) (Icc 0 x') :=
      (preyNullclineGap_continuousOn hp₁ yStar).mono Icc_subset_Ici_self
    have hdiff_0x' : DifferentiableOn ℝ (preyNullclineGap f₁ yStar) (Ioo 0 x') :=
      fun t ht ↦
        (hasDerivAt_preyNullclineGap hp₁ yStar ht.1.le).differentiableAt.differentiableWithinAt
    obtain ⟨c₁, hc₁, hdc₁⟩ :=
      exists_deriv_eq_slope (preyNullclineGap f₁ yStar) hx'0 hcont_0x' hdiff_0x'
    have hdc₁_neg : deriv (preyNullclineGap f₁ yStar) c₁ < 0 := by
      rw [hgx', zero_sub, sub_zero, eq_div_iff hx'0.ne'] at hdc₁
      nlinarith
    have hanti := deriv_preyNullclineGap_strictAntiOn hp₁ hy hc₁.1.le (hx'0.le.trans hc₂.1.le)
      (hc₁.2.trans hc₂.1)
    linarith
  · have hcont_xx' : ContinuousOn (preyNullclineGap f₁ yStar) (Icc x x') :=
      (preyNullclineGap_continuousOn hp₁ yStar).mono fun t ht ↦ mem_Ici.mpr (hx0.le.trans ht.1)
    obtain ⟨c₂, hc₂, hdc₂⟩ := exists_deriv_eq_zero hgt hcont_xx' (hgx.trans hgx'.symm)
    have hanti := deriv_preyNullclineGap_strictAntiOn hp₁ hy hx0.le (hx0.le.trans hc₂.1.le) hc₂.1
    linarith

/-- Any positive root of `1 - x - y_* f̃₁(x) = 0` when `y_* β₁ < 1` satisfies `x ∈ (0, 1)` and
`y_* f̃₁'(x) > -1`. -/
theorem pos_root_bounds_of_mul_lt_one {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {yStar x : ℝ}
    (hy : 0 < yStar) (hmul : yStar * perCapita f₁ 0 < 1) (hx0 : 0 < x)
    (hgx : preyNullclineGap f₁ yStar x = 0) :
    x ∈ Ioo 0 1 ∧ -1 < yStar * deriv (perCapita f₁) x := by
  have hx1 : x < 1 := by
    have hpc : 0 < perCapita f₁ x := hp₁.pos_of_nonneg hx0.le
    rw [preyNullclineGap_def] at hgx
    nlinarith
  have hcont0x : ContinuousOn (preyNullclineGap f₁ yStar) (Icc 0 x) :=
    (preyNullclineGap_continuousOn hp₁ yStar).mono Icc_subset_Ici_self
  have hdiff0x : DifferentiableOn ℝ (preyNullclineGap f₁ yStar) (Ioo 0 x) :=
    fun t ht ↦
      (hasDerivAt_preyNullclineGap hp₁ yStar ht.1.le).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (preyNullclineGap f₁ yStar) hx0 hcont0x hdiff0x
  have h0 : 0 < preyNullclineGap f₁ yStar 0 := by rw [preyNullclineGap_zero]; linarith
  have hdc_neg : deriv (preyNullclineGap f₁ yStar) c < 0 := by
    rw [hgx, zero_sub, sub_zero, eq_div_iff hx0.ne'] at hmv
    nlinarith
  have hslope : deriv (preyNullclineGap f₁ yStar) x < 0 :=
    (deriv_preyNullclineGap_strictAntiOn hp₁ hy hc.1.le hx0.le hc.2).trans hdc_neg
  rw [(hasDerivAt_preyNullclineGap hp₁ yStar hx0.le).deriv] at hslope
  exact ⟨⟨hx0, hx1⟩, by linarith⟩

/-- Sharp repair for `Arxiv_submission.tex:139, 152` when `y_* β₁ = 1`: `x = 0` is always a root,
and a unique positive root `x_• ∈ (0, 1)` exists iff `y_* f̃₁'(0) < -1`. -/
theorem pos_root_iff_of_mul_eq_one {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {yStar : ℝ}
    (hy : 0 < yStar) (hmul : yStar * perCapita f₁ 0 = 1) :
    preyNullclineGap f₁ yStar 0 = 0 ∧
      ((∃ x > (0 : ℝ), preyNullclineGap f₁ yStar x = 0) ↔
        yStar * deriv (perCapita f₁) 0 < -1) ∧
      (yStar * deriv (perCapita f₁) 0 < -1 →
        ∃! x : ℝ, 0 < x ∧ preyNullclineGap f₁ yStar x = 0) := by
  have hg0 : preyNullclineGap f₁ yStar 0 = 0 := by rw [preyNullclineGap_zero, hmul, sub_self]
  have h1 : preyNullclineGap f₁ yStar 1 < 0 := preyNullclineGap_one_neg hp₁ hy
  have hderiv_pos_iff : yStar * deriv (perCapita f₁) 0 < -1 ↔
      0 < deriv (preyNullclineGap f₁ yStar) 0 := by
    rw [(hasDerivAt_preyNullclineGap hp₁ yStar le_rfl).deriv]
    constructor <;> intro h <;> linarith
  have hex : yStar * deriv (perCapita f₁) 0 < -1 →
      ∃! x : ℝ, 0 < x ∧ preyNullclineGap f₁ yStar x = 0 := by
    intro hlt
    have hd0 : 0 < deriv (preyNullclineGap f₁ yStar) 0 := hderiv_pos_iff.mp hlt
    have hhas : HasDerivAt (preyNullclineGap f₁ yStar) (deriv (preyNullclineGap f₁ yStar) 0) 0 :=
      (hasDerivAt_preyNullclineGap hp₁ yStar le_rfl).congr_deriv
        (hasDerivAt_preyNullclineGap hp₁ yStar le_rfl).deriv.symm
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 < t⁻¹ * (preyNullclineGap f₁ yStar (0 + t) - preyNullclineGap f₁ yStar 0) :=
      hhas.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hd0)
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
    obtain ⟨a, ha_pos, ha_lt, ha_pos_gap⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧
        0 < preyNullclineGap f₁ yStar a := by
      let a := min (δ / 2) (1 / 2)
      have ha0 : 0 < a := lt_min (half_pos hδ_pos) (by norm_num)
      have ha1 : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have ha_mem : a ∈ Ioo 0 δ := ⟨ha0, (min_le_left _ _).trans_lt (half_lt_self hδ_pos)⟩
      have hslope_pos := hδ ha_mem
      rw [zero_add, hg0, sub_zero] at hslope_pos
      have ha_inv_pos : 0 < a⁻¹ := inv_pos.mpr ha0
      exact ⟨a, ha0, ha1, (mul_pos_iff_of_pos_left ha_inv_pos).mp hslope_pos⟩
    have hcont : ContinuousOn (preyNullclineGap f₁ yStar) (Icc a 1) :=
      (preyNullclineGap_continuousOn hp₁ yStar).mono fun t ht ↦ mem_Ici.mpr (ha_pos.le.trans ht.1)
    obtain ⟨x, hxIcc, hgx⟩ :=
      intermediate_value_Icc' ha_lt.le hcont ⟨h1.le, ha_pos_gap.le⟩
    have hx_pos : 0 < x := ha_pos.trans_le hxIcc.1
    refine ⟨x, ⟨hx_pos, hgx⟩, fun x' ⟨hx'0, hgx'⟩ ↦ ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · exact not_three_roots_preyNullclineGap hp₁ hy le_rfl hx'0 hlt' hg0 hgx' hgx
    · exact not_three_roots_preyNullclineGap hp₁ hy le_rfl hx_pos hgt' hg0 hgx hgx'
  refine ⟨hg0, ⟨?_, fun hlt ↦ let ⟨x, hx, _⟩ := hex hlt; ⟨x, hx⟩⟩, hex⟩
  rintro ⟨x, hx0, hgx⟩
  have hcont : ContinuousOn (preyNullclineGap f₁ yStar) (Icc 0 x) :=
    (preyNullclineGap_continuousOn hp₁ yStar).mono Icc_subset_Ici_self
  have hdiff : DifferentiableOn ℝ (preyNullclineGap f₁ yStar) (Ioo 0 x) :=
    fun t ht ↦
      (hasDerivAt_preyNullclineGap hp₁ yStar ht.1.le).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (preyNullclineGap f₁ yStar) hx0 hcont hdiff
  have hdc0 : deriv (preyNullclineGap f₁ yStar) c = 0 := by
    rw [hmv, hgx, hg0, sub_zero, zero_div]
  have hlt0 : deriv (preyNullclineGap f₁ yStar) c < deriv (preyNullclineGap f₁ yStar) 0 :=
    deriv_preyNullclineGap_strictAntiOn hp₁ hy le_rfl hc.1.le hc.1
  exact hderiv_pos_iff.mpr (by linarith [hdc0, hlt0])

/-- Counterexample for `Arxiv_submission.tex:139, 152`: Holling II with
`a₁ = 2, b₁ = 1/4, a₂ = 1, b₂ = 1, d₁ = 1/2, d₂ = 1/3` satisfies all hypotheses (I)-(IV) and
(a)-(d) and has `y_* = 1/2`, `β₁ = 2`, `y_* β₁ = 1`, yet zero positive roots of
`1 - x - y_* f̃₁(x) = 0`. -/
theorem not_always_two_roots_when_yStar_mul_beta1_eq_one :
    let f₁ := hollingII 2 (1 / 4)
    let f₂ := hollingII 1 1
    let d₂ : ℝ := 1 / 3
    let yStar : ℝ := 1 / 2
    FunctionalResponseHyp f₁ 8 ∧ PerCapitaHyp f₁ ∧
      FunctionalResponseHyp f₂ 1 ∧ PerCapitaHyp f₂ ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < f₁ 1 ∧
      0 < yStar ∧ f₂ yStar = d₂ ∧
      yStar * perCapita f₁ 0 = 1 ∧
      ¬ ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ 0 < x₂ ∧ x₁ ≠ x₂ ∧
        preyNullclineGap f₁ yStar x₁ = 0 ∧ preyNullclineGap f₁ yStar x₂ = 0 := by
  intro f₁ f₂ d₂ yStar
  have hf1 : FunctionalResponseHyp f₁ 8 := by
    have h := functionalResponseHyp_hollingII (a := 2) (b := 1 / 4) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hp1 : PerCapitaHyp f₁ := perCapitaHyp_hollingII (by norm_num) (by norm_num)
  have hf2 : FunctionalResponseHyp f₂ 1 := by
    have h := functionalResponseHyp_hollingII (a := 1) (b := 1) (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hp2 : PerCapitaHyp f₂ := perCapitaHyp_hollingII (by norm_num) (by norm_num)
  have hf1_1 : (1 / 2 : ℝ) < f₁ 1 := by dsimp [f₁]; rw [hollingII_def]; norm_num
  have hf2_y : f₂ yStar = d₂ := by dsimp [f₂, yStar, d₂]; rw [hollingII_def]; norm_num
  have hpc0 : perCapita f₁ 0 = 2 := by
    dsimp [f₁]; rw [perCapita_hollingII (by norm_num) (by norm_num)]; norm_num
  have hmul : yStar * perCapita f₁ 0 = 1 := by rw [hpc0]; norm_num [yStar]
  refine ⟨hf1, hp1, hf2, hp2, by norm_num, hf1_1, by norm_num [yStar], hf2_y, hmul, ?_⟩
  rintro ⟨x₁, _, hx₁_pos, _, _, hg₁, _⟩
  rw [preyNullclineGap_def] at hg₁
  have hpc1 : perCapita f₁ x₁ = 2 / (1 + (1 / 4) * x₁) :=
    perCapita_hollingII (by norm_num) (by linarith)
  rw [hpc1] at hg₁
  have hden : 1 + (1 / 4 : ℝ) * x₁ ≠ 0 := by nlinarith
  field_simp [hden] at hg₁
  nlinarith [mul_self_nonneg x₁]

/-- Unique saddle-node threshold `(x_*^S, y_*^S, d₂^S)` when `f̃₁'(0) / β₁ < -1` (so the curve
`y = y_* f̃₁(x)` can touch `y = 1 - x` tangentially at an interior `x_*^S ∈ (0, 1)`). -/
theorem existsUnique_saddleNodeThreshold {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ}
    (hp₁ : PerCapitaHyp f₁) (hf₂ : FunctionalResponseHyp f₂ f₂Inf)
    (hslope : deriv (perCapita f₁) 0 / perCapita f₁ 0 < -1) :
    ∃! xS : ℝ, xS ∈ Ioo 0 1 ∧
      let yS := (1 - xS) / perCapita f₁ xS
      0 < yS ∧ yS * perCapita f₁ 0 > 1 ∧
      preyNullclineGap f₁ yS xS = 0 ∧
      yS * deriv (perCapita f₁) xS = -1 ∧
      f₂ yS ∈ Ioo 0 f₂Inf := by
  let G : ℝ → ℝ := fun x ↦ -perCapita f₁ x - (1 - x) * deriv (perCapita f₁) x
  have hG_deriv : ∀ x ≥ (0 : ℝ), HasDerivAt G (-(1 - x) * deriv (deriv (perCapita f₁)) x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t ↦ -perCapita f₁ t) (-deriv (perCapita f₁) x) x :=
      (hp₁.differentiableAt hx).hasDerivAt.neg
    have h1x : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by simp)
    have h2' : DifferentiableAt ℝ (deriv (perCapita f₁)) x :=
      ((hp₁.contDiffAt_two x hx).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h2 : HasDerivAt (fun t ↦ (1 - t) * deriv (perCapita f₁) t)
        ((-1) * deriv (perCapita f₁) x + (1 - x) * deriv (deriv (perCapita f₁)) x) x :=
      h1x.fun_mul h2'.hasDerivAt
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hG_cont : ContinuousOn G (Icc 0 1) :=
    fun x hx ↦ (hG_deriv x hx.1).continuousAt.continuousWithinAt
  have hG_anti : StrictAntiOn G (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hG_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hG_deriv x hx.1.le).deriv]
    have h2pos : 0 < deriv (deriv (perCapita f₁)) x := hp₁.second_deriv_pos x hx.1.le
    have h1x : 0 < 1 - x := by linarith [hx.2]
    nlinarith
  have hG0 : 0 < G 0 := by
    dsimp [G]
    have hβ : 0 < perCapita f₁ 0 := hp₁.zero_pos
    have hlt := (div_lt_iff₀ hβ).mp hslope
    linarith
  have hG1 : G 1 < 0 := by
    dsimp [G]
    have hf1 : 0 < perCapita f₁ 1 := hp₁.pos_of_nonneg zero_le_one
    linarith
  obtain ⟨xS, hxSIcc, hGS⟩ := intermediate_value_Icc' zero_le_one hG_cont ⟨hG1.le, hG0.le⟩
  have hxS0 : 0 < xS := lt_of_le_of_ne hxSIcc.1 fun h ↦ by rw [← h] at hGS; linarith
  have hxS1 : xS < 1 := lt_of_le_of_ne hxSIcc.2 fun h ↦ by rw [h] at hGS; linarith
  have hpcS : 0 < perCapita f₁ xS := hp₁.pos_of_nonneg hxS0.le
  set yS : ℝ := (1 - xS) / perCapita f₁ xS
  have hyS : 0 < yS := div_pos (by linarith) hpcS
  have hgapS : preyNullclineGap f₁ yS xS = 0 := by
    rw [preyNullclineGap_def, show yS * perCapita f₁ xS = 1 - xS from
      div_mul_cancel₀ (1 - xS) hpcS.ne', sub_self]
  have htanS : yS * deriv (perCapita f₁) xS = -1 := by
    have hGS' : -perCapita f₁ xS - (1 - xS) * deriv (perCapita f₁) xS = 0 := hGS
    dsimp only [yS]
    field_simp [hpcS.ne']
    linarith
  have hΦ_deriv : ∀ x ∈ Ioo 0 1, HasDerivAt (fun t ↦ (1 - t) / perCapita f₁ t)
      (G x / perCapita f₁ x ^ 2) x := by
    intro x hx
    have h1x : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by simp)
    have hpcx : perCapita f₁ x ≠ 0 := (hp₁.pos_of_nonneg hx.1.le).ne'
    exact (h1x.fun_div (hp₁.differentiableAt hx.1.le).hasDerivAt hpcx).congr_deriv
      (by dsimp [G]; ring)
  have hΦ_cont : ContinuousOn (fun t ↦ (1 - t) / perCapita f₁ t) (Icc 0 xS) :=
    fun t ht ↦ ContinuousAt.continuousWithinAt <|
      (continuousAt_const.sub continuousAt_id).div
        (hp₁.differentiableAt ht.1).continuousAt (hp₁.pos_of_nonneg ht.1).ne'
  have hΦ_diff : DifferentiableOn ℝ (fun t ↦ (1 - t) / perCapita f₁ t) (Ioo 0 xS) :=
    fun t ht ↦ (hΦ_deriv t ⟨ht.1, ht.2.trans hxS1⟩).differentiableAt.differentiableWithinAt
  have hyS_gt : 1 < yS * perCapita f₁ 0 := by
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (fun t ↦ (1 - t) / perCapita f₁ t)
      hxS0 hΦ_cont hΦ_diff
    rw [(hΦ_deriv c ⟨hc.1, hc.2.trans hxS1⟩).deriv] at hmv
    have hGc : 0 < G c := by
      rw [← hGS]
      exact hG_anti ⟨hc.1.le, (hc.2.trans hxS1).le⟩ hxSIcc hc.2
    have hc_pos : 0 < G c / perCapita f₁ c ^ 2 :=
      div_pos hGc (sq_pos_of_pos (hp₁.pos_of_nonneg hc.1.le))
    have hdiff_val : (1 - (0 : ℝ)) / perCapita f₁ 0 < yS := by
      rw [hmv] at hc_pos
      have hnum := (div_pos_iff_of_pos_right (sub_pos.mpr hxS0)).mp hc_pos
      dsimp only [yS]
      linarith
    have h0' := (div_lt_iff₀ hp₁.zero_pos).mp
      (by simpa only [sub_zero] using hdiff_val)
    nlinarith
  have hd2S : f₂ yS ∈ Ioo 0 f₂Inf := ⟨hf₂.pos_of_pos hyS, hf₂.lt_asymptote hyS.le⟩
  refine ⟨xS, ⟨⟨hxS0, hxS1⟩, hyS, hyS_gt, hgapS, htanS, hd2S⟩, ?_⟩
  rintro x' ⟨hx'Ioo, _, _, hgap', htan', _⟩
  have hGx' : G x' = 0 := by
    rw [preyNullclineGap_def] at hgap'
    have heq0 : 1 - x' = ((1 - x') / perCapita f₁ x') * perCapita f₁ x' :=
      (div_mul_cancel₀ _ (hp₁.pos_of_nonneg hx'Ioo.1.le).ne').symm
    dsimp [G]
    rw [heq0, mul_assoc, mul_left_comm ((1 - x') / perCapita f₁ x') (perCapita f₁ x') _, htan']
    ring
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hG_anti ⟨hx'Ioo.1.le, hx'Ioo.2.le⟩ hxSIcc hlt; linarith
  · have := hG_anti hxSIcc ⟨hx'Ioo.1.le, hx'Ioo.2.le⟩ hgt; linarith

/-- At the saddle-node value `yS` (`preyNullclineGap f₁ yS xS = 0` and `yS * f̃₁'(xS) = -1`),
`preyNullclineGap f₁ yS x < 0` for every `x ≥ 0` with `x ≠ xS`. -/
private lemma preyNullclineGap_saddleNode_neg_of_ne {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁)
    {xS yS : ℝ} (hxS : 0 < xS) (hyS : 0 < yS) (hgapS : preyNullclineGap f₁ yS xS = 0)
    (htanS : yS * deriv (perCapita f₁) xS = -1) {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ xS) :
    preyNullclineGap f₁ yS x < 0 := by
  have hdS : deriv (preyNullclineGap f₁ yS) xS = 0 := by
    rw [(hasDerivAt_preyNullclineGap hp₁ yS hxS.le).deriv, htanS]
    ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont : ContinuousOn (preyNullclineGap f₁ yS) (Icc x xS) :=
      (preyNullclineGap_continuousOn hp₁ yS).mono fun t ht ↦ mem_Ici.mpr (hx.trans ht.1)
    have hdiff : DifferentiableOn ℝ (preyNullclineGap f₁ yS) (Ioo x xS) :=
      fun t ht ↦ (hasDerivAt_preyNullclineGap hp₁ yS
        (hx.trans ht.1.le)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (preyNullclineGap f₁ yS) hlt hcont hdiff
    have hdc_pos : 0 < deriv (preyNullclineGap f₁ yS) c := by
      rw [← hdS]
      exact deriv_preyNullclineGap_strictAntiOn hp₁ hyS (hx.trans hc.1.le) hxS.le hc.2
    rw [hgapS, zero_sub, eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
    nlinarith
  · have hcont : ContinuousOn (preyNullclineGap f₁ yS) (Icc xS x) :=
      (preyNullclineGap_continuousOn hp₁ yS).mono fun t ht ↦ mem_Ici.mpr (hxS.le.trans ht.1)
    have hdiff : DifferentiableOn ℝ (preyNullclineGap f₁ yS) (Ioo xS x) :=
      fun t ht ↦ (hasDerivAt_preyNullclineGap hp₁ yS
        (hxS.le.trans ht.1.le)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (preyNullclineGap f₁ yS) hgt hcont hdiff
    have hdc_neg : deriv (preyNullclineGap f₁ yS) c < 0 := by
      rw [← hdS]
      exact deriv_preyNullclineGap_strictAntiOn hp₁ hyS hxS.le (hxS.le.trans hc.1.le) hc.1
    rw [hgapS, sub_zero, eq_div_iff (sub_pos.mpr hgt).ne'] at hmv
    nlinarith

/-- For `d₂ > d₂^S` (`Arxiv_submission.tex:155`), `y_* > y_*^S` and `1 - x - y_* f̃₁(x) = 0` has
no nonnegative solutions. -/
theorem no_root_of_gt_saddleNode {f₁ f₂ : ℝ → ℝ} {f₂Inf : ℝ} (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) {xS yS d₂ : ℝ} (hxS : 0 < xS) (hyS : 0 < yS)
    (hgapS : preyNullclineGap f₁ yS xS = 0) (htanS : yS * deriv (perCapita f₁) xS = -1)
    {yStar : ℝ} (hyStar : 0 < yStar) (hfy : f₂ yStar = d₂) (hd2 : f₂ yS < d₂) :
    ∀ x ≥ (0 : ℝ), preyNullclineGap f₁ yStar x < 0 := by
  have hy_lt : yS < yStar := by
    by_contra hle
    push Not at hle
    have := hf₂.strictMonoOn.monotoneOn hyStar.le hyS.le hle
    linarith
  intro x hx
  have hle0 : preyNullclineGap f₁ yS x ≤ 0 := by
    by_cases heq : x = xS
    · subst heq; exact hgapS.le
    · exact (preyNullclineGap_saddleNode_neg_of_ne hp₁ hxS hyS hgapS htanS hx heq).le
  have hpc : 0 < perCapita f₁ x := hp₁.pos_of_nonneg hx
  rw [preyNullclineGap_def] at hle0 ⊢
  nlinarith

/-- At `d₂ = d₂^S`, `xS` is the unique nonnegative root of `1 - x - yS * f̃₁(x) = 0`. -/
theorem existsUnique_root_at_saddleNode {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) {xS yS : ℝ}
    (hxS : 0 < xS) (hyS : 0 < yS) (hgapS : preyNullclineGap f₁ yS xS = 0)
    (htanS : yS * deriv (perCapita f₁) xS = -1) :
    ∃! x : ℝ, 0 ≤ x ∧ preyNullclineGap f₁ yS x = 0 := by
  refine ⟨xS, ⟨hxS.le, hgapS⟩, fun x ⟨hx, hgx⟩ ↦ ?_⟩
  by_contra hne
  have := preyNullclineGap_saddleNode_neg_of_ne hp₁ hxS hyS hgapS htanS hx hne
  linarith

/-- Sharp repair for `Arxiv_submission.tex:155`: for `d₂ < d₂^S` and `y_* β₁ > 1`, there exist
exactly two positive roots `0 < x_⋆ < xS < x_• < 1` with `y_* f̃₁'(x_⋆) < -1`, `y_* f̃₁'(x_•) > -1`,
and `z_⋆ < z_•`. -/
theorem exists_two_pos_roots_of_lt_saddleNode {f₁ f₂ : ℝ → ℝ} {f₁Inf f₂Inf : ℝ}
    (hf₁ : FunctionalResponseHyp f₁ f₁Inf) (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) (hp₂ : PerCapitaHyp f₂)
    {xS yS d₁ d₂ : ℝ} (hxS : xS ∈ Ioo 0 1) (hyS : 0 < yS)
    (hgapS : preyNullclineGap f₁ yS xS = 0)
    {yStar : ℝ} (hyStar : 0 < yStar) (hfy : f₂ yStar = d₂) (hd2 : d₂ < f₂ yS)
    (hbeta : 1 < yStar * perCapita f₁ 0) :
    ∃ xStar xDot : ℝ,
      0 < xStar ∧ xStar < xS ∧ xS < xDot ∧ xDot < 1 ∧
      preyNullclineGap f₁ yStar xStar = 0 ∧ preyNullclineGap f₁ yStar xDot = 0 ∧
      yStar * deriv (perCapita f₁) xStar < -1 ∧
      -1 < yStar * deriv (perCapita f₁) xDot ∧
      (∀ x ≥ (0 : ℝ), preyNullclineGap f₁ yStar x = 0 → x = xStar ∨ x = xDot) ∧
      (f₁ xStar - d₁) / perCapita f₂ yStar < (f₁ xDot - d₁) / perCapita f₂ yStar := by
  have hyStar_lt : yStar < yS := by
    by_contra hle
    push Not at hle
    have := hf₂.strictMonoOn.monotoneOn hyS.le hyStar.le hle
    linarith
  have hg0 : preyNullclineGap f₁ yStar 0 < 0 := by rw [preyNullclineGap_zero]; linarith
  have hg1 : preyNullclineGap f₁ yStar 1 < 0 := preyNullclineGap_one_neg hp₁ hyStar
  have hgS : 0 < preyNullclineGap f₁ yStar xS := by
    have hpcS : 0 < perCapita f₁ xS := hp₁.pos_of_nonneg hxS.1.le
    rw [preyNullclineGap_def] at hgapS ⊢
    nlinarith
  have hcont0S : ContinuousOn (preyNullclineGap f₁ yStar) (Icc 0 xS) :=
    (preyNullclineGap_continuousOn hp₁ yStar).mono Icc_subset_Ici_self
  have hcontS1 : ContinuousOn (preyNullclineGap f₁ yStar) (Icc xS 1) :=
    (preyNullclineGap_continuousOn hp₁ yStar).mono fun t ht ↦ mem_Ici.mpr (hxS.1.le.trans ht.1)
  obtain ⟨xStar, hxStarIcc, hgStar⟩ :=
    intermediate_value_Icc hxS.1.le hcont0S ⟨hg0.le, hgS.le⟩
  obtain ⟨xDot, hxDotIcc, hgDot⟩ :=
    intermediate_value_Icc' hxS.2.le hcontS1 ⟨hg1.le, hgS.le⟩
  have hxStar_pos : 0 < xStar := lt_of_le_of_ne hxStarIcc.1 fun h ↦ by rw [← h] at hgStar; linarith
  have hxStar_lt : xStar < xS := lt_of_le_of_ne hxStarIcc.2 fun h ↦ by rw [h] at hgStar; linarith
  have hxDot_gt : xS < xDot := lt_of_le_of_ne hxDotIcc.1 fun h ↦ by rw [← h] at hgDot; linarith
  have hxDot_lt : xDot < 1 := lt_of_le_of_ne hxDotIcc.2 fun h ↦ by rw [h] at hgDot; linarith
  have hslope_star : yStar * deriv (perCapita f₁) xStar < -1 := by
    have hcont : ContinuousOn (preyNullclineGap f₁ yStar) (Icc xStar xS) :=
      (preyNullclineGap_continuousOn hp₁ yStar).mono fun t ht ↦
        mem_Ici.mpr (hxStar_pos.le.trans ht.1)
    have hdiff : DifferentiableOn ℝ (preyNullclineGap f₁ yStar) (Ioo xStar xS) :=
      fun t ht ↦ (hasDerivAt_preyNullclineGap hp₁ yStar
        (hxStar_pos.le.trans ht.1.le)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (preyNullclineGap f₁ yStar) hxStar_lt hcont hdiff
    have hdc_pos : 0 < deriv (preyNullclineGap f₁ yStar) c := by
      rw [hmv, hgStar, sub_zero]
      exact div_pos hgS (sub_pos.mpr hxStar_lt)
    have hdc_lt : deriv (preyNullclineGap f₁ yStar) c < deriv (preyNullclineGap f₁ yStar) xStar :=
      deriv_preyNullclineGap_strictAntiOn hp₁ hyStar hxStar_pos.le
        (hxStar_pos.le.trans hc.1.le) hc.1
    rw [(hasDerivAt_preyNullclineGap hp₁ yStar hxStar_pos.le).deriv] at hdc_lt
    linarith
  have hslope_dot : -1 < yStar * deriv (perCapita f₁) xDot := by
    have hcont : ContinuousOn (preyNullclineGap f₁ yStar) (Icc xS xDot) :=
      (preyNullclineGap_continuousOn hp₁ yStar).mono fun t ht ↦ mem_Ici.mpr (hxS.1.le.trans ht.1)
    have hdiff : DifferentiableOn ℝ (preyNullclineGap f₁ yStar) (Ioo xS xDot) :=
      fun t ht ↦ (hasDerivAt_preyNullclineGap hp₁ yStar
        (hxS.1.le.trans ht.1.le)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (preyNullclineGap f₁ yStar) hxDot_gt hcont hdiff
    have hdc_neg : deriv (preyNullclineGap f₁ yStar) c < 0 := by
      rw [hmv, hgDot, zero_sub]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hgS) (sub_pos.mpr hxDot_gt)
    have hdc_gt : deriv (preyNullclineGap f₁ yStar) xDot < deriv (preyNullclineGap f₁ yStar) c :=
      deriv_preyNullclineGap_strictAntiOn hp₁ hyStar (hxS.1.le.trans hc.1.le)
        (hxS.1.le.trans hxDot_gt.le) hc.2
    rw [(hasDerivAt_preyNullclineGap hp₁ yStar (hxS.1.le.trans hxDot_gt.le)).deriv] at hdc_gt
    linarith
  have huniq : ∀ x ≥ (0 : ℝ), preyNullclineGap f₁ yStar x = 0 → x = xStar ∨ x = xDot := by
    intro x hx hgx
    by_contra hne
    push Not at hne
    rcases lt_or_gt_of_ne hne.1 with hlt1 | hgt1
    · exact not_three_roots_preyNullclineGap hp₁ hyStar hx hlt1 (hxStar_lt.trans hxDot_gt)
        hgx hgStar hgDot
    · rcases lt_or_gt_of_ne hne.2 with hlt2 | hgt2
      · exact not_three_roots_preyNullclineGap hp₁ hyStar hxStar_pos.le hgt1 hlt2
          hgStar hgx hgDot
      · exact not_three_roots_preyNullclineGap hp₁ hyStar hxStar_pos.le (hxStar_lt.trans hxDot_gt)
          hgt2 hgStar hgDot hgx
  have hz_lt : (f₁ xStar - d₁) / perCapita f₂ yStar < (f₁ xDot - d₁) / perCapita f₂ yStar := by
    have hf2y : 0 < perCapita f₂ yStar := hp₂.pos_of_nonneg hyStar.le
    have hf1_lt : f₁ xStar < f₁ xDot :=
      hf₁.strictMonoOn hxStar_pos.le (hxS.1.le.trans hxDot_gt.le) (hxStar_lt.trans hxDot_gt)
    exact div_lt_div_of_pos_right (by linarith) hf2y
  exact ⟨xStar, xDot, hxStar_pos, hxStar_lt, hxDot_gt, hxDot_lt, hgStar, hgDot,
    hslope_star, hslope_dot, huniq, hz_lt⟩

/-- Counterexample for `Arxiv_submission.tex:155`: on Table 1 Holling II parameters
(`a₁ = 498/100, b₁ = 62/10, a₂ = 46/100, b₂ = 2, d₁ = 2/5`), `d₂ = 1/20 < d₂^S`, yet
`y_* β₁ = 83/120 < 1`, so there is only ONE positive root `x` of `1 - x - y_* f̃₁(x) = 0`, not two.
-/
theorem not_always_two_roots_for_all_d2_lt_d2S :
    let f₁ := hollingII (498 / 100) (62 / 10)
    let f₂ := hollingII (46 / 100) 2
    let d₂ : ℝ := 1 / 20
    let yStar : ℝ := 5 / 36
    FunctionalResponseHyp f₁ ((498 / 100) / (62 / 10)) ∧ PerCapitaHyp f₁ ∧
      FunctionalResponseHyp f₂ ((46 / 100) / 2) ∧ PerCapitaHyp f₂ ∧
      0 < (2 / 5 : ℝ) ∧ (2 / 5 : ℝ) < f₁ 1 ∧
      ∃ xS yS : ℝ, xS ∈ Ioo 0 1 ∧ 0 < yS ∧
        preyNullclineGap f₁ yS xS = 0 ∧ yS * deriv (perCapita f₁) xS = -1 ∧
        0 < yStar ∧ f₂ yStar = d₂ ∧ d₂ < f₂ yS ∧
        ¬ ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ 0 < x₂ ∧ x₁ ≠ x₂ ∧
          preyNullclineGap f₁ yStar x₁ = 0 ∧ preyNullclineGap f₁ yStar x₂ = 0 := by
  intro f₁ f₂ d₂ yStar
  have hf1 : FunctionalResponseHyp f₁ ((498 / 100) / (62 / 10)) :=
    functionalResponseHyp_hollingII (by norm_num) (by norm_num)
  have hp1 : PerCapitaHyp f₁ := perCapitaHyp_hollingII (by norm_num) (by norm_num)
  have hf2 : FunctionalResponseHyp f₂ ((46 / 100) / 2) :=
    functionalResponseHyp_hollingII (by norm_num) (by norm_num)
  have hp2 : PerCapitaHyp f₂ := perCapitaHyp_hollingII (by norm_num) (by norm_num)
  have hf1_1 : (2 / 5 : ℝ) < f₁ 1 := by dsimp [f₁]; rw [hollingII_def]; norm_num
  have hslope : deriv (perCapita f₁) 0 / perCapita f₁ 0 < -1 := by
    have hmem : Ioi (-1 / (62 / 10 : ℝ)) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds (by norm_num)
    have hev : perCapita f₁ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ (498 / 100) / (1 + (62 / 10) * t) :=
      eventually_of_mem hmem fun t ht ↦ perCapita_hollingII (by norm_num) ht
    have hd : HasDerivAt (fun t ↦ (498 / 100 : ℝ) / (1 + (62 / 10) * t))
        (-(498 / 100) * (62 / 10) / (1 + (62 / 10) * (0 : ℝ)) ^ 2) 0 :=
      ((hasDerivAt_const (0 : ℝ) (498 / 100 : ℝ)).fun_div
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
          ((hasDerivAt_id (0 : ℝ)).const_mul (62 / 10 : ℝ)))
        (by norm_num)).congr_deriv (by simp)
    have hd0 : deriv (perCapita f₁) 0 = -(498 / 100) * (62 / 10) := by
      rw [hev.deriv_eq, hd.deriv]; norm_num
    have hpc0 : perCapita f₁ 0 = 498 / 100 := by
      rw [perCapita_hollingII (by norm_num) (by norm_num)]; norm_num
    rw [hd0, hpc0]; norm_num
  obtain ⟨xS, ⟨hxS, hyS, _, hgapS, htanS, _⟩, _⟩ :=
    existsUnique_saddleNodeThreshold hp1 hf2 hslope
  set yS := (1 - xS) / perCapita f₁ xS
  have hy_half_le : (1 - (1 / 2 : ℝ)) / perCapita f₁ (1 / 2) ≤ yS := by
    have hle := (preyNullclineGap_saddleNode_neg_of_ne hp1 hxS.1 hyS hgapS htanS
      (x := 1 / 2) (by norm_num))
    by_cases hEq : (1 / 2 : ℝ) = xS
    · dsimp only [yS]; rw [← hEq]
    · have hneg := hle hEq
      have hpc : 0 < perCapita f₁ (1 / 2) := hp1.pos_of_nonneg (by norm_num)
      rw [preyNullclineGap_def] at hneg
      rw [div_le_iff₀ hpc]; linarith
  have hpc_half : perCapita f₁ (1 / 2) = (498 / 100) / (1 + (62 / 10) * (1 / 2)) :=
    perCapita_hollingII (by norm_num) (by norm_num)
  have hy_lt_half : yStar < (1 - (1 / 2 : ℝ)) / perCapita f₁ (1 / 2) := by
    rw [hpc_half]; norm_num [yStar]
  have hyStar_lt_yS : yStar < yS := hy_lt_half.trans_le hy_half_le
  have hf2_y : f₂ yStar = d₂ := by dsimp [f₂, yStar, d₂]; rw [hollingII_def]; norm_num
  have hd2_lt : d₂ < f₂ yS := by
    rw [← hf2_y]
    exact hf2.strictMonoOn (by norm_num [yStar]) hyS.le hyStar_lt_yS
  refine ⟨hf1, hp1, hf2, hp2, by norm_num, hf1_1, xS, yS, hxS, hyS, hgapS, htanS,
    by norm_num [yStar], hf2_y, hd2_lt, ?_⟩
  have hmul_lt : yStar * perCapita f₁ 0 < 1 := by
    rw [perCapita_hollingII (by norm_num) (by norm_num)]
    norm_num [yStar]
  obtain ⟨x₀, _, huniq⟩ := existsUnique_pos_root_of_mul_lt_one hp1 (by norm_num [yStar]) hmul_lt
  rintro ⟨x₁, x₂, hx₁, hx₂, hne, hg₁, hg₂⟩
  have h1 : x₁ = x₀ := huniq x₁ ⟨hx₁, hg₁⟩
  have h2 : x₂ = x₀ := huniq x₂ ⟨hx₂, hg₂⟩
  exact hne (h1.trans h2.symm)

end Papers.arxiv_2307_09128
