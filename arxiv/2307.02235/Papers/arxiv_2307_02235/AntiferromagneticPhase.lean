module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar M. Rahmatullaev, Obid Sh.
   Karshiboev, "The phase transition for the three-state SOS model with one-level competing
   interactions on the binary tree", arXiv:2307.02235 (v1), https://arxiv.org/abs/2307.02235.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02235.FerromagneticPhase

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Absence of Antiferromagnetic Phases on the Invariant Set and Two-Periodic DLR Collapse

This module formalizes Section 5 of Muzaffar M. Rahmatullaev and Obid Sh.
Karshiboev, *The phase transition for the three-state SOS model with one-level competing
interactions on the binary tree* (`arXiv:2307.02235v1`):

1. **Quadratic reduction of two-periodic points on the invariant set `I`** (eqs.
   `\eqref{funct}`–`\eqref{eq14}`):
   Explicit polynomial coefficients `antiPolyA` ($A(\theta; \theta_1)$), `antiPolyB`
   ($B(\theta; \theta_1)$), and `antiPolyC` ($C(\theta; \theta_1)$), the quadratic polynomial
   `antiQuad` ($A u^2 + B u + C$), the exact rational identity
   `iterate_two_invariantMap_sub_self_eq`, and the characterization
   `isAntiferromagneticPhase_on_invariantSet_iff`.
2. **Theorem 2, non-vacuity, and unconditional proof of Conjecture 1**:
   Positivity `antiPolyA_pos` and `antiPolyC_pos` yield `antiQuad_pos_of_antiPolyB_nonneg` and
   Theorem 2 (`no_antiferromagnetic_phase_on_invariantSet_of_B_nonneg`). Algebraic proof that
   $B < 0$ forces $\theta_1^2 < 1/6$ (`thetaOne_sq_lt_one_sixth_of_antiPolyB_neg`), whence
   $D = B^2 - 4 A C < 0$ (`antiDiscriminant_neg_of_antiPolyB_neg`), proving
   `antiferromagneticSearchSet_eq_empty`, `antiQuad_pos_of_pos`, and Conjecture 1 unconditionally
   under standard Lean axioms (`no_antiferromagnetic_phase_on_invariantSet`), with explicit
   witnesses `exists_antiPolyB_nonneg` and `exists_antiPolyB_neg`.
3. **Remark 4: genuine antiferromagnetic phases outside `I`**:
   Spin-flip equivariance `treeRecursionMap_spinFlip` ($F(u/v, 1/v) = \tau(F(u, v))$) and an
   explicit positive two-periodic non-fixed point `(u, v) ∉ invariantSet` at `(θ, θ₁) = (3, 1)`
   (`exists_antiferromagneticPhase_outside_invariantSet`).
4. **Two-periodic alternating boundary-law DLR measures and collapse on `I`**:
   Constructs `altBoundaryLawGibbsPMF` and `altBoundaryLawApproxMeasure`, proves projective
   marginal consistency (`marginal_altBoundaryLawGibbsPMF_succ`,
   `marginal_altBoundaryLawGibbsPMF_le`) and infinite-volume DLR Gibbs measure existence
   (`exists_altBoundaryLawInfiniteGibbsMeasure`), exhibits two distinct alternating infinite-volume
   DLR Gibbs measures outside `I` at `(3, 1)`
   (`exists_two_periodic_dlr_gibbs_outside_invariantSet`), and proves that on `I` all two-periodic
   alternating boundary-law DLR marginals collapse to translation-invariant ones under Theorem 2
   (`altBoundaryLaw_collapse_on_invariantSet_of_B_nonneg`) and unconditionally
   (`altBoundaryLaw_collapse_on_invariantSet`).

## Main declarations

- `antiPolyA`, `antiPolyB`, `antiPolyC`, `antiQuad`, `antiDiscriminant`,
  `iterate_two_invariantMap_sub_self_eq`, `antiQuad_eq_zero_iff_periodic_two_not_fixed`,
  `isAntiferromagneticPhase_on_invariantSet_iff`.
- `no_antiferromagnetic_phase_on_invariantSet_of_B_nonneg` (Theorem 2 `\label{thm45}`),
  `exists_antiPolyB_nonneg`, `exists_antiPolyB_neg`.
- `antiferromagneticSearchSet_eq_empty`, `no_antiferromagnetic_phase_on_invariantSet`
  (Conjecture 1).
- `treeRecursionMap_spinFlip`, `antiferromagneticPhase_not_mem_invariantSet`,
  `exists_antiferromagneticPhase_outside_invariantSet` (Remark 4 `\label{rmk4}`).
- `altBoundaryPair`, `altBoundaryLawWeights`, `altBoundaryLawGibbsPMF`,
  `marginal_altBoundaryLawGibbsPMF_succ`, `marginal_altBoundaryLawGibbsPMF_le`,
  `altBoundaryLawApproxMeasure`, `exists_altBoundaryLawInfiniteGibbsMeasure`,
  `exists_two_periodic_dlr_gibbs_outside_invariantSet`,
  `altBoundaryLaw_collapse_on_invariantSet_of_B_nonneg`, `altBoundaryLaw_collapse_on_invariantSet`.

## Source correspondence

- Section 5 (`\label{per}`, eqs. `\eqref{funct}`–`\eqref{eq14}`): `antiPolyA`, `antiPolyB`,
  `antiPolyC`, `antiQuad`, `iterate_two_invariantMap_sub_self_eq`,
  `antiQuad_eq_zero_iff_periodic_two_not_fixed`, `isAntiferromagneticPhase_on_invariantSet_iff`.
- Theorem 2 (`\label{thm45}`, Figure 3): `antiQuad_pos_of_antiPolyB_nonneg`,
  `no_antiferromagnetic_phase_on_invariantSet_of_B_nonneg`,
  `altBoundaryLaw_collapse_on_invariantSet_of_B_nonneg`.
- Discriminant $D$ and Conjecture 1: `antiDiscriminant`,
  `thetaOne_sq_lt_one_sixth_of_antiPolyB_neg`, `antiDiscriminant_neg_of_antiPolyB_neg`,
  `antiferromagneticSearchSet_eq_empty`, `no_antiferromagnetic_phase_on_invariantSet`,
  `altBoundaryLaw_collapse_on_invariantSet`.
- Remark 4: `antiferromagneticPhase_not_mem_invariantSet`,
  `exists_antiferromagneticPhase_outside_invariantSet`,
  `exists_two_periodic_dlr_gibbs_outside_invariantSet`.
-/

namespace Papers.arxiv_2307_02235

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology

section QuadraticReduction

public section

/-- Coefficient `A(θ; θ₁)` of `u²` in eq. `\eqref{eq14}`. -/
def antiPolyA (θ θ₁ : ℝ) : ℝ :=
  θ ^ 6 + 2 * θ ^ 4 * θ₁ ^ 2 + 2 * θ ^ 3 * θ₁ + θ ^ 2 + 2 * θ * θ₁ + 1

theorem antiPolyA_def (θ θ₁ : ℝ) :
    antiPolyA θ θ₁ =
      θ ^ 6 + 2 * θ ^ 4 * θ₁ ^ 2 + 2 * θ ^ 3 * θ₁ + θ ^ 2 + 2 * θ * θ₁ + 1 := by
  rw [antiPolyA]

/-- Coefficient `B(θ; θ₁)` of `u` in eq. `\eqref{eq14}`. -/
def antiPolyB (θ θ₁ : ℝ) : ℝ :=
  2 * θ ^ 7 * θ₁ + 4 * θ ^ 5 * θ₁ ^ 3 + 2 * θ ^ 5 * θ₁ + 6 * θ ^ 4 * θ₁ ^ 2 +
    4 * θ ^ 3 * θ₁ ^ 3 - θ ^ 4 + 2 * θ ^ 3 * θ₁ + 10 * θ ^ 2 * θ₁ ^ 2 + 6 * θ * θ₁ + 1

theorem antiPolyB_def (θ θ₁ : ℝ) :
    antiPolyB θ θ₁ =
      2 * θ ^ 7 * θ₁ + 4 * θ ^ 5 * θ₁ ^ 3 + 2 * θ ^ 5 * θ₁ + 6 * θ ^ 4 * θ₁ ^ 2 +
        4 * θ ^ 3 * θ₁ ^ 3 - θ ^ 4 + 2 * θ ^ 3 * θ₁ + 10 * θ ^ 2 * θ₁ ^ 2 + 6 * θ * θ₁ + 1 := by
  rw [antiPolyB]

/-- Constant coefficient `C(θ; θ₁)` in eq. `\eqref{eq14}`. -/
def antiPolyC (θ θ₁ : ℝ) : ℝ :=
  θ ^ 8 + 4 * θ ^ 6 * θ₁ ^ 2 + 4 * θ ^ 4 * θ₁ ^ 4 + 4 * θ ^ 5 * θ₁ +
    8 * θ ^ 3 * θ₁ ^ 3 + 2 * θ ^ 4 + 6 * θ ^ 2 * θ₁ ^ 2 + 2 * θ ^ 2 + 4 * θ * θ₁ + 1

theorem antiPolyC_def (θ θ₁ : ℝ) :
    antiPolyC θ θ₁ =
      θ ^ 8 + 4 * θ ^ 6 * θ₁ ^ 2 + 4 * θ ^ 4 * θ₁ ^ 4 + 4 * θ ^ 5 * θ₁ +
        8 * θ ^ 3 * θ₁ ^ 3 + 2 * θ ^ 4 + 6 * θ ^ 2 * θ₁ ^ 2 + 2 * θ ^ 2 + 4 * θ * θ₁ + 1 := by
  rw [antiPolyC]

/-- Quadratic polynomial `A u² + B u + C` governing two-periodic points on `I`
(eq. `\eqref{eq14}`). -/
def antiQuad (θ θ₁ u : ℝ) : ℝ :=
  antiPolyA θ θ₁ * u ^ 2 + antiPolyB θ θ₁ * u + antiPolyC θ θ₁

theorem antiQuad_def (θ θ₁ u : ℝ) :
    antiQuad θ θ₁ u = antiPolyA θ θ₁ * u ^ 2 + antiPolyB θ θ₁ * u + antiPolyC θ θ₁ := by
  rw [antiQuad]

/-- Discriminant `D(θ; θ₁) = B² - 4 A C` of the quadratic equation `\eqref{eq14}`. -/
def antiDiscriminant (θ θ₁ : ℝ) : ℝ :=
  (antiPolyB θ θ₁) ^ 2 - 4 * antiPolyA θ θ₁ * antiPolyC θ θ₁

theorem antiDiscriminant_def (θ θ₁ : ℝ) :
    antiDiscriminant θ θ₁ = (antiPolyB θ θ₁) ^ 2 - 4 * antiPolyA θ θ₁ * antiPolyC θ θ₁ := by
  rw [antiDiscriminant]

theorem antiPolyA_pos {θ θ₁ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : 0 ≤ θ₁) :
    0 < antiPolyA θ θ₁ := by
  rw [antiPolyA_def]
  positivity

theorem antiPolyC_pos {θ θ₁ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : 0 ≤ θ₁) :
    0 < antiPolyC θ θ₁ := by
  rw [antiPolyC_def]
  positivity

theorem invariantMap_sub_self_eq {θ θ₁ u : ℝ} (hden : invariantMapDen θ θ₁ u ≠ 0) :
    invariantMap θ θ₁ u - u =
      (invariantMapNum θ θ₁ u - u * invariantMapDen θ θ₁ u) / invariantMapDen θ θ₁ u := by
  rw [invariantMap_def]
  field_simp [hden]

/-- Exact rational factorization of `f(f(u)) - u` (eqs. `\eqref{funct}`–`\eqref{eq14}`):
`f(f(u)) - u = ((N(u) - u D(u)) (A u² + B u + C)) / (D(u)² D(f(u)))`. -/
theorem iterate_two_invariantMap_sub_self_eq {θ θ₁ u : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (hu : 0 ≤ u) :
    invariantMap θ θ₁ (invariantMap θ θ₁ u) - u =
      ((invariantMapNum θ θ₁ u - u * invariantMapDen θ θ₁ u) * antiQuad θ θ₁ u) /
        ((invariantMapDen θ θ₁ u) ^ 2 * invariantMapDen θ θ₁ (invariantMap θ θ₁ u)) := by
  have hf_nonneg : 0 ≤ invariantMap θ θ₁ u := (invariantMap_pos hθ hθ₁ hu).le
  have hD : invariantMapDen θ θ₁ u ≠ 0 := (invariantMapDen_pos hθ.le hθ₁.le hu).ne'
  have hDf : invariantMapDen θ θ₁ (invariantMap θ θ₁ u) ≠ 0 :=
    (invariantMapDen_pos hθ.le hθ₁.le hf_nonneg).ne'
  simp only [invariantMap_def, invariantMapNum_def, invariantMapDen_def, antiQuad_def,
    antiPolyA_def, antiPolyB_def, antiPolyC_def] at hD hDf ⊢
  field_simp [hD, hDf]
  ring

end

end QuadraticReduction

section TheoremTwoAndConjectureOne

public section

/-- When `B(θ; θ₁) ≥ 0` and `θ, θ₁ ≥ 0`, `A u² + B u + C > 0` for every `u > 0`. -/
theorem antiQuad_pos_of_antiPolyB_nonneg {θ θ₁ u : ℝ} (hθ : 0 ≤ θ) (hθ₁ : 0 ≤ θ₁) (hu : 0 < u)
    (hB : 0 ≤ antiPolyB θ θ₁) :
    0 < antiQuad θ θ₁ u := by
  have hA := antiPolyA_pos hθ hθ₁
  have hC := antiPolyC_pos hθ hθ₁
  rw [antiQuad_def]
  positivity

/-- Whenever `θ > 0`, `θ₁ > 0`, and `B(θ; θ₁) < 0`, the unique negative term `-θ⁴` in `B` forces
`6 θ⁴ θ₁² < θ⁴`, hence `θ₁² < 1 / 6`. -/
theorem thetaOne_sq_lt_one_sixth_of_antiPolyB_neg {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (hB : antiPolyB θ θ₁ < 0) :
    θ₁ ^ 2 < 1 / 6 := by
  have hbound : 6 * θ ^ 4 * θ₁ ^ 2 - θ ^ 4 < antiPolyB θ θ₁ := by
    rw [antiPolyB_def]
    have hpos : 0 < 2 * θ ^ 7 * θ₁ + 4 * θ ^ 5 * θ₁ ^ 3 + 2 * θ ^ 5 * θ₁ +
        4 * θ ^ 3 * θ₁ ^ 3 + 2 * θ ^ 3 * θ₁ + 10 * θ ^ 2 * θ₁ ^ 2 + 6 * θ * θ₁ + 1 := by
      positivity
    linarith
  have hprod : θ ^ 4 * (6 * θ₁ ^ 2 - 1) < 0 := by linarith
  have hθ4 : 0 < θ ^ 4 := by positivity
  have hlin : 6 * θ₁ ^ 2 - 1 < 0 :=
    (mul_neg_iff.mp hprod).resolve_right (fun h ↦ by linarith [h.1]) |>.2
  linarith

/-- For all `θ > 0`, `θ₁ > 0` with `θ₁² ≤ 1 / 6`, the discriminant `D(θ; θ₁) = B² - 4 A C` is
strictly negative. -/
theorem antiDiscriminant_neg_of_thetaOne_sq_le_one_sixth {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (hθ₁_sq : θ₁ ^ 2 ≤ 1 / 6) :
    antiDiscriminant θ θ₁ < 0 := by
  have h1 : 0 ≤ 1 - θ₁ ^ 2 := by linarith
  have h3_4 : 0 ≤ 3 - 4 * θ₁ ^ 2 := by linarith
  have h7_17 : 0 ≤ 7 - 17 * θ₁ ^ 2 := by linarith
  have h7_6 : 0 ≤ 7 - 6 * θ₁ ^ 2 := by linarith
  have h5_6 : 0 ≤ 5 - 6 * θ₁ ^ 2 := by linarith
  have hθ₁_fourth : θ₁ ^ 4 ≤ (1 / 6 : ℝ) ^ 2 := by nlinarith [sq_nonneg θ₁]
  have h7_1_6 : 0 ≤ 7 - θ₁ ^ 2 - 6 * θ₁ ^ 4 := by linarith
  have h7_7_2 : 0 ≤ 7 - 7 * θ₁ ^ 2 - 2 * θ₁ ^ 4 := by linarith
  have h6_3_4 : 0 ≤ 6 - 3 * θ₁ ^ 2 - 4 * θ₁ ^ 4 := by linarith
  have g3 : 0 ≤ 12 * θ ^ 3 * θ₁ * (3 - 4 * θ₁ ^ 2) := by positivity
  have g4 : 0 ≤ 4 * θ ^ 4 * θ₁ ^ 2 * (7 - 17 * θ₁ ^ 2) := by positivity
  have g5 : 0 ≤ 8 * θ ^ 5 * θ₁ * (7 - θ₁ ^ 2 - 6 * θ₁ ^ 4) := by positivity
  have g6 : 0 ≤ 8 * θ ^ 6 * θ₁ ^ 2 * (7 - 7 * θ₁ ^ 2 - 2 * θ₁ ^ 4) := by positivity
  have g7 : 0 ≤ 8 * θ ^ 7 * θ₁ * (6 - 3 * θ₁ ^ 2 - 4 * θ₁ ^ 4) := by positivity
  have g8 : 0 ≤ 68 * θ ^ 8 * θ₁ ^ 2 * (1 - θ₁ ^ 2) := by positivity
  have g9 : 0 ≤ 8 * θ ^ 9 * θ₁ ^ 3 * (5 - 6 * θ₁ ^ 2) := by positivity
  have g10a : 0 ≤ 12 * θ ^ 10 * (1 - θ₁ ^ 2) := by positivity
  have g10b : 0 ≤ 16 * θ ^ 10 * θ₁ ^ 4 * (1 - θ₁ ^ 2) := by positivity
  have g11 : 0 ≤ 4 * θ ^ 11 * θ₁ * (7 - 6 * θ₁ ^ 2) := by positivity
  have g12 : 0 ≤ 16 * θ ^ 12 * θ₁ ^ 2 * (1 - θ₁ ^ 2) := by positivity
  have g14 : 0 ≤ 4 * θ ^ 14 * (1 - θ₁ ^ 2) := by positivity
  have hneg : 0 < 3 + 12 * θ * θ₁ + 12 * θ ^ 2 + 18 * θ ^ 4 + 12 * θ ^ 6 +
      11 * θ ^ 8 + 12 * θ ^ 9 * θ₁ := by positivity
  have hid : -antiDiscriminant θ θ₁ =
      (3 + 12 * θ * θ₁ + 12 * θ ^ 2 + 18 * θ ^ 4 + 12 * θ ^ 6 + 11 * θ ^ 8 + 12 * θ ^ 9 * θ₁) +
      12 * θ ^ 3 * θ₁ * (3 - 4 * θ₁ ^ 2) +
      4 * θ ^ 4 * θ₁ ^ 2 * (7 - 17 * θ₁ ^ 2) +
      8 * θ ^ 5 * θ₁ * (7 - θ₁ ^ 2 - 6 * θ₁ ^ 4) +
      8 * θ ^ 6 * θ₁ ^ 2 * (7 - 7 * θ₁ ^ 2 - 2 * θ₁ ^ 4) +
      8 * θ ^ 7 * θ₁ * (6 - 3 * θ₁ ^ 2 - 4 * θ₁ ^ 4) +
      68 * θ ^ 8 * θ₁ ^ 2 * (1 - θ₁ ^ 2) +
      8 * θ ^ 9 * θ₁ ^ 3 * (5 - 6 * θ₁ ^ 2) +
      12 * θ ^ 10 * (1 - θ₁ ^ 2) +
      16 * θ ^ 10 * θ₁ ^ 4 * (1 - θ₁ ^ 2) +
      4 * θ ^ 11 * θ₁ * (7 - 6 * θ₁ ^ 2) +
      16 * θ ^ 12 * θ₁ ^ 2 * (1 - θ₁ ^ 2) +
      4 * θ ^ 14 * (1 - θ₁ ^ 2) := by
    rw [antiDiscriminant_def, antiPolyA_def, antiPolyB_def, antiPolyC_def]
    ring
  linarith

/-- Whenever `θ > 0`, `θ₁ > 0`, and `B(θ; θ₁) < 0`, the discriminant `D(θ; θ₁)` is strictly
negative. -/
theorem antiDiscriminant_neg_of_antiPolyB_neg {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (hB : antiPolyB θ θ₁ < 0) :
    antiDiscriminant θ θ₁ < 0 :=
  antiDiscriminant_neg_of_thetaOne_sq_le_one_sixth hθ hθ₁
    (thetaOne_sq_lt_one_sixth_of_antiPolyB_neg hθ hθ₁ hB).le

/-- Exact emptiness of the search region `𝒮 = {(θ, θ₁) ∈ (0, ∞)² : D ≥ 0, B < 0}` (Section 5,
eq. on line 348). -/
theorem antiferromagneticSearchSet_eq_empty :
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ 0 ≤ antiDiscriminant p.1 p.2 ∧
      antiPolyB p.1 p.2 < 0} = ∅ := by
  ext ⟨θ, θ₁⟩
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hθ hθ₁ hD
  by_contra! hB
  exact (antiDiscriminant_neg_of_antiPolyB_neg hθ hθ₁ hB).not_ge hD

/-- When `θ ≥ 0`, `θ₁ ≥ 0`, and `D(θ; θ₁) < 0`, `A u² + B u + C > 0` for every `u ∈ ℝ`. -/
theorem antiQuad_pos_of_antiDiscriminant_neg {θ θ₁ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : 0 ≤ θ₁)
    (hD : antiDiscriminant θ θ₁ < 0) (u : ℝ) :
    0 < antiQuad θ θ₁ u := by
  have hA := antiPolyA_pos hθ hθ₁
  have hsq : 0 ≤ (2 * antiPolyA θ θ₁ * u + antiPolyB θ θ₁) ^ 2 := sq_nonneg _
  have hid : 4 * antiPolyA θ θ₁ * antiQuad θ θ₁ u =
      (2 * antiPolyA θ θ₁ * u + antiPolyB θ θ₁) ^ 2 - antiDiscriminant θ θ₁ := by
    rw [antiQuad_def, antiDiscriminant_def]
    ring
  have hprod : 0 < 4 * antiPolyA θ θ₁ * antiQuad θ θ₁ u := by linarith
  exact (mul_pos_iff.mp hprod).resolve_right (fun h ↦ by linarith [h.1]) |>.2

/-- Unconditional positivity `A u² + B u + C > 0` for all `θ > 0`, `θ₁ > 0`, and `u > 0`. -/
theorem antiQuad_pos_of_pos {θ θ₁ u : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) (hu : 0 < u) :
    0 < antiQuad θ θ₁ u := by
  rcases le_or_gt 0 (antiPolyB θ θ₁) with hB | hB
  · exact antiQuad_pos_of_antiPolyB_nonneg hθ.le hθ₁.le hu hB
  · exact antiQuad_pos_of_antiDiscriminant_neg hθ.le hθ₁.le
      (antiDiscriminant_neg_of_antiPolyB_neg hθ hθ₁ hB) u

/-- Unconditional positivity `A u² + B u + C > 0` for all `θ > 0`, `θ₁ > 0`, and `u ≥ 0`. -/
theorem antiQuad_pos_of_nonneg {θ θ₁ u : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) (hu : 0 ≤ u) :
    0 < antiQuad θ θ₁ u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simpa [antiQuad_def] using antiPolyC_pos hθ.le hθ₁.le
  · exact antiQuad_pos_of_pos hθ hθ₁ hpos

/-- On `[0, ∞)` for `θ, θ₁ > 0`, `u` is a two-periodic non-fixed point of `f` if and only if
`A u² + B u + C = 0` (eqs. `\eqref{funct}`–`\eqref{eq14}`). -/
theorem antiQuad_eq_zero_iff_periodic_two_not_fixed {θ θ₁ u : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (hu : 0 ≤ u) :
    (invariantMap θ θ₁ (invariantMap θ θ₁ u) = u ∧ invariantMap θ θ₁ u ≠ u) ↔
      antiQuad θ θ₁ u = 0 := by
  have hf_nonneg : 0 ≤ invariantMap θ θ₁ u := (invariantMap_pos hθ hθ₁ hu).le
  have hD_pos : 0 < invariantMapDen θ θ₁ u := invariantMapDen_pos hθ.le hθ₁.le hu
  have hDf_pos : 0 < invariantMapDen θ θ₁ (invariantMap θ θ₁ u) :=
    invariantMapDen_pos hθ.le hθ₁.le hf_nonneg
  have hden_ne : (invariantMapDen θ θ₁ u) ^ 2 * invariantMapDen θ θ₁ (invariantMap θ θ₁ u) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hD_pos.ne') hDf_pos.ne'
  have hne_iff : invariantMap θ θ₁ u ≠ u ↔
      invariantMapNum θ θ₁ u - u * invariantMapDen θ θ₁ u ≠ 0 := by
    rw [ne_eq, ← sub_eq_zero, invariantMap_sub_self_eq hD_pos.ne', div_eq_zero_iff]
    simp [hD_pos.ne']
  rw [← sub_eq_zero, iterate_two_invariantMap_sub_self_eq hθ hθ₁ hu, div_eq_zero_iff, hne_iff]
  simp only [mul_eq_zero, hden_ne, or_false]
  constructor
  · rintro ⟨h1, h2⟩
    exact h1.resolve_left h2
  · intro hq
    exact absurd hq (antiQuad_pos_of_nonneg hθ hθ₁ hu).ne'

/-- Characterization of antiferromagnetic phases of `F` on the invariant set `I`: `(u, 1)` is an
antiferromagnetic phase if and only if `u > 0` and `A u² + B u + C = 0`. -/
theorem isAntiferromagneticPhase_on_invariantSet_iff {θ θ₁ u : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) :
    IsAntiferromagneticPhase θ θ₁ (u, 1) ↔ 0 < u ∧ antiQuad θ θ₁ u = 0 := by
  rw [isAntiferromagneticPhase_iff]
  constructor
  · rintro ⟨hu, _, hper, hnotfix⟩
    have hden : invariantMapDen θ θ₁ u ≠ 0 := (invariantMapDen_pos hθ.le hθ₁.le hu.le).ne'
    have h2 : (treeRecursionMap θ θ₁)^[2] (u, 1) =
        (invariantMap θ θ₁ (invariantMap θ θ₁ u), 1) :=
      iterate_treeRecursionMap_on_invariantSet hθ hθ₁ hu.le 2
    change (treeRecursionMap θ θ₁)^[2] (u, 1) = (u, 1) at hper
    change treeRecursionMap θ θ₁ (u, 1) ≠ (u, 1) at hnotfix
    rw [h2, Prod.mk.injEq] at hper
    rw [treeRecursionMap_on_invariantSet hden, ne_eq, Prod.mk.injEq] at hnotfix
    refine ⟨hu, (antiQuad_eq_zero_iff_periodic_two_not_fixed hθ hθ₁ hu.le).mp ⟨hper.1, ?_⟩⟩
    exact fun h ↦ hnotfix ⟨h, rfl⟩
  · rintro ⟨hu, hquad⟩
    obtain ⟨hper1, hnotfix1⟩ :=
      (antiQuad_eq_zero_iff_periodic_two_not_fixed hθ hθ₁ hu.le).mpr hquad
    have hden : invariantMapDen θ θ₁ u ≠ 0 := (invariantMapDen_pos hθ.le hθ₁.le hu.le).ne'
    have h2 : (treeRecursionMap θ θ₁)^[2] (u, 1) =
        (invariantMap θ θ₁ (invariantMap θ θ₁ u), 1) :=
      iterate_treeRecursionMap_on_invariantSet hθ hθ₁ hu.le 2
    refine ⟨hu, zero_lt_one, ?_, ?_⟩
    · change (treeRecursionMap θ θ₁)^[2] (u, 1) = (u, 1)
      rw [h2, hper1]
    · change treeRecursionMap θ θ₁ (u, 1) ≠ (u, 1)
      rw [treeRecursionMap_on_invariantSet hden, ne_eq, Prod.mk.injEq]
      exact fun h ↦ hnotfix1 h.1

/-- **Theorem 2**: if `θ > 0`, `θ₁ > 0`, and `B(θ; θ₁) ≥ 0`, then the model
admits no antiferromagnetic phases (two-periodic non-fixed points) on the invariant set `I`. -/
theorem no_antiferromagnetic_phase_on_invariantSet_of_B_nonneg {θ θ₁ : ℝ} (hθ : 0 < θ)
    (hθ₁ : 0 < θ₁) (hB : 0 ≤ antiPolyB θ θ₁) :
    ∀ x ∈ invariantSet, ¬ IsAntiferromagneticPhase θ θ₁ x := by
  rintro ⟨u, v⟩ hv hanti
  simp only [mem_invariantSet_iff] at hv
  subst hv
  obtain ⟨hu, hquad⟩ := (isAntiferromagneticPhase_on_invariantSet_iff hθ hθ₁).mp hanti
  exact (antiQuad_pos_of_antiPolyB_nonneg hθ.le hθ₁.le hu hB).ne' hquad

/-- Non-vacuity witness for **Theorem 2**: `(1, 1) ∈ (0, ∞)²` satisfies
`B(1; 1) ≥ 0`. -/
theorem exists_antiPolyB_nonneg :
    ∃ θ θ₁ : ℝ, 0 < θ ∧ 0 < θ₁ ∧ 0 ≤ antiPolyB θ θ₁ := by
  refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
  norm_num [antiPolyB_def]

/-- Non-vacuity witness showing the `B < 0` region of Section 5 (Figure 3) is nonempty:
at `(θ, θ₁) = (2, 1/100)`, `B(2; 1/100) < 0` and `D(2; 1/100) < 0`. -/
theorem exists_antiPolyB_neg :
    ∃ θ θ₁ : ℝ, 0 < θ ∧ 0 < θ₁ ∧ antiPolyB θ θ₁ < 0 ∧ antiDiscriminant θ θ₁ < 0 := by
  refine ⟨2, 1 / 100, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [antiPolyB_def]
  · exact antiDiscriminant_neg_of_antiPolyB_neg (by norm_num) (by norm_num) (by
      norm_num [antiPolyB_def])

/-- **Conjecture 1** (proved unconditionally under standard Lean axioms): for all `θ > 0` and
`θ₁ > 0`, the three-state SOS model with one-level next-nearest-neighbor interactions on the
binary tree has no antiferromagnetic phases on the invariant set `I`. -/
theorem no_antiferromagnetic_phase_on_invariantSet {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) :
    ∀ x ∈ invariantSet, ¬ IsAntiferromagneticPhase θ θ₁ x := by
  rintro ⟨u, v⟩ hv hanti
  simp only [mem_invariantSet_iff] at hv
  subst hv
  obtain ⟨hu, hquad⟩ := (isAntiferromagneticPhase_on_invariantSet_iff hθ hθ₁).mp hanti
  exact (antiQuad_pos_of_pos hθ hθ₁ hu).ne' hquad

end

end TheoremTwoAndConjectureOne

section RemarkFourOutsideInvariantSet

public section

/-- **Remark 4**: any antiferromagnetic phase `x ∈ (0, ∞)²` of
`treeRecursionMap θ θ₁` must lie outside the invariant set `I = {v = 1}`. -/
theorem antiferromagneticPhase_not_mem_invariantSet {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    {x : ℝ × ℝ} (hanti : IsAntiferromagneticPhase θ θ₁ x) :
    x ∉ invariantSet :=
  fun hx ↦ no_antiferromagnetic_phase_on_invariantSet hθ hθ₁ x hx hanti

/-- Exact spin-flip (`0 ↔ 2`) equivariance of `treeRecursionMap θ θ₁`:
`F(u/v, 1/v) = (F₁(u, v) / F₂(u, v), 1 / F₂(u, v))` for all `θ, θ₁, u, v > 0`. -/
theorem treeRecursionMap_spinFlip {θ θ₁ u v : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (hu : 0 < u) (hv : 0 < v) :
    treeRecursionMap θ θ₁ (u / v, 1 / v) =
      ((treeRecursionMap θ θ₁ (u, v)).1 / (treeRecursionMap θ θ₁ (u, v)).2,
       1 / (treeRecursionMap θ θ₁ (u, v)).2) := by
  have hden : 0 < 1 + 2 * θ * θ₁ * u + 2 * θ ^ 2 * θ₁ ^ 2 * v +
      θ ^ 2 * u ^ 2 + 2 * θ ^ 3 * θ₁ * u * v + θ ^ 4 * v ^ 2 := by positivity
  have hN2 : 0 < θ ^ 4 + 2 * θ ^ 3 * θ₁ * u + 2 * θ ^ 2 * θ₁ ^ 2 * v +
      θ ^ 2 * u ^ 2 + 2 * θ * θ₁ * u * v + v ^ 2 := by positivity
  rw [treeRecursionMap_def, treeRecursionMap_def, Prod.mk.injEq]
  constructor
  · field_simp [hv.ne', hden.ne', hN2.ne']
    ring
  · field_simp [hv.ne', hden.ne', hN2.ne']
    ring

/-- **Remark 4 (`\label{rmk4}`, explicit witness)**: at `(θ, θ₁) = (3, 1)`, there exists an
antiferromagnetic phase `x = (u, v) ∈ (0, ∞)²` outside the invariant set `I` (satisfying
`F(u, v) = (u/v, 1/v)` with `0 < v < 1`, hence `F^[2] x = x` and `F x ≠ x`). -/
theorem exists_antiferromagneticPhase_outside_invariantSet :
    ∃ x : ℝ × ℝ, IsAntiferromagneticPhase 3 1 x ∧ x ∉ invariantSet := by
  let q : ℝ → ℝ := fun y ↦ 4 * y ^ 4 - 16 * y ^ 3 - 39 * y ^ 2 - 16 * y + 4
  have hq_cont : ContinuousOn q (Set.Icc (1 / 7 : ℝ) (1 / 5)) := by
    have hc : Continuous q := by fun_prop
    exact hc.continuousOn
  have hq_lo : 0 < q (1 / 7) := by norm_num [q]
  have hq_hi : q (1 / 5) < 0 := by norm_num [q]
  obtain ⟨y, hyIcc, hqy⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 7 : ℝ) ≤ 1 / 5) hq_cont ⟨hq_hi.le, hq_lo.le⟩
  have hy_lo : (1 / 7 : ℝ) ≤ y := hyIcc.1
  have hy_hi : y ≤ 1 / 5 := hyIcc.2
  have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy_lo
  have hy_lt1 : y < 1 := lt_of_le_of_lt hy_hi (by norm_num)
  let u : ℝ := (8 * y - y ^ 2 - 1) / 3
  let v : ℝ := y ^ 2
  have hv_pos : 0 < v := sq_pos_of_pos hy_pos
  have hv_lt1 : v < 1 := by
    dsimp only [v]
    nlinarith
  have hu_pos : 0 < u := by
    dsimp only [u]
    nlinarith
  have hden : 0 < 1 + 2 * 3 * 1 * u + 2 * 3 ^ 2 * 1 ^ 2 * v +
      3 ^ 2 * u ^ 2 + 2 * 3 ^ 3 * 1 * u * v + 3 ^ 4 * v ^ 2 := by positivity
  have hF : treeRecursionMap 3 1 (u, v) = (u / v, 1 / v) := by
    rw [treeRecursionMap_def, Prod.mk.injEq]
    constructor
    · rw [div_eq_div_iff hden.ne' hv_pos.ne', ← sub_eq_zero]
      have hid :
          (3 ^ 2 + 2 * 3 * 1 * u + 2 * 3 ^ 2 * 1 ^ 2 * v +
              u ^ 2 + 2 * 3 * 1 * u * v + 3 ^ 2 * v ^ 2) * v -
            u * (1 + 2 * 3 * 1 * u + 2 * 3 ^ 2 * 1 ^ 2 * v +
              3 ^ 2 * u ^ 2 + 2 * 3 ^ 3 * 1 * u * v + 3 ^ 4 * v ^ 2) =
            64 * y ^ 2 * q y / 9 := by
        dsimp only [u, v, q]
        ring
      rw [hid, hqy]
      ring
    · field_simp [hden.ne', hv_pos.ne']
      dsimp only [u, v]
      ring
  have hper : Function.IsPeriodicPt (treeRecursionMap 3 1) 2 (u, v) := by
    change treeRecursionMap 3 1 (treeRecursionMap 3 1 (u, v)) = (u, v)
    rw [hF, treeRecursionMap_spinFlip (by norm_num) (by norm_num) hu_pos hv_pos, hF]
    ext <;> field_simp [hv_pos.ne']
  have hnotfix : ¬ Function.IsFixedPt (treeRecursionMap 3 1) (u, v) := by
    change treeRecursionMap 3 1 (u, v) ≠ (u, v)
    intro heq
    rw [hF, Prod.mk.injEq] at heq
    have hv1 : v ^ 2 = 1 := by
      have h := congrArg (· * v) heq.2
      rw [div_mul_cancel₀ 1 hv_pos.ne'] at h
      nlinarith
    nlinarith
  have hnotI : (u, v) ∉ invariantSet := by
    rw [mem_invariantSet_iff]
    exact hv_lt1.ne
  exact ⟨(u, v), (isAntiferromagneticPhase_iff 3 1 (u, v)).mpr ⟨hu_pos, hv_pos, hper, hnotfix⟩,
    hnotI⟩

end

end RemarkFourOutsideInvariantSet

section TwoPeriodicDLRMeasures

public section

/-- Alternating boundary-law parameter pair along depth `n`: `(u, v)` at even depth and `F(u, v)`
at odd depth. -/
noncomputable def altBoundaryPair (θ θ₁ : ℝ) (x : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  if n % 2 = 0 then x else treeRecursionMap θ θ₁ x

theorem altBoundaryPair_def (θ θ₁ : ℝ) (x : ℝ × ℝ) (n : ℕ) :
    altBoundaryPair θ θ₁ x n = if n % 2 = 0 then x else treeRecursionMap θ θ₁ x := by
  rw [altBoundaryPair]

@[simp] theorem altBoundaryPair_zero (θ θ₁ : ℝ) (x : ℝ × ℝ) :
    altBoundaryPair θ θ₁ x 0 = x := by
  simp [altBoundaryPair_def]

@[simp] theorem altBoundaryPair_one (θ θ₁ : ℝ) (x : ℝ × ℝ) :
    altBoundaryPair θ θ₁ x 1 = treeRecursionMap θ θ₁ x := by
  simp [altBoundaryPair_def]

theorem altBoundaryPair_pos {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) {x : ℝ × ℝ}
    (hx₁ : 0 < x.1) (hx₂ : 0 < x.2) (n : ℕ) :
    0 < (altBoundaryPair θ θ₁ x n).1 ∧ 0 < (altBoundaryPair θ θ₁ x n).2 := by
  rw [altBoundaryPair_def]
  split_ifs
  · exact ⟨hx₁, hx₂⟩
  · exact treeRecursionMap_pos hθ hθ₁ hx₁ hx₂

theorem treeRecursionMap_altBoundaryPair_succ {θ θ₁ : ℝ} {x : ℝ × ℝ}
    (hper : Function.IsPeriodicPt (treeRecursionMap θ θ₁) 2 x) (n : ℕ) :
    treeRecursionMap θ θ₁ (altBoundaryPair θ θ₁ x (n + 1)) = altBoundaryPair θ θ₁ x n := by
  change (treeRecursionMap θ θ₁)^[2] x = x at hper
  rw [Function.iterate_succ_apply', Function.iterate_one] at hper
  rw [altBoundaryPair_def, altBoundaryPair_def]
  by_cases hn : n % 2 = 0
  · have hns : (n + 1) % 2 ≠ 0 := by omega
    simp [hn, hns, hper]
  · have hns : (n + 1) % 2 = 0 := by omega
    simp [hn, hns]

/-- Alternating boundary weights `(1, (altBoundaryPair θ θ₁ x n).1, (altBoundaryPair θ θ₁ x n).2)`
at sphere `W_n`. -/
noncomputable def altBoundaryLawWeights (θ θ₁ : ℝ) (x : ℝ × ℝ) (n : ℕ) : SOSState → ℝ :=
  boundaryLawWeights (altBoundaryPair θ θ₁ x n).1 (altBoundaryPair θ θ₁ x n).2

theorem altBoundaryLawWeights_def (θ θ₁ : ℝ) (x : ℝ × ℝ) (n : ℕ) :
    altBoundaryLawWeights θ θ₁ x n =
      boundaryLawWeights (altBoundaryPair θ θ₁ x n).1 (altBoundaryPair θ θ₁ x n).2 := by
  rw [altBoundaryLawWeights]

theorem altBoundaryLawWeights_pos {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁) {x : ℝ × ℝ}
    (hx₁ : 0 < x.1) (hx₂ : 0 < x.2) (n : ℕ) (i : SOSState) :
    0 < altBoundaryLawWeights θ θ₁ x n i := by
  have hp := altBoundaryPair_pos hθ hθ₁ hx₁ hx₂ n
  rw [altBoundaryLawWeights_def]
  exact boundaryLawWeights_pos hp.1 hp.2 i

/-- Finite-volume Gibbs probability mass function on `V_n` induced by the two-periodic alternating
boundary law at `(θ, θ₁)` seeded by `x`. -/
noncomputable def altBoundaryLawGibbsPMF (θ θ₁ : ℝ) (x : ℝ × ℝ) (n : ℕ)
    (σ : ball 2 n → SOSState) : ℝ :=
  boundaryLawGibbsPMF θ θ₁ (altBoundaryPair θ θ₁ x n).1 (altBoundaryPair θ θ₁ x n).2 n σ

theorem altBoundaryLawGibbsPMF_def (θ θ₁ : ℝ) (x : ℝ × ℝ) (n : ℕ) (σ : ball 2 n → SOSState) :
    altBoundaryLawGibbsPMF θ θ₁ x n σ =
      boundaryLawGibbsPMF θ θ₁ (altBoundaryPair θ θ₁ x n).1 (altBoundaryPair θ θ₁ x n).2 n σ := by
  rw [altBoundaryLawGibbsPMF]

/-- One-step projective marginal consistency for two-periodic alternating boundary laws. -/
theorem marginal_altBoundaryLawGibbsPMF_succ {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    {x : ℝ × ℝ} (hx₁ : 0 < x.1) (hx₂ : 0 < x.2)
    (hper : Function.IsPeriodicPt (treeRecursionMap θ θ₁) 2 x) (n : ℕ) (σ₀ : ball 2 n → SOSState) :
    (∑ σ : ball 2 (n + 1) → SOSState with restrictBallCfg σ = σ₀,
      altBoundaryLawGibbsPMF θ θ₁ x (n + 1) σ) =
      altBoundaryLawGibbsPMF θ θ₁ x n σ₀ := by
  have hp := altBoundaryPair_pos hθ hθ₁ hx₁ hx₂ (n + 1)
  have hmap := treeRecursionMap_altBoundaryPair_succ hper n
  rw [← Prod.eta (altBoundaryPair θ θ₁ x (n + 1)), ← Prod.eta (altBoundaryPair θ θ₁ x n)] at hmap
  simpa only [altBoundaryLawGibbsPMF_def] using
    marginal_boundaryLawGibbsPMF_succ_of_map hθ hθ₁ hp.1 hp.2 hmap n σ₀

/-- Multi-step projective marginal consistency for two-periodic alternating boundary laws across all
`m ≤ n`. -/
theorem marginal_altBoundaryLawGibbsPMF_le {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    {x : ℝ × ℝ} (hx₁ : 0 < x.1) (hx₂ : 0 < x.2)
    (hper : Function.IsPeriodicPt (treeRecursionMap θ θ₁) 2 x)
    {m n : ℕ} (hmn : m ≤ n) (τ : ball 2 m → SOSState) :
    (∑ σ : ball 2 n → SOSState with restrictBallCfgLe hmn σ = τ,
      altBoundaryLawGibbsPMF θ θ₁ x n σ) =
      altBoundaryLawGibbsPMF θ θ₁ x m τ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero =>
    have huniv :
        (Finset.univ.filter fun σ : ball 2 (m + 0) → SOSState ↦
          restrictBallCfgLe hmn σ = τ) = {τ} := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h ↦ funext fun ⟨z, hz⟩ ↦ congrFun h ⟨z, hz⟩,
        fun h ↦ funext fun ⟨z, hz⟩ ↦ congrFun h ⟨z, hz⟩⟩
    rw [huniv, Finset.sum_singleton]
    rfl
  | succ k ih =>
    have hmnk : m ≤ m + k := Nat.le_add_right m k
    have hsplit :
        (∑ σ : ball 2 (m + (k + 1)) → SOSState with restrictBallCfgLe hmn σ = τ,
            altBoundaryLawGibbsPMF θ θ₁ x (m + (k + 1)) σ) =
          ∑ ρ : ball 2 (m + k) → SOSState with restrictBallCfgLe hmnk ρ = τ,
            ∑ σ : ball 2 (m + k + 1) → SOSState with restrictBallCfg σ = ρ,
              altBoundaryLawGibbsPMF θ θ₁ x (m + k + 1) σ := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext σ
        simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        constructor
        · intro h
          refine ⟨restrictBallCfg σ, ?_, rfl⟩
          funext z
          exact congrFun h z
        · rintro ⟨ρ, hρ, rfl⟩
          funext z
          exact congrFun hρ z
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h₁ h₂
        simp only [mem_filter, mem_univ, true_and] at h₁ h₂
        exact hab (h₁.symm.trans h₂)
    rw [hsplit]
    simp_rw [marginal_altBoundaryLawGibbsPMF_succ hθ hθ₁ hx₁ hx₂ hper (m + k)]
    exact ih hmnk

/-- Finite-volume approximating probability measure for a two-periodic alternating boundary law. -/
noncomputable def altBoundaryLawApproxMeasure {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (x : ℝ × ℝ) (hx₁ : 0 < x.1) (hx₂ : 0 < x.2) (n : ℕ) :
    ProbabilityMeasure (BinaryTreeVertex → SOSState) :=
  weightsApproxMeasure θ θ₁ (altBoundaryLawWeights θ θ₁ x n)
    (altBoundaryLawWeights_pos hθ hθ₁ hx₁ hx₂ n) n

/-- Infinite-volume DLR Gibbs measure existence for any positive two-periodic orbit `x` of
`treeRecursionMap θ θ₁`: produces a `ProbabilityMeasure` satisfying `IsVolDLRCompatible` with exact
alternating ball-cylinder marginals `altBoundaryLawGibbsPMF θ θ₁ x m` and root spin-probability
ratios `x = (u, v)`. -/
theorem exists_altBoundaryLawInfiniteGibbsMeasure {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    {x : ℝ × ℝ} (hx₁ : 0 < x.1) (hx₂ : 0 < x.2)
    (hper : Function.IsPeriodicPt (treeRecursionMap θ θ₁) 2 x) :
    ∃ μ : ProbabilityMeasure (BinaryTreeVertex → SOSState),
      IsVolDLRCompatible (sosVolKernel 1 (Real.log θ) (Real.log θ₁))
        (μ : Measure (BinaryTreeVertex → SOSState)) ∧
      (∀ (m : ℕ) (τ : ball 2 m → SOSState),
        (μ : Measure (BinaryTreeVertex → SOSState)).real (ballCylinder m τ) =
          altBoundaryLawGibbsPMF θ θ₁ x m τ) ∧
      ((μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 1) /
          (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = x.1) ∧
      ((μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 2) /
          (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) = x.2) := by
  let μs := altBoundaryLawApproxMeasure hθ hθ₁ x hx₁ hx₂
  have hcompat :
      ∀ Γ : Finset BinaryTreeVertex, ∀ᶠ n in atTop, ∀ (f : C(BinaryTreeVertex → SOSState, ℝ)),
        ∫ ξ, f ξ ∂(μs n : Measure (BinaryTreeVertex → SOSState)) =
          ∫ ξ, (∫ ξ', f (spliceConfig Γ ξ' ξ)
              ∂(sosVolKernel 1 (Real.log θ) (Real.log θ₁) Γ ξ))
            ∂(μs n : Measure (BinaryTreeVertex → SOSState)) := by
    intro Γ
    obtain ⟨N, hΓN⟩ := exists_subset_ball (k := 2) Γ
    refine eventually_atTop.mpr ⟨N + 1, fun n hn f ↦ ?_⟩
    exact weightsApproxMeasure_dlr_of_subset (altBoundaryLawWeights_pos hθ hθ₁ hx₁ hx₂ n) hΓN hn f
  obtain ⟨μ, hclus, hDLR⟩ :=
    exists_isVolDLRCompatible_and_mapClusterPt
      (isFellerVolKernel_sosVolKernel 1 (Real.log θ) (Real.log θ₁)) μs hcompat
  have hcyl :
      ∀ (m : ℕ) (τ : ball 2 m → SOSState),
        (μ : Measure (BinaryTreeVertex → SOSState)).real (ballCylinder m τ) =
          altBoundaryLawGibbsPMF θ θ₁ x m τ := by
    intro m τ
    have hcl := isClopen_ballCylinder m τ
    have hev :
        ∀ᶠ n in atTop,
          (μs n : Measure (BinaryTreeVertex → SOSState)).real (ballCylinder m τ) =
            altBoundaryLawGibbsPMF θ θ₁ x m τ := by
      refine eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩
      dsimp only [μs, altBoundaryLawApproxMeasure]
      rw [measureReal_ballCylinder_weightsApproxMeasure
        (altBoundaryLawWeights_pos hθ hθ₁ hx₁ hx₂ n) hn τ]
      simpa only [altBoundaryLawGibbsPMF_def, boundaryLawGibbsPMF_eq_weightsGibbsPMF,
        altBoundaryLawWeights_def] using
        marginal_altBoundaryLawGibbsPMF_le hθ hθ₁ hx₁ hx₂ hper hn τ
    exact le_antisymm
      (clusterPt_measureReal_le_of_isClopen hclus hcl (hev.mono fun _ h ↦ h.le))
      (le_clusterPt_measureReal_of_isClopen hclus hcl (hev.mono fun _ h ↦ h.ge))
  have hroot :
      ∀ i : SOSState,
        (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent i) =
          boundaryLawWeights x.1 x.2 i / (1 + x.1 + x.2) := by
    intro i
    have hri : rootSpin (fun _ : ball 2 0 ↦ i) = i := rfl
    rw [rootSpinEvent_eq_ballCylinder, hcyl 0 (fun _ ↦ i), altBoundaryLawGibbsPMF_def,
      altBoundaryPair_zero, boundaryLawGibbsPMF_def, subtreeWeight_zero,
      totalBallPartitionFunction_eq_sum_rootPartitionFunction, hri]
    simp [rootPartitionFunction_zero, boundaryLawWeights_zero,
      boundaryLawWeights_one, boundaryLawWeights_two, add_assoc]
  have hden_ne : (1 + x.1 + x.2) ≠ 0 := by positivity
  have h0 : (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 0) =
      1 / (1 + x.1 + x.2) := by
    simpa [boundaryLawWeights_zero] using hroot 0
  have h1 : (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 1) =
      x.1 / (1 + x.1 + x.2) := by
    simpa [boundaryLawWeights_one] using hroot 1
  have h2 : (μ : Measure (BinaryTreeVertex → SOSState)).real (rootSpinEvent 2) =
      x.2 / (1 + x.1 + x.2) := by
    simpa [boundaryLawWeights_two] using hroot 2
  refine ⟨μ, hDLR, hcyl, ?_, ?_⟩
  · rw [h1, h0]
    field_simp [hden_ne]
  · rw [h2, h0]
    field_simp [hden_ne]

/-- **Remark 4, infinite-volume DLR Gibbs-measure witness**: at `(θ, θ₁) = (3, 1)`,
there exist a genuine antiferromagnetic orbit `{x, F x}` outside `I` and two distinct
infinite-volume DLR Gibbs probability measures `μ₀ ≠ μ₁` with alternating ball marginals
`altBoundaryLawGibbsPMF 3 1 x m` and `altBoundaryLawGibbsPMF 3 1 (F x) m`. -/
theorem exists_two_periodic_dlr_gibbs_outside_invariantSet :
    ∃ (x : ℝ × ℝ) (μ₀ μ₁ : ProbabilityMeasure (BinaryTreeVertex → SOSState)),
      IsAntiferromagneticPhase 3 1 x ∧ x ∉ invariantSet ∧
      IsVolDLRCompatible (sosVolKernel 1 (Real.log 3) (Real.log 1))
        (μ₀ : Measure (BinaryTreeVertex → SOSState)) ∧
      IsVolDLRCompatible (sosVolKernel 1 (Real.log 3) (Real.log 1))
        (μ₁ : Measure (BinaryTreeVertex → SOSState)) ∧
      (∀ (m : ℕ) (τ : ball 2 m → SOSState),
        (μ₀ : Measure (BinaryTreeVertex → SOSState)).real (ballCylinder m τ) =
          altBoundaryLawGibbsPMF 3 1 x m τ) ∧
      (∀ (m : ℕ) (τ : ball 2 m → SOSState),
        (μ₁ : Measure (BinaryTreeVertex → SOSState)).real (ballCylinder m τ) =
          altBoundaryLawGibbsPMF 3 1 (treeRecursionMap 3 1 x) m τ) ∧
      μ₀ ≠ μ₁ := by
  obtain ⟨x, hanti, hnotI⟩ := exists_antiferromagneticPhase_outside_invariantSet
  obtain ⟨hx₁, hx₂, hper, hnotfix⟩ := (isAntiferromagneticPhase_iff 3 1 x).mp hanti
  have hFx_pos := treeRecursionMap_pos (by norm_num : (0 : ℝ) < 3) zero_lt_one hx₁ hx₂
  have hper_Fx :
      Function.IsPeriodicPt (treeRecursionMap 3 1) 2 (treeRecursionMap 3 1 x) := by
    change (treeRecursionMap 3 1)^[2] (treeRecursionMap 3 1 x) = treeRecursionMap 3 1 x
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    have hp : (treeRecursionMap 3 1)^[2] x = x := hper
    rw [hp]
  obtain ⟨μ₀, hDLR₀, hcyl₀, hu₀, hv₀⟩ :=
    exists_altBoundaryLawInfiniteGibbsMeasure (by norm_num : (0 : ℝ) < 3) zero_lt_one hx₁ hx₂ hper
  obtain ⟨μ₁, hDLR₁, hcyl₁, hu₁, hv₁⟩ :=
    exists_altBoundaryLawInfiniteGibbsMeasure (by norm_num : (0 : ℝ) < 3) zero_lt_one
      hFx_pos.1 hFx_pos.2 hper_Fx
  have hne : μ₀ ≠ μ₁ := boundaryLawInfiniteGibbs_ne_of_ne hu₀ hv₀ hu₁ hv₁ (fun h ↦ hnotfix h.symm)
  exact ⟨x, μ₀, μ₁, hanti, hnotI, hDLR₀, hDLR₁, hcyl₀, hcyl₁, hne⟩

/-- **Theorem 2, DLR boundary-law collapse on `I`**: when `B(θ; θ₁) ≥ 0`, every
two-periodic point `x ∈ I ∩ (0, ∞)²` of `treeRecursionMap θ θ₁` is actually a fixed point, so its
alternating finite-volume Gibbs marginals `altBoundaryLawGibbsPMF θ θ₁ x m` and infinite-volume
ball-cylinder marginals collapse to translation-invariant `boundaryLawGibbsPMF θ θ₁ x.1 x.2 m`. -/
theorem altBoundaryLaw_collapse_on_invariantSet_of_B_nonneg {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    (hB : 0 ≤ antiPolyB θ θ₁) {x : ℝ × ℝ} (hxI : x ∈ invariantSet) (hx₁ : 0 < x.1)
    (hper : Function.IsPeriodicPt (treeRecursionMap θ θ₁) 2 x) :
    Function.IsFixedPt (treeRecursionMap θ θ₁) x ∧
      (∀ (m : ℕ) (τ : ball 2 m → SOSState),
        altBoundaryLawGibbsPMF θ θ₁ x m τ = boundaryLawGibbsPMF θ θ₁ x.1 x.2 m τ) := by
  have hx₂ : 0 < x.2 := by
    rw [mem_invariantSet_iff] at hxI
    linarith
  have hfix : Function.IsFixedPt (treeRecursionMap θ θ₁) x := by
    by_contra hnotfix
    exact no_antiferromagnetic_phase_on_invariantSet_of_B_nonneg hθ hθ₁ hB x hxI
      ((isAntiferromagneticPhase_iff θ θ₁ x).mpr ⟨hx₁, hx₂, hper, hnotfix⟩)
  refine ⟨hfix, fun m τ ↦ ?_⟩
  rw [altBoundaryLawGibbsPMF_def, altBoundaryPair_def]
  have hfix_eq : treeRecursionMap θ θ₁ x = x := hfix
  split_ifs <;> simp [hfix_eq]

/-- **Conjecture 1, unconditional DLR boundary-law collapse on `I`**: for all `θ > 0` and
`θ₁ > 0`, every two-periodic point `x ∈ I ∩ (0, ∞)²` of `treeRecursionMap θ θ₁` is a fixed point,
so all two-periodic alternating boundary-law Gibbs marginals `altBoundaryLawGibbsPMF θ θ₁ x m`
collapse identically to translation-invariant `boundaryLawGibbsPMF θ θ₁ x.1 x.2 m`. -/
theorem altBoundaryLaw_collapse_on_invariantSet {θ θ₁ : ℝ} (hθ : 0 < θ) (hθ₁ : 0 < θ₁)
    {x : ℝ × ℝ} (hxI : x ∈ invariantSet) (hx₁ : 0 < x.1)
    (hper : Function.IsPeriodicPt (treeRecursionMap θ θ₁) 2 x) :
    Function.IsFixedPt (treeRecursionMap θ θ₁) x ∧
      (∀ (m : ℕ) (τ : ball 2 m → SOSState),
        altBoundaryLawGibbsPMF θ θ₁ x m τ = boundaryLawGibbsPMF θ θ₁ x.1 x.2 m τ) := by
  have hx₂ : 0 < x.2 := by
    rw [mem_invariantSet_iff] at hxI
    linarith
  have hfix : Function.IsFixedPt (treeRecursionMap θ θ₁) x := by
    by_contra hnotfix
    exact no_antiferromagnetic_phase_on_invariantSet hθ hθ₁ x hxI
      ((isAntiferromagneticPhase_iff θ θ₁ x).mpr ⟨hx₁, hx₂, hper, hnotfix⟩)
  refine ⟨hfix, fun m τ ↦ ?_⟩
  rw [altBoundaryLawGibbsPMF_def, altBoundaryPair_def]
  have hfix_eq : treeRecursionMap θ θ₁ x = x := hfix
  split_ifs <;> simp [hfix_eq]

end

end TwoPeriodicDLRMeasures

end Papers.arxiv_2307_02235
