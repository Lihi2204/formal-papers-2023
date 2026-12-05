module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinten A. Graham, Frederic Marazzato,
   Peter R. Wolenski, "A Bisection Method to Solve The Elvis Problem With Convex Bounded
   Velocity Sets", arXiv:2303.08281v1, https://arxiv.org/abs/2303.08281v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08281.Problem
public import TauCeti.Analysis.Convex.Subdifferential

import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Compiled-Source Discrepancies for the Elvis Bisection Algorithm

Formal verification of two compiled-source discrepancies in Section 3 (`Algorithm.tex:227, 245–246,
258–264`) of Graham–Marazzato–Wolenski (*A bisection method to solve the Elvis problem with convex
bounded velocity sets*, `arXiv:2303.08281`), together with their repaired counterparts:

1. **Swapped bisection bracket updates in Step 4(b)/(c)** (`Algorithm.tex:245–246`):
   - `paperStep4b` keeps the left subinterval `[l, y]` while updating the probe to `(r + y) / 2`,
     and `paperStep4c` keeps `[y, r]` while updating the probe to `(l + y) / 2`.
   - `counterexample_paperStep4b_ejects_iterate_and_minimizer` and
     `counterexample_paperStep4c_ejects_iterate_and_minimizer` exhibit genuine admissible
     velocity sets (`isotropicBall 1`) and exact subgradients where both the new iterate `y'` and
     the unique minimizer `y* = 0` fall strictly outside the updated bracket `[l', r']`.
   - `repairedStep_preserves_bracket` proves bracket preservation for the corrected updates
     `repairedStep4b` and `repairedStep4c`.

2. **Initial bracket `[Π_Σ(x₀), Π_Σ(x₁)]` need not contain a minimizer**
   (`Algorithm.tex:227, 258–264`):
   - Using the admissible sheared ellipse `shearedEllipse`, `F₁ = isotropicBall 1`,
     `x₀ = !₂[-1, -1] ∈ lowerHalfPlane`, and `x₁ = !₂[1, 1] ∈ upperHalfPlane` (with
     `x₀ 0 < x₁ 0`), `counterexample_initial_bracket_misses_minimizer` shows that the unique
     solution is `!₂[2, 0]`, lying strictly outside `[x₀ 0, x₁ 0] = [-1, 1]`.
   - `repaired_initial_bracket_exists` proves that for arbitrary `F₀, F₁ ∈ C₀` and endpoints
     `x₀, x₁`, coercivity yields an explicit bounded interval `[L, R]` (`L < R`) containing the
     first coordinate of every solution.

## Main declarations

- `Papers.arxiv_2303_08281.paperStep4b`, `Papers.arxiv_2303_08281.paperStep4c`,
  `Papers.arxiv_2303_08281.repairedStep4b`, `Papers.arxiv_2303_08281.repairedStep4c`.
- `Papers.arxiv_2303_08281.mem_subdifferential_elvisCost_xAxis_of_subgradients`,
  `Papers.arxiv_2303_08281.counterexample_paperStep4b_ejects_iterate_and_minimizer`,
  `Papers.arxiv_2303_08281.counterexample_paperStep4c_ejects_iterate_and_minimizer`,
  `Papers.arxiv_2303_08281.repairedStep_preserves_bracket`.
- `Papers.arxiv_2303_08281.shearedEllipse`,
  `Papers.arxiv_2303_08281.isAdmissibleDynamics_shearedEllipse`,
  `Papers.arxiv_2303_08281.gauge_shearedEllipse`,
  `Papers.arxiv_2303_08281.sheared_cost_eq`,
  `Papers.arxiv_2303_08281.counterexample_initial_bracket_misses_minimizer`,
  `Papers.arxiv_2303_08281.repaired_initial_bracket_exists`.

## Source correspondence

- `Algorithm.tex:245–246`: `paperStep4b`, `paperStep4c`,
  `counterexample_paperStep4b_ejects_iterate_and_minimizer`,
  `counterexample_paperStep4c_ejects_iterate_and_minimizer`, `repairedStep_preserves_bracket`.
- `Algorithm.tex:227, 258–264`: `shearedEllipse`, `isAdmissibleDynamics_shearedEllipse`,
  `gauge_shearedEllipse`, `sheared_cost_eq`, `counterexample_initial_bracket_misses_minimizer`,
  `repaired_initial_bracket_exists`.

## Formalization notes

Both items above are formalized here with genuine `IsAdmissibleDynamics` counterexamples and
proved repairs.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology RealInnerProductSpace

namespace Papers.arxiv_2303_08281

/-! ### Private Euclidean plane helpers -/

private lemma norm_toLp_two (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanPlane)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma inner_toLp_two (a b c d : ℝ) :
    inner ℝ (!₂[a, b] : EuclideanPlane) !₂[c, d] = a * c + b * d := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma sub_xAxis_eq_smul (y t : ℝ) :
    (!₂[t, 0] : EuclideanPlane) - !₂[y, 0] = (t - y) • (!₂[1, 0] : EuclideanPlane) := by
  ext i
  fin_cases i <;> simp

private lemma subgradient_toDual_isotropicBall_one {w : EuclideanPlane} (hw : ‖w‖ = 1)
    {v : EuclideanPlane} (hv : inner ℝ w v = ‖v‖) :
    InnerProductSpace.toDual ℝ EuclideanPlane w ∈
      TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
        (fun z ↦ (gauge (isotropicBall 1) z : EReal)) v := by
  rw [VariationalAnalysis.mem_subdifferential_gauge_iff
    (isAdmissibleDynamics_isotropicBall zero_lt_one)]
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · rw [mem_isotropicBall_iff] at hu
    change inner ℝ w u ≤ 1
    calc inner ℝ w u ≤ ‖w‖ * ‖u‖ := real_inner_le_norm w u
      _ ≤ 1 * 1 := mul_le_mul hw.le hu (norm_nonneg u) zero_le_one
      _ = 1 := one_mul 1
  · change inner ℝ w v = gauge (isotropicBall 1) v
    rw [hv, isotropicBall_def, VariationalAnalysis.gauge_closedBall_one]

/-! ### Erratum 1: Swapped bisection bracket updates -/

/-- Literal bisection update when `δ < -ε`, returning `(l', r', y') = (l, y, (r + y) / 2)`. -/
noncomputable def paperStep4b (l r y : ℝ) : ℝ × ℝ × ℝ := (l, y, (r + y) / 2)

/-- Definitional unfolding of `paperStep4b`. -/
theorem paperStep4b_def (l r y : ℝ) : paperStep4b l r y = (l, y, (r + y) / 2) := rfl

/-- Evaluation lemma for `paperStep4b`. -/
@[simp, grind =]
theorem paperStep4b_apply (l r y : ℝ) : paperStep4b l r y = (l, y, (r + y) / 2) := rfl

/-- Literal bisection update when `δ > ε`, returning `(l', r', y') = (y, r, (l + y) / 2)`. -/
noncomputable def paperStep4c (l r y : ℝ) : ℝ × ℝ × ℝ := (y, r, (l + y) / 2)

/-- Definitional unfolding of `paperStep4c`. -/
theorem paperStep4c_def (l r y : ℝ) : paperStep4c l r y = (y, r, (l + y) / 2) := rfl

/-- Evaluation lemma for `paperStep4c`. -/
@[simp, grind =]
theorem paperStep4c_apply (l r y : ℝ) : paperStep4c l r y = (y, r, (l + y) / 2) := rfl

/-- Repaired bisection update when `δ < -ε`, returning `(l', r', y') = (y, r, (y + r) / 2)`. -/
noncomputable def repairedStep4b (_l r y : ℝ) : ℝ × ℝ × ℝ := (y, r, (y + r) / 2)

/-- Definitional unfolding of `repairedStep4b`. -/
theorem repairedStep4b_def (l r y : ℝ) : repairedStep4b l r y = (y, r, (y + r) / 2) := rfl

/-- Evaluation lemma for `repairedStep4b`. -/
@[simp, grind =]
theorem repairedStep4b_apply (l r y : ℝ) : repairedStep4b l r y = (y, r, (y + r) / 2) := rfl

/-- Repaired bisection update when `δ > ε`, returning `(l', r', y') = (l, y, (l + y) / 2)`. -/
noncomputable def repairedStep4c (l _r y : ℝ) : ℝ × ℝ × ℝ := (l, y, (l + y) / 2)

/-- Definitional unfolding of `repairedStep4c`. -/
theorem repairedStep4c_def (l r y : ℝ) : repairedStep4c l r y = (l, y, (l + y) / 2) := rfl

/-- Evaluation lemma for `repairedStep4c`. -/
@[simp, grind =]
theorem repairedStep4c_apply (l r y : ℝ) : repairedStep4c l r y = (l, y, (l + y) / 2) := rfl

/-- Dual subgradients `ζ₀ ∈ ∂γ_{F₀}(!₂[y, 0] - x₀)` and `-ζ₁ ∈ ∂γ_{F₁}(x₁ - !₂[y, 0])` induce a
1D subgradient `δ = (ζ₀ + ζ₁) !₂[1, 0]` of the reduced objective
`t ↦ elvisCost F₀ F₁ x₀ x₁ !₂[t, 0]` at `y`. -/
theorem mem_subdifferential_elvisCost_xAxis_of_subgradients
    {F₀ F₁ : Set EuclideanPlane} {x₀ x₁ : EuclideanPlane} {y : ℝ}
    {ζ₀ ζ₁ : StrongDual ℝ EuclideanPlane}
    (hζ₀ : ζ₀ ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
      (fun z ↦ (gauge F₀ z : EReal)) (!₂[y, 0] - x₀))
    (hζ₁ : -ζ₁ ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
      (fun z ↦ (gauge F₁ z : EReal)) (x₁ - !₂[y, 0])) :
    (ζ₀ + ζ₁) !₂[1, 0] ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
      (fun t : ℝ ↦ (elvisCost F₀ F₁ x₀ x₁ !₂[t, 0] : EReal)) y := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hζ₀ hζ₁ ⊢
  intro t
  have h0 := hζ₀ (!₂[t, 0] - x₀)
  have h1 := hζ₁ (x₁ - !₂[t, 0])
  have hdiff0 : (!₂[t, 0] - x₀) - (!₂[y, 0] - x₀) = (t - y) • (!₂[1, 0] : EuclideanPlane) := by
    rw [sub_sub_sub_cancel_right, sub_xAxis_eq_smul]
  have hdiff1 : (x₁ - !₂[t, 0]) - (x₁ - !₂[y, 0]) =
      -((t - y) • (!₂[1, 0] : EuclideanPlane)) := by
    rw [sub_sub_sub_cancel_left, ← neg_sub (!₂[t, 0]) (!₂[y, 0]), sub_xAxis_eq_smul]
  simp only [LinearMap.flip_apply, topDualPairing_apply] at h0 h1
  rw [hdiff0, map_smul, smul_eq_mul] at h0
  rw [hdiff1, map_neg, neg_apply, neg_neg, map_smul, smul_eq_mul] at h1
  change elvisCost F₀ F₁ x₀ x₁ !₂[y, 0] + (t - y) * (ζ₀ + ζ₁) !₂[1, 0] ≤
    elvisCost F₀ F₁ x₀ x₁ !₂[t, 0]
  rw [elvisCost_def, elvisCost_def, FunLike.coe_add, Pi.add_apply, mul_add]
  linarith

/-- Closed-form 1D objective for the symmetric isotropic test problem with
`F₀ = F₁ = isotropicBall 1`, `x₀ = !₂[0, -1]`, and `x₁ = !₂[0, 1]`. -/
theorem symmIsotropicCost_eq (t : ℝ) :
    elvisCost (isotropicBall 1) (isotropicBall 1) !₂[0, -1] !₂[0, 1] !₂[t, 0] =
      2 * Real.sqrt (t ^ 2 + 1) := by
  rw [elvisCost_def, isotropicBall_def, VariationalAnalysis.gauge_closedBall_one,
    VariationalAnalysis.gauge_closedBall_one]
  have hv0 : (!₂[t, 0] : EuclideanPlane) - !₂[0, -1] = !₂[t, 1] := by
    ext i; fin_cases i <;> simp
  have hv1 : (!₂[0, 1] : EuclideanPlane) - !₂[t, 0] = !₂[-t, 1] := by
    ext i; fin_cases i <;> simp
  rw [hv0, hv1, norm_toLp_two, norm_toLp_two]
  ring_nf

/-- The unique solution to the symmetric isotropic test problem `F₀ = F₁ = isotropicBall 1`,
`x₀ = !₂[0, -1]`, `x₁ = !₂[0, 1]` on `xAxisInterface` is `y* = !₂[0, 0]`. -/
theorem symmIsotropic_isElvisSolution_iff (y : EuclideanPlane) :
    IsElvisSolution (isotropicBall 1) (isotropicBall 1) xAxisInterface !₂[0, -1] !₂[0, 1] y ↔
      y = !₂[0, 0] := by
  have hy_eq : ∀ z : EuclideanPlane, z ∈ xAxisInterface → z = !₂[z 0, 0] := fun z hz ↦ by
    ext i
    fin_cases i
    · rfl
    · simpa using hz
  have hcost_ge (t : ℝ) : 2 ≤ 2 * Real.sqrt (t ^ 2 + 1) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (t ^ 2 + 1) :=
      Real.one_le_sqrt.2 (by linarith [sq_nonneg t])
    linarith
  rw [isElvisSolution_iff]
  constructor
  · rintro ⟨hyI, hmin⟩
    have h0mem : (!₂[0, 0] : EuclideanPlane) ∈ xAxisInterface := rfl
    have hyvec := hy_eq y hyI
    have hle : elvisCost (isotropicBall 1) (isotropicBall 1) !₂[0, -1] !₂[0, 1] !₂[y 0, 0] ≤
        elvisCost (isotropicBall 1) (isotropicBall 1) !₂[0, -1] !₂[0, 1] !₂[0, 0] := by
      simpa [← hyvec] using hmin h0mem
    rw [symmIsotropicCost_eq (y 0), symmIsotropicCost_eq 0] at hle
    norm_num at hle
    rw [hyvec, hle]
  · intro hy
    subst hy
    refine ⟨rfl, fun z hz ↦ ?_⟩
    change elvisCost (isotropicBall 1) (isotropicBall 1) !₂[0, -1] !₂[0, 1] !₂[0, 0] ≤
      elvisCost (isotropicBall 1) (isotropicBall 1) !₂[0, -1] !₂[0, 1] z
    rw [hy_eq z hz, symmIsotropicCost_eq 0, symmIsotropicCost_eq (z 0)]
    simpa using hcost_ge (z 0)

/-- Exact subgradient `ζ₀` at `y = -1` for the symmetric isotropic test problem. -/
noncomputable def zeta0CaseB : StrongDual ℝ EuclideanPlane :=
  InnerProductSpace.toDual ℝ EuclideanPlane !₂[-(1 / Real.sqrt 2), 1 / Real.sqrt 2]

/-- Definitional unfolding of `zeta0CaseB`. -/
theorem zeta0CaseB_def :
    zeta0CaseB =
      InnerProductSpace.toDual ℝ EuclideanPlane !₂[-(1 / Real.sqrt 2), 1 / Real.sqrt 2] := rfl

/-- Exact subgradient `ζ₁` at `y = -1` for the symmetric isotropic test problem. -/
noncomputable def zeta1CaseB : StrongDual ℝ EuclideanPlane :=
  InnerProductSpace.toDual ℝ EuclideanPlane !₂[-(1 / Real.sqrt 2), -(1 / Real.sqrt 2)]

/-- Definitional unfolding of `zeta1CaseB`. -/
theorem zeta1CaseB_def :
    zeta1CaseB =
      InnerProductSpace.toDual ℝ EuclideanPlane !₂[-(1 / Real.sqrt 2), -(1 / Real.sqrt 2)] := rfl

/-- Exact subgradient `ζ₀` at `y = 1` for the symmetric isotropic test problem. -/
noncomputable def zeta0CaseC : StrongDual ℝ EuclideanPlane :=
  InnerProductSpace.toDual ℝ EuclideanPlane !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2]

/-- Definitional unfolding of `zeta0CaseC`. -/
theorem zeta0CaseC_def :
    zeta0CaseC =
      InnerProductSpace.toDual ℝ EuclideanPlane !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2] := rfl

/-- Exact subgradient `ζ₁` at `y = 1` for the symmetric isotropic test problem. -/
noncomputable def zeta1CaseC : StrongDual ℝ EuclideanPlane :=
  InnerProductSpace.toDual ℝ EuclideanPlane !₂[1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

/-- Definitional unfolding of `zeta1CaseC`. -/
theorem zeta1CaseC_def :
    zeta1CaseC =
      InnerProductSpace.toDual ℝ EuclideanPlane !₂[1 / Real.sqrt 2, -(1 / Real.sqrt 2)] := rfl

private lemma norm_unit_diag (s₀ s₁ : ℝ) (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) :
    ‖(!₂[s₀ / Real.sqrt 2, s₁ / Real.sqrt 2] : EuclideanPlane)‖ = 1 := by
  rw [norm_toLp_two, div_pow, div_pow, hs₀, hs₁, Real.sq_sqrt zero_le_two]
  norm_num

/-- Counterexample showing that `paperStep4b` (`δ < -ε`) ejects both the next probe `y'` and the
unique minimizer `y* = 0` from the updated bracket `[l', r']`: for `F₀ = F₁ = isotropicBall 1`,
`x₀ = !₂[0, -1]`, `x₁ = !₂[0, 1]`, `[l, r] = [-3, 1]`, `y = -1`, `ε = 1 / 10`, the exact
subgradients `zeta0CaseB, zeta1CaseB` give `δ = -√2 < -1 / 10`, while
`paperStep4b (-3) 1 (-1) = (-3, -1, 0)` puts both `y' = 0` and `y* = 0` outside `[-3, -1]`. -/
theorem counterexample_paperStep4b_ejects_iterate_and_minimizer :
    let F₀ := isotropicBall 1
    let F₁ := isotropicBall 1
    let x₀ : EuclideanPlane := !₂[0, -1]
    let x₁ : EuclideanPlane := !₂[0, 1]
    let yVec : EuclideanPlane := !₂[-1, 0]
    let res := paperStep4b (-3) 1 (-1)
    VariationalAnalysis.IsAdmissibleDynamics F₀ ∧
    VariationalAnalysis.IsAdmissibleDynamics F₁ ∧
    x₀ ∈ lowerHalfPlane ∧
    x₁ ∈ upperHalfPlane ∧
    IsElvisSolution F₀ F₁ xAxisInterface x₀ x₁ !₂[0, 0] ∧
    (∀ y, IsElvisSolution F₀ F₁ xAxisInterface x₀ x₁ y → y = !₂[0, 0]) ∧
    ((-3 : ℝ) < 1 ∧ (-3 + 1 : ℝ) / 2 = -1 ∧ (0 : ℝ) ∈ Set.Icc (-3) 1) ∧
    zeta0CaseB ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
      (fun z ↦ (gauge F₀ z : EReal)) (yVec - x₀) ∧
    -zeta1CaseB ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
      (fun z ↦ (gauge F₁ z : EReal)) (x₁ - yVec) ∧
    zeta0CaseB ∈ VariationalAnalysis.dualNormalCone F₀ ((gauge F₀ (yVec - x₀))⁻¹ • (yVec - x₀)) ∧
    gauge (VariationalAnalysis.oneSidedPolar F₀) zeta0CaseB = 1 ∧
    -zeta1CaseB ∈ VariationalAnalysis.dualNormalCone F₁ ((gauge F₁ (x₁ - yVec))⁻¹ • (x₁ - yVec)) ∧
    gauge (VariationalAnalysis.oneSidedPolar F₁) (-zeta1CaseB) = 1 ∧
    (zeta0CaseB + zeta1CaseB) !₂[1, 0] = -Real.sqrt 2 ∧
    (zeta0CaseB + zeta1CaseB) !₂[1, 0] < -(1 / 10 : ℝ) ∧
    res.2.2 ∉ Set.Icc res.1 res.2.1 ∧
    (0 : ℝ) ∉ Set.Icc res.1 res.2.1 := by
  have hF := isAdmissibleDynamics_isotropicBall zero_lt_one
  have hx₀ : (!₂[0, -1] : EuclideanPlane) ∈ lowerHalfPlane := by
    rw [mem_lowerHalfPlane_iff]
    norm_num
  have hx₁ : (!₂[0, 1] : EuclideanPlane) ∈ upperHalfPlane := by
    rw [mem_upperHalfPlane_iff]
    norm_num
  have hsol : IsElvisSolution (isotropicBall 1) (isotropicBall 1) xAxisInterface
      !₂[0, -1] !₂[0, 1] !₂[0, 0] := (symmIsotropic_isElvisSolution_iff !₂[0, 0]).2 rfl
  have huniq : ∀ y, IsElvisSolution (isotropicBall 1) (isotropicBall 1) xAxisInterface
      !₂[0, -1] !₂[0, 1] y → y = !₂[0, 0] := fun y hy ↦
    (symmIsotropic_isElvisSolution_iff y).1 hy
  have hv₀ : (!₂[-1, 0] : EuclideanPlane) - !₂[0, -1] = !₂[-1, 1] := by
    ext i; fin_cases i <;> simp
  have hv₁ : (!₂[0, 1] : EuclideanPlane) - !₂[-1, 0] = !₂[1, 1] := by
    ext i; fin_cases i <;> simp
  have hv₀_ne : (!₂[-1, 0] : EuclideanPlane) - !₂[0, -1] ≠ 0 := by
    intro h0
    have h0' := congrArg (fun z : EuclideanPlane ↦ z 0) h0
    simp at h0'
  have hv₁_ne : (!₂[0, 1] : EuclideanPlane) - !₂[-1, 0] ≠ 0 := by
    intro h0
    have h0' := congrArg (fun z : EuclideanPlane ↦ z 0) h0
    simp at h0'
  have hζ₀ : zeta0CaseB ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
      (fun z ↦ (gauge (isotropicBall 1) z : EReal)) (!₂[-1, 0] - !₂[0, -1]) := by
    rw [zeta0CaseB_def]
    refine subgradient_toDual_isotropicBall_one ?_ ?_
    · simpa [neg_div] using norm_unit_diag (-1) 1 (by norm_num) (by norm_num)
    · rw [hv₀, inner_toLp_two, norm_toLp_two]
      have hsq : -(1 / Real.sqrt 2) * -1 + 1 / Real.sqrt 2 * 1 = 2 / Real.sqrt 2 := by ring
      rw [hsq, div_eq_iff (Real.sqrt_ne_zero'.2 zero_lt_two)]
      norm_num
  have hζ₁ : -zeta1CaseB ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
      (fun z ↦ (gauge (isotropicBall 1) z : EReal)) (!₂[0, 1] - !₂[-1, 0]) := by
    have hneg : -zeta1CaseB =
        InnerProductSpace.toDual ℝ EuclideanPlane !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
      rw [zeta1CaseB_def, ← map_neg]
      congr 1
      ext i; fin_cases i <;> simp
    rw [hneg]
    refine subgradient_toDual_isotropicBall_one ?_ ?_
    · exact norm_unit_diag 1 1 (by norm_num) (by norm_num)
    · rw [hv₁, inner_toLp_two, norm_toLp_two]
      have hsq : 1 / Real.sqrt 2 * 1 + 1 / Real.sqrt 2 * 1 = 2 / Real.sqrt 2 := by ring
      rw [hsq, div_eq_iff (Real.sqrt_ne_zero'.2 zero_lt_two)]
      norm_num
  have hopt₀ := optimalVelocity_props hF hv₀_ne hζ₀
  have hopt₁ := optimalVelocity_props hF hv₁_ne hζ₁
  have hδ : (zeta0CaseB + zeta1CaseB) !₂[1, 0] = -Real.sqrt 2 := by
    rw [FunLike.coe_add, Pi.add_apply, zeta0CaseB_def, zeta1CaseB_def]
    change inner ℝ (!₂[-(1 / Real.sqrt 2), 1 / Real.sqrt 2] : EuclideanPlane) !₂[1, 0] +
        inner ℝ (!₂[-(1 / Real.sqrt 2), -(1 / Real.sqrt 2)] : EuclideanPlane) !₂[1, 0] =
      -Real.sqrt 2
    rw [inner_toLp_two, inner_toLp_two]
    have h2 : -(1 / Real.sqrt 2) * 1 + 1 / Real.sqrt 2 * 0 +
        (-(1 / Real.sqrt 2) * 1 + -(1 / Real.sqrt 2) * 0) = -(2 / Real.sqrt 2) := by ring
    rw [h2, neg_inj, div_eq_iff (Real.sqrt_ne_zero'.2 zero_lt_two)]
    exact (Real.mul_self_sqrt zero_le_two).symm
  have hδ_lt : (zeta0CaseB + zeta1CaseB) !₂[1, 0] < -(1 / 10 : ℝ) := by
    rw [hδ, neg_lt_neg_iff]
    exact Real.lt_sqrt_of_sq_lt (by norm_num : (1 / 10 : ℝ) ^ 2 < 2)
  refine ⟨hF, hF, hx₀, hx₁, hsol, huniq, ⟨by norm_num, by norm_num, by norm_num⟩,
    hζ₀, hζ₁, hopt₀.2.1, hopt₀.2.2.1, hopt₁.2.1, hopt₁.2.2.1, hδ, hδ_lt, ?_, ?_⟩
  · simp [paperStep4b_apply]
  · simp [paperStep4b_apply]

/-- Counterexample showing that `paperStep4c` (`δ > ε`) ejects both the next probe `y'` and the
unique minimizer `y* = 0` from the updated bracket `[l', r']`: for `F₀ = F₁ = isotropicBall 1`,
`x₀ = !₂[0, -1]`, `x₁ = !₂[0, 1]`, `[l, r] = [-1, 3]`, `y = 1`, `ε = 1 / 10`, the exact
subgradients `zeta0CaseC, zeta1CaseC` give `δ = √2 > 1 / 10`, while
`paperStep4c (-1) 3 1 = (1, 3, 0)` puts both `y' = 0` and `y* = 0` outside `[1, 3]`. -/
theorem counterexample_paperStep4c_ejects_iterate_and_minimizer :
    let F₀ := isotropicBall 1
    let F₁ := isotropicBall 1
    let x₀ : EuclideanPlane := !₂[0, -1]
    let x₁ : EuclideanPlane := !₂[0, 1]
    let yVec : EuclideanPlane := !₂[1, 0]
    let res := paperStep4c (-1) 3 1
    VariationalAnalysis.IsAdmissibleDynamics F₀ ∧
    VariationalAnalysis.IsAdmissibleDynamics F₁ ∧
    x₀ ∈ lowerHalfPlane ∧
    x₁ ∈ upperHalfPlane ∧
    IsElvisSolution F₀ F₁ xAxisInterface x₀ x₁ !₂[0, 0] ∧
    (∀ y, IsElvisSolution F₀ F₁ xAxisInterface x₀ x₁ y → y = !₂[0, 0]) ∧
    ((-1 : ℝ) < 3 ∧ (-1 + 3 : ℝ) / 2 = 1 ∧ (0 : ℝ) ∈ Set.Icc (-1) 3) ∧
    zeta0CaseC ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
      (fun z ↦ (gauge F₀ z : EReal)) (yVec - x₀) ∧
    -zeta1CaseC ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
      (fun z ↦ (gauge F₁ z : EReal)) (x₁ - yVec) ∧
    zeta0CaseC ∈ VariationalAnalysis.dualNormalCone F₀ ((gauge F₀ (yVec - x₀))⁻¹ • (yVec - x₀)) ∧
    gauge (VariationalAnalysis.oneSidedPolar F₀) zeta0CaseC = 1 ∧
    -zeta1CaseC ∈ VariationalAnalysis.dualNormalCone F₁ ((gauge F₁ (x₁ - yVec))⁻¹ • (x₁ - yVec)) ∧
    gauge (VariationalAnalysis.oneSidedPolar F₁) (-zeta1CaseC) = 1 ∧
    (zeta0CaseC + zeta1CaseC) !₂[1, 0] = Real.sqrt 2 ∧
    (1 / 10 : ℝ) < (zeta0CaseC + zeta1CaseC) !₂[1, 0] ∧
    res.2.2 ∉ Set.Icc res.1 res.2.1 ∧
    (0 : ℝ) ∉ Set.Icc res.1 res.2.1 := by
  have hF := isAdmissibleDynamics_isotropicBall zero_lt_one
  have hx₀ : (!₂[0, -1] : EuclideanPlane) ∈ lowerHalfPlane := by
    rw [mem_lowerHalfPlane_iff]
    norm_num
  have hx₁ : (!₂[0, 1] : EuclideanPlane) ∈ upperHalfPlane := by
    rw [mem_upperHalfPlane_iff]
    norm_num
  have hsol : IsElvisSolution (isotropicBall 1) (isotropicBall 1) xAxisInterface
      !₂[0, -1] !₂[0, 1] !₂[0, 0] := (symmIsotropic_isElvisSolution_iff !₂[0, 0]).2 rfl
  have huniq : ∀ y, IsElvisSolution (isotropicBall 1) (isotropicBall 1) xAxisInterface
      !₂[0, -1] !₂[0, 1] y → y = !₂[0, 0] := fun y hy ↦
    (symmIsotropic_isElvisSolution_iff y).1 hy
  have hv₀ : (!₂[1, 0] : EuclideanPlane) - !₂[0, -1] = !₂[1, 1] := by
    ext i; fin_cases i <;> simp
  have hv₁ : (!₂[0, 1] : EuclideanPlane) - !₂[1, 0] = !₂[-1, 1] := by
    ext i; fin_cases i <;> simp
  have hv₀_ne : (!₂[1, 0] : EuclideanPlane) - !₂[0, -1] ≠ 0 := by
    intro h0
    have h0' := congrArg (fun z : EuclideanPlane ↦ z 0) h0
    simp at h0'
  have hv₁_ne : (!₂[0, 1] : EuclideanPlane) - !₂[1, 0] ≠ 0 := by
    intro h0
    have h0' := congrArg (fun z : EuclideanPlane ↦ z 0) h0
    simp at h0'
  have hζ₀ : zeta0CaseC ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
      (fun z ↦ (gauge (isotropicBall 1) z : EReal)) (!₂[1, 0] - !₂[0, -1]) := by
    rw [zeta0CaseC_def]
    refine subgradient_toDual_isotropicBall_one ?_ ?_
    · exact norm_unit_diag 1 1 (by norm_num) (by norm_num)
    · rw [hv₀, inner_toLp_two, norm_toLp_two]
      have hsq : 1 / Real.sqrt 2 * 1 + 1 / Real.sqrt 2 * 1 = 2 / Real.sqrt 2 := by ring
      rw [hsq, div_eq_iff (Real.sqrt_ne_zero'.2 zero_lt_two)]
      norm_num
  have hζ₁ : -zeta1CaseC ∈ TauCeti.subdifferential (topDualPairing ℝ EuclideanPlane).flip
      (fun z ↦ (gauge (isotropicBall 1) z : EReal)) (!₂[0, 1] - !₂[1, 0]) := by
    have hneg : -zeta1CaseC =
        InnerProductSpace.toDual ℝ EuclideanPlane !₂[-(1 / Real.sqrt 2), 1 / Real.sqrt 2] := by
      rw [zeta1CaseC_def, ← map_neg]
      congr 1
      ext i; fin_cases i <;> simp
    rw [hneg]
    refine subgradient_toDual_isotropicBall_one ?_ ?_
    · simpa [neg_div] using norm_unit_diag (-1) 1 (by norm_num) (by norm_num)
    · rw [hv₁, inner_toLp_two, norm_toLp_two]
      have hsq : -(1 / Real.sqrt 2) * -1 + 1 / Real.sqrt 2 * 1 = 2 / Real.sqrt 2 := by ring
      rw [hsq, div_eq_iff (Real.sqrt_ne_zero'.2 zero_lt_two)]
      norm_num
  have hopt₀ := optimalVelocity_props hF hv₀_ne hζ₀
  have hopt₁ := optimalVelocity_props hF hv₁_ne hζ₁
  have hδ : (zeta0CaseC + zeta1CaseC) !₂[1, 0] = Real.sqrt 2 := by
    rw [FunLike.coe_add, Pi.add_apply, zeta0CaseC_def, zeta1CaseC_def]
    change inner ℝ (!₂[1 / Real.sqrt 2, 1 / Real.sqrt 2] : EuclideanPlane) !₂[1, 0] +
        inner ℝ (!₂[1 / Real.sqrt 2, -(1 / Real.sqrt 2)] : EuclideanPlane) !₂[1, 0] =
      Real.sqrt 2
    rw [inner_toLp_two, inner_toLp_two]
    have h2 : 1 / Real.sqrt 2 * 1 + 1 / Real.sqrt 2 * 0 +
        (1 / Real.sqrt 2 * 1 + -(1 / Real.sqrt 2) * 0) = 2 / Real.sqrt 2 := by ring
    rw [h2, div_eq_iff (Real.sqrt_ne_zero'.2 zero_lt_two)]
    exact (Real.mul_self_sqrt zero_le_two).symm
  have hδ_gt : (1 / 10 : ℝ) < (zeta0CaseC + zeta1CaseC) !₂[1, 0] := by
    rw [hδ]
    exact Real.lt_sqrt_of_sq_lt (by norm_num : (1 / 10 : ℝ) ^ 2 < 2)
  refine ⟨hF, hF, hx₀, hx₁, hsol, huniq, ⟨by norm_num, by norm_num, by norm_num⟩,
    hζ₀, hζ₁, hopt₀.2.1, hopt₀.2.2.1, hopt₁.2.1, hopt₁.2.2.1, hδ, hδ_gt, ?_, ?_⟩
  · simp [paperStep4c_apply]
  · simp [paperStep4c_apply]

/-- Sharp repaired bisection-step invariant: under `l < r`, midpoint `y = (l + r) / 2`,
`l ≤ y* ≤ r` for an optimal crossing point `!₂[y*, 0]`, tolerance `ε ≥ 0`, and a 1D subgradient
`δ` of `t ↦ elvisCost F₀ F₁ x₀ x₁ !₂[t, 0]` at `y`:
- if `δ < -ε`, then `y* ∈ [y, r]` and `(y + r) / 2 ∈ [y, r]`;
- if `δ > ε`, then `y* ∈ [l, y]` and `(l + y) / 2 ∈ [l, y]`. -/
theorem repairedStep_preserves_bracket {F₀ F₁ : Set EuclideanPlane}
    {x₀ x₁ : EuclideanPlane} {l r y yStar δ ε : ℝ}
    (hlr : l < r) (hy : y = (l + r) / 2) (hbracket : yStar ∈ Set.Icc l r)
    (hsol : IsElvisSolution F₀ F₁ xAxisInterface x₀ x₁ !₂[yStar, 0])
    (hδ : δ ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
      (fun t : ℝ ↦ (elvisCost F₀ F₁ x₀ x₁ !₂[t, 0] : EReal)) y)
    (hε : 0 ≤ ε) :
    (δ < -ε → yStar ∈ Set.Icc y r ∧ (y + r) / 2 ∈ Set.Icc y r) ∧
    (ε < δ → yStar ∈ Set.Icc l y ∧ (l + y) / 2 ∈ Set.Icc l y) := by
  have hy_mem : (!₂[y, 0] : EuclideanPlane) ∈ xAxisInterface := rfl
  have hmin_le : elvisCost F₀ F₁ x₀ x₁ !₂[yStar, 0] ≤ elvisCost F₀ F₁ x₀ x₁ !₂[y, 0] :=
    (isElvisSolution_iff.1 hsol).2 hy_mem
  have hsubgrad : elvisCost F₀ F₁ x₀ x₁ !₂[y, 0] + (yStar - y) * δ ≤
      elvisCost F₀ F₁ x₀ x₁ !₂[yStar, 0] :=
    (TauCeti.mem_subdifferential_coe_iff (LinearMap.mul ℝ ℝ)
      (fun t : ℝ ↦ elvisCost F₀ F₁ x₀ x₁ !₂[t, 0])).1 hδ yStar
  have hprod_nonpos : (yStar - y) * δ ≤ 0 := by linarith
  have hly : l < y := by linarith
  have hyr : y < r := by linarith
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hδ_neg : δ < 0 := by linarith
    have hy_le : y ≤ yStar := by
      by_contra hnot
      have hneg : yStar - y < 0 := by linarith
      have hpos : 0 < (yStar - y) * δ := mul_pos_of_neg_of_neg hneg hδ_neg
      linarith
    exact ⟨⟨hy_le, hbracket.2⟩, ⟨by linarith, by linarith⟩⟩
  · have hδ_pos : 0 < δ := by linarith
    have hle_y : yStar ≤ y := by
      by_contra hnot
      have hpos : 0 < yStar - y := by linarith
      have hpos_prod : 0 < (yStar - y) * δ := mul_pos hpos hδ_pos
      linarith
    exact ⟨⟨hbracket.1, hle_y⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Erratum 2: Initial bracket `[Π_Σ(x₀), Π_Σ(x₁)]` need not contain a minimizer -/

/-- Sheared centered ellipse `{(v₀, v₁) ∈ ℝ² | (v₀ - 4 v₁)² + v₁² ≤ 1}`. -/
def shearedEllipse : Set EuclideanPlane :=
  {v : EuclideanPlane | (v 0 - 4 * v 1) ^ 2 + v 1 ^ 2 ≤ 1}

/-- Definitional unfolding of `shearedEllipse`. -/
theorem shearedEllipse_def :
    shearedEllipse = {v : EuclideanPlane | (v 0 - 4 * v 1) ^ 2 + v 1 ^ 2 ≤ 1} := rfl

/-- Membership criterion for `shearedEllipse`. -/
@[simp, grind =]
theorem mem_shearedEllipse_iff {v : EuclideanPlane} :
    v ∈ shearedEllipse ↔ (v 0 - 4 * v 1) ^ 2 + v 1 ^ 2 ≤ 1 := Iff.rfl

private def shearLinearMap : EuclideanPlane →ₗ[ℝ] EuclideanPlane where
  toFun v := !₂[v 0 - 4 * v 1, v 1]
  map_add' u v := by
    ext i
    fin_cases i
    · simp; ring
    · simp
  map_smul' c v := by
    ext i
    fin_cases i
    · simp; ring
    · simp

private lemma shearLinearMap_preimage_closedBall :
    shearLinearMap ⁻¹' Metric.closedBall (0 : EuclideanPlane) 1 = shearedEllipse := by
  ext v
  rw [Set.mem_preimage, mem_closedBall_zero_iff, mem_shearedEllipse_iff,
    ← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp [shearLinearMap]

/-- The sheared centered ellipse `shearedEllipse` is an admissible dynamics set in `C₀`. -/
theorem isAdmissibleDynamics_shearedEllipse :
    VariationalAnalysis.IsAdmissibleDynamics shearedEllipse := by
  have hcont0 : Continuous (fun v : EuclideanPlane ↦ v 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hcont1 : Continuous (fun v : EuclideanPlane ↦ v 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hcl : IsClosed shearedEllipse := by
    rw [shearedEllipse_def]
    exact isClosed_le
      (((hcont0.sub (continuous_const.mul hcont1)).pow 2).add (hcont1.pow 2)) continuous_const
  have hquad_le (v : EuclideanPlane) :
      v 0 ^ 2 + v 1 ^ 2 ≤ 33 * ((v 0 - 4 * v 1) ^ 2 + v 1 ^ 2) := by
    have hsq1 : 0 ≤ (v 0 - 8 * v 1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (v 0 - 4 * v 1) ^ 2 := sq_nonneg _
    nlinarith
  have hbdd : Bornology.IsBounded shearedEllipse := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanPlane)).2 ⟨6, fun v hv ↦ ?_⟩
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg v) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hv' : (v 0 - 4 * v 1) ^ 2 + v 1 ^ 2 ≤ 1 := mem_shearedEllipse_iff.1 hv
    have hle := hquad_le v
    nlinarith
  have hconv : Convex ℝ shearedEllipse := by
    rw [← shearLinearMap_preimage_closedBall]
    exact (convex_closedBall (0 : EuclideanPlane) 1).linear_preimage shearLinearMap
  have hball_sub : Metric.ball (0 : EuclideanPlane) (1 / 6) ⊆ shearedEllipse := by
    intro v hv
    rw [mem_ball_zero_iff] at hv
    have hvsq : v 0 ^ 2 + v 1 ^ 2 < (1 / 6 : ℝ) ^ 2 := by
      have hsq : ‖v‖ ^ 2 < (1 / 6 : ℝ) ^ 2 := by
        nlinarith [norm_nonneg v]
      rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    have hrev : (v 0 - 4 * v 1) ^ 2 + v 1 ^ 2 ≤ 33 * (v 0 ^ 2 + v 1 ^ 2) := by
      have hsq1 : 0 ≤ (v 0 + 4 * v 1) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ v 0 ^ 2 := sq_nonneg _
      nlinarith
    rw [mem_shearedEllipse_iff]
    nlinarith
  have hint : (0 : EuclideanPlane) ∈ interior shearedEllipse :=
    interior_mono hball_sub (by rw [Metric.isOpen_ball.interior_eq]; norm_num)
  exact (VariationalAnalysis.isAdmissibleDynamics_iff).2 ⟨hcl, hbdd, hconv, hint⟩

/-- Exact Minkowski gauge of `shearedEllipse`. -/
theorem gauge_shearedEllipse (v : EuclideanPlane) :
    gauge shearedEllipse v = Real.sqrt ((v 0 - 4 * v 1) ^ 2 + v 1 ^ 2) := by
  rw [← shearLinearMap_preimage_closedBall,
    LinearMap.gauge_preimage shearLinearMap (Metric.closedBall (0 : EuclideanPlane) 1) v,
    VariationalAnalysis.gauge_closedBall_one]
  change ‖(!₂[v 0 - 4 * v 1, v 1] : EuclideanPlane)‖ = _
  exact norm_toLp_two (v 0 - 4 * v 1) (v 1)

/-- Closed-form 1D objective for the sheared-ellipse counterexample with `F₀ = shearedEllipse`,
`F₁ = isotropicBall 1`, `x₀ = !₂[-1, -1]`, and `x₁ = !₂[1, 1]`. -/
theorem sheared_cost_eq (t : ℝ) :
    elvisCost shearedEllipse (isotropicBall 1) !₂[-1, -1] !₂[1, 1] !₂[t, 0] =
      Real.sqrt ((t - 3) ^ 2 + 1) + Real.sqrt ((t - 1) ^ 2 + 1) := by
  rw [elvisCost_def, gauge_shearedEllipse, isotropicBall_def,
    VariationalAnalysis.gauge_closedBall_one]
  have hv0 : (!₂[t, 0] : EuclideanPlane) - !₂[-1, -1] = !₂[t + 1, 1] := by
    ext i; fin_cases i <;> simp
  have hv1 : (!₂[1, 1] : EuclideanPlane) - !₂[t, 0] = !₂[1 - t, 1] := by
    ext i; fin_cases i <;> simp
  rw [hv0, hv1, norm_toLp_two]
  have h00 : (!₂[t + 1, 1] : EuclideanPlane) 0 = t + 1 := rfl
  have h01 : (!₂[t + 1, 1] : EuclideanPlane) 1 = 1 := rfl
  rw [h00, h01]
  have heq0 : (t + 1 - 4 * 1) ^ 2 + 1 ^ 2 = (t - 3) ^ 2 + 1 := by ring
  have heq1 : (1 - t) ^ 2 + 1 ^ 2 = (t - 1) ^ 2 + 1 := by ring
  rw [heq0, heq1]

private lemma sheared_cost_strict_min_aux (t : ℝ) :
    2 * Real.sqrt 2 ≤ Real.sqrt ((t - 3) ^ 2 + 1) + Real.sqrt ((t - 1) ^ 2 + 1) ∧
    (t ≠ 2 → 2 * Real.sqrt 2 < Real.sqrt ((t - 3) ^ 2 + 1) + Real.sqrt ((t - 1) ^ 2 + 1)) := by
  let a : ℝ := Real.sqrt ((t - 3) ^ 2 + 1)
  let b : ℝ := Real.sqrt ((t - 1) ^ 2 + 1)
  have ha_pos : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hb_pos : 0 < b := Real.sqrt_pos.2 (by positivity)
  have ha_sq : a ^ 2 = (t - 3) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = (t - 1) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  let s : ℝ := t - 2
  have hab_sq : (a * b) ^ 2 = s ^ 4 + 4 := by
    calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
      _ = ((t - 3) ^ 2 + 1) * ((t - 1) ^ 2 + 1) := by rw [ha_sq, hb_sq]
      _ = (t - 2) ^ 4 + 4 := by ring
  have hab_ge : 2 ≤ a * b := by
    have h4 : (2 : ℝ) ^ 2 ≤ (a * b) ^ 2 := by
      rw [hab_sq]
      linarith [sq_nonneg (s ^ 2)]
    exact (sq_le_sq₀ zero_le_two (mul_pos ha_pos hb_pos).le).1 h4
  have hsum_sq : (a + b) ^ 2 ≥ 2 * s ^ 2 + 8 := by
    have hsum_eq : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    have hquad : a ^ 2 + b ^ 2 = 2 * s ^ 2 + 4 := by
      rw [ha_sq, hb_sq]
      dsimp [s]
      ring
    linarith
  have h2sqrt2_sq : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hle : 2 * Real.sqrt 2 ≤ a + b := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), h2sqrt2_sq]
    linarith [sq_nonneg s]
  refine ⟨hle, fun hne ↦ ?_⟩
  have hs_ne : s ≠ 0 := sub_ne_zero.2 hne
  have hs_sq_pos : 0 < s ^ 2 := sq_pos_iff.2 hs_ne
  rw [← sq_lt_sq₀ (by positivity) (by positivity), h2sqrt2_sq]
  linarith

/-- Counterexample showing that the initial bracket `[Π_Σ(x₀), Π_Σ(x₁)]` need not contain a
solution to `(P)`: for `F₀ = shearedEllipse`, `F₁ = isotropicBall 1`, `x₀ = !₂[-1, -1]`,
`x₁ = !₂[1, 1]`, we have `x₀ ∈ lowerHalfPlane`, `x₁ ∈ upperHalfPlane`, and `x₀ 0 < x₁ 0`,
yet `!₂[2, 0]` is the unique `IsElvisSolution` (with cost `2 * √2`), every `y ∈ xAxisInterface`
with `y 0 ∈ [x₀ 0, x₁ 0] = [-1, 1]` has strictly larger cost `> 2 * √2`, and hence no solution
lies in `[x₀ 0, x₁ 0]`. -/
theorem counterexample_initial_bracket_misses_minimizer :
    let x₀ : EuclideanPlane := !₂[-1, -1]
    let x₁ : EuclideanPlane := !₂[1, 1]
    VariationalAnalysis.IsAdmissibleDynamics shearedEllipse ∧
    VariationalAnalysis.IsAdmissibleDynamics (isotropicBall 1) ∧
    x₀ ∈ lowerHalfPlane ∧
    x₁ ∈ upperHalfPlane ∧
    x₀ 0 < x₁ 0 ∧
    IsElvisSolution shearedEllipse (isotropicBall 1) xAxisInterface x₀ x₁ !₂[2, 0] ∧
    (∀ y, IsElvisSolution shearedEllipse (isotropicBall 1) xAxisInterface x₀ x₁ y →
      y = !₂[2, 0]) ∧
    elvisCost shearedEllipse (isotropicBall 1) x₀ x₁ !₂[2, 0] = 2 * Real.sqrt 2 ∧
    (∀ y ∈ xAxisInterface, y 0 ∈ Set.Icc (x₀ 0) (x₁ 0) →
      2 * Real.sqrt 2 < elvisCost shearedEllipse (isotropicBall 1) x₀ x₁ y) ∧
    (¬ ∃ y, IsElvisSolution shearedEllipse (isotropicBall 1) xAxisInterface x₀ x₁ y ∧
      y 0 ∈ Set.Icc (x₀ 0) (x₁ 0)) := by
  have hx₀ : (!₂[-1, -1] : EuclideanPlane) ∈ lowerHalfPlane := by
    rw [mem_lowerHalfPlane_iff]
    norm_num
  have hx₁ : (!₂[1, 1] : EuclideanPlane) ∈ upperHalfPlane := by
    rw [mem_upperHalfPlane_iff]
    norm_num
  have hlt0 : (!₂[-1, -1] : EuclideanPlane) 0 < (!₂[1, 1] : EuclideanPlane) 0 := by norm_num
  have hcost2 : elvisCost shearedEllipse (isotropicBall 1) !₂[-1, -1] !₂[1, 1] !₂[2, 0] =
      2 * Real.sqrt 2 := by
    rw [sheared_cost_eq 2]
    norm_num
    ring
  have hy_vec : ∀ z : EuclideanPlane, z ∈ xAxisInterface → z = !₂[z 0, 0] := fun z hz ↦ by
    ext i
    fin_cases i
    · rfl
    · simpa using hz
  have hsol2 : IsElvisSolution shearedEllipse (isotropicBall 1) xAxisInterface
      !₂[-1, -1] !₂[1, 1] !₂[2, 0] := by
    refine ⟨rfl, fun z hz ↦ ?_⟩
    change elvisCost shearedEllipse (isotropicBall 1) !₂[-1, -1] !₂[1, 1] !₂[2, 0] ≤
      elvisCost shearedEllipse (isotropicBall 1) !₂[-1, -1] !₂[1, 1] z
    rw [hy_vec z hz, sheared_cost_eq (z 0), hcost2]
    exact (sheared_cost_strict_min_aux (z 0)).1
  have huniq : ∀ y, IsElvisSolution shearedEllipse (isotropicBall 1) xAxisInterface
      !₂[-1, -1] !₂[1, 1] y → y = !₂[2, 0] := by
    intro y hy
    have hyI : y ∈ xAxisInterface := (isElvisSolution_iff.1 hy).1
    have hle : elvisCost shearedEllipse (isotropicBall 1) !₂[-1, -1] !₂[1, 1] !₂[y 0, 0] ≤
        elvisCost shearedEllipse (isotropicBall 1) !₂[-1, -1] !₂[1, 1] !₂[2, 0] := by
      simpa [← hy_vec y hyI] using (isElvisSolution_iff.1 hy).2 rfl
    rw [sheared_cost_eq (y 0), hcost2] at hle
    have hy0 : y 0 = 2 := by
      by_contra hne
      have hlt := (sheared_cost_strict_min_aux (y 0)).2 hne
      linarith
    rw [hy_vec y hyI, hy0]
  have hstrict_on_bracket : ∀ y ∈ xAxisInterface,
      y 0 ∈ Set.Icc ((!₂[-1, -1] : EuclideanPlane) 0) ((!₂[1, 1] : EuclideanPlane) 0) →
      2 * Real.sqrt 2 < elvisCost shearedEllipse (isotropicBall 1) !₂[-1, -1] !₂[1, 1] y := by
    intro y hyI hy_mem
    have hy_le : y 0 ≤ 1 := by simpa using hy_mem.2
    have hne : y 0 ≠ 2 := by linarith
    rw [hy_vec y hyI, sheared_cost_eq (y 0)]
    exact (sheared_cost_strict_min_aux (y 0)).2 hne
  have hno_sol : ¬ ∃ y, IsElvisSolution shearedEllipse (isotropicBall 1) xAxisInterface
      !₂[-1, -1] !₂[1, 1] y ∧
      y 0 ∈ Set.Icc ((!₂[-1, -1] : EuclideanPlane) 0) ((!₂[1, 1] : EuclideanPlane) 0) := by
    rintro ⟨y, hy, hy_mem⟩
    have hy2 := huniq y hy
    have hle1 : y 0 ≤ 1 := by simpa using hy_mem.2
    have hy0_eq : y 0 = 2 := by simp [hy2]
    linarith
  exact ⟨isAdmissibleDynamics_shearedEllipse, isAdmissibleDynamics_isotropicBall zero_lt_one,
    hx₀, hx₁, hlt0, hsol2, huniq, hcost2, hstrict_on_bracket, hno_sol⟩

/-- Existence of a valid initial bracket for any admissible velocity sets `F₀, F₁ ∈ C₀` and
arbitrary endpoints `x₀, x₁`: coercivity of `elvisCost` provides explicit bounds `L < R` such
that every solution `y` satisfies `y 0 ∈ [L, R]`. -/
theorem repaired_initial_bracket_exists {F₀ F₁ : Set EuclideanPlane}
    (hF₀ : VariationalAnalysis.IsAdmissibleDynamics F₀)
    (hF₁ : VariationalAnalysis.IsAdmissibleDynamics F₁)
    (x₀ x₁ : EuclideanPlane) :
    ∃ L R : ℝ, L < R ∧
      ∀ y, IsElvisSolution F₀ F₁ xAxisInterface x₀ x₁ y → y 0 ∈ Set.Icc L R := by
  obtain ⟨R₀, hR₀⟩ :=
    (VariationalAnalysis.isAdmissibleDynamics_iff.1 hF₀).2.1.subset_closedBall (0 : EuclideanPlane)
  obtain ⟨R₁, hR₁⟩ :=
    (VariationalAnalysis.isAdmissibleDynamics_iff.1 hF₁).2.1.subset_closedBall (0 : EuclideanPlane)
  let M : ℝ := max (max R₀ R₁) 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hF₀M : F₀ ⊆ Metric.closedBall (0 : EuclideanPlane) M :=
    hR₀.trans (Metric.closedBall_subset_closedBall ((le_max_left R₀ R₁).trans (le_max_left _ 1)))
  have hF₁M : F₁ ⊆ Metric.closedBall (0 : EuclideanPlane) M :=
    hR₁.trans (Metric.closedBall_subset_closedBall ((le_max_right R₀ R₁).trans (le_max_left _ 1)))
  have hF₀abs : Absorbent ℝ F₀ :=
    absorbent_nhds_zero
      (mem_interior_iff_mem_nhds.1 (VariationalAnalysis.isAdmissibleDynamics_iff.1 hF₀).2.2.2)
  have hF₁abs : Absorbent ℝ F₁ :=
    absorbent_nhds_zero
      (mem_interior_iff_mem_nhds.1 (VariationalAnalysis.isAdmissibleDynamics_iff.1 hF₁).2.2.2)
  let C₀ : ℝ := elvisCost F₀ F₁ x₀ x₁ 0
  have hC₀_nonneg : 0 ≤ C₀ := add_nonneg (gauge_nonneg _) (gauge_nonneg _)
  let R : ℝ := (M * C₀ + ‖x₀‖ + ‖x₁‖) / 2 + 1
  have hR_pos : 0 < R := by positivity
  refine ⟨-R, R, by linarith, fun y hy ↦ ?_⟩
  have h0_mem : (0 : EuclideanPlane) ∈ xAxisInterface := rfl
  have hcost_le : elvisCost F₀ F₁ x₀ x₁ y ≤ C₀ := (isElvisSolution_iff.1 hy).2 h0_mem
  have hg₀ : ‖y - x₀‖ / M ≤ gauge F₀ (y - x₀) :=
    le_gauge_of_subset_closedBall hF₀abs hMpos.le hF₀M
  have hg₁ : ‖x₁ - y‖ / M ≤ gauge F₁ (x₁ - y) :=
    le_gauge_of_subset_closedBall hF₁abs hMpos.le hF₁M
  have hsum_norm : ‖y - x₀‖ + ‖x₁ - y‖ ≤ M * C₀ := by
    have hdiv : (‖y - x₀‖ + ‖x₁ - y‖) / M ≤ C₀ := by
      rw [add_div]
      exact (add_le_add hg₀ hg₁).trans (by simpa [elvisCost_def] using hcost_le)
    rw [mul_comm M C₀]
    exact (div_le_iff₀ hMpos).1 hdiv
  have hnorm_y0 : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (y - x₀) x₀
  have hnorm_y1 : ‖y‖ ≤ ‖x₁ - y‖ + ‖x₁‖ := by
    rw [norm_sub_rev]
    simpa [sub_add_cancel] using norm_add_le (y - x₁) x₁
  have hnorm_y : 2 * ‖y‖ ≤ M * C₀ + ‖x₀‖ + ‖x₁‖ := by linarith
  have hcoord : |y 0| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
  have hR_def : R = (M * C₀ + ‖x₀‖ + ‖x₁‖) / 2 + 1 := rfl
  have habs : |y 0| ≤ R := by linarith
  exact abs_le.1 habs

end Papers.arxiv_2303_08281
