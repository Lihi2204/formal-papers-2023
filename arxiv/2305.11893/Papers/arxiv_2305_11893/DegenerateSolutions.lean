module

/- Source paper attribution (adapted work):
   Adapted from: V. A. Goloveshkin, A. G. Kudryavtsev, N. N. Myagkov,
   "Solutions of the (3 + 1) dimensional Charney-Obukhov equation for the ocean,
   Part I: case of ``separation'' of variables", arXiv:2305.11893 (v1),
   https://arxiv.org/abs/2305.11893v1. Copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2305_11893.Defs
public import Papers.arxiv_2305_11893.PlanarHelmholtz
public import Papers.arxiv_2305_11893.SeparationOfVariables

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Degenerate Hyperbolic Separated Solutions (Solutions 6 and 9)

Formalization of the degenerate (`K = 0`) hyperbolic separated solutions (Solution 6 and
Solution 9) of the (3 + 1)-dimensional nonlinear Charney–Obukhov equation for the ocean with
quadratic zonal background flows and flat-bottom / rigid-lid boundary conditions, proved under
standard Lean axioms from V. A. Goloveshkin, A. G. Kudryavtsev, and N. N. Myagkov, *Solutions
of the (3 + 1) dimensional Charney-Obukhov equation for the ocean, Part I: case of
``separation'' of variables* (`arXiv:2305.11893v1`).

Boundary-operator evaluation, boundary-condition satisfaction, and combined solution theorems
explicitly guard against denominator vanishing (`sol6Denom kz H ≠ 0`, `sol9Denom kz H ≠ 0`) via
`kz ≠ 0` and `H ≠ 0`, justified by `sol6Denom_ne_zero` and `sol9Denom_ne_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.11893v1`):
- Solution 6, `\eqref{eq19}`–`\eqref{eq22}` (lines 256–288): `sol6Denom`, `sol6M`,
  `sol6Denom_ne_zero`, `sol6StreamFun`, `sol6StreamFun_eq_separated`, `sol6BCFormula`,
  `sol6_isCharneyObukhovSolOn`, `sol6_isCharneyObukhovSolOn_oceanSlab`,
  `sol6_isCharneyObukhovSolOn_univ`, `sol6_charneyObukhovBCOp_eq`,
  `sol6_satisfiesCharneyObukhovBCOn`, `sol6_satisfiesCharneyObukhovBCOn_univ`,
  `sol6_solution_oceanSlab`, `sol6_solution` (in `namespace Papers.arxiv_2305_11893`).
- Solution 9, `\eqref{eq29}`–`\eqref{eq31}` (lines 349–375): `sol9Denom`, `sol9M`,
  `sol9Denom_ne_zero`, `sol9StreamFun`, `sol9StreamFun_eq_separated`, `sol9BCFormula`,
  `sol9_isCharneyObukhovSolOn`, `sol9_isCharneyObukhovSolOn_oceanSlab`,
  `sol9_isCharneyObukhovSolOn_univ`, `sol9_charneyObukhovBCOp_eq`,
  `sol9_satisfiesCharneyObukhovBCOn`, `sol9_satisfiesCharneyObukhovBCOn_univ`,
  `sol9_solution_oceanSlab`, `sol9_solution` (in `namespace Papers.arxiv_2305_11893`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11893

open Set

/-! ### 1. Calculus Helpers for Hyperbolic and Quadratic Profiles -/

section Helpers

private lemma sinh_sub_mul_cosh_lt_zero {x : ℝ} (hx : 0 < x) :
    Real.sinh x - x * Real.cosh x < 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.sinh t - t * Real.cosh t
  have hg_cont : ContinuousOn g (Ici 0) :=
    (Real.continuous_sinh.sub (continuous_id.mul Real.continuous_cosh)).continuousOn
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-t * Real.sinh t) t := fun t ↦ by
    exact ((Real.hasDerivAt_sinh t).fun_sub
      ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t))).congr_deriv (by ring)
  have hanti : StrictAntiOn g (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hg_cont fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hg_deriv t).deriv]
    nlinarith [Real.sinh_pos_iff.mpr ht]
  simpa [g] using hanti (le_refl 0) (le_of_lt hx) hx

private lemma sinh_sub_mul_cosh_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Real.sinh x - x * Real.cosh x ≠ 0 := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have hneg := sinh_sub_mul_cosh_lt_zero (neg_pos.mpr hx_neg)
    rw [Real.sinh_neg, Real.cosh_neg] at hneg
    intro h0; linarith
  · exact (sinh_sub_mul_cosh_lt_zero hx_pos).ne

private lemma contDiff_sinh_mul (kz : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun z ↦ Real.sinh (kz * z)) :=
  Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)

private lemma contDiff_cosh_mul (kz : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun z ↦ Real.cosh (kz * z)) :=
  Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

private lemma hasDerivAt_sinh_mul (kz z : ℝ) :
    HasDerivAt (fun s ↦ Real.sinh (kz * s)) (kz * Real.cosh (kz * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul kz).sinh

private lemma hasDerivAt_cosh_mul (kz z : ℝ) :
    HasDerivAt (fun s ↦ Real.cosh (kz * s)) (kz * Real.sinh (kz * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul kz).cosh

private lemma deriv_deriv_sinh_mul (kz z : ℝ) :
    deriv (deriv (fun t ↦ Real.sinh (kz * t))) z = kz ^ 2 * Real.sinh (kz * z) := by
  have h1 : deriv (fun t ↦ Real.sinh (kz * t)) = fun t ↦ kz * Real.cosh (kz * t) :=
    funext fun t ↦ (hasDerivAt_sinh_mul kz t).deriv
  rw [h1, ((hasDerivAt_cosh_mul kz z).const_mul kz).deriv]; ring

private lemma deriv_deriv_cosh_mul (kz z : ℝ) :
    deriv (deriv (fun t ↦ Real.cosh (kz * t))) z = kz ^ 2 * Real.cosh (kz * z) := by
  have h1 : deriv (fun t ↦ Real.cosh (kz * t)) = fun t ↦ kz * Real.sinh (kz * t) :=
    funext fun t ↦ (hasDerivAt_cosh_mul kz t).deriv
  rw [h1, ((hasDerivAt_sinh_mul kz z).const_mul kz).deriv]; ring

private lemma contDiff_quad {n : WithTop ℕ∞} (a b c : ℝ) :
    ContDiff ℝ n (fun z : ℝ ↦ a * z ^ 2 + b * z + c) :=
  ((contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)).add
    contDiff_const

private lemma hasDerivAt_quad (a b c z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (2 * a * z + b) z := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (1 * z + z * 1) z := by
    simpa [sq] using (hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)
  exact (((hsq.const_mul a).fun_add ((hasDerivAt_id' z).const_mul b)).add_const c).congr_deriv
    (by ring)

private lemma deriv_deriv_quad (a b c z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c)) z = 2 * a := by
  have h1 : deriv (fun t : ℝ ↦ a * t ^ 2 + b * t + c) = fun t ↦ 2 * a * t + b :=
    funext fun t ↦ (hasDerivAt_quad a b c t).deriv
  rw [h1, (((hasDerivAt_id' z).const_mul (2 * a)).add_const b).deriv]; ring

end Helpers

/-! ### 2. Solution 6 -/

section Solution6

/-- Denominator `sinh(kz H) - cosh(kz H) kz H` appearing in the Solution 6 parameter `M`
(`\eqref{eq20}`). -/
@[expose] def sol6Denom (kz H : ℝ) : ℝ :=
  Real.sinh (kz * H) - Real.cosh (kz * H) * kz * H

/-- Definitional unfolding of `sol6Denom`. -/
theorem sol6Denom_def (kz H : ℝ) :
    sol6Denom kz H = Real.sinh (kz * H) - Real.cosh (kz * H) * kz * H := rfl

/-- Evaluation formula for `sol6Denom`. -/
@[simp, grind =]
theorem sol6Denom_apply (kz H : ℝ) :
    sol6Denom kz H = Real.sinh (kz * H) - Real.cosh (kz * H) * kz * H := rfl

/-- Boundary parameter `M` for Solution 6 (`\eqref{eq20}`). -/
@[expose] def sol6M (kz H : ℝ) : ℝ :=
  (2 * Real.sinh (kz * H) - Real.cosh (kz * H) * kz * H) / sol6Denom kz H

/-- Definitional unfolding of `sol6M`. -/
theorem sol6M_def (kz H : ℝ) :
    sol6M kz H = (2 * Real.sinh (kz * H) - Real.cosh (kz * H) * kz * H) / sol6Denom kz H := rfl

/-- Evaluation formula for `sol6M`. -/
@[simp, grind =]
theorem sol6M_apply (kz H : ℝ) :
    sol6M kz H = (2 * Real.sinh (kz * H) - Real.cosh (kz * H) * kz * H) / sol6Denom kz H := rfl

/-- Automatic non-vanishing of `sol6Denom kz H` whenever `kz ≠ 0` and `H ≠ 0`. -/
theorem sol6Denom_ne_zero {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) : sol6Denom kz H ≠ 0 := by
  rw [sol6Denom_def]
  have hne := sinh_sub_mul_cosh_ne_zero (mul_ne_zero hkz hH)
  rwa [show Real.sinh (kz * H) - kz * H * Real.cosh (kz * H) =
    Real.sinh (kz * H) - Real.cosh (kz * H) * kz * H by ring] at hne

/-- Streamfunction of Solution 6 (`\eqref{eq19}`):
`sinh(kz z) F(x - V t, y) + (-1/2 β z^2 + 1/2 β H M z - V) y`. -/
@[expose] def sol6StreamFun (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sinh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
    (-1 / 2 * β * q.2 2 ^ 2 + 1 / 2 * β * H * sol6M kz H * q.2 2 - V) * q.2 1

/-- Definitional unfolding of `sol6StreamFun`. -/
theorem sol6StreamFun_def (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sol6StreamFun β kz H V F = fun q ↦
      Real.sinh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
        (-1 / 2 * β * q.2 2 ^ 2 + 1 / 2 * β * H * sol6M kz H * q.2 2 - V) * q.2 1 := rfl

/-- Evaluation formula for `sol6StreamFun`. -/
@[simp, grind =]
theorem sol6StreamFun_apply (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    sol6StreamFun β kz H V F q =
      Real.sinh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
        (-1 / 2 * β * q.2 2 ^ 2 + 1 / 2 * β * H * sol6M kz H * q.2 2 - V) * q.2 1 := rfl

/-- Representation of `sol6StreamFun` as a `separatedStreamFun`. -/
theorem sol6StreamFun_eq_separated (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sol6StreamFun β kz H V F =
      separatedStreamFun (fun z ↦ Real.sinh (kz * z))
        (fun z ↦ -1 / 2 * β * z ^ 2 + 1 / 2 * β * H * sol6M kz H * z - V) V F := by
  ext q; simp [sol6StreamFun_apply, separatedStreamFun_apply]

/-- Explicit boundary-condition operator formula for Solution 6 (`\eqref{eq22}`). -/
@[expose] def sol6BCFormula (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -1 / 2 * TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β *
    (-Real.cosh (kz * w 2) * kz * w 2 ^ 2 +
      Real.cosh (kz * w 2) * kz * H * sol6M kz H * w 2 +
      2 * Real.sinh (kz * w 2) * w 2 - Real.sinh (kz * w 2) * H * sol6M kz H)

/-- Definitional unfolding of `sol6BCFormula`. -/
theorem sol6BCFormula_def (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) :
    sol6BCFormula β kz H V F t = fun w ↦
      -1 / 2 * TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β *
        (-Real.cosh (kz * w 2) * kz * w 2 ^ 2 +
          Real.cosh (kz * w 2) * kz * H * sol6M kz H * w 2 +
          2 * Real.sinh (kz * w 2) * w 2 - Real.sinh (kz * w 2) * H * sol6M kz H) := rfl

/-- Evaluation formula for `sol6BCFormula`. -/
@[simp, grind =]
theorem sol6BCFormula_apply (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    sol6BCFormula β kz H V F t w =
      -1 / 2 * TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β *
        (-Real.cosh (kz * w 2) * kz * w 2 ^ 2 +
          Real.cosh (kz * w 2) * kz * H * sol6M kz H * w 2 +
          2 * Real.sinh (kz * w 2) * w 2 - Real.sinh (kz * w 2) * H * sol6M kz H) := rfl

private def sol6U (β kz H V z : ℝ) : ℝ :=
  -1 / 2 * β * z ^ 2 + 1 / 2 * β * H * sol6M kz H * z - V

private lemma sol6U_eq_quad (β kz H V : ℝ) :
    sol6U β kz H V =
      fun z ↦ (-1 / 2 * β) * z ^ 2 + (1 / 2 * β * H * sol6M kz H) * z + (-V) := by
  ext z; simp only [sol6U]; ring

private lemma sol6U_contDiff (β kz H V : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (sol6U β kz H V) := by
  rw [sol6U_eq_quad]; exact contDiff_quad _ _ _

private lemma sol6U_hasDerivAt (β kz H V z : ℝ) :
    HasDerivAt (sol6U β kz H V) (-β * z + 1 / 2 * β * H * sol6M kz H) z := by
  rw [sol6U_eq_quad]; exact (hasDerivAt_quad _ _ _ z).congr_deriv (by ring)

private lemma sol6_ode (β kz H V z : ℝ) :
    -(V + sol6U β kz H V z) *
        (deriv (deriv (fun s ↦ Real.sinh (kz * s))) z - kz ^ 2 * Real.sinh (kz * z)) +
      Real.sinh (kz * z) * (deriv (deriv (sol6U β kz H V)) z + β) = 0 := by
  rw [deriv_deriv_sinh_mul, sol6U_eq_quad, deriv_deriv_quad]; ring

private lemma sol6_wronskian_eq (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V z : ℝ) :
    Real.sinh (kz * z) * deriv (sol6U β kz H V) z -
        deriv (fun s ↦ Real.sinh (kz * s)) z * (V + sol6U β kz H V z) =
      -1 / 2 * β *
        (-Real.cosh (kz * z) * kz * z ^ 2 + Real.cosh (kz * z) * kz * H * sol6M kz H * z +
          2 * Real.sinh (kz * z) * z - Real.sinh (kz * z) * H * sol6M kz H) := by
  apply mul_right_cancel₀ (sol6Denom_ne_zero hkz hH)
  rw [(sol6U_hasDerivAt β kz H V z).deriv, (hasDerivAt_sinh_mul kz z).deriv]
  simp only [sol6U]; ring

private lemma sol6_wronskian_zero (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V : ℝ) :
    Real.sinh (kz * 0) * deriv (sol6U β kz H V) 0 -
        deriv (fun s ↦ Real.sinh (kz * s)) 0 * (V + sol6U β kz H V 0) = 0 := by
  rw [sol6_wronskian_eq β hkz hH V 0]; simp

private lemma sol6_wronskian_top (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V : ℝ) :
    Real.sinh (kz * H) * deriv (sol6U β kz H V) H -
        deriv (fun s ↦ Real.sinh (kz * s)) H * (V + sol6U β kz H V H) = 0 := by
  rw [sol6_wronskian_eq β hkz hH V H]
  have hmul : sol6M kz H * sol6Denom kz H =
      2 * Real.sinh (kz * H) - Real.cosh (kz * H) * kz * H := by
    rw [sol6M_apply]
    exact div_mul_cancel₀ _ (sol6Denom_ne_zero hkz hH)
  rw [sol6Denom_apply] at hmul
  linear_combination (1 / 2 * β * H) * hmul

/-- Solution 6 solves the (3 + 1)-dimensional Charney–Obukhov equation on `travelingWaveDomain V Ω`
whenever `F` satisfies the planar Helmholtz equation `∂₀² F + ∂₁² F + kz^2 F = 0` on `Ω`
(`\eqref{eq21}`). -/
theorem sol6_isCharneyObukhovSolOn (β kz H V : ℝ)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (kz ^ 2) Ω F) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω) (sol6StreamFun β kz H V F) := by
  rw [sol6StreamFun_eq_separated]
  exact isCharneyObukhovSolOn_separatedStreamFun hF (contDiff_sinh_mul kz)
    (sol6U_contDiff β kz H V) (sol6_ode β kz H V)

/-- Specialization of `sol6_isCharneyObukhovSolOn` to the physical ocean-slab domain
`oceanSlabDomain V H Ω`. -/
theorem sol6_isCharneyObukhovSolOn_oceanSlab (β kz H V : ℝ)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (kz ^ 2) Ω F) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H Ω) (sol6StreamFun β kz H V F) := by
  rw [sol6StreamFun_eq_separated]
  exact isCharneyObukhovSolOn_oceanSlab_separatedStreamFun hF (contDiff_sinh_mul kz)
    (sol6U_contDiff β kz H V) (sol6_ode β kz H V)

/-- Global specialization (`Ω = ⊤`) of `sol6_isCharneyObukhovSolOn` for
`IsPlanarHelmholtz (kz ^ 2) F`. -/
theorem sol6_isCharneyObukhovSolOn_univ (β kz H V : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (kz ^ 2) F) :
    IsCharneyObukhovSolOn β Set.univ (sol6StreamFun β kz H V F) := by
  simpa using sol6_isCharneyObukhovSolOn β kz H V hF

/-- Pointwise evaluation of `charneyObukhovBCOp` on Solution 6 at any $C^2$ point of `F` when
`kz ≠ 0` and `H ≠ 0` (`\eqref{eq22}`). -/
theorem sol6_charneyObukhovBCOp_eq (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![w 0 - V * t, w 1])) :
    charneyObukhovBCOp (sol6StreamFun β kz H V F) t w = sol6BCFormula β kz H V F t w := by
  rw [sol6StreamFun_eq_separated]
  change charneyObukhovBCOp
      (separatedStreamFun (fun z ↦ Real.sinh (kz * z)) (sol6U β kz H V) V F) t w =
    sol6BCFormula β kz H V F t w
  rw [charneyObukhovBCOp_separatedStreamFun hF (contDiff_sinh_mul kz).contDiffAt
      (sol6U_contDiff β kz H V).contDiffAt,
    sol6_wronskian_eq β hkz hH V (w 2), sol6BCFormula_apply]
  ring

/-- Open-domain satisfaction of the rigid-lid / flat-bottom boundary conditions for Solution 6
when `kz ≠ 0` and `H ≠ 0`. -/
theorem sol6_satisfiesCharneyObukhovBCOn (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V : ℝ)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (sol6StreamFun β kz H V F) := by
  rw [sol6StreamFun_eq_separated]
  exact satisfiesCharneyObukhovBCOn_separatedStreamFun hF hdom (contDiff_sinh_mul kz)
    (sol6U_contDiff β kz H V) (sol6_wronskian_zero β hkz hH V) (sol6_wronskian_top β hkz hH V)

/-- Global satisfaction of the rigid-lid / flat-bottom boundary conditions for Solution 6
when `kz ≠ 0` and `H ≠ 0`. -/
theorem sol6_satisfiesCharneyObukhovBCOn_univ (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0)
    (V : ℝ) {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F) :
    SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol6StreamFun β kz H V F) :=
  sol6_satisfiesCharneyObukhovBCOn β hkz hH V (Ω := ⊤) (I := Set.univ) (Ωₕ := Set.univ)
    hF.contDiffOn fun _ _ _ _ ↦ trivial

/-- Combined PDE and boundary-condition theorem for Solution 6 on the physical ocean-slab domain
`oceanSlabDomain V H Ω` and `I × Ωₕ` when `kz ≠ 0` and `H ≠ 0`. -/
theorem sol6_solution_oceanSlab (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V : ℝ)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (kz ^ 2) Ω F)
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H Ω) (sol6StreamFun β kz H V F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol6StreamFun β kz H V F) :=
  ⟨sol6_isCharneyObukhovSolOn_oceanSlab β kz H V hF,
    sol6_satisfiesCharneyObukhovBCOn β hkz hH V hF.1 hdom⟩

/-- Combined theorem: for global `F` satisfying `IsPlanarHelmholtz (kz ^ 2) F` and non-degenerate
`kz ≠ 0`, `H ≠ 0`, Solution 6 solves the Charney–Obukhov equation globally and satisfies the
rigid-lid / flat-bottom boundary conditions everywhere. -/
theorem sol6_solution (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (kz ^ 2) F) :
    IsCharneyObukhovSolOn β Set.univ (sol6StreamFun β kz H V F) ∧
      SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol6StreamFun β kz H V F) :=
  ⟨sol6_isCharneyObukhovSolOn_univ β kz H V hF,
    sol6_satisfiesCharneyObukhovBCOn_univ β hkz hH V (contDiffOn_univ.mp hF.1)⟩

end Solution6

/-! ### 3. Solution 9 -/

section Solution9

/-- Denominator `sinh(kz H) H kz` appearing in the Solution 9 parameter `M` (`\eqref{eq30}`). -/
@[expose] def sol9Denom (kz H : ℝ) : ℝ :=
  Real.sinh (kz * H) * H * kz

/-- Definitional unfolding of `sol9Denom`. -/
theorem sol9Denom_def (kz H : ℝ) :
    sol9Denom kz H = Real.sinh (kz * H) * H * kz := rfl

/-- Evaluation formula for `sol9Denom`. -/
@[simp, grind =]
theorem sol9Denom_apply (kz H : ℝ) :
    sol9Denom kz H = Real.sinh (kz * H) * H * kz := rfl

/-- Boundary parameter `M` for Solution 9 (`\eqref{eq30}`). -/
@[expose] def sol9M (kz H : ℝ) : ℝ :=
  1 - 2 * (Real.cosh (kz * H) / sol9Denom kz H)

/-- Definitional unfolding of `sol9M`. -/
theorem sol9M_def (kz H : ℝ) :
    sol9M kz H = 1 - 2 * (Real.cosh (kz * H) / sol9Denom kz H) := rfl

/-- Evaluation formula for `sol9M`. -/
@[simp, grind =]
theorem sol9M_apply (kz H : ℝ) :
    sol9M kz H = 1 - 2 * (Real.cosh (kz * H) / sol9Denom kz H) := rfl

/-- Automatic non-vanishing of `sol9Denom kz H` whenever `kz ≠ 0` and `H ≠ 0`. -/
theorem sol9Denom_ne_zero {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) : sol9Denom kz H ≠ 0 := by
  rw [sol9Denom_def]
  exact mul_ne_zero (mul_ne_zero (Real.sinh_ne_zero.mpr (mul_ne_zero hkz hH)) hH) hkz

/-- Streamfunction of Solution 9 (`\eqref{eq29}`):
`cosh(kz z) F(x - V t, y) + (-1/2 β z^2 + 1/2 β H^2 M - V) y`. -/
@[expose] def sol9StreamFun (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.cosh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
    (-1 / 2 * β * q.2 2 ^ 2 + 1 / 2 * β * H ^ 2 * sol9M kz H - V) * q.2 1

/-- Definitional unfolding of `sol9StreamFun`. -/
theorem sol9StreamFun_def (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sol9StreamFun β kz H V F = fun q ↦
      Real.cosh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
        (-1 / 2 * β * q.2 2 ^ 2 + 1 / 2 * β * H ^ 2 * sol9M kz H - V) * q.2 1 := rfl

/-- Evaluation formula for `sol9StreamFun`. -/
@[simp, grind =]
theorem sol9StreamFun_apply (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    sol9StreamFun β kz H V F q =
      Real.cosh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
        (-1 / 2 * β * q.2 2 ^ 2 + 1 / 2 * β * H ^ 2 * sol9M kz H - V) * q.2 1 := rfl

/-- Representation of `sol9StreamFun` as a `separatedStreamFun`. -/
theorem sol9StreamFun_eq_separated (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sol9StreamFun β kz H V F =
      separatedStreamFun (fun z ↦ Real.cosh (kz * z))
        (fun z ↦ -1 / 2 * β * z ^ 2 + 1 / 2 * β * H ^ 2 * sol9M kz H - V) V F := by
  ext q; simp [sol9StreamFun_apply, separatedStreamFun_apply]

/-- Explicit boundary-condition operator formula for Solution 9 (`\eqref{eq31}`). -/
@[expose] def sol9BCFormula (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -1 / 2 * TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β *
    (-Real.sinh (kz * w 2) * kz * w 2 ^ 2 +
      Real.sinh (kz * w 2) * kz * H ^ 2 * sol9M kz H +
      2 * Real.cosh (kz * w 2) * w 2)

/-- Definitional unfolding of `sol9BCFormula`. -/
theorem sol9BCFormula_def (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) :
    sol9BCFormula β kz H V F t = fun w ↦
      -1 / 2 * TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β *
        (-Real.sinh (kz * w 2) * kz * w 2 ^ 2 +
          Real.sinh (kz * w 2) * kz * H ^ 2 * sol9M kz H +
          2 * Real.cosh (kz * w 2) * w 2) := rfl

/-- Evaluation formula for `sol9BCFormula`. -/
@[simp, grind =]
theorem sol9BCFormula_apply (β kz H V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    sol9BCFormula β kz H V F t w =
      -1 / 2 * TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β *
        (-Real.sinh (kz * w 2) * kz * w 2 ^ 2 +
          Real.sinh (kz * w 2) * kz * H ^ 2 * sol9M kz H +
          2 * Real.cosh (kz * w 2) * w 2) := rfl

private def sol9U (β kz H V z : ℝ) : ℝ :=
  -1 / 2 * β * z ^ 2 + 1 / 2 * β * H ^ 2 * sol9M kz H - V

private lemma sol9U_eq_quad (β kz H V : ℝ) :
    sol9U β kz H V =
      fun z ↦ (-1 / 2 * β) * z ^ 2 + 0 * z + (1 / 2 * β * H ^ 2 * sol9M kz H - V) := by
  ext z; simp only [sol9U]; ring

private lemma sol9U_contDiff (β kz H V : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (sol9U β kz H V) := by
  rw [sol9U_eq_quad]; exact contDiff_quad _ _ _

private lemma sol9U_hasDerivAt (β kz H V z : ℝ) :
    HasDerivAt (sol9U β kz H V) (-β * z) z := by
  rw [sol9U_eq_quad]; exact (hasDerivAt_quad _ _ _ z).congr_deriv (by ring)

private lemma sol9_ode (β kz H V z : ℝ) :
    -(V + sol9U β kz H V z) *
        (deriv (deriv (fun s ↦ Real.cosh (kz * s))) z - kz ^ 2 * Real.cosh (kz * z)) +
      Real.cosh (kz * z) * (deriv (deriv (sol9U β kz H V)) z + β) = 0 := by
  rw [deriv_deriv_cosh_mul, sol9U_eq_quad, deriv_deriv_quad]; ring

private lemma sol9_wronskian_eq (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V z : ℝ) :
    Real.cosh (kz * z) * deriv (sol9U β kz H V) z -
        deriv (fun s ↦ Real.cosh (kz * s)) z * (V + sol9U β kz H V z) =
      -1 / 2 * β *
        (-Real.sinh (kz * z) * kz * z ^ 2 + Real.sinh (kz * z) * kz * H ^ 2 * sol9M kz H +
          2 * Real.cosh (kz * z) * z) := by
  apply mul_right_cancel₀ (sol9Denom_ne_zero hkz hH)
  rw [(sol9U_hasDerivAt β kz H V z).deriv, (hasDerivAt_cosh_mul kz z).deriv]
  simp only [sol9U]; ring

private lemma sol9_wronskian_zero (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V : ℝ) :
    Real.cosh (kz * 0) * deriv (sol9U β kz H V) 0 -
        deriv (fun s ↦ Real.cosh (kz * s)) 0 * (V + sol9U β kz H V 0) = 0 := by
  rw [sol9_wronskian_eq β hkz hH V 0]; simp

private lemma sol9_wronskian_top (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V : ℝ) :
    Real.cosh (kz * H) * deriv (sol9U β kz H V) H -
        deriv (fun s ↦ Real.cosh (kz * s)) H * (V + sol9U β kz H V H) = 0 := by
  rw [sol9_wronskian_eq β hkz hH V H, sol9M_apply, sol9Denom_apply]
  have hmul : (Real.cosh (kz * H) / sol9Denom kz H) * sol9Denom kz H = Real.cosh (kz * H) :=
    div_mul_cancel₀ _ (sol9Denom_ne_zero hkz hH)
  rw [sol9Denom_apply] at hmul
  linear_combination (β * H) * hmul

/-- Solution 9 solves the (3 + 1)-dimensional Charney–Obukhov equation on `travelingWaveDomain V Ω`
whenever `F` satisfies the planar Helmholtz equation `∂₀² F + ∂₁² F + kz^2 F = 0` on `Ω`
(`\eqref{eq21}`). -/
theorem sol9_isCharneyObukhovSolOn (β kz H V : ℝ)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (kz ^ 2) Ω F) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω) (sol9StreamFun β kz H V F) := by
  rw [sol9StreamFun_eq_separated]
  exact isCharneyObukhovSolOn_separatedStreamFun hF (contDiff_cosh_mul kz)
    (sol9U_contDiff β kz H V) (sol9_ode β kz H V)

/-- Specialization of `sol9_isCharneyObukhovSolOn` to the physical ocean-slab domain
`oceanSlabDomain V H Ω`. -/
theorem sol9_isCharneyObukhovSolOn_oceanSlab (β kz H V : ℝ)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (kz ^ 2) Ω F) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H Ω) (sol9StreamFun β kz H V F) := by
  rw [sol9StreamFun_eq_separated]
  exact isCharneyObukhovSolOn_oceanSlab_separatedStreamFun hF (contDiff_cosh_mul kz)
    (sol9U_contDiff β kz H V) (sol9_ode β kz H V)

/-- Global specialization (`Ω = ⊤`) of `sol9_isCharneyObukhovSolOn` for
`IsPlanarHelmholtz (kz ^ 2) F`. -/
theorem sol9_isCharneyObukhovSolOn_univ (β kz H V : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (kz ^ 2) F) :
    IsCharneyObukhovSolOn β Set.univ (sol9StreamFun β kz H V F) := by
  simpa using sol9_isCharneyObukhovSolOn β kz H V hF

/-- Pointwise evaluation of `charneyObukhovBCOp` on Solution 9 at any $C^2$ point of `F` when
`kz ≠ 0` and `H ≠ 0` (`\eqref{eq31}`). -/
theorem sol9_charneyObukhovBCOp_eq (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![w 0 - V * t, w 1])) :
    charneyObukhovBCOp (sol9StreamFun β kz H V F) t w = sol9BCFormula β kz H V F t w := by
  rw [sol9StreamFun_eq_separated]
  change charneyObukhovBCOp
      (separatedStreamFun (fun z ↦ Real.cosh (kz * z)) (sol9U β kz H V) V F) t w =
    sol9BCFormula β kz H V F t w
  rw [charneyObukhovBCOp_separatedStreamFun hF (contDiff_cosh_mul kz).contDiffAt
      (sol9U_contDiff β kz H V).contDiffAt,
    sol9_wronskian_eq β hkz hH V (w 2), sol9BCFormula_apply]
  ring

/-- Open-domain satisfaction of the rigid-lid / flat-bottom boundary conditions for Solution 9
when `kz ≠ 0` and `H ≠ 0`. -/
theorem sol9_satisfiesCharneyObukhovBCOn (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V : ℝ)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (sol9StreamFun β kz H V F) := by
  rw [sol9StreamFun_eq_separated]
  exact satisfiesCharneyObukhovBCOn_separatedStreamFun hF hdom (contDiff_cosh_mul kz)
    (sol9U_contDiff β kz H V) (sol9_wronskian_zero β hkz hH V) (sol9_wronskian_top β hkz hH V)

/-- Global satisfaction of the rigid-lid / flat-bottom boundary conditions for Solution 9
when `kz ≠ 0` and `H ≠ 0`. -/
theorem sol9_satisfiesCharneyObukhovBCOn_univ (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0)
    (V : ℝ) {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F) :
    SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol9StreamFun β kz H V F) :=
  sol9_satisfiesCharneyObukhovBCOn β hkz hH V (Ω := ⊤) (I := Set.univ) (Ωₕ := Set.univ)
    hF.contDiffOn fun _ _ _ _ ↦ trivial

/-- Combined PDE and boundary-condition theorem for Solution 9 on the physical ocean-slab domain
`oceanSlabDomain V H Ω` and `I × Ωₕ` when `kz ≠ 0` and `H ≠ 0`. -/
theorem sol9_solution_oceanSlab (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V : ℝ)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (kz ^ 2) Ω F)
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H Ω) (sol9StreamFun β kz H V F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol9StreamFun β kz H V F) :=
  ⟨sol9_isCharneyObukhovSolOn_oceanSlab β kz H V hF,
    sol9_satisfiesCharneyObukhovBCOn β hkz hH V hF.1 hdom⟩

/-- Combined theorem: for global `F` satisfying `IsPlanarHelmholtz (kz ^ 2) F` and non-degenerate
`kz ≠ 0`, `H ≠ 0`, Solution 9 solves the Charney–Obukhov equation globally and satisfies the
rigid-lid / flat-bottom boundary conditions everywhere. -/
theorem sol9_solution (β : ℝ) {kz H : ℝ} (hkz : kz ≠ 0) (hH : H ≠ 0) (V : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (kz ^ 2) F) :
    IsCharneyObukhovSolOn β Set.univ (sol9StreamFun β kz H V F) ∧
      SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol9StreamFun β kz H V F) :=
  ⟨sol9_isCharneyObukhovSolOn_univ β kz H V hF,
    sol9_satisfiesCharneyObukhovBCOn_univ β hkz hH V (contDiffOn_univ.mp hF.1)⟩

end Solution9

end Papers.arxiv_2305_11893
