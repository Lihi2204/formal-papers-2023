module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Goloveshkin, A. G. Kudryavtsev, N. N.
   Myagkov, "Solutions of the (3 + 1) dimensional Charney-Obukhov equation for the ocean, Part
   I: case of ``separation'' of variables", arXiv:2305.11893 (v1),
   https://arxiv.org/abs/2305.11893v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11893.Defs
public import Papers.arxiv_2305_11893.PlanarHelmholtz
public import Papers.arxiv_2305_11893.SeparationOfVariables

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Mixed Hyperbolic-Cosine Exact Solutions of the Charney–Obukhov Equation

Formalization of Solutions 7 and 8 from V. A. Goloveshkin, A. G. Kudryavtsev, and N. N. Myagkov,
*Solutions of the (3 + 1) dimensional Charney-Obukhov equation for the ocean, Part I: case of
``separation'' of variables* (`arXiv:2305.11893v1`), proved under standard Lean axioms.

Both families pair `cosh(kz z)` with a trigonometric (Solution 7, `K^2 = -kz^2 + Kr^2`) or
hyperbolic (Solution 8, `K^2 = kz^2 - Kr^2`) zonal background flow `U(z)`. All divisions
(`K ≠ 0`, `sol7Denom kz K H ≠ 0`, `sol8Denom kz K H ≠ 0`) are guarded explicitly, and
`sol8Denom_ne_zero` proves automatic nonvanishing for `H ≠ 0`, `Kr ≠ 0`, `K ≠ 0`,
`K^2 = kz^2 - Kr^2`.

## Source correspondence

From `main.tex` (`arXiv:2305.11893v1`):
- Solution 7, `\eqref{eq23}`–`\eqref{eq25}` (lines 289–317): `sol7Denom`, `sol7M`,
  `sol7StreamFun`, `sol7BCFormula`, `sol7_isCharneyObukhovSolOn`, `sol7_charneyObukhovBCOp_eq`,
  `sol7_satisfiesCharneyObukhovBCOn`, `sol7_solution`, `sol7_solution_oceanSlab`,
  `sol7_solution_univ`.
- Solution 8, `\eqref{eq26}`–`\eqref{eq28}` (lines 319–348): `sol8Denom`, `sol8M`,
  `sol8StreamFun`, `sol8BCFormula`, `sol8Denom_ne_zero`, `sol8_isCharneyObukhovSolOn`,
  `sol8_charneyObukhovBCOp_eq`, `sol8_satisfiesCharneyObukhovBCOn`, `sol8_solution`,
  `sol8_solution_oceanSlab`, `sol8_solution_univ`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11893

/-! ### 1. Private Trigonometric and Hyperbolic Calculus Helpers -/

section Helpers

private lemma contDiff_cosh_mul (c : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun z ↦ Real.cosh (c * z)) :=
  Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

private lemma contDiff_cos_mul (c : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun z ↦ Real.cos (c * z)) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private lemma hasDerivAt_sinh_mul (c z : ℝ) :
    HasDerivAt (fun s ↦ Real.sinh (c * s)) (c * Real.cosh (c * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul c).sinh

private lemma hasDerivAt_cosh_mul (c z : ℝ) :
    HasDerivAt (fun s ↦ Real.cosh (c * s)) (c * Real.sinh (c * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul c).cosh

private lemma hasDerivAt_sin_mul (c z : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (c * s)) (c * Real.cos (c * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul c).sin

private lemma hasDerivAt_cos_mul (c z : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (c * s)) (-c * Real.sin (c * z)) z := by
  simpa [mul_comm, neg_mul] using ((hasDerivAt_id z).const_mul c).cos

private lemma deriv_deriv_cosh_mul (c z : ℝ) :
    deriv (deriv (fun s ↦ Real.cosh (c * s))) z = c ^ 2 * Real.cosh (c * z) := by
  have h1 : deriv (fun s ↦ Real.cosh (c * s)) = fun s ↦ c * Real.sinh (c * s) :=
    funext fun s ↦ (hasDerivAt_cosh_mul c s).deriv
  rw [h1, ((hasDerivAt_sinh_mul c z).const_mul c).deriv]
  ring

private lemma abs_lt_abs_of_sq_eq_sub_sq {kz Kr K : ℝ} (hK : K ^ 2 = kz ^ 2 - Kr ^ 2)
    (hKr : Kr ≠ 0) : |K| < |kz| := by
  have hKr2 : 0 < Kr ^ 2 := sq_pos_of_ne_zero hKr
  exact sq_lt_sq.mp (by linarith)

end Helpers

/-! ### 2. Hyperbolic-Cosine / Trigonometric Family -/

section Solution7

/-- Boundary-condition denominator for the cosh–trigonometric background-flow amplitude. -/
@[expose] def sol7Denom (kz K H : ℝ) : ℝ :=
  Real.sinh (kz * H) * kz * Real.cos (K * H) + K * Real.cosh (kz * H) * Real.sin (K * H)
/-- Definitional unfolding of `sol7Denom`. -/
theorem sol7Denom_def (kz K H : ℝ) : sol7Denom kz K H =
    Real.sinh (kz * H) * kz * Real.cos (K * H) + K * Real.cosh (kz * H) * Real.sin (K * H) := rfl
/-- Evaluation formula for `sol7Denom`. -/
@[simp, grind =] theorem sol7Denom_apply (kz K H : ℝ) : sol7Denom kz K H =
    Real.sinh (kz * H) * kz * Real.cos (K * H) + K * Real.cosh (kz * H) * Real.sin (K * H) := rfl

/-- Background-flow amplitude constant `M` for `sol7StreamFun`. -/
@[expose] def sol7M (kz K H : ℝ) : ℝ := (Real.sinh (kz * H) * kz) / sol7Denom kz K H
/-- Definitional unfolding of `sol7M`. -/
theorem sol7M_def (kz K H : ℝ) :
    sol7M kz K H = (Real.sinh (kz * H) * kz) / sol7Denom kz K H := rfl
/-- Evaluation formula for `sol7M`. -/
@[simp, grind =] theorem sol7M_apply (kz K H : ℝ) :
    sol7M kz K H = (Real.sinh (kz * H) * kz) / sol7Denom kz K H := rfl

/-- Geostrophic streamfunction combining a `cosh(kz z)` vertical mode with a cosine zonal
background flow. -/
@[expose] def sol7StreamFun (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.cosh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
    (β * (Real.cos (K * q.2 2) * sol7M kz K H - 1) / K ^ 2 - V) * q.2 1
/-- Definitional unfolding of `sol7StreamFun`. -/
theorem sol7StreamFun_def (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : sol7StreamFun β V kz K H F q =
    Real.cosh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
      (β * (Real.cos (K * q.2 2) * sol7M kz K H - 1) / K ^ 2 - V) * q.2 1 := rfl
/-- Evaluation formula for `sol7StreamFun`. -/
@[simp, grind =] theorem sol7StreamFun_apply (β V kz K H : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    sol7StreamFun β V kz K H F q =
      Real.cosh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
        (β * (Real.cos (K * q.2 2) * sol7M kz K H - 1) / K ^ 2 - V) * q.2 1 := rfl

/-- Separated-variable form of `sol7StreamFun`. -/
theorem sol7StreamFun_eq_separated (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sol7StreamFun β V kz K H F = separatedStreamFun (fun z ↦ Real.cosh (kz * z))
      (fun z ↦ β * (Real.cos (K * z) * sol7M kz K H - 1) / K ^ 2 - V) V F := by
  ext q; simp only [sol7StreamFun_apply, separatedStreamFun_apply]

/-- Closed-form boundary-condition operator expression for `sol7StreamFun`. -/
@[expose] def sol7BCFormula (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K ^ (-2 : ℤ) *
    (Real.sinh (kz * w 2) * kz * Real.cos (K * w 2) * sol7M kz K H -
      Real.sinh (kz * w 2) * kz + Real.cosh (kz * w 2) * K * Real.sin (K * w 2) * sol7M kz K H)
/-- Definitional unfolding of `sol7BCFormula`. -/
theorem sol7BCFormula_def (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : sol7BCFormula β V kz K H F t w =
    -TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K ^ (-2 : ℤ) *
      (Real.sinh (kz * w 2) * kz * Real.cos (K * w 2) * sol7M kz K H -
        Real.sinh (kz * w 2) * kz +
        Real.cosh (kz * w 2) * K * Real.sin (K * w 2) * sol7M kz K H) := rfl
/-- Evaluation formula for `sol7BCFormula`. -/
@[simp, grind =] theorem sol7BCFormula_apply (β V kz K H : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    sol7BCFormula β V kz K H F t w =
      -TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K ^ (-2 : ℤ) *
        (Real.sinh (kz * w 2) * kz * Real.cos (K * w 2) * sol7M kz K H -
          Real.sinh (kz * w 2) * kz +
          Real.cosh (kz * w 2) * K * Real.sin (K * w 2) * sol7M kz K H) := rfl

private lemma sol7_U_contDiff (β V K M : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun z ↦ β * (Real.cos (K * z) * M - 1) / K ^ 2 - V) :=
  ((contDiff_const.mul (((contDiff_cos_mul K).mul contDiff_const).sub
    contDiff_const)).div_const _).sub contDiff_const

private lemma sol7_U_hasDerivAt (β V K M z : ℝ) :
    HasDerivAt (fun s ↦ β * (Real.cos (K * s) * M - 1) / K ^ 2 - V)
      (β * (-K * Real.sin (K * z) * M) / K ^ 2) z :=
  (((((hasDerivAt_cos_mul K z).mul_const M).sub_const 1).const_mul β).div_const _).sub_const V

private lemma sol7_U_deriv_deriv (β V K M z : ℝ) :
    deriv (deriv (fun s ↦ β * (Real.cos (K * s) * M - 1) / K ^ 2 - V)) z =
      β * (-(K ^ 2) * Real.cos (K * z) * M) / K ^ 2 := by
  have h1 : deriv (fun s ↦ β * (Real.cos (K * s) * M - 1) / K ^ 2 - V) =
      fun s ↦ β * (-K * Real.sin (K * s) * M) / K ^ 2 :=
    funext fun s ↦ (sol7_U_hasDerivAt β V K M s).deriv
  have h2 :=
    ((((hasDerivAt_sin_mul K z).const_mul (-K)).mul_const M).const_mul β).div_const (K ^ 2)
  rw [h1, h2.deriv]; ring

private lemma sol7_ode {β V kz Kr K H : ℝ} (hK : K ^ 2 = -kz ^ 2 + Kr ^ 2)
    (hK_ne : K ≠ 0) (hden : sol7Denom kz K H ≠ 0) (z : ℝ) :
    -(V + (β * (Real.cos (K * z) * sol7M kz K H - 1) / K ^ 2 - V)) *
        (deriv (deriv (fun s ↦ Real.cosh (kz * s))) z - Kr ^ 2 * Real.cosh (kz * z)) +
      Real.cosh (kz * z) *
        (deriv (deriv (fun s ↦ β * (Real.cos (K * s) * sol7M kz K H - 1) / K ^ 2 - V)) z +
          β) = 0 := by
  rw [deriv_deriv_cosh_mul, sol7_U_deriv_deriv, sol7M_apply]
  have hKr2 : Kr ^ 2 = K ^ 2 + kz ^ 2 := by linarith
  rw [hKr2]; field_simp [hK_ne, hden]; ring

private lemma sol7_wronskian_eq (β V kz K H z : ℝ)
    (hK_ne : K ≠ 0) (hden : sol7Denom kz K H ≠ 0) :
    Real.cosh (kz * z) *
        deriv (fun s ↦ β * (Real.cos (K * s) * sol7M kz K H - 1) / K ^ 2 - V) z -
      deriv (fun s ↦ Real.cosh (kz * s)) z *
        (V + (β * (Real.cos (K * z) * sol7M kz K H - 1) / K ^ 2 - V)) =
      -β * K ^ (-2 : ℤ) *
        (Real.sinh (kz * z) * kz * Real.cos (K * z) * sol7M kz K H -
          Real.sinh (kz * z) * kz +
          Real.cosh (kz * z) * K * Real.sin (K * z) * sol7M kz K H) := by
  rw [(sol7_U_hasDerivAt β V K (sol7M kz K H) z).deriv, (hasDerivAt_cosh_mul kz z).deriv,
    sol7M_apply, show K ^ (-2 : ℤ) = (K ^ (2 : ℕ))⁻¹ by norm_num]
  field_simp [hK_ne, hden]; ring

/-- `sol7StreamFun` solves the Charney–Obukhov equation on `travelingWaveDomain V Ω` whenever `F`
solves the planar Helmholtz equation with eigenvalue `Kr^2` on `Ω`, `K^2 = -kz^2 + Kr^2`,
`K ≠ 0`, and `sol7Denom kz K H ≠ 0`. -/
theorem sol7_isCharneyObukhovSolOn {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    (hK : K ^ 2 = -kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol7Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω) (sol7StreamFun β V kz K H F) := by
  rw [sol7StreamFun_eq_separated]
  exact isCharneyObukhovSolOn_separatedStreamFun hF (contDiff_cosh_mul kz)
    (sol7_U_contDiff β V K (sol7M kz K H)) (sol7_ode hK hK_ne hden)

/-- Global specialization (`Ω = ⊤`) of `sol7_isCharneyObukhovSolOn`. -/
theorem sol7_isCharneyObukhovSolOn_univ {β V kz Kr K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (Kr ^ 2) F)
    (hK : K ^ 2 = -kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol7Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β Set.univ (sol7StreamFun β V kz K H F) := by
  simpa using sol7_isCharneyObukhovSolOn hF hK hK_ne hden

/-- Pointwise evaluation of `charneyObukhovBCOp` on `sol7StreamFun` matches `sol7BCFormula` when
`K ≠ 0` and `sol7Denom kz K H ≠ 0`. -/
theorem sol7_charneyObukhovBCOp_eq (β V kz K H : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![w 0 - V * t, w 1]))
    (hK_ne : K ≠ 0) (hden : sol7Denom kz K H ≠ 0) :
    charneyObukhovBCOp (sol7StreamFun β V kz K H F) t w = sol7BCFormula β V kz K H F t w := by
  rw [sol7StreamFun_eq_separated, charneyObukhovBCOp_separatedStreamFun hF
    (contDiff_cosh_mul kz).contDiffAt (sol7_U_contDiff β V K (sol7M kz K H)).contDiffAt,
    sol7_wronskian_eq β V kz K H (w 2) hK_ne hden, sol7BCFormula_apply]
  ring

/-- `sol7StreamFun` satisfies the flat-bottom (`z = 0`) and rigid-lid (`z = H`) boundary
conditions on `I × Ωₕ` whenever `K ≠ 0`, `sol7Denom kz K H ≠ 0`, and the traveling-wave image of
`I × Ωₕ` lies in `Ω`. -/
theorem sol7_satisfiesCharneyObukhovBCOn {β V kz K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK_ne : K ≠ 0) (hden : sol7Denom kz K H ≠ 0) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (sol7StreamFun β V kz K H F) := by
  rw [sol7StreamFun_eq_separated]
  refine satisfiesCharneyObukhovBCOn_separatedStreamFun hF hdom
    (contDiff_cosh_mul kz) (sol7_U_contDiff β V K (sol7M kz K H)) ?_ ?_
  · rw [sol7_wronskian_eq β V kz K H 0 hK_ne hden]; simp
  · rw [sol7_wronskian_eq β V kz K H H hK_ne hden]
    have hmul : sol7Denom kz K H * sol7M kz K H = Real.sinh (kz * H) * kz := by
      rw [sol7M_apply, mul_comm, div_mul_cancel₀ _ hden]
    rw [sol7Denom_apply] at hmul
    linear_combination -(β * K ^ (-2 : ℤ)) * hmul

/-- Global specialization (`Ω = ⊤`, `I = Set.univ`, `Ωₕ = Set.univ`) of
`sol7_satisfiesCharneyObukhovBCOn`. -/
theorem sol7_satisfiesCharneyObukhovBCOn_univ {β V kz K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F)
    (hK_ne : K ≠ 0) (hden : sol7Denom kz K H ≠ 0) :
    SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol7StreamFun β V kz K H F) :=
  sol7_satisfiesCharneyObukhovBCOn (Ω := ⊤) hF.contDiffOn (fun _ _ _ _ ↦ trivial) hK_ne hden

/-- Combined PDE and boundary-condition theorem for `sol7StreamFun` on `travelingWaveDomain V Ω`
and `I × Ωₕ`. -/
theorem sol7_solution {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK : K ^ 2 = -kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol7Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω) (sol7StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol7StreamFun β V kz K H F) :=
  ⟨sol7_isCharneyObukhovSolOn hF hK hK_ne hden,
    sol7_satisfiesCharneyObukhovBCOn hF.1 hdom hK_ne hden⟩

/-- Combined PDE and boundary-condition theorem for `sol7StreamFun` on the physical ocean-slab
domain `oceanSlabDomain V H Ω` and `I × Ωₕ`. -/
theorem sol7_solution_oceanSlab {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK : K ^ 2 = -kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol7Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H Ω) (sol7StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol7StreamFun β V kz K H F) := by
  refine ⟨?_, sol7_satisfiesCharneyObukhovBCOn hF.1 hdom hK_ne hden⟩
  rw [sol7StreamFun_eq_separated]
  exact isCharneyObukhovSolOn_oceanSlab_separatedStreamFun hF (contDiff_cosh_mul kz)
    (sol7_U_contDiff β V K (sol7M kz K H)) (sol7_ode hK hK_ne hden)

/-- Global combined PDE and boundary-condition theorem for `sol7StreamFun`. -/
theorem sol7_solution_univ {β V kz Kr K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (Kr ^ 2) F)
    (hK : K ^ 2 = -kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol7Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β Set.univ (sol7StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol7StreamFun β V kz K H F) :=
  ⟨sol7_isCharneyObukhovSolOn_univ hF hK hK_ne hden,
    sol7_satisfiesCharneyObukhovBCOn_univ (hF.contDiff_top.of_le le_top) hK_ne hden⟩

end Solution7

/-! ### 3. Hyperbolic-Cosine / Hyperbolic Family -/

section Solution8

/-- Boundary-condition denominator for the cosh–hyperbolic background-flow amplitude. -/
@[expose] def sol8Denom (kz K H : ℝ) : ℝ :=
  -Real.sinh (kz * H) * kz * Real.cosh (K * H) + K * Real.cosh (kz * H) * Real.sinh (K * H)
/-- Definitional unfolding of `sol8Denom`. -/
theorem sol8Denom_def (kz K H : ℝ) : sol8Denom kz K H =
    -Real.sinh (kz * H) * kz * Real.cosh (K * H) + K * Real.cosh (kz * H) * Real.sinh (K * H) :=
  rfl
/-- Evaluation formula for `sol8Denom`. -/
@[simp, grind =] theorem sol8Denom_apply (kz K H : ℝ) : sol8Denom kz K H =
    -Real.sinh (kz * H) * kz * Real.cosh (K * H) + K * Real.cosh (kz * H) * Real.sinh (K * H) :=
  rfl

/-- Background-flow amplitude constant `M` for `sol8StreamFun`. -/
@[expose] def sol8M (kz K H : ℝ) : ℝ := (Real.sinh (kz * H) * kz) / sol8Denom kz K H
/-- Definitional unfolding of `sol8M`. -/
theorem sol8M_def (kz K H : ℝ) :
    sol8M kz K H = (Real.sinh (kz * H) * kz) / sol8Denom kz K H := rfl
/-- Evaluation formula for `sol8M`. -/
@[simp, grind =] theorem sol8M_apply (kz K H : ℝ) :
    sol8M kz K H = (Real.sinh (kz * H) * kz) / sol8Denom kz K H := rfl

/-- Geostrophic streamfunction combining a `cosh(kz z)` vertical mode with a hyperbolic-cosine
zonal background flow. -/
@[expose] def sol8StreamFun (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.cosh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
    (β * (Real.cosh (K * q.2 2) * sol8M kz K H + 1) / K ^ 2 - V) * q.2 1
/-- Definitional unfolding of `sol8StreamFun`. -/
theorem sol8StreamFun_def (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : sol8StreamFun β V kz K H F q =
    Real.cosh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
      (β * (Real.cosh (K * q.2 2) * sol8M kz K H + 1) / K ^ 2 - V) * q.2 1 := rfl
/-- Evaluation formula for `sol8StreamFun`. -/
@[simp, grind =] theorem sol8StreamFun_apply (β V kz K H : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    sol8StreamFun β V kz K H F q =
      Real.cosh (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
        (β * (Real.cosh (K * q.2 2) * sol8M kz K H + 1) / K ^ 2 - V) * q.2 1 := rfl

/-- Separated-variable form of `sol8StreamFun`. -/
theorem sol8StreamFun_eq_separated (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sol8StreamFun β V kz K H F = separatedStreamFun (fun z ↦ Real.cosh (kz * z))
      (fun z ↦ β * (Real.cosh (K * z) * sol8M kz K H + 1) / K ^ 2 - V) V F := by
  ext q; simp only [sol8StreamFun_apply, separatedStreamFun_apply]

/-- Closed-form boundary-condition operator expression for `sol8StreamFun`. -/
@[expose] def sol8BCFormula (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K ^ (-2 : ℤ) *
    (-Real.sinh (kz * w 2) * kz * Real.cosh (K * w 2) * sol8M kz K H -
      Real.sinh (kz * w 2) * kz + Real.cosh (kz * w 2) * K * Real.sinh (K * w 2) * sol8M kz K H)
/-- Definitional unfolding of `sol8BCFormula`. -/
theorem sol8BCFormula_def (β V kz K H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : sol8BCFormula β V kz K H F t w =
    TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K ^ (-2 : ℤ) *
      (-Real.sinh (kz * w 2) * kz * Real.cosh (K * w 2) * sol8M kz K H -
        Real.sinh (kz * w 2) * kz +
        Real.cosh (kz * w 2) * K * Real.sinh (K * w 2) * sol8M kz K H) := rfl
/-- Evaluation formula for `sol8BCFormula`. -/
@[simp, grind =] theorem sol8BCFormula_apply (β V kz K H : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    sol8BCFormula β V kz K H F t w =
      TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K ^ (-2 : ℤ) *
        (-Real.sinh (kz * w 2) * kz * Real.cosh (K * w 2) * sol8M kz K H -
          Real.sinh (kz * w 2) * kz +
          Real.cosh (kz * w 2) * K * Real.sinh (K * w 2) * sol8M kz K H) := rfl

private lemma sol8Denom_neg_kz (kz K H : ℝ) : sol8Denom (-kz) K H = sol8Denom kz K H := by
  simp only [sol8Denom_apply, neg_mul, Real.cosh_neg, Real.sinh_neg]; ring

private lemma sol8Denom_neg_K (kz K H : ℝ) : sol8Denom kz (-K) H = sol8Denom kz K H := by
  simp only [sol8Denom_apply, neg_mul, Real.cosh_neg, Real.sinh_neg]; ring

private lemma sol8Denom_neg_H (kz K H : ℝ) : sol8Denom kz K (-H) = -sol8Denom kz K H := by
  simp only [sol8Denom_apply, mul_neg, Real.cosh_neg, Real.sinh_neg]; ring

private lemma abs_sol8Denom (kz K H : ℝ) :
    |sol8Denom kz K H| = |sol8Denom (|kz|) (|K|) (|H|)| := by
  rcases abs_cases kz with ⟨hkz, _⟩ | ⟨hkz, _⟩ <;>
  rcases abs_cases K with ⟨hK, _⟩ | ⟨hK, _⟩ <;>
  rcases abs_cases H with ⟨hH, _⟩ | ⟨hH, _⟩ <;>
  simp only [hkz, hK, hH, sol8Denom_neg_kz, sol8Denom_neg_K, sol8Denom_neg_H, abs_neg]

/-- The denominator `sol8Denom kz K H` never vanishes whenever `H ≠ 0`, `Kr ≠ 0`, `K ≠ 0`, and
`K^2 = kz^2 - Kr^2`. -/
theorem sol8Denom_ne_zero {kz Kr K H : ℝ} (hH : H ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2)
    (hK_ne : K ≠ 0) (hKr : Kr ≠ 0) : sol8Denom kz K H ≠ 0 := by
  have hH_pos : 0 < |H| := abs_pos.mpr hH
  have hK_pos : 0 < |K| := abs_pos.mpr hK_ne
  have hK_lt : |K| < |kz| := abs_lt_abs_of_sq_eq_sub_sq hK hKr
  have hxy : |K| * |H| < |kz| * |H| := mul_lt_mul_of_pos_right hK_lt hH_pos
  have hsh : Real.sinh (|K| * |H|) * Real.cosh (|kz| * |H|) <
      Real.sinh (|kz| * |H|) * Real.cosh (|K| * |H|) := by
    have hdiff : Real.sinh (|kz| * |H|) * Real.cosh (|K| * |H|) -
        Real.sinh (|K| * |H|) * Real.cosh (|kz| * |H|) =
        Real.sinh (|kz| * |H| - |K| * |H|) := by rw [Real.sinh_sub]; ring
    have hpos : 0 < Real.sinh (|kz| * |H| - |K| * |H|) :=
      Real.sinh_pos_iff.mpr (sub_pos.mpr hxy)
    linarith
  have hpos_prod : 0 < Real.sinh (|K| * |H|) * Real.cosh (|kz| * |H|) :=
    mul_pos (Real.sinh_pos_iff.mpr (mul_pos hK_pos hH_pos)) (Real.cosh_pos _)
  have hmul : |K| * (Real.sinh (|K| * |H|) * Real.cosh (|kz| * |H|)) <
      |kz| * (Real.sinh (|kz| * |H|) * Real.cosh (|K| * |H|)) :=
    mul_lt_mul' hK_lt.le hsh hpos_prod.le (hK_pos.trans hK_lt)
  have hneg : sol8Denom |kz| |K| |H| < 0 := by rw [sol8Denom_apply]; linarith
  intro h0
  have habs := abs_sol8Denom kz K H
  rw [h0, abs_zero] at habs
  exact hneg.ne (abs_eq_zero.mp habs.symm)

private lemma sol8_U_contDiff (β V K M : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun z ↦ β * (Real.cosh (K * z) * M + 1) / K ^ 2 - V) :=
  ((contDiff_const.mul (((contDiff_cosh_mul K).mul contDiff_const).add
    contDiff_const)).div_const _).sub contDiff_const

private lemma sol8_U_hasDerivAt (β V K M z : ℝ) :
    HasDerivAt (fun s ↦ β * (Real.cosh (K * s) * M + 1) / K ^ 2 - V)
      (β * (K * Real.sinh (K * z) * M) / K ^ 2) z :=
  (((((hasDerivAt_cosh_mul K z).mul_const M).add_const 1).const_mul β).div_const _).sub_const V

private lemma sol8_U_deriv_deriv (β V K M z : ℝ) :
    deriv (deriv (fun s ↦ β * (Real.cosh (K * s) * M + 1) / K ^ 2 - V)) z =
      β * (K ^ 2 * Real.cosh (K * z) * M) / K ^ 2 := by
  have h1 : deriv (fun s ↦ β * (Real.cosh (K * s) * M + 1) / K ^ 2 - V) =
      fun s ↦ β * (K * Real.sinh (K * s) * M) / K ^ 2 :=
    funext fun s ↦ (sol8_U_hasDerivAt β V K M s).deriv
  have h2 :=
    ((((hasDerivAt_sinh_mul K z).const_mul K).mul_const M).const_mul β).div_const (K ^ 2)
  rw [h1, h2.deriv]; ring

private lemma sol8_ode {β V kz Kr K H : ℝ} (hK : K ^ 2 = kz ^ 2 - Kr ^ 2)
    (hK_ne : K ≠ 0) (hden : sol8Denom kz K H ≠ 0) (z : ℝ) :
    -(V + (β * (Real.cosh (K * z) * sol8M kz K H + 1) / K ^ 2 - V)) *
        (deriv (deriv (fun s ↦ Real.cosh (kz * s))) z - Kr ^ 2 * Real.cosh (kz * z)) +
      Real.cosh (kz * z) *
        (deriv (deriv (fun s ↦ β * (Real.cosh (K * s) * sol8M kz K H + 1) / K ^ 2 - V)) z +
          β) = 0 := by
  rw [deriv_deriv_cosh_mul, sol8_U_deriv_deriv, sol8M_apply]
  have hKr2 : Kr ^ 2 = kz ^ 2 - K ^ 2 := by linarith
  rw [hKr2]; field_simp [hK_ne, hden]; ring

private lemma sol8_wronskian_eq (β V kz K H z : ℝ)
    (hK_ne : K ≠ 0) (hden : sol8Denom kz K H ≠ 0) :
    Real.cosh (kz * z) *
        deriv (fun s ↦ β * (Real.cosh (K * s) * sol8M kz K H + 1) / K ^ 2 - V) z -
      deriv (fun s ↦ Real.cosh (kz * s)) z *
        (V + (β * (Real.cosh (K * z) * sol8M kz K H + 1) / K ^ 2 - V)) =
      β * K ^ (-2 : ℤ) *
        (-Real.sinh (kz * z) * kz * Real.cosh (K * z) * sol8M kz K H -
          Real.sinh (kz * z) * kz +
          Real.cosh (kz * z) * K * Real.sinh (K * z) * sol8M kz K H) := by
  rw [(sol8_U_hasDerivAt β V K (sol8M kz K H) z).deriv, (hasDerivAt_cosh_mul kz z).deriv,
    sol8M_apply, show K ^ (-2 : ℤ) = (K ^ (2 : ℕ))⁻¹ by norm_num]
  field_simp [hK_ne, hden]; ring

/-- `sol8StreamFun` solves the Charney–Obukhov equation on `travelingWaveDomain V Ω` whenever `F`
solves the planar Helmholtz equation with eigenvalue `Kr^2` on `Ω`, `K^2 = kz^2 - Kr^2`,
`K ≠ 0`, and `sol8Denom kz K H ≠ 0`. -/
theorem sol8_isCharneyObukhovSolOn_of_denom_ne_zero {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol8Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω) (sol8StreamFun β V kz K H F) := by
  rw [sol8StreamFun_eq_separated]
  exact isCharneyObukhovSolOn_separatedStreamFun hF (contDiff_cosh_mul kz)
    (sol8_U_contDiff β V K (sol8M kz K H)) (sol8_ode hK hK_ne hden)

/-- `sol8StreamFun` solves the Charney–Obukhov equation on `travelingWaveDomain V Ω`
unconditionally in `sol8Denom` under `H ≠ 0`, `Kr ≠ 0`, `K^2 = kz^2 - Kr^2`, and `K ≠ 0`. -/
theorem sol8_isCharneyObukhovSolOn {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    (hH : H ≠ 0) (hKr : Kr ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω) (sol8StreamFun β V kz K H F) :=
  sol8_isCharneyObukhovSolOn_of_denom_ne_zero hF hK hK_ne (sol8Denom_ne_zero hH hK hK_ne hKr)

/-- Global specialization (`Ω = ⊤`) of `sol8_isCharneyObukhovSolOn`. -/
theorem sol8_isCharneyObukhovSolOn_univ {β V kz Kr K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (Kr ^ 2) F)
    (hH : H ≠ 0) (hKr : Kr ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β Set.univ (sol8StreamFun β V kz K H F) := by
  simpa using sol8_isCharneyObukhovSolOn hF hH hKr hK hK_ne

/-- Pointwise evaluation of `charneyObukhovBCOp` on `sol8StreamFun` matches `sol8BCFormula` when
`K ≠ 0` and `sol8Denom kz K H ≠ 0`. -/
theorem sol8_charneyObukhovBCOp_eq (β V kz K H : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![w 0 - V * t, w 1]))
    (hK_ne : K ≠ 0) (hden : sol8Denom kz K H ≠ 0) :
    charneyObukhovBCOp (sol8StreamFun β V kz K H F) t w = sol8BCFormula β V kz K H F t w := by
  rw [sol8StreamFun_eq_separated, charneyObukhovBCOp_separatedStreamFun hF
    (contDiff_cosh_mul kz).contDiffAt (sol8_U_contDiff β V K (sol8M kz K H)).contDiffAt,
    sol8_wronskian_eq β V kz K H (w 2) hK_ne hden, sol8BCFormula_apply]
  ring

/-- `sol8StreamFun` satisfies the flat-bottom (`z = 0`) and rigid-lid (`z = H`) boundary
conditions on `I × Ωₕ` whenever `K ≠ 0`, `sol8Denom kz K H ≠ 0`, and the traveling-wave image of
`I × Ωₕ` lies in `Ω`. -/
theorem sol8_satisfiesCharneyObukhovBCOn_of_denom_ne_zero {β V kz K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK_ne : K ≠ 0) (hden : sol8Denom kz K H ≠ 0) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (sol8StreamFun β V kz K H F) := by
  rw [sol8StreamFun_eq_separated]
  refine satisfiesCharneyObukhovBCOn_separatedStreamFun hF hdom
    (contDiff_cosh_mul kz) (sol8_U_contDiff β V K (sol8M kz K H)) ?_ ?_
  · rw [sol8_wronskian_eq β V kz K H 0 hK_ne hden]; simp
  · rw [sol8_wronskian_eq β V kz K H H hK_ne hden]
    have hmul : sol8Denom kz K H * sol8M kz K H = Real.sinh (kz * H) * kz := by
      rw [sol8M_apply, mul_comm, div_mul_cancel₀ _ hden]
    rw [sol8Denom_apply] at hmul
    linear_combination (β * K ^ (-2 : ℤ)) * hmul

/-- `sol8StreamFun` satisfies the flat-bottom (`z = 0`) and rigid-lid (`z = H`) boundary
conditions on `I × Ωₕ` unconditionally in `sol8Denom` under `H ≠ 0`, `Kr ≠ 0`, `K^2 = kz^2 - Kr^2`,
and `K ≠ 0`. -/
theorem sol8_satisfiesCharneyObukhovBCOn {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiffOn ℝ 2 F Ω)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hH : H ≠ 0) (hKr : Kr ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (sol8StreamFun β V kz K H F) :=
  sol8_satisfiesCharneyObukhovBCOn_of_denom_ne_zero hF hdom hK_ne
    (sol8Denom_ne_zero hH hK hK_ne hKr)

/-- Global specialization (`Ω = ⊤`, `I = Set.univ`, `Ωₕ = Set.univ`) of
`sol8_satisfiesCharneyObukhovBCOn_of_denom_ne_zero`. -/
theorem sol8_satisfiesCharneyObukhovBCOn_univ_of_denom_ne_zero {β V kz K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F)
    (hK_ne : K ≠ 0) (hden : sol8Denom kz K H ≠ 0) :
    SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol8StreamFun β V kz K H F) :=
  sol8_satisfiesCharneyObukhovBCOn_of_denom_ne_zero (Ω := ⊤) hF.contDiffOn
    (fun _ _ _ _ ↦ trivial) hK_ne hden

/-- Global specialization (`Ω = ⊤`, `I = Set.univ`, `Ωₕ = Set.univ`) of
`sol8_satisfiesCharneyObukhovBCOn`. -/
theorem sol8_satisfiesCharneyObukhovBCOn_univ {β V kz Kr K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F)
    (hH : H ≠ 0) (hKr : Kr ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol8StreamFun β V kz K H F) :=
  sol8_satisfiesCharneyObukhovBCOn_univ_of_denom_ne_zero hF hK_ne
    (sol8Denom_ne_zero hH hK hK_ne hKr)

/-- Combined PDE and boundary-condition theorem for `sol8StreamFun` on `travelingWaveDomain V Ω`
assuming `sol8Denom kz K H ≠ 0`. -/
theorem sol8_solution_of_denom_ne_zero {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol8Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω) (sol8StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol8StreamFun β V kz K H F) :=
  ⟨sol8_isCharneyObukhovSolOn_of_denom_ne_zero hF hK hK_ne hden,
    sol8_satisfiesCharneyObukhovBCOn_of_denom_ne_zero hF.1 hdom hK_ne hden⟩

/-- Combined PDE and boundary-condition theorem for `sol8StreamFun` on `travelingWaveDomain V Ω`
using `sol8Denom_ne_zero`. -/
theorem sol8_solution {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hH : H ≠ 0) (hKr : Kr ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω) (sol8StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol8StreamFun β V kz K H F) :=
  sol8_solution_of_denom_ne_zero hF hdom hK hK_ne (sol8Denom_ne_zero hH hK hK_ne hKr)

/-- Combined PDE and boundary-condition theorem for `sol8StreamFun` on `oceanSlabDomain V H Ω`
using `sol8Denom_ne_zero`. -/
theorem sol8_solution_oceanSlab {β V kz Kr K H : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hH : H ≠ 0) (hKr : Kr ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H Ω) (sol8StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol8StreamFun β V kz K H F) := by
  have hden := sol8Denom_ne_zero hH hK hK_ne hKr
  refine ⟨?_, sol8_satisfiesCharneyObukhovBCOn_of_denom_ne_zero hF.1 hdom hK_ne hden⟩
  rw [sol8StreamFun_eq_separated]
  exact isCharneyObukhovSolOn_oceanSlab_separatedStreamFun hF (contDiff_cosh_mul kz)
    (sol8_U_contDiff β V K (sol8M kz K H)) (sol8_ode hK hK_ne hden)

/-- Global combined PDE and boundary-condition theorem for `sol8StreamFun` assuming
`sol8Denom kz K H ≠ 0`. -/
theorem sol8_solution_univ_of_denom_ne_zero {β V kz Kr K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (Kr ^ 2) F)
    (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol8Denom kz K H ≠ 0) :
    IsCharneyObukhovSolOn β Set.univ (sol8StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol8StreamFun β V kz K H F) := by
  simpa using sol8_solution_of_denom_ne_zero (Ω := ⊤) (I := Set.univ) (Ωₕ := Set.univ) hF
    (fun _ _ _ _ ↦ Set.mem_univ _) hK hK_ne hden

/-- Global combined PDE and boundary-condition theorem for `sol8StreamFun` using
`sol8Denom_ne_zero`. -/
theorem sol8_solution_univ {β V kz Kr K H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz (Kr ^ 2) F)
    (hH : H ≠ 0) (hKr : Kr ≠ 0) (hK : K ^ 2 = kz ^ 2 - Kr ^ 2) (hK_ne : K ≠ 0) :
    IsCharneyObukhovSolOn β Set.univ (sol8StreamFun β V kz K H F) ∧
      SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol8StreamFun β V kz K H F) :=
  sol8_solution_univ_of_denom_ne_zero hF hK hK_ne (sol8Denom_ne_zero hH hK hK_ne hKr)

end Solution8

end Papers.arxiv_2305_11893
