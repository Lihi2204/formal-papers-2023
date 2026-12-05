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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trigonometric Exact Solutions of the Charney–Obukhov Equation

Formalization of Solutions 1, 2, and 3 (`\eqref{eq3}`–`\eqref{eq12}`, lines 95–179 of
`main.tex`, `arXiv:2305.11893v1`) by V. A. Goloveshkin,
A. G. Kudryavtsev, and N. N. Myagkov.

## Main declarations

- **Solution 1 (`\eqref{eq3}`–`\eqref{eq5}`)**: `sol1StreamFun`, `sol1BCFormula`,
  `sol1StreamFun_eq_separated`, `sol1_isCharneyObukhovSolOn`, `sol1_isCharneyObukhovSolOn_univ`,
  `sol1_charneyObukhovBCOp_eq`, `sol1_satisfiesCharneyObukhovBCOn_open`,
  `sol1_satisfiesCharneyObukhovBCOn`, `sol1_solution_oceanSlab`, `sol1_solution`.
- **Solution 2 (`\eqref{eq6}`–`\eqref{eq9}`)**: `sol2Denom`, `sol2M`, `sol2StreamFun`,
  `sol2BCFormula`, `sol2StreamFun_eq_separated`, `sol2_isCharneyObukhovSolOn`,
  `sol2_isCharneyObukhovSolOn_univ`, `sol2_charneyObukhovBCOp_eq`,
  `sol2_satisfiesCharneyObukhovBCOn_open`, `sol2_satisfiesCharneyObukhovBCOn`,
  `sol2_solution_oceanSlab`, `sol2_solution`.
- **Solution 3 (`\eqref{eq10}`–`\eqref{eq12}`)**: `sol3Denom`, `sol3M`, `sol3StreamFun`,
  `sol3BCFormula`, `sol3StreamFun_eq_separated`, `sol3_isCharneyObukhovSolOn`,
  `sol3_isCharneyObukhovSolOn_univ`, `sol3_charneyObukhovBCOp_eq`,
  `sol3_satisfiesCharneyObukhovBCOn_open`, `sol3_satisfiesCharneyObukhovBCOn`,
  `sol3_solution_oceanSlab`, `sol3_solution`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11893

open Set TauCeti.PDE

/-! ### 1. Vertical Trigonometric Calculus Helpers -/

private lemma hasDerivAt_sin_mul (a z : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (a * s)) (a * Real.cos (a * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul a).sin

private lemma hasDerivAt_cos_mul (a z : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (a * s)) (-a * Real.sin (a * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul a).cos

private lemma contDiff_sin_mul (a : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (fun s ↦ Real.sin (a * s)) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

private lemma contDiff_cos_mul (a : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (fun s ↦ Real.cos (a * s)) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private lemma deriv_deriv_sin_mul (a z : ℝ) :
    deriv (deriv (fun s ↦ Real.sin (a * s))) z = -(a ^ 2) * Real.sin (a * z) := by
  rw [show deriv (fun s ↦ Real.sin (a * s)) = fun s ↦ a * Real.cos (a * s) from
    funext fun s ↦ (hasDerivAt_sin_mul a s).deriv]
  simpa [pow_two, mul_assoc, mul_neg, neg_mul] using ((hasDerivAt_cos_mul a z).const_mul a).deriv

private lemma deriv_deriv_cos_mul (a z : ℝ) :
    deriv (deriv (fun s ↦ Real.cos (a * s))) z = -(a ^ 2) * Real.cos (a * z) := by
  rw [show deriv (fun s ↦ Real.cos (a * s)) = fun s ↦ -a * Real.sin (a * s) from
    funext fun s ↦ (hasDerivAt_cos_mul a s).deriv]
  simpa [pow_two, mul_assoc, neg_mul] using ((hasDerivAt_sin_mul a z).const_mul (-a)).deriv

private def trigZonalU (a b c K V z : ℝ) : ℝ :=
  (a * Real.sin (K * z) + b * Real.cos (K * z) + c) / K ^ 2 - V

private lemma trigZonalU_contDiff (a b c K V : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (trigZonalU a b c K V) :=
  ((((contDiff_const.mul (contDiff_sin_mul K)).add
    (contDiff_const.mul (contDiff_cos_mul K))).add contDiff_const).div_const (K ^ 2)).sub
    contDiff_const

private lemma trigZonalU_hasDerivAt (a b c K V z : ℝ) :
    HasDerivAt (trigZonalU a b c K V)
      ((a * (K * Real.cos (K * z)) + b * (-K * Real.sin (K * z))) / K ^ 2) z :=
  (((((hasDerivAt_sin_mul K z).const_mul a).fun_add
    ((hasDerivAt_cos_mul K z).const_mul b)).add_const c).div_const (K ^ 2)).sub_const V

private lemma trigZonalU_deriv_deriv (a b c K V z : ℝ) :
    deriv (deriv (trigZonalU a b c K V)) z =
      (-K ^ 2 * (a * Real.sin (K * z) + b * Real.cos (K * z))) / K ^ 2 := by
  rw [show deriv (trigZonalU a b c K V) = fun s ↦
      (a * K * Real.cos (K * s) - b * K * Real.sin (K * s)) / K ^ 2 from
      funext fun s ↦ by rw [(trigZonalU_hasDerivAt a b c K V s).deriv]; ring,
    ((((hasDerivAt_cos_mul K z).const_mul (a * K)).fun_sub
      ((hasDerivAt_sin_mul K z).const_mul (b * K))).div_const (K ^ 2)).deriv]
  ring

/-! ### 2. Solution 1 -/

section Solution1

/-- Geostrophic streamfunction for Solution 1 (`\eqref{eq3}`): depth-independent planar Helmholtz
mode `F` superposed on a cosine zonal background flow. -/
@[expose] def sol1StreamFun (β V H P : ℝ) (n : ℕ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
    (Real.cos (Real.pi * n * q.2 2 / H) * P -
      β * H ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) - V) * q.2 1

/-- Evaluation formula for `sol1StreamFun`. -/
@[simp, grind =] theorem sol1StreamFun_apply (β V H P : ℝ) (n : ℕ)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    sol1StreamFun β V H P n F q =
      F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
        (Real.cos (Real.pi * n * q.2 2 / H) * P -
          β * H ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) - V) * q.2 1 := rfl

/-- Explicit boundary-condition operator formula for Solution 1 (`\eqref{eq5}`). -/
@[expose] def sol1BCFormula (V H P : ℝ) (n : ℕ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1])) *
    Real.sin (Real.pi * n * w 2 / H) * Real.pi * n * P * H⁻¹

/-- Evaluation formula for `sol1BCFormula`. -/
@[simp, grind =] theorem sol1BCFormula_apply (V H P : ℝ) (n : ℕ)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    sol1BCFormula V H P n F t w =
      -(TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1])) *
        Real.sin (Real.pi * n * w 2 / H) * Real.pi * n * P * H⁻¹ := rfl

/-- Representation of `sol1StreamFun` as a separated streamfunction. -/
theorem sol1StreamFun_eq_separated (β V H P : ℝ) (n : ℕ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sol1StreamFun β V H P n F =
      separatedStreamFun (fun _ ↦ 1)
        (fun z ↦ Real.cos (Real.pi * n * z / H) * P -
          β * H ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) - V) V F := by
  ext q; simp only [sol1StreamFun_apply, separatedStreamFun_apply, one_mul]

private lemma sol1U_eq (β V H P : ℝ) (n : ℕ) :
    (fun z ↦ Real.cos (Real.pi * n * z / H) * P -
        β * H ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) - V) =
      fun z ↦ Real.cos ((Real.pi * n / H) * z) * P -
        (β * H ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) + V) := by
  ext z; simp only [mul_div_right_comm]; ring

private lemma sol1U_contDiff (β V H P : ℝ) (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun z ↦ Real.cos (Real.pi * n * z / H) * P -
      β * H ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) - V) := by
  rw [sol1U_eq]; exact ((contDiff_cos_mul (Real.pi * n / H)).mul contDiff_const).sub contDiff_const

private lemma sol1U_hasDerivAt (β V H P : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (Real.pi * n * s / H) * P -
        β * H ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) - V)
      (-(Real.pi * n / H) * Real.sin (Real.pi * n * z / H) * P) z := by
  rw [sol1U_eq]
  simpa only [mul_div_right_comm] using
    ((hasDerivAt_cos_mul (Real.pi * n / H) z).mul_const P).sub_const _

private lemma sol1_ode {β V H P : ℝ} {n : ℕ} (hH : H ≠ 0) (hn : n ≠ 0) (z : ℝ) :
    -(V + (Real.cos (Real.pi * n * z / H) * P -
          β * H ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) - V)) *
        (deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) z - (Real.pi ^ 2 * (n : ℝ) ^ 2 / H ^ 2) * 1) +
      1 * (deriv (deriv (fun s ↦ Real.cos (Real.pi * n * s / H) * P -
        β * H ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) - V)) z + β) = 0 := by
  have hd2 : deriv (deriv (fun s ↦ Real.cos (Real.pi * n * s / H) * P -
      β * H ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) - V)) z =
      -((Real.pi * n / H) ^ 2) * Real.cos (Real.pi * n * z / H) * P := by
    rw [show deriv (fun s ↦ Real.cos (Real.pi * n * s / H) * P -
        β * H ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) - V) = fun s ↦
        (-(Real.pi * n / H) * P) * Real.sin ((Real.pi * n / H) * s) from
        funext fun s ↦ by
          rw [(sol1U_hasDerivAt β V H P n s).deriv]; simp only [mul_div_right_comm]; ring,
      ((hasDerivAt_sin_mul (Real.pi * n / H) z).const_mul (-(Real.pi * n / H) * P)).deriv]
    simp only [mul_div_right_comm]; ring
  have hd1 : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) z = 0 := by simp
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [hd1, hd2]; field_simp [hH, hn_real, Real.pi_ne_zero]; ring

private lemma sol1_wronskian_eq {β V H P : ℝ} (hH : H ≠ 0) (n : ℕ) (z : ℝ) :
    (1 : ℝ) * deriv (fun s ↦ Real.cos (Real.pi * n * s / H) * P -
          β * H ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) - V) z -
        deriv (fun _ : ℝ ↦ (1 : ℝ)) z *
          (V + (Real.cos (Real.pi * n * z / H) * P -
            β * H ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) - V)) =
      -Real.sin (Real.pi * n * z / H) * Real.pi * n * P * H⁻¹ := by
  have hf' : deriv (fun _ : ℝ ↦ (1 : ℝ)) z = 0 := by simp
  rw [hf', (sol1U_hasDerivAt β V H P n z).deriv]; field_simp [hH]; ring

private lemma sol1_bc_dom {β V H P : ℝ} {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : H ≠ 0) (hF : ContDiffOn ℝ 2 F Ω)
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (sol1StreamFun β V H P n F) := by
  rw [sol1StreamFun_eq_separated]
  refine satisfiesCharneyObukhovBCOn_separatedStreamFun hF hdom contDiff_const
    (sol1U_contDiff β V H P n) (by rw [sol1_wronskian_eq hH]; simp) ?_
  rw [sol1_wronskian_eq hH, mul_div_cancel_right₀ _ hH, mul_comm Real.pi (n : ℝ),
    Real.sin_nat_mul_pi]; simp

/-- Solution 1 solves the Charney–Obukhov equation on `travelingWaveDomain V Ω` whenever `F`
solves `IsPlanarHelmholtzOn (π² n² / H²) Ω F`, `H ≠ 0`, and `n ≠ 0`. -/
theorem sol1_isCharneyObukhovSolOn {β V H P : ℝ} {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : H ≠ 0) (hn : n ≠ 0)
    (hF : IsPlanarHelmholtzOn (Real.pi ^ 2 * (n : ℝ) ^ 2 / H ^ 2) Ω F) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω) (sol1StreamFun β V H P n F) := by
  rw [sol1StreamFun_eq_separated]
  exact isCharneyObukhovSolOn_separatedStreamFun hF contDiff_const (sol1U_contDiff β V H P n)
    (sol1_ode hH hn)

/-- Global specialization (`Ω = ⊤`) of `sol1_isCharneyObukhovSolOn`. -/
theorem sol1_isCharneyObukhovSolOn_univ {β V H P : ℝ} {n : ℕ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : H ≠ 0) (hn : n ≠ 0)
    (hF : IsPlanarHelmholtz (Real.pi ^ 2 * (n : ℝ) ^ 2 / H ^ 2) F) :
    IsCharneyObukhovSolOn β Set.univ (sol1StreamFun β V H P n F) := by
  simpa using sol1_isCharneyObukhovSolOn (Ω := ⊤) hH hn hF

/-- Evaluation of the Charney–Obukhov boundary-condition operator on Solution 1 (`\eqref{eq5}`). -/
theorem sol1_charneyObukhovBCOp_eq {β V H P : ℝ} {n : ℕ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hH : H ≠ 0) (_hn : n ≠ 0) (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![w 0 - V * t, w 1])) :
    charneyObukhovBCOp (sol1StreamFun β V H P n F) t w = sol1BCFormula V H P n F t w := by
  rw [sol1StreamFun_eq_separated, charneyObukhovBCOp_separatedStreamFun hF contDiffAt_const
    (sol1U_contDiff β V H P n).contDiffAt, sol1_wronskian_eq hH, sol1BCFormula_apply]; ring

/-- Open-domain boundary satisfaction for Solution 1 at `z = 0` and `z = H`. -/
theorem sol1_satisfiesCharneyObukhovBCOn_open {β V H P : ℝ} {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : H ≠ 0) (_hn : n ≠ 0) (hF : ContDiffOn ℝ 2 F Ω) :
    ∀ t : ℝ, ∀ xh : EuclideanSpace ℝ (Fin 2),
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      charneyObukhovBCOp (sol1StreamFun β V H P n F) t (slabJoin xh 0) = 0 ∧
        charneyObukhovBCOp (sol1StreamFun β V H P n F) t (slabJoin xh H) = 0 :=
  fun t xh hmem ↦ (sol1_bc_dom (I := {t}) (Ωₕ := {xh}) hH hF
    (fun _ ht _ hxh ↦ by subst ht hxh; exact hmem) t rfl xh rfl).2.2

/-- Global boundary satisfaction for Solution 1 on `ℝ × ℝ²`. -/
theorem sol1_satisfiesCharneyObukhovBCOn {β V H P : ℝ} {n : ℕ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : H ≠ 0) (_hn : n ≠ 0) (hF : ContDiff ℝ 2 F) :
    SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol1StreamFun β V H P n F) :=
  sol1_bc_dom (Ω := ⊤) hH hF.contDiffOn fun _ _ _ _ ↦ trivial

/-- Physical ocean-slab PDE and boundary-condition theorem for Solution 1. -/
theorem sol1_solution_oceanSlab {β V H P : ℝ} {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : 0 < H) (hn : n ≠ 0)
    (hF : IsPlanarHelmholtzOn (Real.pi ^ 2 * (n : ℝ) ^ 2 / H ^ 2) Ω F)
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H Ω) (sol1StreamFun β V H P n F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol1StreamFun β V H P n F) :=
  ⟨by rw [sol1StreamFun_eq_separated]
      exact isCharneyObukhovSolOn_oceanSlab_separatedStreamFun hF contDiff_const
        (sol1U_contDiff β V H P n) (sol1_ode hH.ne' hn),
    sol1_bc_dom hH.ne' hF.1 hdom⟩

/-- Global combined PDE and boundary-condition theorem for Solution 1. -/
theorem sol1_solution {β V H P : ℝ} {n : ℕ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : H ≠ 0) (hn : n ≠ 0)
    (hF : IsPlanarHelmholtz (Real.pi ^ 2 * (n : ℝ) ^ 2 / H ^ 2) F) :
    IsCharneyObukhovSolOn β Set.univ (sol1StreamFun β V H P n F) ∧
      SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol1StreamFun β V H P n F) :=
  ⟨sol1_isCharneyObukhovSolOn_univ hH hn hF,
    sol1_satisfiesCharneyObukhovBCOn hH hn (contDiffOn_univ.mp hF.1)⟩

end Solution1

/-! ### 3. Solution 2 -/

section Solution2

/-- Denominator appearing in the coefficient `M` of Solution 2 (`\eqref{eq7}`). -/
@[expose] def sol2Denom (kz K H : ℝ) : ℝ :=
  K * Real.sin (kz * H) * Real.cos (K * H) - kz * Real.cos (kz * H) * Real.sin (K * H)

/-- Evaluation formula for `sol2Denom`. -/
@[simp, grind =] theorem sol2Denom_apply (kz K H : ℝ) :
    sol2Denom kz K H =
      K * Real.sin (kz * H) * Real.cos (K * H) - kz * Real.cos (kz * H) * Real.sin (K * H) := rfl

/-- Amplitude coefficient `M` for the trigonometric zonal background flow in Solution 2
(`\eqref{eq7}`). -/
@[expose] def sol2M (kz K H : ℝ) : ℝ :=
  (kz * Real.cos (kz * H) * Real.cos (K * H) - kz * Real.cos (kz * H) +
    K * Real.sin (kz * H) * Real.sin (K * H)) / sol2Denom kz K H

/-- Evaluation formula for `sol2M`. -/
@[simp, grind =] theorem sol2M_apply (kz K H : ℝ) :
    sol2M kz K H =
      (kz * Real.cos (kz * H) * Real.cos (K * H) - kz * Real.cos (kz * H) +
        K * Real.sin (kz * H) * Real.sin (K * H)) / sol2Denom kz K H := rfl

/-- Geostrophic streamfunction for Solution 2 (`\eqref{eq6}`): sine vertical wave mode superposed on
a trigonometric zonal background flow. -/
@[expose] def sol2StreamFun (β V H kz K : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sin (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
    (β * (Real.sin (K * q.2 2) * sol2M kz K H + Real.cos (K * q.2 2) - 1) / K ^ 2 - V) * q.2 1

/-- Evaluation formula for `sol2StreamFun`. -/
@[simp, grind =] theorem sol2StreamFun_apply (β V H kz K : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    sol2StreamFun β V H kz K F q =
      Real.sin (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
        (β * (Real.sin (K * q.2 2) * sol2M kz K H + Real.cos (K * q.2 2) - 1) / K ^ 2 - V) *
          q.2 1 := rfl

/-- Explicit boundary-condition operator formula for Solution 2 (`\eqref{eq9}`). -/
@[expose] def sol2BCFormula (β V H kz K : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K⁻¹ ^ 2 *
    (sol2M kz K H *
        (K * Real.sin (kz * w 2) * Real.cos (K * w 2) -
          kz * Real.cos (kz * w 2) * Real.sin (K * w 2)) -
      kz * Real.cos (kz * w 2) * Real.cos (K * w 2) +
      kz * Real.cos (kz * w 2) - K * Real.sin (kz * w 2) * Real.sin (K * w 2))

/-- Evaluation formula for `sol2BCFormula`. -/
@[simp, grind =] theorem sol2BCFormula_apply (β V H kz K : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    sol2BCFormula β V H kz K F t w =
      TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K⁻¹ ^ 2 *
        (sol2M kz K H *
            (K * Real.sin (kz * w 2) * Real.cos (K * w 2) -
              kz * Real.cos (kz * w 2) * Real.sin (K * w 2)) -
          kz * Real.cos (kz * w 2) * Real.cos (K * w 2) +
          kz * Real.cos (kz * w 2) - K * Real.sin (kz * w 2) * Real.sin (K * w 2)) := rfl

private lemma sol2U_eq (β V H kz K : ℝ) :
    (fun z ↦ β * (Real.sin (K * z) * sol2M kz K H + Real.cos (K * z) - 1) / K ^ 2 - V) =
      trigZonalU (β * sol2M kz K H) β (-β) K V := by ext z; simp [trigZonalU]; ring

/-- Representation of `sol2StreamFun` as a separated streamfunction. -/
theorem sol2StreamFun_eq_separated (β V H kz K : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sol2StreamFun β V H kz K F =
      separatedStreamFun (fun z ↦ Real.sin (kz * z))
        (fun z ↦ β * (Real.sin (K * z) * sol2M kz K H + Real.cos (K * z) - 1) / K ^ 2 - V)
        V F := by ext q; simp only [sol2StreamFun_apply, separatedStreamFun_apply]

private lemma sol2_ode {β V H kz Kr K : ℝ} (hK : K ^ 2 = kz ^ 2 + Kr ^ 2)
    (hK_ne : K ≠ 0) (hden : sol2Denom kz K H ≠ 0) (z : ℝ) :
    -(V + trigZonalU (β * sol2M kz K H) β (-β) K V z) *
        (deriv (deriv (fun s ↦ Real.sin (kz * s))) z - Kr ^ 2 * Real.sin (kz * z)) +
      Real.sin (kz * z) * (deriv (deriv (trigZonalU (β * sol2M kz K H) β (-β) K V)) z + β) = 0 := by
  rw [deriv_deriv_sin_mul, trigZonalU_deriv_deriv,
    show -(kz ^ 2) * Real.sin (kz * z) - Kr ^ 2 * Real.sin (kz * z) =
      -K ^ 2 * Real.sin (kz * z) by rw [hK]; ring]
  simp only [trigZonalU, sol2M_apply]; field_simp [hK_ne, hden]; ring

private lemma sol2_wronskian_eq {β V H kz K : ℝ} (hK_ne : K ≠ 0) (z : ℝ) :
    Real.sin (kz * z) * deriv (trigZonalU (β * sol2M kz K H) β (-β) K V) z -
        deriv (fun s ↦ Real.sin (kz * s)) z * (V + trigZonalU (β * sol2M kz K H) β (-β) K V z) =
      β * K⁻¹ ^ 2 *
        (sol2M kz K H *
            (K * Real.sin (kz * z) * Real.cos (K * z) - kz * Real.cos (kz * z) * Real.sin (K * z)) -
          kz * Real.cos (kz * z) * Real.cos (K * z) +
          kz * Real.cos (kz * z) - K * Real.sin (kz * z) * Real.sin (K * z)) := by
  rw [(hasDerivAt_sin_mul kz z).deriv,
    (trigZonalU_hasDerivAt (β * sol2M kz K H) β (-β) K V z).deriv]
  simp only [trigZonalU]; field_simp [hK_ne]; ring

private lemma sol2_bc_dom {β V H kz K : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hK_ne : K ≠ 0) (hden : sol2Denom kz K H ≠ 0)
    (hF : ContDiffOn ℝ 2 F Ω)
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (sol2StreamFun β V H kz K F) := by
  rw [sol2StreamFun_eq_separated, sol2U_eq]
  refine satisfiesCharneyObukhovBCOn_separatedStreamFun hF hdom (contDiff_sin_mul kz)
    (trigZonalU_contDiff _ _ _ _ _) (by rw [sol2_wronskian_eq hK_ne]; simp) ?_
  rw [sol2_wronskian_eq hK_ne]
  have hM : sol2M kz K H * sol2Denom kz K H = kz * Real.cos (kz * H) * Real.cos (K * H) -
      kz * Real.cos (kz * H) + K * Real.sin (kz * H) * Real.sin (K * H) := by
    rw [sol2M_apply]; exact div_mul_cancel₀ _ hden
  rw [sol2Denom_apply] at hM; linear_combination β * K⁻¹ ^ 2 * hM

/-- Solution 2 solves the Charney–Obukhov equation on `travelingWaveDomain V Ω` whenever `F`
solves `IsPlanarHelmholtzOn (Kr ^ 2) Ω F`, `K ^ 2 = kz ^ 2 + Kr ^ 2`, `K ≠ 0`, and
`sol2Denom kz K H ≠ 0`. -/
theorem sol2_isCharneyObukhovSolOn {β V H kz Kr K : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hK : K ^ 2 = kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0)
    (hden : sol2Denom kz K H ≠ 0) (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω) (sol2StreamFun β V H kz K F) := by
  rw [sol2StreamFun_eq_separated, sol2U_eq]
  exact isCharneyObukhovSolOn_separatedStreamFun hF (contDiff_sin_mul kz)
    (trigZonalU_contDiff _ _ _ _ _) (sol2_ode hK hK_ne hden)

/-- Global specialization (`Ω = ⊤`) of `sol2_isCharneyObukhovSolOn`. -/
theorem sol2_isCharneyObukhovSolOn_univ {β V H kz Kr K : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hK : K ^ 2 = kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0)
    (hden : sol2Denom kz K H ≠ 0) (hF : IsPlanarHelmholtz (Kr ^ 2) F) :
    IsCharneyObukhovSolOn β Set.univ (sol2StreamFun β V H kz K F) := by
  simpa using sol2_isCharneyObukhovSolOn (Ω := ⊤) hK hK_ne hden hF

/-- Evaluation of the Charney–Obukhov boundary-condition operator on Solution 2 (`\eqref{eq9}`). -/
theorem sol2_charneyObukhovBCOp_eq {β V H kz K : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hK_ne : K ≠ 0) (hden : sol2Denom kz K H ≠ 0)
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![w 0 - V * t, w 1])) :
    charneyObukhovBCOp (sol2StreamFun β V H kz K F) t w = sol2BCFormula β V H kz K F t w := by
  rw [sol2StreamFun_eq_separated, sol2U_eq,
    charneyObukhovBCOp_separatedStreamFun hF (contDiff_sin_mul kz).contDiffAt
      (trigZonalU_contDiff _ _ _ _ _).contDiffAt,
    sol2_wronskian_eq hK_ne, sol2BCFormula_apply, sol2M_apply]
  field_simp [hK_ne, hden]

/-- Open-domain boundary satisfaction for Solution 2 at `z = 0` and `z = H`. -/
theorem sol2_satisfiesCharneyObukhovBCOn_open {β V H kz K : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hK_ne : K ≠ 0) (hden : sol2Denom kz K H ≠ 0)
    (hF : ContDiffOn ℝ 2 F Ω) :
    ∀ t : ℝ, ∀ xh : EuclideanSpace ℝ (Fin 2),
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      charneyObukhovBCOp (sol2StreamFun β V H kz K F) t (slabJoin xh 0) = 0 ∧
        charneyObukhovBCOp (sol2StreamFun β V H kz K F) t (slabJoin xh H) = 0 :=
  fun t xh hmem ↦ (sol2_bc_dom (I := {t}) (Ωₕ := {xh}) hK_ne hden hF
    (fun _ ht _ hxh ↦ by subst ht hxh; exact hmem) t rfl xh rfl).2.2

/-- Global boundary satisfaction for Solution 2 on `ℝ × ℝ²`. -/
theorem sol2_satisfiesCharneyObukhovBCOn {β V H kz K : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hK_ne : K ≠ 0) (hden : sol2Denom kz K H ≠ 0)
    (hF : ContDiff ℝ 2 F) :
    SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol2StreamFun β V H kz K F) :=
  sol2_bc_dom (Ω := ⊤) hK_ne hden hF.contDiffOn fun _ _ _ _ ↦ trivial

/-- Physical ocean-slab PDE and boundary-condition theorem for Solution 2. -/
theorem sol2_solution_oceanSlab {β V H kz Kr K : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (_hH : 0 < H)
    (hK : K ^ 2 = kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol2Denom kz K H ≠ 0)
    (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H Ω) (sol2StreamFun β V H kz K F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol2StreamFun β V H kz K F) :=
  ⟨by rw [sol2StreamFun_eq_separated, sol2U_eq]
      exact isCharneyObukhovSolOn_oceanSlab_separatedStreamFun hF (contDiff_sin_mul kz)
        (trigZonalU_contDiff _ _ _ _ _) (sol2_ode hK hK_ne hden),
    sol2_bc_dom hK_ne hden hF.1 hdom⟩

/-- Global combined PDE and boundary-condition theorem for Solution 2. -/
theorem sol2_solution {β V H kz Kr K : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hK : K ^ 2 = kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0)
    (hden : sol2Denom kz K H ≠ 0) (hF : IsPlanarHelmholtz (Kr ^ 2) F) :
    IsCharneyObukhovSolOn β Set.univ (sol2StreamFun β V H kz K F) ∧
      SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol2StreamFun β V H kz K F) :=
  ⟨sol2_isCharneyObukhovSolOn_univ hK hK_ne hden hF,
    sol2_satisfiesCharneyObukhovBCOn hK_ne hden (contDiffOn_univ.mp hF.1)⟩

end Solution2

/-! ### 4. Solution 3 -/

section Solution3

/-- Denominator appearing in the coefficient `M` of Solution 3 (`\eqref{eq11}`). -/
@[expose] def sol3Denom (kz K H : ℝ) : ℝ :=
  kz * Real.sin (kz * H) * Real.cos (K * H) - K * Real.cos (kz * H) * Real.sin (K * H)

/-- Evaluation formula for `sol3Denom`. -/
@[simp, grind =] theorem sol3Denom_apply (kz K H : ℝ) :
    sol3Denom kz K H =
      kz * Real.sin (kz * H) * Real.cos (K * H) - K * Real.cos (kz * H) * Real.sin (K * H) := rfl

/-- Amplitude coefficient `M` for the trigonometric zonal background flow in Solution 3
(`\eqref{eq11}`). -/
@[expose] def sol3M (kz K H : ℝ) : ℝ := kz * Real.sin (kz * H) / sol3Denom kz K H

/-- Evaluation formula for `sol3M`. -/
@[simp, grind =] theorem sol3M_apply (kz K H : ℝ) :
    sol3M kz K H = kz * Real.sin (kz * H) / sol3Denom kz K H := rfl

/-- Geostrophic streamfunction for Solution 3 (`\eqref{eq10}`): cosine vertical wave mode superposed
on a trigonometric zonal background flow. -/
@[expose] def sol3StreamFun (β V H kz K : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.cos (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
    (β * (Real.cos (K * q.2 2) * sol3M kz K H - 1) / K ^ 2 - V) * q.2 1

/-- Evaluation formula for `sol3StreamFun`. -/
@[simp, grind =] theorem sol3StreamFun_apply (β V H kz K : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    sol3StreamFun β V H kz K F q =
      Real.cos (kz * q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) +
        (β * (Real.cos (K * q.2 2) * sol3M kz K H - 1) / K ^ 2 - V) * q.2 1 := rfl

/-- Explicit boundary-condition operator formula for Solution 3 (`\eqref{eq12}`). -/
@[expose] def sol3BCFormula (β V H kz K : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K⁻¹ ^ 2 *
    (sol3M kz K H *
        (kz * Real.sin (kz * w 2) * Real.cos (K * w 2) -
          K * Real.cos (kz * w 2) * Real.sin (K * w 2)) - kz * Real.sin (kz * w 2))

/-- Evaluation formula for `sol3BCFormula`. -/
@[simp, grind =] theorem sol3BCFormula_apply (β V H kz K : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    sol3BCFormula β V H kz K F t w =
      TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) * β * K⁻¹ ^ 2 *
        (sol3M kz K H *
            (kz * Real.sin (kz * w 2) * Real.cos (K * w 2) -
              K * Real.cos (kz * w 2) * Real.sin (K * w 2)) - kz * Real.sin (kz * w 2)) := rfl

private lemma sol3U_eq (β V H kz K : ℝ) :
    (fun z ↦ β * (Real.cos (K * z) * sol3M kz K H - 1) / K ^ 2 - V) =
      trigZonalU 0 (β * sol3M kz K H) (-β) K V := by ext z; simp [trigZonalU]; ring

/-- Representation of `sol3StreamFun` as a separated streamfunction. -/
theorem sol3StreamFun_eq_separated (β V H kz K : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sol3StreamFun β V H kz K F =
      separatedStreamFun (fun z ↦ Real.cos (kz * z))
        (fun z ↦ β * (Real.cos (K * z) * sol3M kz K H - 1) / K ^ 2 - V) V F := by
  ext q; simp only [sol3StreamFun_apply, separatedStreamFun_apply]

private lemma sol3_ode {β V H kz Kr K : ℝ} (hK : K ^ 2 = kz ^ 2 + Kr ^ 2)
    (hK_ne : K ≠ 0) (hden : sol3Denom kz K H ≠ 0) (z : ℝ) :
    -(V + trigZonalU 0 (β * sol3M kz K H) (-β) K V z) *
        (deriv (deriv (fun s ↦ Real.cos (kz * s))) z - Kr ^ 2 * Real.cos (kz * z)) +
      Real.cos (kz * z) * (deriv (deriv (trigZonalU 0 (β * sol3M kz K H) (-β) K V)) z + β) = 0 := by
  rw [deriv_deriv_cos_mul, trigZonalU_deriv_deriv,
    show -(kz ^ 2) * Real.cos (kz * z) - Kr ^ 2 * Real.cos (kz * z) =
      -K ^ 2 * Real.cos (kz * z) by rw [hK]; ring]
  simp only [trigZonalU, sol3M_apply]; field_simp [hK_ne, hden]; ring

private lemma sol3_wronskian_eq {β V H kz K : ℝ} (hK_ne : K ≠ 0) (z : ℝ) :
    Real.cos (kz * z) * deriv (trigZonalU 0 (β * sol3M kz K H) (-β) K V) z -
        deriv (fun s ↦ Real.cos (kz * s)) z * (V + trigZonalU 0 (β * sol3M kz K H) (-β) K V z) =
      β * K⁻¹ ^ 2 *
        (sol3M kz K H *
            (kz * Real.sin (kz * z) * Real.cos (K * z) -
              K * Real.cos (kz * z) * Real.sin (K * z)) - kz * Real.sin (kz * z)) := by
  rw [(hasDerivAt_cos_mul kz z).deriv,
    (trigZonalU_hasDerivAt 0 (β * sol3M kz K H) (-β) K V z).deriv]
  simp only [trigZonalU]; field_simp [hK_ne]; ring

private lemma sol3_bc_dom {β V H kz K : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hK_ne : K ≠ 0) (hden : sol3Denom kz K H ≠ 0)
    (hF : ContDiffOn ℝ 2 F Ω)
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    SatisfiesCharneyObukhovBCOn H I Ωₕ (sol3StreamFun β V H kz K F) := by
  rw [sol3StreamFun_eq_separated, sol3U_eq]
  refine satisfiesCharneyObukhovBCOn_separatedStreamFun hF hdom (contDiff_cos_mul kz)
    (trigZonalU_contDiff _ _ _ _ _) (by rw [sol3_wronskian_eq hK_ne]; simp) ?_
  rw [sol3_wronskian_eq hK_ne]
  have hM : sol3M kz K H * sol3Denom kz K H = kz * Real.sin (kz * H) := by
    rw [sol3M_apply]; exact div_mul_cancel₀ _ hden
  rw [sol3Denom_apply] at hM; linear_combination β * K⁻¹ ^ 2 * hM

/-- Solution 3 solves the Charney–Obukhov equation on `travelingWaveDomain V Ω` whenever `F`
solves `IsPlanarHelmholtzOn (Kr ^ 2) Ω F`, `K ^ 2 = kz ^ 2 + Kr ^ 2`, `K ≠ 0`, and
`sol3Denom kz K H ≠ 0`. -/
theorem sol3_isCharneyObukhovSolOn {β V H kz Kr K : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hK : K ^ 2 = kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0)
    (hden : sol3Denom kz K H ≠ 0) (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F) :
    IsCharneyObukhovSolOn β (travelingWaveDomain V Ω) (sol3StreamFun β V H kz K F) := by
  rw [sol3StreamFun_eq_separated, sol3U_eq]
  exact isCharneyObukhovSolOn_separatedStreamFun hF (contDiff_cos_mul kz)
    (trigZonalU_contDiff _ _ _ _ _) (sol3_ode hK hK_ne hden)

/-- Global specialization (`Ω = ⊤`) of `sol3_isCharneyObukhovSolOn`. -/
theorem sol3_isCharneyObukhovSolOn_univ {β V H kz Kr K : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hK : K ^ 2 = kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0)
    (hden : sol3Denom kz K H ≠ 0) (hF : IsPlanarHelmholtz (Kr ^ 2) F) :
    IsCharneyObukhovSolOn β Set.univ (sol3StreamFun β V H kz K F) := by
  simpa using sol3_isCharneyObukhovSolOn (Ω := ⊤) hK hK_ne hden hF

/-- Evaluation of the Charney–Obukhov boundary-condition operator on Solution 3 (`\eqref{eq12}`). -/
theorem sol3_charneyObukhovBCOp_eq {β V H kz K : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hK_ne : K ≠ 0) (hden : sol3Denom kz K H ≠ 0)
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 ![w 0 - V * t, w 1])) :
    charneyObukhovBCOp (sol3StreamFun β V H kz K F) t w = sol3BCFormula β V H kz K F t w := by
  rw [sol3StreamFun_eq_separated, sol3U_eq,
    charneyObukhovBCOp_separatedStreamFun hF (contDiff_cos_mul kz).contDiffAt
      (trigZonalU_contDiff _ _ _ _ _).contDiffAt,
    sol3_wronskian_eq hK_ne, sol3BCFormula_apply, sol3M_apply]
  field_simp [hK_ne, hden]

/-- Open-domain boundary satisfaction for Solution 3 at `z = 0` and `z = H`. -/
theorem sol3_satisfiesCharneyObukhovBCOn_open {β V H kz K : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hK_ne : K ≠ 0) (hden : sol3Denom kz K H ≠ 0)
    (hF : ContDiffOn ℝ 2 F Ω) :
    ∀ t : ℝ, ∀ xh : EuclideanSpace ℝ (Fin 2),
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      charneyObukhovBCOp (sol3StreamFun β V H kz K F) t (slabJoin xh 0) = 0 ∧
        charneyObukhovBCOp (sol3StreamFun β V H kz K F) t (slabJoin xh H) = 0 :=
  fun t xh hmem ↦ (sol3_bc_dom (I := {t}) (Ωₕ := {xh}) hK_ne hden hF
    (fun _ ht _ hxh ↦ by subst ht hxh; exact hmem) t rfl xh rfl).2.2

/-- Global boundary satisfaction for Solution 3 on `ℝ × ℝ²`. -/
theorem sol3_satisfiesCharneyObukhovBCOn {β V H kz K : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hK_ne : K ≠ 0) (hden : sol3Denom kz K H ≠ 0)
    (hF : ContDiff ℝ 2 F) :
    SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol3StreamFun β V H kz K F) :=
  sol3_bc_dom (Ω := ⊤) hK_ne hden hF.contDiffOn fun _ _ _ _ ↦ trivial

/-- Physical ocean-slab PDE and boundary-condition theorem for Solution 3. -/
theorem sol3_solution_oceanSlab {β V H kz Kr K : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {I : Set ℝ} {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (_hH : 0 < H)
    (hK : K ^ 2 = kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0) (hden : sol3Denom kz K H ≠ 0)
    (hF : IsPlanarHelmholtzOn (Kr ^ 2) Ω F)
    (hdom : ∀ t ∈ I, ∀ xh ∈ Ωₕ,
      WithLp.toLp 2 ![xh 0 - V * t, xh 1] ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsCharneyObukhovSolOn β (oceanSlabDomain V H Ω) (sol3StreamFun β V H kz K F) ∧
      SatisfiesCharneyObukhovBCOn H I Ωₕ (sol3StreamFun β V H kz K F) :=
  ⟨by rw [sol3StreamFun_eq_separated, sol3U_eq]
      exact isCharneyObukhovSolOn_oceanSlab_separatedStreamFun hF (contDiff_cos_mul kz)
        (trigZonalU_contDiff _ _ _ _ _) (sol3_ode hK hK_ne hden),
    sol3_bc_dom hK_ne hden hF.1 hdom⟩

/-- Global combined PDE and boundary-condition theorem for Solution 3. -/
theorem sol3_solution {β V H kz Kr K : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hK : K ^ 2 = kz ^ 2 + Kr ^ 2) (hK_ne : K ≠ 0)
    (hden : sol3Denom kz K H ≠ 0) (hF : IsPlanarHelmholtz (Kr ^ 2) F) :
    IsCharneyObukhovSolOn β Set.univ (sol3StreamFun β V H kz K F) ∧
      SatisfiesCharneyObukhovBCOn H Set.univ Set.univ (sol3StreamFun β V H kz K F) :=
  ⟨sol3_isCharneyObukhovSolOn_univ hK hK_ne hden hF,
    sol3_satisfiesCharneyObukhovBCOn hK_ne hden (contDiffOn_univ.mp hF.1)⟩

end Solution3

end Papers.arxiv_2305_11893
