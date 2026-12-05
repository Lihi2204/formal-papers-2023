module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhava Srivastava, Kwadwo Antwi-Fordjour,
   Rana D. Parshad, "Exploring unique dynamics in a predator-prey model with generalist predator
   and group defence in prey", arXiv:2306.13666 (v1), https://arxiv.org/abs/2306.13666. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2306_13666.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Equilibria, Fréchet Derivative, and Jacobian Spectral Analysis

This module formalizes Appendix A and the linear Routh–Hurwitz spectral criteria of
Srivastava, Antwi-Fordjour, and Parshad (`arXiv:2306.13666v1`) under standard Lean axioms:

- **Equilibria (`Appendix A.1`, lines 1225–1236)**: verification that the extinction equilibrium
  `E₀ = (0, 0)`, predator-free equilibrium `E₁ = (K, 0)`, and interior coexistence equilibrium
  `E₂ = (X*, Y*)` are zeros of `vectorField`, positivity criterion `A * D < E < D * (A + K)`, and
  uniqueness of `E₂` in the open positive quadrant `(0, ∞)²`.
- **Fréchet Derivative & Jacobian Matrices (`Appendix A.2`, lines 1241–1325)**: `HasFDerivAt` for
  `vectorField` via `jacobianLin`, determinant and trace formulas at `E₀`, `E₁`, and `E₂`
  (`\eqref{eqn: extinct-dettr}`, `\eqref{eqn: pred-free-dettr}`, `\eqref{eqn:det}`), and
  positivity of `det J(E₂)`.
- **Routh–Hurwitz Spectral Criteria (`Theorem 8`, lines 708–714)**: characterization
  `trace J(E₂) < 0 ↔ C_H < C` and the `2 × 2` Routh–Hurwitz eigenvalue criterion over `ℂ`.
-/

@[expose] public section

namespace Papers.arxiv_2306_13666

noncomputable section

/-! ### Equilibria (`Appendix A.1`, lines 1225–1236) -/

/-- The extinction equilibrium `E₀ = (0, 0)` is a zero of `vectorField` (`Appendix A.1`). -/
theorem extinctionEq_isEquilibrium (R K M C D E A p : ℝ) :
    vectorField R K M C D E A p extinctionEq = (0, 0) := by
  ext
  · change preyRhs R K M C p 0 0 = 0
    rw [preyRhs_def]
    ring
  · change predatorRhs D E A 0 0 = 0
    rw [predatorRhs_def]
    ring

/-- For `K ≠ 0`, the predator-free equilibrium `E₁ = (K, 0)` is a zero of `vectorField`
(`Appendix A.1`). -/
theorem predatorFreeEq_isEquilibrium {R K M C D E A p : ℝ} (hK : K ≠ 0) :
    vectorField R K M C D E A p (predatorFreeEq K) = (0, 0) := by
  ext
  · change preyRhs R K M C p K 0 = 0
    rw [preyRhs_def, div_self hK]
    ring
  · change predatorRhs D E A K 0 = 0
    rw [predatorRhs_def]
    ring

/-- Expanded algebraic formula for `interiorPredatorEq` matching line 1230 of `Appendix A.1`. -/
theorem interiorPredatorEq_eq_expanded {R K M C D E A p : ℝ}
    (hD : D ≠ 0) (hK : K ≠ 0) (hX : 0 < E / D - A) :
    interiorPredatorEq R K M C D E A p =
      -((C * R * (E - A * D) / D - K * R * ((E - A * D) / D) ^ p +
          R * ((E - A * D) / D) ^ (p + 1) - C * K * R) / (K * M)) := by
  have hsub : E / D - A = (E - A * D) / D := by field_simp
  have hpow : ((E - A * D) / D) ^ (p + 1) = ((E - A * D) / D) ^ p * ((E - A * D) / D) := by
    rw [← hsub]
    exact Real.rpow_add_one (ne_of_gt hX) p
  rw [interiorPredatorEq_def, interiorPreyEq_def, hsub, hpow]
  field_simp
  ring

/-- For nonzero parameters `D, E, K, M` and nonvanishing denominator `X* ^ p + C ≠ 0`, the interior
equilibrium `E₂ = (X*, Y*)` is a zero of `vectorField` (`Appendix A.1`). -/
theorem interiorEq_isEquilibrium {R K M C D E A p : ℝ}
    (hD : D ≠ 0) (hE : E ≠ 0) (hK : K ≠ 0) (hM : M ≠ 0)
    (hden : interiorPreyEq D E A ^ p + C ≠ 0) :
    vectorField R K M C D E A p (interiorEq R K M C D E A p) = (0, 0) := by
  ext
  · simp only [vectorField_fst, interiorEq_fst, interiorEq_snd, preyRhs_def,
      interiorPredatorEq_def]
    field_simp
    ring
  · simp only [vectorField_snd, interiorEq_fst, interiorEq_snd, predatorRhs_def,
      interiorPreyEq_def]
    have hXA : E / D - A + A = E / D := sub_add_cancel (E / D) A
    rw [hXA]
    have hdiv : E / (E / D) = D := by field_simp
    rw [hdiv, sub_self, zero_mul]

/-- Biological feasibility (`Appendix A.1`): for positive parameters `R, K, M, C, D`, the interior
equilibrium `E₂ = (X*, Y*)` lies in the open positive quadrant `(0, ∞)²` if and only if
`A * D < E` and `E < D * (A + K)`. -/
theorem interiorEq_pos_iff {R K M C D E A p : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C) (hD : 0 < D) :
    (0 < (interiorEq R K M C D E A p).1 ∧ 0 < (interiorEq R K M C D E A p).2) ↔
      A * D < E ∧ E < D * (A + K) := by
  constructor
  · rintro ⟨hX, hY⟩
    simp only [interiorEq_fst, interiorPreyEq_def] at hX
    simp only [interiorEq_snd, interiorPredatorEq_def, interiorPreyEq_def] at hY
    have hAD : A * D < E := (lt_div_iff₀ hD).mp (sub_pos.mp hX)
    have hden : 0 < (E / D - A) ^ p + C := add_pos (Real.rpow_pos_of_pos hX p) hC
    have hnum : 0 < R * (1 - (E / D - A) / K) * ((E / D - A) ^ p + C) :=
      (div_pos_iff_of_pos_right hM).mp hY
    have h1 : 0 < R * (1 - (E / D - A) / K) := pos_of_mul_pos_left hnum (le_of_lt hden)
    have h2 : 0 < 1 - (E / D - A) / K := pos_of_mul_pos_right h1 (le_of_lt hR)
    have h4 : E / D - A < K := (div_lt_one hK).mp (sub_pos.mp h2)
    have hDK : E < D * (A + K) := by
      have := (div_lt_iff₀ hD).mp (by linarith : E / D < A + K)
      linarith
    exact ⟨hAD, hDK⟩
  · rintro ⟨hAD, hDK⟩
    have hX : 0 < E / D - A := sub_pos.mpr ((lt_div_iff₀ hD).mpr hAD)
    have hden : 0 < (E / D - A) ^ p + C := add_pos (Real.rpow_pos_of_pos hX p) hC
    have h4 : E / D - A < K := by
      have := (div_lt_iff₀ hD).mpr (by linarith : E < (A + K) * D)
      linarith
    have h2 : 0 < 1 - (E / D - A) / K := sub_pos.mpr ((div_lt_one hK).mpr h4)
    refine ⟨?_, ?_⟩
    · simpa [interiorEq_fst, interiorPreyEq_def] using hX
    · simp only [interiorEq_snd, interiorPredatorEq_def, interiorPreyEq_def]
      exact div_pos (mul_pos (mul_pos hR h2) hden) hM

/-- Uniqueness of the positive interior equilibrium (`Appendix A.1`): any zero `(X, Y)` of
`vectorField` in `(0, ∞)²` equals `interiorEq R K M C D E A p`. -/
theorem interiorEq_unique_in_posQuadrant {R K M C D E A p X Y : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hD : 0 < D) (hA : 0 < A)
    (hX : 0 < X) (hY : 0 < Y)
    (heq : vectorField R K M C D E A p (X, Y) = (0, 0)) :
    (X, Y) = interiorEq R K M C D E A p := by
  have heq1 : preyRhs R K M C p X Y = 0 := congrArg Prod.fst heq
  have heq2 : predatorRhs D E A X Y = 0 := congrArg Prod.snd heq
  rw [predatorRhs_def] at heq2
  have hDE : D - E / (X + A) = 0 :=
    (mul_eq_zero.mp heq2).resolve_right (pow_ne_zero 2 (ne_of_gt hY))
  have hXval : X = interiorPreyEq D E A := by
    rw [interiorPreyEq_def]
    have h2 : E = D * (X + A) :=
      (div_eq_iff (ne_of_gt (add_pos hX hA))).mp (sub_eq_zero.mp hDE).symm
    have h3 : E / D = X + A := (div_eq_iff (ne_of_gt hD)).mpr (by linarith)
    linarith
  rw [preyRhs_def] at heq1
  have hden : 0 < X ^ p + C := add_pos (Real.rpow_pos_of_pos hX p) hC
  have hYval : Y = interiorPredatorEq R K M C D E A p := by
    rw [interiorPredatorEq_def, ← hXval]
    have h2 : M * X * Y = R * X * (1 - X / K) * (X ^ p + C) :=
      (div_eq_iff (ne_of_gt hden)).mp (sub_eq_zero.mp heq1).symm
    apply mul_left_cancel₀ (mul_ne_zero (ne_of_gt hM) (ne_of_gt hX))
    calc
      M * X * Y = R * X * (1 - X / K) * (X ^ p + C) := h2
      _ = M * X * (R * (1 - X / K) * (X ^ p + C) / M) := by field_simp [ne_of_gt hM]
  exact Prod.ext hXval hYval

/-! ### Fréchet Derivative and Jacobian Matrices (`Appendix A.2`, lines 1241–1325) -/

/-- The continuous linear map on `ℝ × ℝ` associated to `jacobianMatrix R K M C D E A p X Y` via
`Matrix.toLin'` conjugated by `ContinuousLinearEquiv.finTwoArrow ℝ ℝ`. -/
def jacobianLin (R K M C D E A p X Y : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  e.toContinuousLinearMap.comp
    ((Matrix.toLin' (jacobianMatrix R K M C D E A p X Y)).toContinuousLinearMap.comp
      e.symm.toContinuousLinearMap)

@[simp]
theorem jacobianLin_apply (R K M C D E A p X Y u v : ℝ) :
    jacobianLin R K M C D E A p X Y (u, v) =
      (jacobianMatrix R K M C D E A p X Y 0 0 * u +
          jacobianMatrix R K M C D E A p X Y 0 1 * v,
        jacobianMatrix R K M C D E A p X Y 1 0 * u +
          jacobianMatrix R K M C D E A p X Y 1 1 * v) := by
  ext <;> simp [jacobianLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Fréchet differentiability of `vectorField` at any point `(X, Y)` with `0 < C`, `0 < X`, and
`0 < A + X` (`Appendix A.2`, lines 1241–1249). -/
theorem hasFDerivAt_vectorField {R K M C D E A p X Y : ℝ}
    (hC : 0 < C) (hX : 0 < X) (hAX : 0 < A + X) :
    HasFDerivAt (vectorField R K M C D E A p) (jacobianLin R K M C D E A p X Y) (X, Y) := by
  have hx : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (X, Y) :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (X, Y) :=
    hasFDerivAt_snd
  have h1a : HasFDerivAt (fun z : ℝ × ℝ ↦ R * z.1 * (1 - z.1 / K))
      ((R * (1 - X / K) + R * X * (-(1 / K))) • ContinuousLinearMap.fst ℝ ℝ ℝ) (X, Y) := by
    have hb0 : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 : ℝ) - z.1 * (1 / K))
        (0 - (1 / K) • ContinuousLinearMap.fst ℝ ℝ ℝ) (X, Y) :=
      (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (X, Y)).sub (hx.mul_const (1 / K))
    have hfun : (fun z : ℝ × ℝ ↦ (1 : ℝ) - z.1 * (1 / K)) =
        (fun z : ℝ × ℝ ↦ 1 - z.1 / K) := by
      funext z
      ring
    rw [hfun] at hb0
    have hb : HasFDerivAt (fun z : ℝ × ℝ ↦ 1 - z.1 / K)
        (-(1 / K) • ContinuousLinearMap.fst ℝ ℝ ℝ) (X, Y) :=
      hb0.congr_fderiv (DFunLike.ext _ _ fun z ↦ by simp)
    refine ((hx.const_mul R).mul hb).congr_fderiv (DFunLike.ext _ _ fun z ↦ ?_)
    simp
    ring
  have hpow : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ p)
      ((p * X ^ (p - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (X, Y) :=
    HasDerivAt.comp_hasFDerivAt (X, Y)
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (ne_of_gt hX))) hx
  have hden_pos : 0 < X ^ p + C := add_pos (Real.rpow_pos_of_pos hX p) hC
  have h1b : HasFDerivAt (fun z : ℝ × ℝ ↦ M * z.1 * z.2 / (z.1 ^ p + C))
      ((((M * Y * (X ^ p + C) - M * X * Y * (p * X ^ (p - 1))) / (X ^ p + C) ^ 2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((M * X / (X ^ p + C)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (X, Y) := by
    have hnum : HasFDerivAt (fun z : ℝ × ℝ ↦ M * z.1 * z.2)
        (((M * Y) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ((M * X) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (X, Y) :=
      ((hx.const_mul M).mul hy).congr_fderiv (DFunLike.ext _ _ fun z ↦ by simp; ring)
    have hinv : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1 ^ p + C)⁻¹)
        ((-((X ^ p + C) ^ 2)⁻¹) • ((p * X ^ (p - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (X, Y) :=
      HasDerivAt.comp_hasFDerivAt (X, Y)
        (hasDerivAt_inv (ne_of_gt hden_pos)) (hpow.add_const C)
    have hprod := hnum.mul hinv
    have hfun : ((fun z : ℝ × ℝ ↦ M * z.1 * z.2) * fun z : ℝ × ℝ ↦ (z.1 ^ p + C)⁻¹) =
        (fun z : ℝ × ℝ ↦ M * z.1 * z.2 / (z.1 ^ p + C)) := by
      funext z
      exact (div_eq_mul_inv _ _).symm
    rw [hfun] at hprod
    refine hprod.congr_fderiv (DFunLike.ext _ _ fun z ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [ne_of_gt hden_pos]
    ring
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ preyRhs R K M C p z.1 z.2)
      ((jacobianMatrix R K M C D E A p X Y 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (jacobianMatrix R K M C D E A p X Y 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (X, Y) := by
    have hsub := h1a.sub h1b
    have hfun : ((fun z : ℝ × ℝ ↦ R * z.1 * (1 - z.1 / K)) -
        fun z : ℝ × ℝ ↦ M * z.1 * z.2 / (z.1 ^ p + C)) =
        (fun z : ℝ × ℝ ↦ preyRhs R K M C p z.1 z.2) := rfl
    rw [hfun] at hsub
    refine hsub.congr_fderiv (DFunLike.ext _ _ fun z ↦ ?_)
    have hXp : X * X ^ (p - 1) = X ^ p := by
      conv_rhs => rw [← sub_add_cancel p 1]
      rw [Real.rpow_add_one (ne_of_gt hX)]
      ring
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    dsimp only [jacobianMatrix_zero_zero, jacobianMatrix_zero_one]
    have hcomm : C + X ^ p = X ^ p + C := add_comm C (X ^ p)
    rw [hcomm]
    have hpow_nz : (X ^ p + C) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hden_pos)
    have hpow_nz1 : X ^ p + C ≠ 0 := ne_of_gt hden_pos
    field_simp [hpow_nz, hpow_nz1]
    linear_combination M * Y * p * hXp * z.1
  have h2a : HasFDerivAt (fun z : ℝ × ℝ ↦ D - E / (z.1 + A))
      ((E / (X + A) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (X, Y) := by
    have hconstD : HasFDerivAt (fun _ : ℝ × ℝ ↦ D) 0 (X, Y) :=
      hasFDerivAt_const (𝕜 := ℝ) D (X, Y)
    have hinv : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1 + A)⁻¹)
        ((-((X + A) ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) (X, Y) :=
      HasDerivAt.comp_hasFDerivAt (X, Y)
        (hasDerivAt_inv (ne_of_gt (add_comm X A ▸ hAX))) (hx.add_const A)
    have hquot : HasFDerivAt (fun z : ℝ × ℝ ↦ E / (z.1 + A))
        ((-(E / (X + A) ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (X, Y) := by
      have hmul := hinv.const_mul E
      have hfun : (fun z : ℝ × ℝ ↦ E * (z.1 + A)⁻¹) =
          (fun z : ℝ × ℝ ↦ E / (z.1 + A)) := by
        funext z
        exact (div_eq_mul_inv _ _).symm
      rw [hfun] at hmul
      exact hmul.congr_fderiv (DFunLike.ext _ _ fun z ↦ by simp; ring)
    have hsub := hconstD.sub hquot
    have hfun : ((fun _ : ℝ × ℝ ↦ D) - fun z : ℝ × ℝ ↦ E / (z.1 + A)) =
        (fun z : ℝ × ℝ ↦ D - E / (z.1 + A)) := rfl
    rw [hfun] at hsub
    exact hsub.congr_fderiv (DFunLike.ext _ _ fun z ↦ by simp)
  have hy2 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 ^ 2)
      ((2 * Y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (X, Y) :=
    (hy.pow 2).congr_fderiv (DFunLike.ext _ _ fun z ↦ by simp)
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ predatorRhs D E A z.1 z.2)
      ((jacobianMatrix R K M C D E A p X Y 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (jacobianMatrix R K M C D E A p X Y 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (X, Y) := by
    have hmul := h2a.mul hy2
    have hfun : ((fun z : ℝ × ℝ ↦ D - E / (z.1 + A)) * fun z : ℝ × ℝ ↦ z.2 ^ 2) =
        (fun z : ℝ × ℝ ↦ predatorRhs D E A z.1 z.2) := rfl
    rw [hfun] at hmul
    refine hmul.congr_fderiv (DFunLike.ext _ _ fun z ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    dsimp only [jacobianMatrix_one_zero, jacobianMatrix_one_one]
    ring
  exact (hfst.prodMk hsnd).congr_fderiv
    (DFunLike.ext _ _ fun z ↦ by rw [jacobianLin_apply]; simp)

/-- Explicit `2 × 2` Jacobian matrix at the extinction equilibrium `E₀ = (0, 0)`
(`Appendix A.2`, lines 1257–1262). -/
theorem jacobian_extinctionEq (R K M C D E A p : ℝ) :
    jacobianMatrix R K M C D E A p 0 0 = !![R, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Characteristic polynomial of `J(E₀)` (`Appendix A.2`, lines 1257–1271):
`det(λ I - J(E₀)) = λ (λ - R)`, so `J(E₀)` has eigenvalues `0` and `R` and is non-hyperbolic
(degenerate, with a zero eigenvalue, rather than a hyperbolic saddle as stated on line 1271). -/
theorem charpoly_jacobian_extinctionEq (R K M C D E A p : ℝ) (lam : ℂ) :
    let J := jacobianMatrix R K M C D E A p 0 0
    (lam - J 0 0) * (lam - J 1 1) - J 0 1 * J 1 0 = lam * (lam - R) := by
  dsimp only
  simp only [jacobian_extinctionEq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_zero]
  ring

/-- Determinant of the Jacobian at the extinction equilibrium `E₀ = (0, 0)`
(`\eqref{eqn: extinct-dettr}`, line 1268). -/
theorem det_jacobian_extinctionEq (R K M C D E A p : ℝ) :
    (jacobianMatrix R K M C D E A p 0 0).det = 0 := by
  simp [Matrix.det_fin_two]

/-- Trace of the Jacobian at the extinction equilibrium `E₀ = (0, 0)`
(`\eqref{eqn: extinct-dettr}`, line 1268). -/
theorem trace_jacobian_extinctionEq (R K M C D E A p : ℝ) :
    (jacobianMatrix R K M C D E A p 0 0).trace = R := by
  simp [Matrix.trace_fin_two]

/-- Explicit `2 × 2` Jacobian matrix at the predator-free equilibrium `E₁ = (K, 0)` for `K ≠ 0`
(`Appendix A.2`, lines 1277–1282). -/
theorem jacobian_predatorFreeEq {R K M C D E A p : ℝ} (hK : K ≠ 0) :
    jacobianMatrix R K M C D E A p K 0 = !![-R, -(M * K / (C + K ^ p)); 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j
  · change jacobianMatrix R K M C D E A p K 0 0 0 = -R
    simp only [jacobianMatrix_zero_zero, mul_zero, zero_mul, zero_div, zero_sub]
    field_simp [hK]
    ring
  · simp
  · simp
  · simp

/-- Determinant of the Jacobian at the predator-free equilibrium `E₁ = (K, 0)`
(`\eqref{eqn: pred-free-dettr}`, line 1288). -/
theorem det_jacobian_predatorFreeEq (R K M C D E A p : ℝ) :
    (jacobianMatrix R K M C D E A p K 0).det = 0 := by
  simp [Matrix.det_fin_two]

/-- Trace of the Jacobian at the predator-free equilibrium `E₁ = (K, 0)`
(`\eqref{eqn: pred-free-dettr}`, line 1288). -/
theorem trace_jacobian_predatorFreeEq {R K M C D E A p : ℝ} (hK : K ≠ 0) :
    (jacobianMatrix R K M C D E A p K 0).trace = -R := by
  simp only [Matrix.trace_fin_two, jacobianMatrix_zero_zero, jacobianMatrix_one_one]
  field_simp [hK]
  ring

/-- Exact entries `J*₁₁, J*₁₂, J*₂₁, J*₂₂` of the Jacobian matrix `J(E₂)` at the interior
equilibrium `E₂ = (X*, Y*)` (`Appendix A.2`, lines 1307–1310). -/
theorem jacobian_interiorEq_entries {R K M C D E A p : ℝ}
    (hD : D ≠ 0) (hE : E ≠ 0) (hK : K ≠ 0) (hM : M ≠ 0)
    (hden : (E / D - A) ^ p + C ≠ 0) :
    let Xstar := interiorPreyEq D E A
    let Ystar := interiorPredatorEq R K M C D E A p
    jacobianMatrix R K M C D E A p Xstar Ystar 0 0 =
      (C * R * (A * D - E) +
        R * (E / D - A) ^ p * (A * D * (p + 1) + D * K * p - E * (p + 1))) /
        (D * K * ((E / D - A) ^ p + C)) ∧
    jacobianMatrix R K M C D E A p Xstar Ystar 0 1 =
      -(M * (E - A * D) / (D * ((E / D - A) ^ p + C))) ∧
    jacobianMatrix R K M C D E A p Xstar Ystar 1 0 =
      R ^ 2 * (E - D * (A + K)) ^ 2 * ((E / D - A) ^ p + C) ^ 2 / (E * K ^ 2 * M ^ 2) ∧
    jacobianMatrix R K M C D E A p Xstar Ystar 1 1 = 0 := by
  dsimp only
  have hcomm : C + (E / D - A) ^ p = (E / D - A) ^ p + C := add_comm C ((E / D - A) ^ p)
  have hAX : A + (E / D - A) = E / D := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [jacobianMatrix_zero_zero, interiorPreyEq_def, interiorPredatorEq_def, hcomm]
    generalize hu : (E / D - A) ^ p = u at hden ⊢
    field_simp [hD, hK, hM, hden]
    ring
  · simp only [jacobianMatrix_zero_one, interiorPreyEq_def, hcomm]
    field_simp [hD, hden]
  · simp only [jacobianMatrix_one_zero, interiorPreyEq_def, interiorPredatorEq_def, hAX]
    field_simp [hD, hE, hK, hM]
    ring
  · simp only [jacobianMatrix_one_one, interiorPreyEq_def, hAX]
    field_simp [hD, hE]
    ring

/-- Determinant of the Jacobian matrix `J(E₂)` at the interior equilibrium (`\eqref{eqn:det}`,
line 1316). -/
theorem det_jacobian_interiorEq {R K M C D E A p : ℝ}
    (hD : D ≠ 0) (hE : E ≠ 0) (hK : K ≠ 0) (hM : M ≠ 0)
    (hden : (E / D - A) ^ p + C ≠ 0) :
    (jacobianMatrix R K M C D E A p
      (interiorPreyEq D E A) (interiorPredatorEq R K M C D E A p)).det =
      R ^ 2 * (E - A * D) * (A * D + D * K - E) ^ 2 * ((E / D - A) ^ p + C) /
        (D * E * K ^ 2 * M) := by
  obtain ⟨h00, h01, h10, h11⟩ := jacobian_interiorEq_entries (R := R) hD hE hK hM hden
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  generalize hu : (E / D - A) ^ p = u at hden ⊢
  field_simp [hD, hE, hK, hM, hden]
  ring

/-- Positivity of `det J(E₂)` in the interior coexistence regime (`\eqref{eqn:det}`,
line 1316). -/
theorem det_jacobian_interiorEq_pos {R K M C D E A p : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E)
    (hAD : A * D < E) (hDK : E < D * (A + K)) :
    0 < (jacobianMatrix R K M C D E A p
      (interiorPreyEq D E A) (interiorPredatorEq R K M C D E A p)).det := by
  have hX : 0 < E / D - A := sub_pos.mpr ((lt_div_iff₀ hD).mpr hAD)
  have hden : 0 < (E / D - A) ^ p + C := add_pos (Real.rpow_pos_of_pos hX p) hC
  rw [det_jacobian_interiorEq (ne_of_gt hD) (ne_of_gt hE) (ne_of_gt hK) (ne_of_gt hM)
    (ne_of_gt hden)]
  have h1 : 0 < E - A * D := sub_pos.mpr hAD
  have h2 : 0 < A * D + D * K - E := by linarith
  exact div_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_pos hR) h1) (sq_pos_of_pos h2)) hden)
    (mul_pos (mul_pos (mul_pos hD hE) (sq_pos_of_pos hK)) hM)

/-- Trace of the Jacobian matrix `J(E₂)` at the interior equilibrium (`Appendix A.2`,
line 1322). -/
theorem trace_jacobian_interiorEq {R K M C D E A p : ℝ}
    (hD : D ≠ 0) (hE : E ≠ 0) (hK : K ≠ 0) (hM : M ≠ 0)
    (hden : (E / D - A) ^ p + C ≠ 0) :
    (jacobianMatrix R K M C D E A p
      (interiorPreyEq D E A) (interiorPredatorEq R K M C D E A p)).trace =
      (C * R * (A * D - E) +
        R * (E / D - A) ^ p * (A * D * (p + 1) + D * K * p - E * (p + 1))) /
        (D * K * ((E / D - A) ^ p + C)) := by
  obtain ⟨h00, _, _, h11⟩ := jacobian_interiorEq_entries (R := R) hD hE hK hM hden
  rw [Matrix.trace_fin_two, h00, h11, add_zero]

/-! ### Routh–Hurwitz Spectral Criteria (`Theorem 8`, lines 708–714) -/

/-- The trace of `J(E₂)` is strictly negative if and only if `C > C_H` (`Theorem 8`). -/
theorem trace_jacobian_interiorEq_neg_iff {R K M C D E A p : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E)
    (hAD : A * D < E) :
    (jacobianMatrix R K M C D E A p
      (interiorPreyEq D E A) (interiorPredatorEq R K M C D E A p)).trace < 0 ↔
      hopfThreshold K D E A p < C := by
  have hX : 0 < E / D - A := sub_pos.mpr ((lt_div_iff₀ hD).mpr hAD)
  have hden : 0 < (E / D - A) ^ p + C := add_pos (Real.rpow_pos_of_pos hX p) hC
  rw [trace_jacobian_interiorEq (ne_of_gt hD) (ne_of_gt hE) (ne_of_gt hK) (ne_of_gt hM)
    (ne_of_gt hden), hopfThreshold_def]
  have hdenom : 0 < D * K * ((E / D - A) ^ p + C) := mul_pos (mul_pos hD hK) hden
  have hEAD : 0 < E - A * D := sub_pos.mpr hAD
  rw [div_lt_iff₀ hdenom, zero_mul]
  constructor
  · intro hnum
    rw [div_lt_iff₀ hEAD]
    nlinarith
  · intro hCH
    have hlt := (div_lt_iff₀ hEAD).mp hCH
    nlinarith

/-- Routh–Hurwitz criterion for a `2 × 2` real matrix over `ℂ`: all complex eigenvalues of `J`
have strictly negative real part if and only if `J.trace < 0` and `0 < J.det`. -/
theorem twoByTwo_hurwitz_complex_roots_iff (J : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ lam : ℂ, (lam - J 0 0) * (lam - J 1 1) - J 0 1 * J 1 0 = 0 → lam.re < 0) ↔
      J.trace < 0 ∧ 0 < J.det := by
  set t : ℝ := J.trace
  set d : ℝ := J.det
  have hchar : ∀ lam : ℂ,
      (lam - J 0 0) * (lam - J 1 1) - J 0 1 * J 1 0 =
        lam ^ 2 - (t : ℂ) * lam + (d : ℂ) := by
    intro lam
    simp only [t, d, Matrix.trace_fin_two, Matrix.det_fin_two, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  constructor
  · intro hroots
    by_cases hdisc : 0 ≤ t ^ 2 - 4 * d
    · set s : ℝ := Real.sqrt (t ^ 2 - 4 * d)
      have hs2 : s ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hdisc
      have hroot1 : ((((t + s) / 2 : ℝ) : ℂ) - J 0 0) *
          ((((t + s) / 2 : ℝ) : ℂ) - J 1 1) - J 0 1 * J 1 0 = 0 := by
        rw [hchar]; norm_cast; nlinarith
      have hroot2 : ((((t - s) / 2 : ℝ) : ℂ) - J 0 0) *
          ((((t - s) / 2 : ℝ) : ℂ) - J 1 1) - J 0 1 * J 1 0 = 0 := by
        rw [hchar]; norm_cast; nlinarith
      have hre1 : (t + s) / 2 < 0 := by simpa using hroots _ hroot1
      have hre2 : (t - s) / 2 < 0 := by simpa using hroots _ hroot2
      refine ⟨by linarith, ?_⟩
      have hprod : 0 < ((t + s) / 2) * ((t - s) / 2) := mul_pos_of_neg_of_neg hre1 hre2
      nlinarith
    · push Not at hdisc
      set w : ℝ := Real.sqrt (4 * d - t ^ 2)
      have hw2 : w ^ 2 = 4 * d - t ^ 2 := Real.sq_sqrt (by linarith)
      let lam : ℂ := ⟨t / 2, w / 2⟩
      have hroot : (lam - J 0 0) * (lam - J 1 1) - J 0 1 * J 1 0 = 0 := by
        rw [hchar]
        apply Complex.ext
        · simp only [lam, sq, Complex.mul_re, Complex.add_re, Complex.sub_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re]
          nlinarith
        · simp only [lam, sq, Complex.mul_im, Complex.add_im, Complex.sub_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im]
          ring
      have hre : t / 2 < 0 := by simpa [lam] using hroots lam hroot
      exact ⟨by linarith, by nlinarith [sq_nonneg t]⟩
  · rintro ⟨ht, hd⟩ lam hroot
    rw [hchar] at hroot
    have hre : lam.re ^ 2 - lam.im ^ 2 - t * lam.re + d = 0 := by
      simpa [sq, Complex.mul_re, Complex.add_re, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im] using congrArg Complex.re hroot
    have him : (2 * lam.re - t) * lam.im = 0 := by
      have := congrArg Complex.im hroot
      simp only [sq, Complex.mul_im, Complex.add_im, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at this
      linarith
    rcases mul_eq_zero.mp him with hlin | hy0
    · linarith
    · rw [hy0] at hre
      by_contra hnonneg
      push Not at hnonneg
      nlinarith [sq_nonneg lam.re]

end

end Papers.arxiv_2306_13666
