module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "A shooting-Newton procedure for solving fractional terminal value problems",
   arXiv:2312.08516v1, https://arxiv.org/abs/2312.08516, DOI:
   https://doi.org/10.1016/j.amc.2024.129164. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08516.MittagLefflerSemilinear
public import Papers.arxiv_2312_08516.ShootingConvergence
public import Papers.arxiv_2312_08516.VariationalPerturbation

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Closed-Form Analytical Benchmark Solutions for Fractional Terminal Value Problems

Formalizes the closed-form analytical solutions, Volterra integral representations, terminal
variational determinant positivity, and exact single-iteration shooting-Newton convergence for the
three analytical benchmark problems in `arXiv:2312.08516v1` under standard Lean axioms:

- Non-autonomous scalar nonlinear Caputo fractional terminal value problem of order `α = 3 / 10`
  on `[0, 1]` with `|y|^{3 / 2}` nonlinearity, quasi-polynomial solution
  `y(t) = t^8 - 3 t^{83 / 20} + (9 / 4) t^{3 / 10}`, square factorization
  `y(t) = ((3 / 2) t^{3 / 20} - t^4)^2`, Caputo FDE-TVP verification, and weakly singular
  Abel–Volterra integral equation verification.
- Autonomous scalar linear Caputo fractional terminal value problem of order `α = 3 / 10` on
  `[0, 7]` with Mittag-Leffler solution `y(t) = (14 / 5) E_{3 / 10}(-(3 / 2) t^{3 / 10})`, strict
  positivity of the terminal variational determinant, and exact one-step shooting-Newton
  convergence in both linear and nonlinear flow formulations.
- Autonomous planar lower-triangular linear Caputo fractional terminal value problem of order
  `α = 1 / 2` on `[0, 2]` with closed-form matrix powers, explicit `2 × 2` matrix Mittag-Leffler
  formula, strict terminal determinant positivity, exact vector Mittag-Leffler solution recovering
  `y(0) = (2, 3)ᵀ`, and exact one-step shooting-Newton convergence in both flow formulations.

## Main declarations

- `Papers.«arxiv-2312.08516».example1Field`, `Papers.«arxiv-2312.08516».example1Sol`,
  `Papers.«arxiv-2312.08516».example1Sol_ofLp_eq_sq`,
  `Papers.«arxiv-2312.08516».isNonautoCaputoTVPSolution_example1`,
  `Papers.«arxiv-2312.08516».isNonautoVolterraIVPSolution_example1`.
- `Papers.«arxiv-2312.08516».example2Matrix`, `Papers.«arxiv-2312.08516».example2Init`,
  `Papers.«arxiv-2312.08516».example2Terminal`, `Papers.«arxiv-2312.08516».example2Sol`,
  `Papers.«arxiv-2312.08516».det_matrixMittagLefflerOne_example2_pos`,
  `Papers.«arxiv-2312.08516».isCaputoTVPSolution_example2`,
  `Papers.«arxiv-2312.08516».isVolterraIVPSolution_example2`,
  `Papers.«arxiv-2312.08516».shootingNewtonSeq_example2_one_step`.
- `Papers.«arxiv-2312.08516».example4Matrix`, `Papers.«arxiv-2312.08516».example4Init`,
  `Papers.«arxiv-2312.08516».example4Terminal`, `Papers.«arxiv-2312.08516».example4Sol`,
  `Papers.«arxiv-2312.08516».example4Matrix_pow`,
  `Papers.«arxiv-2312.08516».matrixMittagLefflerOne_example4`,
  `Papers.«arxiv-2312.08516».det_matrixMittagLefflerOne_example4_two_pos`,
  `Papers.«arxiv-2312.08516».isCaputoTVPSolution_example4`,
  `Papers.«arxiv-2312.08516».isVolterraIVPSolution_example4`,
  `Papers.«arxiv-2312.08516».shootingNewtonSeq_example4_one_step`.

## Source correspondence

- `ShootingNewton5.tex` (`arXiv:2312.08516v1`, Section 4):
  - Example 1 (`\label{prob1}`, `\label{tabex1}`, lines 697–728):
    `example1Field`, `example1Sol`, `example1Sol_ofLp_eq_sq`,
    `isNonautoCaputoTVPSolution_example1`, `isNonautoVolterraIVPSolution_example1`.
  - Example 2 (`\label{prob2}`, `\label{tabex2}`, lines 730–759):
    `example2Matrix`, `example2Init`, `example2Terminal`, `example2Sol`,
    `det_matrixMittagLefflerOne_example2_pos`, `isCaputoTVPSolution_example2`,
    `isVolterraIVPSolution_example2`, `shootingNewtonSeq_example2_one_step`.
  - Example 4 (`\label{prob4}`, `\label{tabex4}`, lines 801–828):
    `example4Matrix`, `example4Init`, `example4Terminal`, `example4Sol`, `example4Matrix_pow`,
    `matrixMittagLefflerOne_example4`, `det_matrixMittagLefflerOne_example4_two_pos`,
    `isCaputoTVPSolution_example4`, `isVolterraIVPSolution_example4`,
    `shootingNewtonSeq_example4_one_step`.
-/

public section

namespace Papers.arxiv_2312_08516

open Finset MeasureTheory Set
open scoped Topology

/-! ### Shared Fractional Power and Autonomous Linear Shooting Helpers -/

private lemma hasDerivAt_max_zero_rpow {β s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ β) (β * s ^ (β - 1)) s := by
  have hev : (fun x : ℝ ↦ (max 0 x) ^ β) =ᶠ[𝓝 s] fun x : ℝ ↦ x ^ β := by
    filter_upwards [Ioi_mem_nhds hs] with x hx using by rw [max_eq_right (mem_Ioi.mp hx).le]
  exact (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).congr_of_eventuallyEq hev

private lemma riemannLiouvilleIntegrable_deriv_max_zero_rpow {α β t : ℝ}
    (_hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ht : 0 < t) :
    RiemannLiouvilleIntegrable (1 - α) 0 (deriv fun x : ℝ ↦ (max 0 x) ^ β) t := by
  have hpos : 0 < riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ (s - 0) ^ (β - 1)) t := by
    rw [riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) ht]
    have hG1 : 0 < Real.Gamma (β - 1 + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Real.Gamma (1 - α + (β - 1) + 1) := Real.Gamma_pos_of_pos (by linarith)
    have htp : 0 < (t - 0) ^ (1 - α + (β - 1)) := Real.rpow_pos_of_pos (sub_pos.mpr ht) _
    positivity
  have hbase : IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • (s - 0) ^ (β - 1))
      (Ioo 0 t) := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      (intervalIntegral.intervalIntegrable_of_integral_ne_zero ?_)
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
      ← riemannLiouvilleIntegral_def]
    exact hpos.ne'
  rw [riemannLiouvilleIntegrable_iff]
  refine IntegrableOn.congr_fun (hbase.const_mul β) (fun s hs ↦ ?_) measurableSet_Ioo
  rw [(hasDerivAt_max_zero_rpow (β := β) hs.1).deriv, sub_zero]
  dsimp only [smul_eq_mul]; ring

private lemma caputoDeriv_max_rpow {α β t : ℝ} (hα1 : α < 1) (hβ : 0 < β) (ht : 0 < t) :
    caputoDeriv α 0 (fun x : ℝ ↦ (max 0 x) ^ β) t =
      (Real.Gamma (β + 1) / Real.Gamma (β - α + 1)) * t ^ (β - α) := by
  rw [caputoDeriv_def]
  have hcongr : riemannLiouvilleIntegral (1 - α) 0 (deriv fun x : ℝ ↦ (max 0 x) ^ β) t =
      riemannLiouvilleIntegral (1 - α) 0 (β • fun s : ℝ ↦ (s - 0) ^ (β - 1)) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦ by
      rw [(hasDerivAt_max_zero_rpow (β := β) hs.1).deriv, Pi.smul_apply, smul_eq_mul, sub_zero]
  rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) ht, sub_zero,
    show β - 1 + 1 = β by ring, show 1 - α + (β - 1) + 1 = β - α + 1 by ring,
    show 1 - α + (β - 1) = β - α by ring, ← mul_assoc, ← mul_div_assoc,
    ← Real.Gamma_add_one hβ.ne']

private lemma caputoDeriv_single_zero {α t : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ φ s) :
    caputoDeriv α 0 (fun x ↦ EuclideanSpace.single (0 : Fin 1) (φ x)) t =
      EuclideanSpace.single (0 : Fin 1) (caputoDeriv α 0 φ t) := by
  have hsingle : ∀ r : ℝ,
      EuclideanSpace.single (0 : Fin 1) r = r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    intro r; ext i; fin_cases i; simp
  have hlhs : (fun x ↦ EuclideanSpace.single (0 : Fin 1) (φ x)) =
      fun x ↦ φ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := funext fun x ↦ hsingle (φ x)
  rw [hlhs, hsingle (caputoDeriv α 0 φ t), caputoDeriv_def, caputoDeriv_def,
    riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  have hcongr : EqOn (deriv fun x ↦ φ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (fun s ↦ deriv φ s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (Ioo 0 t) :=
    fun s hs ↦ ((hφ s hs).hasDerivAt.smul_const _).deriv
  rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [hcongr hs, smul_smul, ← smul_eq_mul], integral_smul_const]

private lemma autonomousLinear_shootingNewtonSeq_one_step {m : ℕ} {α T : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (L : Matrix (Fin m) (Fin m) ℝ)
    (ρStar η : EuclideanSpace ℝ (Fin m))
    (hη : η = Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
      (matrixMittagLefflerOne α (T ^ α • L)) ρStar)
    (hdet : (matrixMittagLefflerOne α (T ^ α • L)).det ≠ 0) :
    (let yT := fun ρ ↦ nonautoLinearFlow α T (fun _ ↦ L) 0 ρ T
     let ΦT := fun _ : EuclideanSpace ℝ (Fin m) ↦ linearVariationalMatrix α T (fun _ ↦ L) T
     IsWellPosedTVPRoot yT ΦT η ρStar ∧ shootingNewtonSeq yT ΦT η η 1 = ρStar ∧
       ∀ (ρ₀ : EuclideanSpace ℝ (Fin m)) {ℓ : ℕ}, 1 ≤ ℓ →
         shootingNewtonSeq yT ΦT η ρ₀ ℓ = ρStar) ∧
    (let yT := fun ρ ↦ ivpFlow α T (semilinearField L 0) ρ T
     let ΦT := fun ρ ↦ variationalMatrix α T (semilinearField L 0) ρ T
     IsWellPosedTVPRoot yT ΦT η ρStar ∧ shootingNewtonSeq yT ΦT η η 1 = ρStar ∧
       ∀ (ρ₀ : EuclideanSpace ℝ (Fin m)) {ℓ : ℕ}, 1 ≤ ℓ →
         shootingNewtonSeq yT ΦT η ρ₀ ℓ = ρStar) := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have hM : linearVariationalMatrix α T (fun _ ↦ L) T = matrixMittagLefflerOne α (T ^ α • L) :=
    linearVariationalMatrix_const_terminal hα hT L
  have hsemi_eq : semilinearField L 0 = fun y ↦ e L y := by ext y i; simp [e]
  have hf_lip : LipschitzWith ‖e L‖₊ (semilinearField L 0) := hsemi_eq ▸ (e L).lipschitzWith
  have hjac : ∀ y : EuclideanSpace ℝ (Fin m), jacobianMatrix (semilinearField L 0) y = L := by
    intro y; rw [jacobianMatrix_def, hsemi_eq, (e L).fderiv]; exact e.symm_apply_apply L
  have hΦ_eq : (fun ρ ↦ variationalMatrix α T (semilinearField L 0) ρ T) =
      fun _ : EuclideanSpace ℝ (Fin m) ↦ linearVariationalMatrix α T (fun _ ↦ L) T := by
    ext ρ i k; simp [variationalMatrix_apply, hjac]
  have hy_lin : ∀ ρ : EuclideanSpace ℝ (Fin m),
      nonautoLinearFlow α T (fun _ ↦ L) 0 ρ T =
        e (matrixMittagLefflerOne α (T ^ α • L)) ρ := fun ρ ↦ by
    have hsol := isVolterraIVPSolution_iff.mp
      (isVolterraIVPSolution_matrixMittagLefflerPropagator hα T L ρ)
    have hnonauto : IsNonautoVolterraIVPSolution α T (linearField (fun _ ↦ L) 0) ρ
        (fun t ↦ e (matrixMittagLefflerPropagator α L t) ρ) :=
      isNonautoVolterraIVPSolution_iff.mpr ⟨hsol.1, fun t ht ↦
        (hsol.2 t ht).trans (congr_arg (ρ + ·)
          (riemannLiouvilleIntegral_congr fun _ _ ↦ by simp [e]))⟩
    have heq := (existsUnique_nonautoLinearVolterraIVPSolution (b := 0) ρ hα hT
      continuousOn_const continuousOn_const).2 _ hnonauto ⟨hT, le_rfl⟩
    exact heq.symm.trans (by rw [matrixMittagLefflerPropagator_of_nonneg α L hT])
  have hy_eq : (fun ρ ↦ ivpFlow α T (semilinearField L 0) ρ T) =
      fun ρ ↦ nonautoLinearFlow α T (fun _ ↦ L) 0 ρ T := funext fun ρ ↦ by
    have heq := (existsUnique_volterraIVPSolution_of_lipschitz ρ hα hT hf_lip).2
      _ (isVolterraIVPSolution_matrixMittagLefflerPropagator hα T L ρ) ⟨hT, le_rfl⟩
    rw [← heq, matrixMittagLefflerPropagator_of_nonneg α L hT, hy_lin ρ]
  have hstep := shootingNewtonSeq_nonautoLinearFlow_one_step (A := fun _ ↦ L) (b := 0) η
    hα hT continuousOn_const continuousOn_const (hM ▸ hdet)
  have hroot_eq : e (linearVariationalMatrix α T (fun _ ↦ L) T)⁻¹
      (η - nonautoLinearFlow α T (fun _ ↦ L) 0 0 T) = ρStar := by
    rw [hy_lin 0, map_zero, sub_zero, hM, hη]
    change (e (matrixMittagLefflerOne α (T ^ α • L))⁻¹ *
      e (matrixMittagLefflerOne α (T ^ α • L))) ρStar = ρStar
    rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), map_one]; rfl
  dsimp only at hstep ⊢; rw [hroot_eq] at hstep
  rcases hstep with ⟨hwp, _, h1, hall⟩
  have hlin_part : IsWellPosedTVPRoot (fun ρ ↦ nonautoLinearFlow α T (fun _ ↦ L) 0 ρ T)
      (fun _ ↦ linearVariationalMatrix α T (fun _ ↦ L) T) η ρStar ∧
      shootingNewtonSeq (fun ρ ↦ nonautoLinearFlow α T (fun _ ↦ L) 0 ρ T)
        (fun _ ↦ linearVariationalMatrix α T (fun _ ↦ L) T) η η 1 = ρStar ∧
      ∀ (ρ₀ : EuclideanSpace ℝ (Fin m)) {ℓ : ℕ}, 1 ≤ ℓ →
        shootingNewtonSeq (fun ρ ↦ nonautoLinearFlow α T (fun _ ↦ L) 0 ρ T)
          (fun _ ↦ linearVariationalMatrix α T (fun _ ↦ L) T) η ρ₀ ℓ = ρStar :=
    ⟨hwp, h1 η, hall⟩
  exact ⟨hlin_part, hy_eq ▸ hΦ_eq ▸ hlin_part⟩

/-! ### Scalar Nonlinear Fractional Terminal Value Benchmark -/

/-- Non-autonomous scalar vector field on `EuclideanSpace ℝ (Fin 1)` for the order `α = 3 / 10`
nonlinear terminal value problem on `[0, 1]`. -/
noncomputable def example1Field (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0
    (-|y.ofLp 0| ^ (3 / 2 : ℝ) +
      ((Nat.factorial 8 : ℝ) / Real.Gamma (87 / 10)) * t ^ (77 / 10 : ℝ) -
      3 * (Real.Gamma (103 / 20) / Real.Gamma (97 / 20)) * t ^ (77 / 20 : ℝ) +
      ((3 / 2 : ℝ) * t ^ (3 / 20 : ℝ) - t ^ (4 : ℕ)) ^ 3 +
      (9 / 4 : ℝ) * Real.Gamma (13 / 10))

/-- Definitional unfolding of `example1Field`. -/
lemma example1Field_def :
    example1Field = fun t y ↦ EuclideanSpace.single 0
      (-|y.ofLp 0| ^ (3 / 2 : ℝ) +
        ((Nat.factorial 8 : ℝ) / Real.Gamma (87 / 10)) * t ^ (77 / 10 : ℝ) -
        3 * (Real.Gamma (103 / 20) / Real.Gamma (97 / 20)) * t ^ (77 / 20 : ℝ) +
        ((3 / 2 : ℝ) * t ^ (3 / 20 : ℝ) - t ^ (4 : ℕ)) ^ 3 +
        (9 / 4 : ℝ) * Real.Gamma (13 / 10)) := by rfl

@[simp, grind =] theorem example1Field_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    example1Field t y = EuclideanSpace.single 0
      (-|y.ofLp 0| ^ (3 / 2 : ℝ) +
        ((Nat.factorial 8 : ℝ) / Real.Gamma (87 / 10)) * t ^ (77 / 10 : ℝ) -
        3 * (Real.Gamma (103 / 20) / Real.Gamma (97 / 20)) * t ^ (77 / 20 : ℝ) +
        ((3 / 2 : ℝ) * t ^ (3 / 20 : ℝ) - t ^ (4 : ℕ)) ^ 3 +
        (9 / 4 : ℝ) * Real.Gamma (13 / 10)) := by rfl

/-- Closed-form quasi-polynomial trajectory
$y(t) = \max(0, t)^8 - 3 \max(0, t)^{83 / 20} + \frac{9}{4} \max(0, t)^{3 / 10}$ in
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def example1Sol (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0
    ((max 0 t) ^ (8 : ℕ) - 3 * (max 0 t) ^ (83 / 20 : ℝ) + (9 / 4 : ℝ) * (max 0 t) ^ (3 / 10 : ℝ))

/-- Definitional unfolding of `example1Sol`. -/
lemma example1Sol_def :
    example1Sol = fun t ↦ EuclideanSpace.single 0
      ((max 0 t) ^ (8 : ℕ) - 3 * (max 0 t) ^ (83 / 20 : ℝ) +
        (9 / 4 : ℝ) * (max 0 t) ^ (3 / 10 : ℝ)) := by rfl

@[simp, grind =] theorem example1Sol_apply (t : ℝ) :
    example1Sol t = EuclideanSpace.single 0
      ((max 0 t) ^ (8 : ℕ) - 3 * (max 0 t) ^ (83 / 20 : ℝ) +
        (9 / 4 : ℝ) * (max 0 t) ^ (3 / 10 : ℝ)) := by rfl

/-- Square factorization $y(t) = (\frac{3}{2} t^{3 / 20} - t^4)^2$ for $t \ge 0$, nonnegativity
of $\frac{3}{2} t^{3 / 20} - t^4$ on $[0, 1]$, and exact cancellation of the nonlinear term
$-|y(t)|^{3 / 2} + (\frac{3}{2} t^{3 / 20} - t^4)^3 = 0$ across $[0, 1]$. -/
theorem example1Sol_ofLp_eq_sq :
    (∀ {t : ℝ}, 0 ≤ t →
      (example1Sol t).ofLp 0 = ((3 / 2 : ℝ) * t ^ (3 / 20 : ℝ) - t ^ (4 : ℕ)) ^ 2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (3 / 2 : ℝ) * t ^ (3 / 20 : ℝ) - t ^ (4 : ℕ)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      -|(example1Sol t).ofLp 0| ^ (3 / 2 : ℝ) +
        ((3 / 2 : ℝ) * t ^ (3 / 20 : ℝ) - t ^ (4 : ℕ)) ^ 3 = 0) := by
  have hsq : ∀ {t : ℝ}, 0 ≤ t →
      (example1Sol t).ofLp 0 = ((3 / 2 : ℝ) * t ^ (3 / 20 : ℝ) - t ^ (4 : ℕ)) ^ 2 := by
    intro t ht
    simp only [example1Sol_apply, PiLp.single_eq_same, max_eq_right ht]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · norm_num
    · have h1 : (t ^ (3 / 20 : ℝ)) ^ 2 = t ^ (3 / 10 : ℝ) := by
        rw [← Real.rpow_natCast (t ^ (3 / 20 : ℝ)), ← Real.rpow_mul ht]; norm_num
      have h2 : t ^ (3 / 20 : ℝ) * t ^ (4 : ℕ) = t ^ (83 / 20 : ℝ) := by
        rw [← Real.rpow_natCast t 4, ← Real.rpow_add ht_pos]; norm_num
      calc t ^ (8 : ℕ) - 3 * t ^ (83 / 20 : ℝ) + (9 / 4 : ℝ) * t ^ (3 / 10 : ℝ)
          = (t ^ (4 : ℕ)) ^ 2 - 3 * (t ^ (3 / 20 : ℝ) * t ^ (4 : ℕ)) +
              (9 / 4 : ℝ) * (t ^ (3 / 20 : ℝ)) ^ 2 := by rw [h1, h2]; ring
        _ = ((3 / 2 : ℝ) * t ^ (3 / 20 : ℝ) - t ^ (4 : ℕ)) ^ 2 := by ring
  have hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (3 / 2 : ℝ) * t ^ (3 / 20 : ℝ) - t ^ (4 : ℕ) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · norm_num
    · have h4 := Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 (by norm_num : (3 / 20 : ℝ) ≤ 4)
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h4
      linarith [Real.rpow_nonneg ht.1 (3 / 20 : ℝ)]
  refine ⟨hsq, hnonneg, fun t ht ↦ ?_⟩
  let u : ℝ := (3 / 2 : ℝ) * t ^ (3 / 20 : ℝ) - t ^ (4 : ℕ)
  rw [hsq ht.1, show ((3 / 2 : ℝ) * t ^ (3 / 20 : ℝ) - t ^ (4 : ℕ)) = u from rfl,
    abs_of_nonneg (sq_nonneg u), ← Real.rpow_natCast u 2, ← Real.rpow_mul (hnonneg t ht),
    show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- `example1Sol` solves the non-autonomous scalar Caputo fractional terminal value problem on
`[0, 1]` with terminal value `1 / 4` and initial value `example1Sol 0 = 0`. -/
theorem isNonautoCaputoTVPSolution_example1 :
    IsNonautoCaputoTVPSolution (3 / 10) 1 example1Field
      (EuclideanSpace.single 0 (1 / 4)) example1Sol ∧ example1Sol 0 = 0 := by
  let φ : ℝ → ℝ := fun x ↦
    (max 0 x) ^ (8 : ℝ) - 3 * (max 0 x) ^ (83 / 20 : ℝ) + (9 / 4 : ℝ) * (max 0 x) ^ (3 / 10 : ℝ)
  have hsol_φ : example1Sol = fun x ↦ EuclideanSpace.single 0 (φ x) := by
    ext x i; simp [example1Sol_apply, φ]
  have hm : Continuous fun x : ℝ ↦ max 0 x := continuous_const.max continuous_id
  have hcont_φ : Continuous φ :=
    ((hm.rpow_const fun _ ↦ Or.inr (by norm_num)).sub
      (continuous_const.mul (hm.rpow_const fun _ ↦ Or.inr (by norm_num)))).add
      (continuous_const.mul (hm.rpow_const fun _ ↦ Or.inr (by norm_num)))
  have hsingle : ∀ r : ℝ,
      EuclideanSpace.single (0 : Fin 1) r = r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    intro r; ext i; fin_cases i; simp
  have hcont : Continuous example1Sol := by
    rw [hsol_φ]; exact (hcont_φ.smul continuous_const).congr fun x ↦ (hsingle (φ x)).symm
  have h0 : example1Sol 0 = 0 := by ext i; simp [example1Sol_apply]
  have h1 : example1Sol 1 = EuclideanSpace.single 0 (1 / 4) := by
    ext i; simp [example1Sol_apply]; norm_num
  refine ⟨isNonautoCaputoTVPSolution_iff.mpr ⟨hcont.continuousOn, fun t ht ↦ ?_, h1⟩, h0⟩
  have hα0 : (0 : ℝ) < 3 / 10 := by norm_num
  have hα1 : (3 / 10 : ℝ) < 1 := by norm_num
  have hφ_deriv : ∀ s > 0, HasDerivAt φ
      (8 * s ^ ((8 : ℝ) - 1) - 3 * ((83 / 20 : ℝ) * s ^ ((83 / 20 : ℝ) - 1)) +
        (9 / 4 : ℝ) * ((3 / 10 : ℝ) * s ^ ((3 / 10 : ℝ) - 1))) s := fun s hs ↦
    ((hasDerivAt_max_zero_rpow (β := 8) hs).sub
      ((hasDerivAt_max_zero_rpow (β := 83 / 20) hs).const_mul 3)).add
      ((hasDerivAt_max_zero_rpow (β := 3 / 10) hs).const_mul (9 / 4))
  nth_rw 1 [hsol_φ]
  rw [caputoDeriv_single_zero fun s hs ↦ (hφ_deriv s hs.1).differentiableAt]
  let g₁ : ℝ → ℝ := deriv fun x : ℝ ↦ (max 0 x) ^ (8 : ℝ)
  let g₂ : ℝ → ℝ := deriv fun x : ℝ ↦ (max 0 x) ^ (83 / 20 : ℝ)
  let g₃ : ℝ → ℝ := deriv fun x : ℝ ↦ (max 0 x) ^ (3 / 10 : ℝ)
  have hg₁ := riemannLiouvilleIntegrable_deriv_max_zero_rpow (β := 8) hα0 hα1 (by norm_num) ht.1
  have hg₂ :=
    riemannLiouvilleIntegrable_deriv_max_zero_rpow (β := 83 / 20) hα0 hα1 (by norm_num) ht.1
  have hg₃ :=
    riemannLiouvilleIntegrable_deriv_max_zero_rpow (β := 3 / 10) hα0 hα1 (by norm_num) ht.1
  have hcap_φ : caputoDeriv (3 / 10) 0 φ t =
      caputoDeriv (3 / 10) 0 (fun x : ℝ ↦ (max 0 x) ^ (8 : ℝ)) t -
        3 * caputoDeriv (3 / 10) 0 (fun x : ℝ ↦ (max 0 x) ^ (83 / 20 : ℝ)) t +
        (9 / 4 : ℝ) * caputoDeriv (3 / 10) 0 (fun x : ℝ ↦ (max 0 x) ^ (3 / 10 : ℝ)) t := by
    rw [caputoDeriv_def]
    have hcongr : riemannLiouvilleIntegral (1 - 3 / 10) 0 (deriv φ) t =
        riemannLiouvilleIntegral (1 - 3 / 10) 0 (g₁ - (3 : ℝ) • g₂ + (9 / 4 : ℝ) • g₃) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ by
        dsimp only [g₁, g₂, g₃, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [(hφ_deriv s hs.1).deriv, (hasDerivAt_max_zero_rpow (β := 8) hs.1).deriv,
          (hasDerivAt_max_zero_rpow (β := 83 / 20) hs.1).deriv,
          (hasDerivAt_max_zero_rpow (β := 3 / 10) hs.1).deriv]
    rw [hcongr, riemannLiouvilleIntegral_add (hg₁.sub (hg₂.smul 3)) (hg₃.smul (9 / 4)),
      riemannLiouvilleIntegral_sub hg₁ (hg₂.smul 3), riemannLiouvilleIntegral_const_smul,
      riemannLiouvilleIntegral_const_smul, smul_eq_mul, smul_eq_mul]; rfl
  rw [hcap_φ, caputoDeriv_max_rpow hα1 (by norm_num) ht.1,
    caputoDeriv_max_rpow hα1 (by norm_num) ht.1, caputoDeriv_max_rpow hα1 (by norm_num) ht.1]
  have hfact : Real.Gamma ((8 : ℝ) + 1) = (Nat.factorial 8 : ℝ) := by
    exact_mod_cast Real.Gamma_nat_eq_factorial 8
  have hcancel := example1Sol_ofLp_eq_sq.2.2 t ⟨ht.1.le, ht.2⟩
  rw [example1Field_apply]; congr 1
  rw [hfact, show (8 : ℝ) - 3 / 10 + 1 = 87 / 10 by norm_num,
    show (8 : ℝ) - 3 / 10 = 77 / 10 by norm_num, show (83 / 20 : ℝ) + 1 = 103 / 20 by norm_num,
    show (83 / 20 : ℝ) - 3 / 10 + 1 = 97 / 20 by norm_num,
    show (83 / 20 : ℝ) - 3 / 10 = 77 / 20 by norm_num,
    show (3 / 10 : ℝ) + 1 = 13 / 10 by norm_num, show (3 / 10 : ℝ) - 3 / 10 + 1 = 1 by norm_num,
    show (3 / 10 : ℝ) - 3 / 10 = 0 by norm_num, Real.Gamma_one, div_one, Real.rpow_zero, mul_one]
  linarith

/-- `example1Sol` solves the weakly singular non-autonomous Abel–Volterra fractional integral
equation on `[0, 1]` with initial value `0`. -/
theorem isNonautoVolterraIVPSolution_example1 :
    IsNonautoVolterraIVPSolution (3 / 10) 1 example1Field 0 example1Sol := by
  obtain ⟨htvp, h0⟩ := isNonautoCaputoTVPSolution_example1
  rcases isNonautoCaputoTVPSolution_iff.mp htvp with ⟨hcont, hcap, _⟩
  let v₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let dφ : ℝ → ℝ := fun s ↦
    8 * s ^ (7 : ℝ) - (249 / 20 : ℝ) * s ^ (63 / 20 : ℝ) + (27 / 40 : ℝ) * s ^ (-7 / 10 : ℝ)
  have hd_sol : ∀ s > 0, HasDerivAt example1Sol (dφ s • v₀) s := fun s hs ↦ by
    have hd_num : HasDerivAt
        (fun x : ℝ ↦ (max 0 x) ^ (8 : ℝ) - 3 * (max 0 x) ^ (83 / 20 : ℝ) +
          (9 / 4 : ℝ) * (max 0 x) ^ (3 / 10 : ℝ)) (dφ s) s :=
      (((hasDerivAt_max_zero_rpow (β := 8) hs).sub
        ((hasDerivAt_max_zero_rpow (β := 83 / 20) hs).const_mul 3)).add
        ((hasDerivAt_max_zero_rpow (β := 3 / 10) hs).const_mul (9 / 4))).congr_deriv <| by
          dsimp only [dφ]
          rw [show (8 : ℝ) - 1 = 7 by norm_num, show (83 / 20 : ℝ) - 1 = 63 / 20 by norm_num,
            show (3 / 10 : ℝ) - 1 = -7 / 10 by norm_num]; ring
    refine (hd_num.smul_const v₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    ext i; fin_cases i; simp [v₀, example1Sol_apply]
  have hint_rpow : ∀ p : ℝ, -1 < p → IntegrableOn (fun s : ℝ ↦ s ^ p) (Ioo 0 1) := fun p hp ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  have hint_dφ : IntegrableOn dφ (Ioo 0 1) :=
    (((hint_rpow 7 (by norm_num)).const_mul 8).sub
      ((hint_rpow (63 / 20) (by norm_num)).const_mul (249 / 20))).add
      ((hint_rpow (-7 / 10) (by norm_num)).const_mul (27 / 40))
  exact isNonautoVolterraIVPSolution_of_isNonautoCaputoIVPSolution (by norm_num) (by norm_num)
    (isNonautoCaputoIVPSolution_iff.mpr ⟨hcont, hcap, h0⟩)
    (fun s hs ↦ (hd_sol s hs.1).differentiableAt.differentiableWithinAt)
    (IntegrableOn.congr_fun (hint_dφ.smul_const v₀)
      (fun s hs ↦ ((hd_sol s hs.1).deriv).symm) measurableSet_Ioo)

/-! ### Autonomous Scalar Linear Mittag-Leffler Benchmark -/

/-- Scalar coefficient matrix `-(3 / 2) • 1` on `Fin 1` for the order `α = 3 / 10` autonomous
linear terminal value benchmark on `[0, 7]`. -/
noncomputable def example2Matrix : Matrix (Fin 1) (Fin 1) ℝ := -(3 / 2 : ℝ) • 1

/-- Definitional unfolding of `example2Matrix`. -/
lemma example2Matrix_def : example2Matrix = -(3 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rfl

@[simp, grind =] theorem example2Matrix_apply (i j : Fin 1) :
    example2Matrix i j = -(3 / 2 : ℝ) := by
  fin_cases i; fin_cases j; simp [example2Matrix_def]

/-- Exact initial value `14 / 5` in `EuclideanSpace ℝ (Fin 1)` for the scalar linear
Mittag-Leffler benchmark. -/
noncomputable def example2Init : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (14 / 5)

/-- Definitional unfolding of `example2Init`. -/
lemma example2Init_def : example2Init = EuclideanSpace.single 0 (14 / 5) := by rfl

@[simp, grind =] theorem example2Init_ofLp : example2Init.ofLp 0 = 14 / 5 := by
  simp [example2Init_def]

/-- Terminal value `(14 / 5) E_{3 / 10}(-(3 / 2) · 7^{3 / 10})` at `T = 7` in
`EuclideanSpace ℝ (Fin 1)` for the scalar linear Mittag-Leffler benchmark. -/
noncomputable def example2Terminal : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0
    ((14 / 5 : ℝ) * Real.mittagLefflerOne (3 / 10) (-(3 / 2 : ℝ) * (7 : ℝ) ^ (3 / 10 : ℝ)))

/-- Definitional unfolding of `example2Terminal`. -/
lemma example2Terminal_def :
    example2Terminal = EuclideanSpace.single 0
      ((14 / 5 : ℝ) *
        Real.mittagLefflerOne (3 / 10) (-(3 / 2 : ℝ) * (7 : ℝ) ^ (3 / 10 : ℝ))) := by rfl

@[simp, grind =] theorem example2Terminal_ofLp :
    example2Terminal.ofLp 0 =
      (14 / 5 : ℝ) * Real.mittagLefflerOne (3 / 10) (-(3 / 2 : ℝ) * (7 : ℝ) ^ (3 / 10 : ℝ)) := by
  simp [example2Terminal_def]

/-- Closed-form Mittag-Leffler trajectory
$y(t) = \frac{14}{5} E_{3 / 10}(-\frac{3}{2} \max(0, t)^{3 / 10})$ in `EuclideanSpace ℝ (Fin 1)`.
-/
noncomputable def example2Sol (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0
    ((14 / 5 : ℝ) * Real.mittagLefflerOne (3 / 10) (-(3 / 2 : ℝ) * (max 0 t) ^ (3 / 10 : ℝ)))

/-- Definitional unfolding of `example2Sol`. -/
lemma example2Sol_def :
    example2Sol = fun t ↦ EuclideanSpace.single 0
      ((14 / 5 : ℝ) *
        Real.mittagLefflerOne (3 / 10) (-(3 / 2 : ℝ) * (max 0 t) ^ (3 / 10 : ℝ))) := by rfl

@[simp, grind =] theorem example2Sol_apply (t : ℝ) :
    example2Sol t = EuclideanSpace.single 0
      ((14 / 5 : ℝ) *
        Real.mittagLefflerOne (3 / 10) (-(3 / 2 : ℝ) * (max 0 t) ^ (3 / 10 : ℝ))) := by rfl

private lemma matrixMittagLefflerOne_example2 (z : ℝ) :
    matrixMittagLefflerOne (3 / 10) (z • example2Matrix) =
      Real.mittagLefflerOne (3 / 10) (-(3 / 2 : ℝ) * z) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [example2Matrix_def, smul_smul, show z * -(3 / 2 : ℝ) = -(3 / 2 : ℝ) * z by ring]
  exact matrixMittagLefflerOne_smul_one (by norm_num) _

private lemma example2Sol_eq_propagator :
    example2Sol = fun t ↦ Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
      (matrixMittagLefflerPropagator (3 / 10) example2Matrix t) example2Init := by
  ext t i; fin_cases i
  rw [matrixMittagLefflerPropagator_def, matrixMittagLefflerOne_example2, map_smul, map_one,
    smul_apply, one_apply_eq_self]
  change (example2Sol t).ofLp 0 =
    Real.mittagLefflerOne (3 / 10) (-(3 / 2 : ℝ) * max 0 t ^ (3 / 10 : ℝ)) * example2Init.ofLp 0
  simp [example2Sol_apply, example2Init_ofLp, mul_comm]

private lemma example2Terminal_eq_mittagLeffler :
    example2Terminal = Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
      (matrixMittagLefflerOne (3 / 10) ((7 : ℝ) ^ (3 / 10 : ℝ) • example2Matrix))
      example2Init := by
  have h := congr_fun example2Sol_eq_propagator 7
  rw [matrixMittagLefflerPropagator_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 7)] at h
  refine (?_ : example2Terminal = example2Sol 7).trans h
  rw [example2Terminal_def, example2Sol_apply, max_eq_right (by norm_num : (0 : ℝ) ≤ 7)]

/-- Strict positivity of the terminal matrix Mittag-Leffler determinant at `T = 7` for the scalar
autonomous linear benchmark. -/
theorem det_matrixMittagLefflerOne_example2_pos :
    0 < (matrixMittagLefflerOne (3 / 10) ((7 : ℝ) ^ (3 / 10 : ℝ) • example2Matrix)).det := by
  rw [matrixMittagLefflerOne_example2, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one,
    mul_one]
  exact mittagLefflerOne_pos_of_lt_one (by norm_num) (by norm_num) _

/-- `example2Sol` solves the scalar autonomous linear Caputo fractional terminal value problem on
`[0, 7]` with terminal value `example2Terminal` and initial value `example2Init`. -/
theorem isCaputoTVPSolution_example2 :
    IsCaputoTVPSolution (3 / 10) 7 (semilinearField example2Matrix 0)
      example2Terminal example2Sol ∧ example2Sol 0 = example2Init := by
  refine ⟨?_, ?_⟩
  · rw [example2Terminal_eq_mittagLeffler, example2Sol_eq_propagator]
    exact isCaputoTVPSolution_matrixMittagLefflerPropagator
      (by norm_num) (by norm_num) (by norm_num) example2Matrix example2Init
  · rw [example2Sol_eq_propagator]; dsimp only
    rw [matrixMittagLefflerPropagator_zero (by norm_num), map_one, one_apply_eq_self]

/-- `example2Sol` solves the scalar autonomous linear Abel–Volterra fractional initial value
problem on `[0, 7]` with initial value `example2Init`. -/
theorem isVolterraIVPSolution_example2 :
    IsVolterraIVPSolution (3 / 10) 7 (semilinearField example2Matrix 0)
      example2Init example2Sol := by
  rw [example2Sol_eq_propagator]
  exact isVolterraIVPSolution_matrixMittagLefflerPropagator (by norm_num) 7
    example2Matrix example2Init

/-- Exact one-step shooting-Newton convergence to `example2Init` on the scalar autonomous linear
benchmark on `[0, 7]` for both `nonautoLinearFlow`/`linearVariationalMatrix` and
`ivpFlow`/`variationalMatrix`. -/
theorem shootingNewtonSeq_example2_one_step :
    (let yT := fun ρ ↦ nonautoLinearFlow (3 / 10) 7 (fun _ ↦ example2Matrix) 0 ρ 7
     let ΦT := fun _ : EuclideanSpace ℝ (Fin 1) ↦
       linearVariationalMatrix (3 / 10) 7 (fun _ ↦ example2Matrix) 7
     IsWellPosedTVPRoot yT ΦT example2Terminal example2Init ∧
       shootingNewtonSeq yT ΦT example2Terminal example2Terminal 1 = example2Init ∧
       ∀ (ρ₀ : EuclideanSpace ℝ (Fin 1)) {ℓ : ℕ}, 1 ≤ ℓ →
         shootingNewtonSeq yT ΦT example2Terminal ρ₀ ℓ = example2Init) ∧
    (let yT := fun ρ ↦ ivpFlow (3 / 10) 7 (semilinearField example2Matrix 0) ρ 7
     let ΦT := fun ρ ↦ variationalMatrix (3 / 10) 7 (semilinearField example2Matrix 0) ρ 7
     IsWellPosedTVPRoot yT ΦT example2Terminal example2Init ∧
       shootingNewtonSeq yT ΦT example2Terminal example2Terminal 1 = example2Init ∧
       ∀ (ρ₀ : EuclideanSpace ℝ (Fin 1)) {ℓ : ℕ}, 1 ≤ ℓ →
         shootingNewtonSeq yT ΦT example2Terminal ρ₀ ℓ = example2Init) :=
  autonomousLinear_shootingNewtonSeq_one_step (by norm_num) (by norm_num) example2Matrix
    example2Init example2Terminal example2Terminal_eq_mittagLeffler
    det_matrixMittagLefflerOne_example2_pos.ne'

/-! ### Autonomous Planar Linear Mittag-Leffler Benchmark -/

/-- Lower-triangular `2 × 2` system matrix `!![-3, 0; -2, -1]` for the order `α = 1 / 2` planar
autonomous linear terminal value benchmark on `[0, 2]`. -/
def example4Matrix : Matrix (Fin 2) (Fin 2) ℝ := !![(-3 : ℝ), 0; -2, -1]

/-- Definitional unfolding of `example4Matrix`. -/
lemma example4Matrix_def : example4Matrix = !![(-3 : ℝ), 0; -2, -1] := by rfl

/-- Exact initial vector `(2, 3)ᵀ` in `EuclideanSpace ℝ (Fin 2)` for the planar autonomous linear
benchmark. -/
noncomputable def example4Init : EuclideanSpace ℝ (Fin 2) := !₂[(2 : ℝ), 3]

/-- Definitional unfolding of `example4Init`. -/
lemma example4Init_def : example4Init = !₂[(2 : ℝ), 3] := by rfl

/-- Terminal vector at `T = 2` in `EuclideanSpace ℝ (Fin 2)` for the planar autonomous linear
benchmark. -/
noncomputable def example4Terminal : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * Real.mittagLefflerOne (1 / 2) (-3 * (2 : ℝ) ^ (1 / 2 : ℝ)),
     2 * Real.mittagLefflerOne (1 / 2) (-3 * (2 : ℝ) ^ (1 / 2 : ℝ)) +
       Real.mittagLefflerOne (1 / 2) (-(2 : ℝ) ^ (1 / 2 : ℝ))]

/-- Definitional unfolding of `example4Terminal`. -/
lemma example4Terminal_def :
    example4Terminal =
      !₂[2 * Real.mittagLefflerOne (1 / 2) (-3 * (2 : ℝ) ^ (1 / 2 : ℝ)),
         2 * Real.mittagLefflerOne (1 / 2) (-3 * (2 : ℝ) ^ (1 / 2 : ℝ)) +
           Real.mittagLefflerOne (1 / 2) (-(2 : ℝ) ^ (1 / 2 : ℝ))] := by rfl

/-- Closed-form planar Mittag-Leffler trajectory in `EuclideanSpace ℝ (Fin 2)` for the order
`α = 1 / 2` linear terminal value benchmark. -/
noncomputable def example4Sol (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * Real.mittagLefflerOne (1 / 2) (-3 * (max 0 t) ^ (1 / 2 : ℝ)),
     2 * Real.mittagLefflerOne (1 / 2) (-3 * (max 0 t) ^ (1 / 2 : ℝ)) +
       Real.mittagLefflerOne (1 / 2) (-(max 0 t) ^ (1 / 2 : ℝ))]

/-- Definitional unfolding of `example4Sol`. -/
lemma example4Sol_def :
    example4Sol = fun t ↦
      !₂[2 * Real.mittagLefflerOne (1 / 2) (-3 * (max 0 t) ^ (1 / 2 : ℝ)),
         2 * Real.mittagLefflerOne (1 / 2) (-3 * (max 0 t) ^ (1 / 2 : ℝ)) +
           Real.mittagLefflerOne (1 / 2) (-(max 0 t) ^ (1 / 2 : ℝ))] := by rfl

@[simp, grind =] theorem example4Sol_apply (t : ℝ) :
    example4Sol t =
      !₂[2 * Real.mittagLefflerOne (1 / 2) (-3 * (max 0 t) ^ (1 / 2 : ℝ)),
         2 * Real.mittagLefflerOne (1 / 2) (-3 * (max 0 t) ^ (1 / 2 : ℝ)) +
           Real.mittagLefflerOne (1 / 2) (-(max 0 t) ^ (1 / 2 : ℝ))] := by rfl

/-- Closed-form matrix power identity for `example4Matrix ^ j` across all `j : ℕ`. -/
theorem example4Matrix_pow (j : ℕ) :
    example4Matrix ^ j = !![(-3 : ℝ) ^ j, 0; (-3 : ℝ) ^ j - (-1 : ℝ) ^ j, (-1 : ℝ) ^ j] := by
  induction j with
  | zero => ext i k; fin_cases i <;> fin_cases k <;> simp
  | succ j ih =>
    rw [pow_succ, ih, example4Matrix_def]; ext i k; fin_cases i <;> fin_cases k
    · simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

/-- Explicit `2 × 2` closed-form evaluation of
`matrixMittagLefflerOne (1 / 2) (z • example4Matrix)` for every `z ∈ ℝ`. -/
theorem matrixMittagLefflerOne_example4 (z : ℝ) :
    matrixMittagLefflerOne (1 / 2) (z • example4Matrix) =
      !![Real.mittagLefflerOne (1 / 2) (-3 * z), 0;
         Real.mittagLefflerOne (1 / 2) (-3 * z) - Real.mittagLefflerOne (1 / 2) (-z),
         Real.mittagLefflerOne (1 / 2) (-z)] := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hml3 : HasSum (fun j : ℕ ↦ (-3 * z) ^ j / Real.Gamma ((1 / 2 : ℝ) * (j : ℝ) + 1))
      (Real.mittagLefflerOne (1 / 2) (-3 * z)) :=
    Real.mittagLefflerOne_def _ _ ▸ Real.hasSum_mittagLeffler hα 1 (-3 * z)
  have hml1 : HasSum (fun j : ℕ ↦ (-z) ^ j / Real.Gamma ((1 / 2 : ℝ) * (j : ℝ) + 1))
      (Real.mittagLefflerOne (1 / 2) (-z)) :=
    Real.mittagLefflerOne_def _ _ ▸ Real.hasSum_mittagLeffler hα 1 (-z)
  ext i k; fin_cases i <;> fin_cases k
  · refine (hasSum_matrixMittagLefflerOne_apply hα (z • example4Matrix) 0 0).unique
      (hml3.congr_fun fun j ↦ ?_)
    rw [smul_pow, example4Matrix_pow]
    dsimp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]
    rw [show z ^ j * (-3 : ℝ) ^ j = (-3 * z) ^ j by rw [← mul_pow]; ring]; ring
  · refine (hasSum_matrixMittagLefflerOne_apply hα (z • example4Matrix) 0 1).unique
      ((hasSum_zero (α := ℝ)).congr_fun fun j ↦ ?_)
    rw [smul_pow, example4Matrix_pow]; simp
  · refine (hasSum_matrixMittagLefflerOne_apply hα (z • example4Matrix) 1 0).unique
      ((hml3.sub hml1).congr_fun fun j ↦ ?_)
    rw [smul_pow, example4Matrix_pow]
    dsimp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    rw [show (-3 * z) ^ j = (-3 : ℝ) ^ j * z ^ j by rw [← mul_pow],
      show (-z) ^ j = (-1 : ℝ) ^ j * z ^ j by rw [← mul_pow]; ring]; ring
  · refine (hasSum_matrixMittagLefflerOne_apply hα (z • example4Matrix) 1 1).unique
      (hml1.congr_fun fun j ↦ ?_)
    rw [smul_pow, example4Matrix_pow]
    dsimp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    rw [show (-z) ^ j = (-1 : ℝ) ^ j * z ^ j by rw [← mul_pow]; ring]; ring

/-- Strict positivity of the terminal matrix Mittag-Leffler determinant at `T = 2` for the planar
autonomous linear benchmark. -/
theorem det_matrixMittagLefflerOne_example4_two_pos :
    0 < (matrixMittagLefflerOne (1 / 2) ((2 : ℝ) ^ (1 / 2 : ℝ) • example4Matrix)).det := by
  rw [matrixMittagLefflerOne_example4, Matrix.det_fin_two_of]
  have h1 : 0 < Real.mittagLefflerOne (1 / 2) (-3 * (2 : ℝ) ^ (1 / 2 : ℝ)) :=
    mittagLefflerOne_pos_of_lt_one (by norm_num) (by norm_num) _
  have h2 : 0 < Real.mittagLefflerOne (1 / 2) (-(2 : ℝ) ^ (1 / 2 : ℝ)) :=
    mittagLefflerOne_pos_of_lt_one (by norm_num) (by norm_num) _
  nlinarith

private lemma example4Sol_eq_propagator :
    example4Sol = fun t ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (matrixMittagLefflerPropagator (1 / 2) example4Matrix t) example4Init := by
  ext t i
  rw [Matrix.ofLp_toEuclideanCLM, matrixMittagLefflerPropagator_def,
    matrixMittagLefflerOne_example4, example4Sol_apply, example4Init_def]
  fin_cases i <;> (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)

private lemma example4Terminal_eq_mittagLeffler :
    example4Terminal = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (matrixMittagLefflerOne (1 / 2) ((2 : ℝ) ^ (1 / 2 : ℝ) • example4Matrix))
      example4Init := by
  have h := congr_fun example4Sol_eq_propagator 2
  rw [matrixMittagLefflerPropagator_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at h
  refine (?_ : example4Terminal = example4Sol 2).trans h
  rw [example4Terminal_def, example4Sol_apply, max_eq_right (by norm_num : (0 : ℝ) ≤ 2)]

/-- `example4Sol` solves the planar autonomous linear Caputo fractional terminal value problem on
`[0, 2]` with terminal value `example4Terminal` and initial value `example4Init`. -/
theorem isCaputoTVPSolution_example4 :
    IsCaputoTVPSolution (1 / 2) 2 (semilinearField example4Matrix 0)
      example4Terminal example4Sol ∧ example4Sol 0 = example4Init := by
  refine ⟨?_, ?_⟩
  · rw [example4Terminal_eq_mittagLeffler, example4Sol_eq_propagator]
    exact isCaputoTVPSolution_matrixMittagLefflerPropagator
      (by norm_num) (by norm_num) (by norm_num) example4Matrix example4Init
  · rw [example4Sol_eq_propagator]; dsimp only
    rw [matrixMittagLefflerPropagator_zero (by norm_num), map_one, one_apply_eq_self]

/-- `example4Sol` solves the planar autonomous linear Abel–Volterra fractional initial value
problem on `[0, 2]` with initial value `example4Init`. -/
theorem isVolterraIVPSolution_example4 :
    IsVolterraIVPSolution (1 / 2) 2 (semilinearField example4Matrix 0)
      example4Init example4Sol := by
  rw [example4Sol_eq_propagator]
  exact isVolterraIVPSolution_matrixMittagLefflerPropagator (by norm_num) 2
    example4Matrix example4Init

/-- Exact one-step shooting-Newton convergence to `example4Init` on the planar autonomous linear
benchmark on `[0, 2]` for both `nonautoLinearFlow`/`linearVariationalMatrix` and
`ivpFlow`/`variationalMatrix`. -/
theorem shootingNewtonSeq_example4_one_step :
    (let yT := fun ρ ↦ nonautoLinearFlow (1 / 2) 2 (fun _ ↦ example4Matrix) 0 ρ 2
     let ΦT := fun _ : EuclideanSpace ℝ (Fin 2) ↦
       linearVariationalMatrix (1 / 2) 2 (fun _ ↦ example4Matrix) 2
     IsWellPosedTVPRoot yT ΦT example4Terminal example4Init ∧
       shootingNewtonSeq yT ΦT example4Terminal example4Terminal 1 = example4Init ∧
       ∀ (ρ₀ : EuclideanSpace ℝ (Fin 2)) {ℓ : ℕ}, 1 ≤ ℓ →
         shootingNewtonSeq yT ΦT example4Terminal ρ₀ ℓ = example4Init) ∧
    (let yT := fun ρ ↦ ivpFlow (1 / 2) 2 (semilinearField example4Matrix 0) ρ 2
     let ΦT := fun ρ ↦ variationalMatrix (1 / 2) 2 (semilinearField example4Matrix 0) ρ 2
     IsWellPosedTVPRoot yT ΦT example4Terminal example4Init ∧
       shootingNewtonSeq yT ΦT example4Terminal example4Terminal 1 = example4Init ∧
       ∀ (ρ₀ : EuclideanSpace ℝ (Fin 2)) {ℓ : ℕ}, 1 ≤ ℓ →
         shootingNewtonSeq yT ΦT example4Terminal ρ₀ ℓ = example4Init) :=
  autonomousLinear_shootingNewtonSeq_one_step (by norm_num) (by norm_num) example4Matrix
    example4Init example4Terminal example4Terminal_eq_mittagLeffler
    det_matrixMittagLefflerOne_example4_two_pos.ne'

end Papers.arxiv_2312_08516
