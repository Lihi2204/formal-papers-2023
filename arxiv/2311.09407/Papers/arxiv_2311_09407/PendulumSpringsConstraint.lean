module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Paulin Fuente, Carlos Manuel López
   Arellano, Jaime Manuel Cabrera, "Singular Lagrangians and the Faddeev-Jackiw Formalism in
   Classical Mechanics", arXiv:2311.09407 (v2), https://arxiv.org/abs/2311.09407, DOI:
   https://doi.org/10.1007/s10773-024-05626-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.ConstraintReduction
import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.Variational
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Pendulum and Two Springs: Singular Lagrangian, Constraints, and Consistency

Formalization under standard Lean axioms of the first half of Section 2.2 (*Pendulum and two
springs*, equations `\label{21}` through `\label{27}`) of Jorge Paulin Fuente, Carlos Manuel
López Arellano, and Jaime Manuel Cabrera, *Singular Lagrangians and the Faddeev-Jackiw Formalism
in Classical Mechanics* (`Main.tex`, `arXiv:2311.09407v2`).

## Main declarations

- **Second-order singular Lagrangian**: `pendulumSpringsLagrangian`,
  `lagrangianMomentum_pendulumSpringsLagrangian`,
  `lagrangianMomentum_pendulumSpringsLagrangian_two_eq`,
  `velocityHessianMatrix_pendulumSpringsLagrangian`,
  `det_velocityHessianMatrix_pendulumSpringsLagrangian`,
  `isSingularLagrangian_pendulumSpringsLagrangian`,
  `rank_velocityHessianMatrix_pendulumSpringsLagrangian`.
- **First-order Faddeev–Jackiw linearization (`\label{22}`–`\label{23}`)**:
  `pendulumSpringsOneForm0`, `pendulumSpringsPotential0`,
  `partialDeriv_pendulumSpringsPotential0`, `grad_pendulumSpringsPotential0`,
  `faddeevJackiwLagrangian_pendulumSprings0`,
  `partialDeriv_faddeevJackiwLagrangian_pendulumSprings0_three_eq_zero_iff`,
  `partialDeriv_faddeevJackiwLagrangian_pendulumSprings0_four_eq_zero_iff`,
  `faddeevJackiwLagrangian_pendulumSprings0_recover`.
- **Initial $5 \times 5$ symplectic matrix, zero mode, and constraint (`\label{24}`–`\label{25}`)**:
  `pendulumSpringsSymplectic0`, `faddeevJackiwMatrix_pendulumSpringsOneForm0`,
  `pendulumSpringsZeroMode0`, `det_pendulumSpringsSymplectic0`,
  `mulVec_pendulumSpringsSymplectic0_eq_zero_iff`, `rank_pendulumSpringsSymplectic0`,
  `pendulumSpringsConstraint`, `pendulumSpringsConstraintVec`,
  `partialDeriv_pendulumSpringsConstraint`, `zeroModeConstraint_pendulumSprings0`,
  `pendulumSpringsConstraint_eq_zero_of_mulVec_eq_grad`, `not_isGaugeZeroMode_pendulumSprings0`.
- **Liao–Huang $6 \times 5$ consistency matrix and termination (`\label{26}`–`\label{27}`)**:
  `pendulumSpringsLiaoHuangMatrix`, `liaoHuangMatrix_pendulumSprings0`,
  `pendulumSpringsLiaoHuangMode`, `transpose_mulVec_pendulumSpringsLiaoHuangMatrix_mode`,
  `transpose_mulVec_pendulumSpringsLiaoHuangMatrix_eq_zero_iff`,
  `rank_pendulumSpringsLiaoHuangMatrix`, `dotProduct_pendulumSpringsLiaoHuangMode_liaoHuangVec`,
  `dotProduct_pendulumSpringsLiaoHuangMode_liaoHuangVec_of_constraint`, `pendulumSpringsOneForm1`.

## Source correspondence

From `Main.tex` (`arXiv:2311.09407v2`, Section 2.2, lines 283–344):
- `\label{21}`: `pendulumSpringsLagrangian`, `isSingularLagrangian_pendulumSpringsLagrangian`.
- `\label{22}`–`\label{23}`: `pendulumSpringsOneForm0`, `pendulumSpringsPotential0`,
  `faddeevJackiwLagrangian_pendulumSprings0`, `faddeevJackiwLagrangian_pendulumSprings0_recover`
  (note that `\label{22}`, and `\label{27}` consistently use the third one-form
  component $p_x l \cos\theta + p_y l \sin\theta$, whereas the inline summary lists on lines 298
  and 343 omit the factor $l$ on $p_x \cos\theta$).
- `\label{24}`–`\label{25}`: `pendulumSpringsSymplectic0`, `pendulumSpringsZeroMode0`,
  `pendulumSpringsConstraint`, `zeroModeConstraint_pendulumSprings0`.
- `\label{26}`: `pendulumSpringsLiaoHuangMatrix`, `pendulumSpringsLiaoHuangMode`,
  `dotProduct_pendulumSpringsLiaoHuangMode_liaoHuangVec_of_constraint`.
- `\label{27}`: `pendulumSpringsOneForm1`.
-/

public section

namespace Papers.arxiv_2311_09407

open Dynamics PaperLib.Dynamics
open scoped Matrix

private lemma ps_diff_coord {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y j) x := differentiableAt_apply (𝕜 := ℝ) j x

private lemma ps_pd_coord {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; rw [partialDeriv_coord_self]; simp
  · rw [partialDeriv_coord_of_ne hij]; simp [hij]

private lemma ps_diff_sq {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y j ^ 2) x := by
  rw [show (fun y : Fin n → ℝ ↦ y j ^ 2) = fun y ↦ y j * y j from funext fun y ↦ sq (y j)]
  exact (ps_diff_coord j x).fun_mul (ps_diff_coord j x)

private lemma ps_pd_sq {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j ^ 2) x = if i = j then 2 * x j else 0 := by
  rw [show (fun y : Fin n → ℝ ↦ y j ^ 2) = fun y ↦ y j * y j from funext fun y ↦ sq (y j),
    partialDeriv_mul i (ps_diff_coord j x) (ps_diff_coord j x), ps_pd_coord]
  split_ifs <;> ring

private lemma ps_diff_cos {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ Real.cos (y j)) x :=
  Real.differentiableAt_cos.comp x (ps_diff_coord j x)

private lemma ps_pd_cos {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ Real.cos (y j)) x =
      if i = j then -Real.sin (x j) else 0 := by
  change partialDeriv i (Real.cos ∘ fun y : Fin n → ℝ ↦ y j) x = _
  rw [partialDeriv_comp_real i Real.differentiableAt_cos (ps_diff_coord j x), Real.deriv_cos,
    ps_pd_coord]; split_ifs <;> ring

private lemma ps_diff_sin {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ Real.sin (y j)) x :=
  Real.differentiableAt_sin.comp x (ps_diff_coord j x)

private lemma ps_pd_sin {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ Real.sin (y j)) x =
      if i = j then Real.cos (x j) else 0 := by
  change partialDeriv i (Real.sin ∘ fun y : Fin n → ℝ ↦ y j) x = _
  rw [partialDeriv_comp_real i Real.differentiableAt_sin (ps_diff_coord j x), Real.deriv_sin,
    ps_pd_coord]; split_ifs <;> ring

private lemma ps_fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

private lemma ps_fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

private lemma ps_fin6_add_cases (K : Fin (5 + 1)) :
    K = Fin.castAdd 1 0 ∨ K = Fin.castAdd 1 1 ∨ K = Fin.castAdd 1 2 ∨
      K = Fin.castAdd 1 3 ∨ K = Fin.castAdd 1 4 ∨ K = Fin.natAdd 5 0 := by
  fin_cases K <;> decide

private lemma ps_rank_of_ker_span_singleton {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {v₀ : Fin n → ℝ} (hker : ∀ v : Fin n → ℝ, A.mulVec v = 0 ↔ ∃ c : ℝ, v = c • v₀)
    (hv₀ : v₀ ≠ 0) : A.rank = n - 1 := by
  have hker_eq : LinearMap.ker A.mulVecLin = Submodule.span ℝ {v₀} := by
    ext v; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, hker_eq, finrank_span_singleton hv₀] at hdim
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) = n - 1; omega

/-! ### 1. Second-order singular Lagrangian, conjugate momenta, and velocity Hessian -/

section SecondOrder

/-- Second-order Lagrangian of a pendulum of mass `m` and length `l` suspended from a pivot
attached to two springs of stiffness `k` and half-span `d` under gravity `g`, in configuration
coordinates `(x, y, θ)` on `Fin 3 → ℝ`. -/
noncomputable def pendulumSpringsLagrangian (m g k l d : ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  m / 2 * (x.2 0 ^ 2 + x.2 1 ^ 2 + l ^ 2 * x.2 2 ^ 2) +
    m * l * (x.2 0 * Real.cos (x.1 2) + x.2 1 * Real.sin (x.1 2)) * x.2 2 -
    m * g * (x.1 1 - l * Real.cos (x.1 2)) - k * (x.1 0 ^ 2 + x.1 1 ^ 2 + d ^ 2)

theorem pendulumSpringsLagrangian_def (m g k l d : ℝ) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    pendulumSpringsLagrangian m g k l d x =
      m / 2 * (x.2 0 ^ 2 + x.2 1 ^ 2 + l ^ 2 * x.2 2 ^ 2) +
        m * l * (x.2 0 * Real.cos (x.1 2) + x.2 1 * Real.sin (x.1 2)) * x.2 2 -
        m * g * (x.1 1 - l * Real.cos (x.1 2)) - k * (x.1 0 ^ 2 + x.1 1 ^ 2 + d ^ 2) := (rfl)

@[simp, grind =]
theorem pendulumSpringsLagrangian_mk (m g k l d : ℝ) (q v : Fin 3 → ℝ) :
    pendulumSpringsLagrangian m g k l d (q, v) =
      m / 2 * (v 0 ^ 2 + v 1 ^ 2 + l ^ 2 * v 2 ^ 2) +
        m * l * (v 0 * Real.cos (q 2) + v 1 * Real.sin (q 2)) * v 2 -
        m * g * (q 1 - l * Real.cos (q 2)) - k * (q 0 ^ 2 + q 1 ^ 2 + d ^ 2) := (rfl)

/-- Conjugate momentum vector `(p_x, p_y, p_θ)` of `pendulumSpringsLagrangian`. -/
theorem lagrangianMomentum_pendulumSpringsLagrangian (m g k l d : ℝ) (q v : Fin 3 → ℝ) :
    lagrangianMomentum (pendulumSpringsLagrangian m g k l d) q v =
      ![m * (v 0 + l * Real.cos (q 2) * v 2),
        m * (v 1 + l * Real.sin (q 2) * v 2),
        m * l ^ 2 * v 2 + m * l * (v 0 * Real.cos (q 2) + v 1 * Real.sin (q 2))] := by
  ext j; rw [lagrangianMomentum_apply]
  let pot : ℝ := -m * g * (q 1 - l * Real.cos (q 2)) - k * (q 0 ^ 2 + q 1 ^ 2 + d ^ 2)
  have hkin : DifferentiableAt ℝ
      (fun u : Fin 3 → ℝ ↦ m / 2 * (u 0 ^ 2 + u 1 ^ 2 + l ^ 2 * u 2 ^ 2)) v :=
    (((ps_diff_sq 0 v).fun_add (ps_diff_sq 1 v)).fun_add
      ((ps_diff_sq 2 v).const_mul (l ^ 2))).const_mul (m / 2)
  have h02 := (ps_diff_coord 0 v).fun_mul (ps_diff_coord 2 v)
  have h12 := (ps_diff_coord 1 v).fun_mul (ps_diff_coord 2 v)
  have hcpl := (h02.const_mul (m * l * Real.cos (q 2))).fun_add
    (h12.const_mul (m * l * Real.sin (q 2)))
  rw [show (fun u : Fin 3 → ℝ ↦ pendulumSpringsLagrangian m g k l d (q, u)) =
      fun u ↦ (m / 2 * (u 0 ^ 2 + u 1 ^ 2 + l ^ 2 * u 2 ^ 2) +
        ((m * l * Real.cos (q 2)) * (u 0 * u 2) + (m * l * Real.sin (q 2)) * (u 1 * u 2))) + pot
      from funext fun u ↦ by rw [pendulumSpringsLagrangian_mk]; dsimp [pot]; ring,
    partialDeriv_add j (hkin.fun_add hcpl) (differentiableAt_const pot), partialDeriv_const,
    add_zero, partialDeriv_add j hkin hcpl, partialDeriv_const_mul,
    partialDeriv_add j ((ps_diff_sq 0 v).fun_add (ps_diff_sq 1 v))
      ((ps_diff_sq 2 v).const_mul (l ^ 2)),
    partialDeriv_add j (ps_diff_sq 0 v) (ps_diff_sq 1 v), partialDeriv_const_mul,
    partialDeriv_add j (h02.const_mul _) (h12.const_mul _),
    partialDeriv_const_mul, partialDeriv_const_mul,
    partialDeriv_mul j (ps_diff_coord 0 v) (ps_diff_coord 2 v),
    partialDeriv_mul j (ps_diff_coord 1 v) (ps_diff_coord 2 v),
    ps_pd_sq, ps_pd_sq, ps_pd_sq, ps_pd_coord, ps_pd_coord, ps_pd_coord]
  rcases ps_fin3_cases j with rfl | rfl | rfl <;>
    (simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]; ring)

/-- Primary momentum constraint `p_θ = l cos θ · p_x + l sin θ · p_y` relating the angular
conjugate momentum to the two Cartesian conjugate momenta. -/
theorem lagrangianMomentum_pendulumSpringsLagrangian_two_eq (m g k l d : ℝ) (q v : Fin 3 → ℝ) :
    lagrangianMomentum (pendulumSpringsLagrangian m g k l d) q v 2 =
      l * Real.cos (q 2) * lagrangianMomentum (pendulumSpringsLagrangian m g k l d) q v 0 +
        l * Real.sin (q 2) * lagrangianMomentum (pendulumSpringsLagrangian m g k l d) q v 1 := by
  rw [lagrangianMomentum_pendulumSpringsLagrangian]
  simp only [Fin.isValue, Matrix.cons_val]
  linear_combination m * l ^ 2 * v 2 * (Real.cos_sq_add_sin_sq (q 2)).symm

/-- Explicit $3 \times 3$ velocity Hessian matrix of `pendulumSpringsLagrangian`. -/
theorem velocityHessianMatrix_pendulumSpringsLagrangian (m g k l d : ℝ) (q v : Fin 3 → ℝ) :
    velocityHessianMatrix (pendulumSpringsLagrangian m g k l d) q v =
      !![m, 0, m * l * Real.cos (q 2);
         0, m, m * l * Real.sin (q 2);
         m * l * Real.cos (q 2), m * l * Real.sin (q 2), m * l ^ 2] := by
  ext i j; conv_lhs => rw [velocityHessianMatrix_def, Matrix.of_apply]
  rw [show (fun u : Fin 3 → ℝ ↦
        lagrangianMomentum (pendulumSpringsLagrangian m g k l d) q u j) =
      fun u ↦ (![m * (u 0 + l * Real.cos (q 2) * u 2), m * (u 1 + l * Real.sin (q 2) * u 2),
        m * l ^ 2 * u 2 + m * l * (u 0 * Real.cos (q 2) + u 1 * Real.sin (q 2))] : Fin 3 → ℝ) j
      from funext fun u ↦ by rw [lagrangianMomentum_pendulumSpringsLagrangian]]
  rcases ps_fin3_cases j with rfl | rfl | rfl
  · simp only [Fin.isValue, Matrix.cons_val]
    rw [partialDeriv_const_mul,
      partialDeriv_add i (ps_diff_coord 0 v) ((ps_diff_coord 2 v).const_mul _),
      partialDeriv_const_mul, ps_pd_coord, ps_pd_coord]
    rcases ps_fin3_cases i with rfl | rfl | rfl <;>
      (simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val]; ring)
  · simp only [Fin.isValue, Matrix.cons_val]
    rw [partialDeriv_const_mul,
      partialDeriv_add i (ps_diff_coord 1 v) ((ps_diff_coord 2 v).const_mul _),
      partialDeriv_const_mul, ps_pd_coord, ps_pd_coord]
    rcases ps_fin3_cases i with rfl | rfl | rfl <;>
      (simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val]; ring)
  · simp only [Fin.isValue, Matrix.cons_val]
    have hlin := ((ps_diff_coord 0 v).const_mul (Real.cos (q 2))).fun_add
      ((ps_diff_coord 1 v).const_mul (Real.sin (q 2)))
    rw [show (fun u : Fin 3 → ℝ ↦
          m * l ^ 2 * u 2 + m * l * (u 0 * Real.cos (q 2) + u 1 * Real.sin (q 2))) =
        fun u ↦ (m * l ^ 2) * u 2 + (m * l) * (Real.cos (q 2) * u 0 + Real.sin (q 2) * u 1) from
        funext fun u ↦ by ring,
      partialDeriv_add i ((ps_diff_coord 2 v).const_mul _) (hlin.const_mul _),
      partialDeriv_const_mul, partialDeriv_const_mul,
      partialDeriv_add i ((ps_diff_coord 0 v).const_mul _) ((ps_diff_coord 1 v).const_mul _),
      partialDeriv_const_mul, partialDeriv_const_mul, ps_pd_coord, ps_pd_coord, ps_pd_coord]
    rcases ps_fin3_cases i with rfl | rfl | rfl <;>
      (simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.of_apply, Matrix.cons_val]; ring)

/-- The velocity Hessian determinant of `pendulumSpringsLagrangian` vanishes identically. -/
theorem det_velocityHessianMatrix_pendulumSpringsLagrangian (m g k l d : ℝ) (q v : Fin 3 → ℝ) :
    (velocityHessianMatrix (pendulumSpringsLagrangian m g k l d) q v).det = 0 := by
  rw [velocityHessianMatrix_pendulumSpringsLagrangian, Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]
  linear_combination -m ^ 3 * l ^ 2 * Real.cos_sq_add_sin_sq (q 2)

/-- `pendulumSpringsLagrangian` is unconditionally singular for all parameters `m, g, k, l, d`. -/
theorem isSingularLagrangian_pendulumSpringsLagrangian (m g k l d : ℝ) :
    IsSingularLagrangian (pendulumSpringsLagrangian m g k l d) :=
  isSingularLagrangian_iff.mpr (det_velocityHessianMatrix_pendulumSpringsLagrangian m g k l d)

/-- Nullspace characterization of `velocityHessianMatrix (pendulumSpringsLagrangian m g k l d)`
when `m ≠ 0`. -/
theorem mulVec_velocityHessianMatrix_pendulumSpringsLagrangian_eq_zero_iff {m : ℝ} (hm : m ≠ 0)
    (g k l d : ℝ) (q v u : Fin 3 → ℝ) :
    (velocityHessianMatrix (pendulumSpringsLagrangian m g k l d) q v).mulVec u = 0 ↔
      ∃ c : ℝ, u = c • ![-l * Real.cos (q 2), -l * Real.sin (q 2), 1] := by
  rw [velocityHessianMatrix_pendulumSpringsLagrangian]
  constructor
  · intro hu
    have h0 := congrFun hu 0; have h1 := congrFun hu 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val, Pi.zero_apply] at h0 h1
    have hu0 : u 0 = -l * Real.cos (q 2) * u 2 :=
      mul_left_cancel₀ hm (by linarith : m * u 0 = m * (-l * Real.cos (q 2) * u 2))
    have hu1 : u 1 = -l * Real.sin (q 2) * u 2 :=
      mul_left_cancel₀ hm (by linarith : m * u 1 = m * (-l * Real.sin (q 2) * u 2))
    refine ⟨u 2, ?_⟩; ext i
    rcases ps_fin3_cases i with rfl | rfl | rfl <;> simp [hu0, hu1, mul_comm]
  · rintro ⟨c, rfl⟩; ext i
    rcases ps_fin3_cases i with rfl | rfl | rfl
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -m * l ^ 2 * c * Real.cos_sq_add_sin_sq (q 2)

/-- Whenever `m ≠ 0`, the velocity Hessian of `pendulumSpringsLagrangian` has rank `2`. -/
theorem rank_velocityHessianMatrix_pendulumSpringsLagrangian {m : ℝ} (hm : m ≠ 0)
    (g k l d : ℝ) (q v : Fin 3 → ℝ) :
    (velocityHessianMatrix (pendulumSpringsLagrangian m g k l d) q v).rank = 2 :=
  ps_rank_of_ker_span_singleton _
    (mulVec_velocityHessianMatrix_pendulumSpringsLagrangian_eq_zero_iff hm g k l d q v)
    (fun h ↦ by have h2 := congrFun h 2; simp at h2)

end SecondOrder

/-! ### 2. First-order Faddeev–Jackiw linearization and Legendre recovery -/

section FirstOrderLinearization

/-- Initial canonical one-form coefficients
$a^{(0)}(\xi) = (p_x, p_y, p_x l \cos\theta + p_y l \sin\theta, 0, 0)$ in symplectic coordinates
$\xi = (x, y, \theta, p_x, p_y)$ on `Fin 5 → ℝ`. -/
noncomputable def pendulumSpringsOneForm0 (l : ℝ) (ξ : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![ξ 3, ξ 4, ξ 3 * l * Real.cos (ξ 2) + ξ 4 * l * Real.sin (ξ 2), 0, 0]

theorem pendulumSpringsOneForm0_def (l : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsOneForm0 l ξ =
      ![ξ 3, ξ 4, ξ 3 * l * Real.cos (ξ 2) + ξ 4 * l * Real.sin (ξ 2), 0, 0] := (rfl)

@[simp, grind =]
theorem pendulumSpringsOneForm0_apply (l : ℝ) (ξ : Fin 5 → ℝ) (i : Fin 5) :
    pendulumSpringsOneForm0 l ξ i =
      (![ξ 3, ξ 4, ξ 3 * l * Real.cos (ξ 2) + ξ 4 * l * Real.sin (ξ 2), 0, 0] : Fin 5 → ℝ) i :=
  (rfl)

/-- Initial symplectic potential
$V^{(0)}(\xi) = \frac{1}{2m}(p_x^2 + p_y^2) + k(x^2 + y^2 + d^2) + mg(y - l \cos\theta)$
on `Fin 5 → ℝ`. -/
noncomputable def pendulumSpringsPotential0 (m g k l d : ℝ) (ξ : Fin 5 → ℝ) : ℝ :=
  1 / (2 * m) * (ξ 3 ^ 2 + ξ 4 ^ 2) + k * (ξ 0 ^ 2 + ξ 1 ^ 2 + d ^ 2) +
    m * g * (ξ 1 - l * Real.cos (ξ 2))

theorem pendulumSpringsPotential0_def (m g k l d : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsPotential0 m g k l d ξ =
      1 / (2 * m) * (ξ 3 ^ 2 + ξ 4 ^ 2) + k * (ξ 0 ^ 2 + ξ 1 ^ 2 + d ^ 2) +
        m * g * (ξ 1 - l * Real.cos (ξ 2)) := (rfl)

@[simp, grind =]
theorem pendulumSpringsPotential0_apply (m g k l d : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsPotential0 m g k l d ξ =
      1 / (2 * m) * (ξ 3 ^ 2 + ξ 4 ^ 2) + k * (ξ 0 ^ 2 + ξ 1 ^ 2 + d ^ 2) +
        m * g * (ξ 1 - l * Real.cos (ξ 2)) := (rfl)

/-- `pendulumSpringsPotential0 m g k l d` is differentiable at every point `ξ : Fin 5 → ℝ`. -/
theorem differentiableAt_pendulumSpringsPotential0 (m g k l d : ℝ) (ξ : Fin 5 → ℝ) :
    DifferentiableAt ℝ (pendulumSpringsPotential0 m g k l d) ξ := by
  rw [show pendulumSpringsPotential0 m g k l d = fun y ↦
      1 / (2 * m) * (y 3 ^ 2 + y 4 ^ 2) + k * (y 0 ^ 2 + y 1 ^ 2 + d ^ 2) +
        m * g * (y 1 - l * Real.cos (y 2)) from funext (pendulumSpringsPotential0_def m g k l d)]
  exact ((((ps_diff_sq 3 ξ).fun_add (ps_diff_sq 4 ξ)).const_mul _).fun_add
    ((((ps_diff_sq 0 ξ).fun_add (ps_diff_sq 1 ξ)).fun_add
      (differentiableAt_const _)).const_mul _)).fun_add
    (((ps_diff_coord 1 ξ).fun_sub ((ps_diff_cos 2 ξ).const_mul _)).const_mul _)

/-- Explicit coordinate partial derivatives of `pendulumSpringsPotential0` for all `i : Fin 5`. -/
@[grind =]
theorem partialDeriv_pendulumSpringsPotential0 (m g k l d : ℝ) (ξ : Fin 5 → ℝ) (i : Fin 5) :
    partialDeriv i (pendulumSpringsPotential0 m g k l d) ξ =
      (![2 * k * ξ 0, 2 * k * ξ 1 + m * g, m * g * l * Real.sin (ξ 2),
        ξ 3 / m, ξ 4 / m] : Fin 5 → ℝ) i := by
  have h1 := ((ps_diff_sq 3 ξ).fun_add (ps_diff_sq 4 ξ)).const_mul (1 / (2 * m))
  have h2 := (((ps_diff_sq 0 ξ).fun_add (ps_diff_sq 1 ξ)).fun_add
    (differentiableAt_const (d ^ 2))).const_mul k
  have h3 := ((ps_diff_coord 1 ξ).fun_sub ((ps_diff_cos 2 ξ).const_mul l)).const_mul (m * g)
  rw [show pendulumSpringsPotential0 m g k l d = fun y : Fin 5 → ℝ ↦
      (1 / (2 * m) * (y 3 ^ 2 + y 4 ^ 2) + k * (y 0 ^ 2 + y 1 ^ 2 + d ^ 2)) +
        m * g * (y 1 - l * Real.cos (y 2)) from funext (pendulumSpringsPotential0_def m g k l d),
    partialDeriv_add i (h1.fun_add h2) h3, partialDeriv_add i h1 h2,
    partialDeriv_const_mul, partialDeriv_add i (ps_diff_sq 3 ξ) (ps_diff_sq 4 ξ),
    partialDeriv_const_mul,
    partialDeriv_add i ((ps_diff_sq 0 ξ).fun_add (ps_diff_sq 1 ξ)) (differentiableAt_const _),
    partialDeriv_const, add_zero, partialDeriv_add i (ps_diff_sq 0 ξ) (ps_diff_sq 1 ξ),
    partialDeriv_const_mul, partialDeriv_sub i (ps_diff_coord 1 ξ) ((ps_diff_cos 2 ξ).const_mul _),
    partialDeriv_const_mul, ps_pd_sq, ps_pd_sq, ps_pd_sq, ps_pd_sq, ps_pd_coord, ps_pd_cos]
  rcases ps_fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]; ring
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]; ring
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]; ring
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]
    by_cases hm : m = 0
    · subst hm; simp
    · field_simp [hm]; ring
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]
    by_cases hm : m = 0
    · subst hm; simp
    · field_simp [hm]; ring

/-- Gradient vector of `pendulumSpringsPotential0`. -/
theorem grad_pendulumSpringsPotential0 (m g k l d : ℝ) (ξ : Fin 5 → ℝ) :
    grad (pendulumSpringsPotential0 m g k l d) ξ =
      ![2 * k * ξ 0, 2 * k * ξ 1 + m * g, m * g * l * Real.sin (ξ 2), ξ 3 / m, ξ 4 / m] := by
  ext i; rw [grad_apply, partialDeriv_pendulumSpringsPotential0]

/-- Explicit expansion of the first-order Faddeev–Jackiw Lagrangian $\mathcal{L}^{(0)}(\xi, v)$. -/
theorem faddeevJackiwLagrangian_pendulumSprings0 (m g k l d : ℝ) (ξ v : Fin 5 → ℝ) :
    faddeevJackiwLagrangian (pendulumSpringsOneForm0 l)
        (pendulumSpringsPotential0 m g k l d) (ξ, v) =
      ξ 3 * v 0 + ξ 4 * v 1 +
        (ξ 3 * l * Real.cos (ξ 2) + ξ 4 * l * Real.sin (ξ 2)) * v 2 -
        pendulumSpringsPotential0 m g k l d ξ := by
  rw [faddeevJackiwLagrangian_mk, dotProduct, Fin.sum_univ_five]
  simp only [Fin.isValue, pendulumSpringsOneForm0_apply, Matrix.cons_val]; ring

private lemma ps_pd_fjLagrangian0_mom (m g k l d : ℝ) (ξ w : Fin 5 → ℝ) (i : Fin 5)
    (hi : i = 3 ∨ i = 4) :
    partialDeriv i (fun y ↦ faddeevJackiwLagrangian (pendulumSpringsOneForm0 l)
        (pendulumSpringsPotential0 m g k l d) (y, w)) ξ =
      if i = 3 then w 0 + l * Real.cos (ξ 2) * w 2 - ξ 3 / m
      else w 1 + l * Real.sin (ξ 2) * w 2 - ξ 4 / m := by
  have hc : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ w 0 + (l * w 2) * Real.cos (y 2)) ξ :=
    (differentiableAt_const _).fun_add ((ps_diff_cos 2 ξ).const_mul _)
  have hs : DifferentiableAt ℝ (fun y : Fin 5 → ℝ ↦ w 1 + (l * w 2) * Real.sin (y 2)) ξ :=
    (differentiableAt_const _).fun_add ((ps_diff_sin 2 ξ).const_mul _)
  have hlin := ((ps_diff_coord 3 ξ).fun_mul hc).fun_add ((ps_diff_coord 4 ξ).fun_mul hs)
  rw [show (fun y ↦ faddeevJackiwLagrangian (pendulumSpringsOneForm0 l)
        (pendulumSpringsPotential0 m g k l d) (y, w)) =
      fun y ↦ (y 3 * (w 0 + (l * w 2) * Real.cos (y 2)) +
        y 4 * (w 1 + (l * w 2) * Real.sin (y 2))) - pendulumSpringsPotential0 m g k l d y from
      funext fun y ↦ by rw [faddeevJackiwLagrangian_pendulumSprings0]; ring,
    partialDeriv_sub i hlin (differentiableAt_pendulumSpringsPotential0 m g k l d ξ),
    partialDeriv_add i ((ps_diff_coord 3 ξ).fun_mul hc) ((ps_diff_coord 4 ξ).fun_mul hs),
    partialDeriv_mul i (ps_diff_coord 3 ξ) hc, partialDeriv_mul i (ps_diff_coord 4 ξ) hs,
    partialDeriv_add i (differentiableAt_const _) ((ps_diff_cos 2 ξ).const_mul _),
    partialDeriv_add i (differentiableAt_const _) ((ps_diff_sin 2 ξ).const_mul _),
    partialDeriv_const, partialDeriv_const, partialDeriv_const_mul, partialDeriv_const_mul,
    ps_pd_coord, ps_pd_coord, ps_pd_cos, ps_pd_sin, partialDeriv_pendulumSpringsPotential0]
  rcases hi with rfl | rfl <;>
    (simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]; ring)

/-- Stationarity of $\mathcal{L}^{(0)}$ with respect to $p_x = \xi_3$ when $m \neq 0$ identifies
$p_x = m(\dot{x} + l \cos\theta \, \dot{\theta})$. -/
theorem partialDeriv_faddeevJackiwLagrangian_pendulumSprings0_three_eq_zero_iff {m : ℝ}
    (hm : m ≠ 0) (g k l d : ℝ) (ξ w : Fin 5 → ℝ) :
    partialDeriv 3 (fun y ↦ faddeevJackiwLagrangian (pendulumSpringsOneForm0 l)
        (pendulumSpringsPotential0 m g k l d) (y, w)) ξ = 0 ↔
      ξ 3 = m * (w 0 + l * Real.cos (ξ 2) * w 2) := by
  rw [ps_pd_fjLagrangian0_mom m g k l d ξ w 3 (Or.inl rfl)]
  simp only [↓reduceIte, sub_eq_zero]
  exact ⟨fun h ↦ by calc ξ 3 = m * (ξ 3 / m) := by field_simp [hm]
      _ = m * (w 0 + l * Real.cos (ξ 2) * w 2) := by rw [← h],
    fun h ↦ by rw [h, mul_div_cancel_left₀ _ hm]⟩

/-- Stationarity of $\mathcal{L}^{(0)}$ with respect to $p_y = \xi_4$ when $m \neq 0$ identifies
$p_y = m(\dot{y} + l \sin\theta \, \dot{\theta})$. -/
theorem partialDeriv_faddeevJackiwLagrangian_pendulumSprings0_four_eq_zero_iff {m : ℝ}
    (hm : m ≠ 0) (g k l d : ℝ) (ξ w : Fin 5 → ℝ) :
    partialDeriv 4 (fun y ↦ faddeevJackiwLagrangian (pendulumSpringsOneForm0 l)
        (pendulumSpringsPotential0 m g k l d) (y, w)) ξ = 0 ↔
      ξ 4 = m * (w 1 + l * Real.sin (ξ 2) * w 2) := by
  rw [ps_pd_fjLagrangian0_mom m g k l d ξ w 4 (Or.inr rfl)]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_eq_zero]
  exact ⟨fun h ↦ by calc ξ 4 = m * (ξ 4 / m) := by field_simp [hm]
      _ = m * (w 1 + l * Real.sin (ξ 2) * w 2) := by rw [← h],
    fun h ↦ by rw [h, mul_div_cancel_left₀ _ hm]⟩

/-- Substituting the stationary momenta $p_x = m(\dot{x} + l \cos\theta \, \dot{\theta})$ and
$p_y = m(\dot{y} + l \sin\theta \, \dot{\theta})$ into $\mathcal{L}^{(0)}$ recovers the
second-order Lagrangian `pendulumSpringsLagrangian m g k l d (q, v)`. -/
theorem faddeevJackiwLagrangian_pendulumSprings0_recover (m g k l d : ℝ)
    (q v : Fin 3 → ℝ) (vpx vpy : ℝ) :
    faddeevJackiwLagrangian (pendulumSpringsOneForm0 l) (pendulumSpringsPotential0 m g k l d)
        (![q 0, q 1, q 2, m * (v 0 + l * Real.cos (q 2) * v 2),
          m * (v 1 + l * Real.sin (q 2) * v 2)], ![v 0, v 1, v 2, vpx, vpy]) =
      pendulumSpringsLagrangian m g k l d (q, v) := by
  rw [faddeevJackiwLagrangian_pendulumSprings0, pendulumSpringsPotential0_apply,
    pendulumSpringsLagrangian_mk]
  simp only [Fin.isValue, Matrix.cons_val]
  by_cases hm : m = 0
  · subst hm; ring
  · have hcs := Real.cos_sq_add_sin_sq (q 2)
    field_simp [hm]; linear_combination m * l ^ 2 * v 2 ^ 2 * hcs

end FirstOrderLinearization

/-! ### 3. Initial $5 \times 5$ symplectic matrix, zero mode, and secondary constraint -/

section InitialSymplecticAndConstraint

/-- Initial $5 \times 5$ Faddeev–Jackiw symplectic matrix $f^{(0)}(\xi)$. -/
noncomputable def pendulumSpringsSymplectic0 (l : ℝ) (ξ : Fin 5 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, -1, 0;
     0, 0, 0, 0, -1;
     0, 0, 0, -l * Real.cos (ξ 2), -l * Real.sin (ξ 2);
     1, 0, l * Real.cos (ξ 2), 0, 0;
     0, 1, l * Real.sin (ξ 2), 0, 0]

theorem pendulumSpringsSymplectic0_def (l : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsSymplectic0 l ξ =
      !![0, 0, 0, -1, 0;
         0, 0, 0, 0, -1;
         0, 0, 0, -l * Real.cos (ξ 2), -l * Real.sin (ξ 2);
         1, 0, l * Real.cos (ξ 2), 0, 0;
         0, 1, l * Real.sin (ξ 2), 0, 0] := (rfl)

@[simp, grind =]
theorem pendulumSpringsSymplectic0_apply (l : ℝ) (ξ : Fin 5 → ℝ) (i j : Fin 5) :
    pendulumSpringsSymplectic0 l ξ i j =
      (!![0, 0, 0, -1, 0;
          0, 0, 0, 0, -1;
          0, 0, 0, -l * Real.cos (ξ 2), -l * Real.sin (ξ 2);
          1, 0, l * Real.cos (ξ 2), 0, 0;
          0, 1, l * Real.sin (ξ 2), 0, 0] : Matrix (Fin 5) (Fin 5) ℝ) i j := (rfl)

private lemma ps_pd_oneForm0_two (l : ℝ) (ξ : Fin 5 → ℝ) (i : Fin 5) :
    partialDeriv i (fun y : Fin 5 → ℝ ↦
      y 3 * l * Real.cos (y 2) + y 4 * l * Real.sin (y 2)) ξ =
      (![0, 0, -ξ 3 * l * Real.sin (ξ 2) + ξ 4 * l * Real.cos (ξ 2),
        l * Real.cos (ξ 2), l * Real.sin (ξ 2)] : Fin 5 → ℝ) i := by
  have ht1 := ((ps_diff_coord 3 ξ).fun_mul (ps_diff_cos 2 ξ)).const_mul l
  have ht2 := ((ps_diff_coord 4 ξ).fun_mul (ps_diff_sin 2 ξ)).const_mul l
  rw [show (fun y : Fin 5 → ℝ ↦ y 3 * l * Real.cos (y 2) + y 4 * l * Real.sin (y 2)) =
      fun y ↦ l * (y 3 * Real.cos (y 2)) + l * (y 4 * Real.sin (y 2)) from funext fun y ↦ by ring,
    partialDeriv_add i ht1 ht2, partialDeriv_const_mul, partialDeriv_const_mul,
    partialDeriv_mul i (ps_diff_coord 3 ξ) (ps_diff_cos 2 ξ),
    partialDeriv_mul i (ps_diff_coord 4 ξ) (ps_diff_sin 2 ξ),
    ps_pd_coord, ps_pd_coord, ps_pd_cos, ps_pd_sin]
  rcases ps_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]; ring)

private lemma ps_pd_oneForm0 (l : ℝ) (ξ : Fin 5 → ℝ) (i j : Fin 5) :
    partialDeriv i (fun y ↦ pendulumSpringsOneForm0 l y j) ξ =
      (!![0, 0, 0, 0, 0;
          0, 0, 0, 0, 0;
          0, 0, -ξ 3 * l * Real.sin (ξ 2) + ξ 4 * l * Real.cos (ξ 2), 0, 0;
          1, 0, l * Real.cos (ξ 2), 0, 0;
          0, 1, l * Real.sin (ξ 2), 0, 0] : Matrix (Fin 5) (Fin 5) ℝ) i j := by
  rcases ps_fin5_cases j with rfl | rfl | rfl | rfl | rfl
  · simp only [pendulumSpringsOneForm0_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val,
      ps_pd_coord]; rcases ps_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [pendulumSpringsOneForm0_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val,
      ps_pd_coord]; rcases ps_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [pendulumSpringsOneForm0_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val,
      ps_pd_oneForm0_two]; rcases ps_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [pendulumSpringsOneForm0_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val,
      partialDeriv_const]; rcases ps_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [pendulumSpringsOneForm0_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val,
      partialDeriv_const]; rcases ps_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp

/-- The Faddeev–Jackiw exterior curl of `pendulumSpringsOneForm0 l` equals
`pendulumSpringsSymplectic0 l`. -/
theorem faddeevJackiwMatrix_pendulumSpringsOneForm0 (l : ℝ) (ξ : Fin 5 → ℝ) :
    faddeevJackiwMatrix (pendulumSpringsOneForm0 l) ξ = pendulumSpringsSymplectic0 l ξ := by
  ext i j
  rw [faddeevJackiwMatrix_apply, ps_pd_oneForm0, ps_pd_oneForm0, pendulumSpringsSymplectic0_apply]
  rcases ps_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases ps_fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]; ring)

/-- `pendulumSpringsSymplectic0 l ξ` is skew-symmetric. -/
theorem transpose_pendulumSpringsSymplectic0 (l : ℝ) (ξ : Fin 5 → ℝ) :
    (pendulumSpringsSymplectic0 l ξ).transpose = -pendulumSpringsSymplectic0 l ξ := by
  rw [← faddeevJackiwMatrix_pendulumSpringsOneForm0, faddeevJackiwMatrix_transpose]

/-- Zero mode $v^{(0)}_1(\xi) = (-l \cos\theta, -l \sin\theta, 1, 0, 0)$ of
`pendulumSpringsSymplectic0 l ξ`. -/
noncomputable def pendulumSpringsZeroMode0 (l : ℝ) (ξ : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-l * Real.cos (ξ 2), -l * Real.sin (ξ 2), 1, 0, 0]

theorem pendulumSpringsZeroMode0_def (l : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsZeroMode0 l ξ = ![-l * Real.cos (ξ 2), -l * Real.sin (ξ 2), 1, 0, 0] := (rfl)

@[simp, grind =]
theorem pendulumSpringsZeroMode0_apply (l : ℝ) (ξ : Fin 5 → ℝ) (i : Fin 5) :
    pendulumSpringsZeroMode0 l ξ i =
      (![-l * Real.cos (ξ 2), -l * Real.sin (ξ 2), 1, 0, 0] : Fin 5 → ℝ) i := (rfl)

/-- `pendulumSpringsZeroMode0 l ξ` is nonzero at every point `ξ`. -/
theorem pendulumSpringsZeroMode0_ne_zero (l : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsZeroMode0 l ξ ≠ 0 := by
  intro h; have h2 := congrFun h 2; simp at h2

/-- `pendulumSpringsZeroMode0 l ξ` lies in the right kernel of `pendulumSpringsSymplectic0 l ξ`. -/
theorem mulVec_pendulumSpringsSymplectic0_zeroMode0 (l : ℝ) (ξ : Fin 5 → ℝ) :
    (pendulumSpringsSymplectic0 l ξ).mulVec (pendulumSpringsZeroMode0 l ξ) = 0 := by
  ext i; rcases ps_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.isValue,
      pendulumSpringsSymplectic0_apply, pendulumSpringsZeroMode0_apply, Matrix.of_apply,
      Matrix.cons_val, Pi.zero_apply]; ring)

/-- `pendulumSpringsZeroMode0 l` is a kernel vector field of
`faddeevJackiwMatrix (pendulumSpringsOneForm0 l)`. -/
theorem isKernelField_pendulumSpringsZeroMode0 (l : ℝ) :
    IsKernelField (faddeevJackiwMatrix (pendulumSpringsOneForm0 l))
      (pendulumSpringsZeroMode0 l) := by
  rw [isKernelField_iff]; intro ξ; rw [faddeevJackiwMatrix_pendulumSpringsOneForm0]
  exact mulVec_pendulumSpringsSymplectic0_zeroMode0 l ξ

/-- `pendulumSpringsSymplectic0 l ξ` has vanishing determinant identically. -/
theorem det_pendulumSpringsSymplectic0 (l : ℝ) (ξ : Fin 5 → ℝ) :
    (pendulumSpringsSymplectic0 l ξ).det = 0 := by
  by_contra hdet
  have hunit : IsUnit (pendulumSpringsSymplectic0 l ξ).det := isUnit_iff_ne_zero.mpr hdet
  have hv := congrArg (pendulumSpringsSymplectic0 l ξ)⁻¹.mulVec
    (mulVec_pendulumSpringsSymplectic0_zeroMode0 l ξ)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hv
  exact pendulumSpringsZeroMode0_ne_zero l ξ hv

/-- Complete right-nullspace characterization of `pendulumSpringsSymplectic0 l ξ`: its kernel is
the one-dimensional line spanned by `pendulumSpringsZeroMode0 l ξ`. -/
theorem mulVec_pendulumSpringsSymplectic0_eq_zero_iff (l : ℝ) (ξ v : Fin 5 → ℝ) :
    (pendulumSpringsSymplectic0 l ξ).mulVec v = 0 ↔
      ∃ c : ℝ, v = c • pendulumSpringsZeroMode0 l ξ := by
  constructor
  · intro hv
    have h0 := congrFun hv 0; have h1 := congrFun hv 1
    have h3 := congrFun hv 3; have h4 := congrFun hv 4
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.isValue,
      pendulumSpringsSymplectic0_apply, Matrix.of_apply, Matrix.cons_val,
      Pi.zero_apply] at h0 h1 h3 h4
    refine ⟨v 2, ?_⟩; ext i
    rcases ps_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp [pendulumSpringsZeroMode0_apply] <;> linarith
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, mulVec_pendulumSpringsSymplectic0_zeroMode0, smul_zero]

/-- Complete left-nullspace characterization of `pendulumSpringsSymplectic0 l ξ`. -/
theorem transpose_mulVec_pendulumSpringsSymplectic0_eq_zero_iff (l : ℝ) (ξ v : Fin 5 → ℝ) :
    (pendulumSpringsSymplectic0 l ξ).transpose.mulVec v = 0 ↔
      ∃ c : ℝ, v = c • pendulumSpringsZeroMode0 l ξ := by
  rw [← faddeevJackiwMatrix_pendulumSpringsOneForm0,
    faddeevJackiwMatrix_transpose_mulVec_eq_zero_iff,
    faddeevJackiwMatrix_pendulumSpringsOneForm0, mulVec_pendulumSpringsSymplectic0_eq_zero_iff]

/-- `pendulumSpringsSymplectic0 l ξ` has rank `4` for all `l : ℝ` and `ξ : Fin 5 → ℝ`. -/
theorem rank_pendulumSpringsSymplectic0 (l : ℝ) (ξ : Fin 5 → ℝ) :
    (pendulumSpringsSymplectic0 l ξ).rank = 4 :=
  ps_rank_of_ker_span_singleton (pendulumSpringsSymplectic0 l ξ)
    (mulVec_pendulumSpringsSymplectic0_eq_zero_iff l ξ)
    (pendulumSpringsZeroMode0_ne_zero l ξ)

/-- Secondary Faddeev–Jackiw constraint
$\Omega^{(0)}_1(\xi) = 2 k l (x \cos\theta + y \sin\theta)$. -/
noncomputable def pendulumSpringsConstraint (k l : ℝ) (ξ : Fin 5 → ℝ) : ℝ :=
  2 * k * l * (ξ 0 * Real.cos (ξ 2) + ξ 1 * Real.sin (ξ 2))

theorem pendulumSpringsConstraint_def (k l : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsConstraint k l ξ =
      2 * k * l * (ξ 0 * Real.cos (ξ 2) + ξ 1 * Real.sin (ξ 2)) := (rfl)

@[simp, grind =]
theorem pendulumSpringsConstraint_apply (k l : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsConstraint k l ξ =
      2 * k * l * (ξ 0 * Real.cos (ξ 2) + ξ 1 * Real.sin (ξ 2)) := (rfl)

/-- Single-component constraint vector `Fin 1 → ℝ` wrapping `pendulumSpringsConstraint`. -/
noncomputable def pendulumSpringsConstraintVec (k l : ℝ) (ξ : Fin 5 → ℝ) : Fin 1 → ℝ :=
  ![pendulumSpringsConstraint k l ξ]

theorem pendulumSpringsConstraintVec_def (k l : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsConstraintVec k l ξ = ![pendulumSpringsConstraint k l ξ] := (rfl)

@[simp, grind =]
theorem pendulumSpringsConstraintVec_zero (k l : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsConstraintVec k l ξ 0 = pendulumSpringsConstraint k l ξ := (rfl)

/-- `pendulumSpringsConstraint k l` is differentiable at every point `ξ : Fin 5 → ℝ`. -/
theorem differentiableAt_pendulumSpringsConstraint (k l : ℝ) (ξ : Fin 5 → ℝ) :
    DifferentiableAt ℝ (pendulumSpringsConstraint k l) ξ := by
  rw [show pendulumSpringsConstraint k l =
      fun y ↦ (2 * k * l) * (y 0 * Real.cos (y 2) + y 1 * Real.sin (y 2)) from
      funext (pendulumSpringsConstraint_def k l)]
  exact (((ps_diff_coord 0 ξ).fun_mul (ps_diff_cos 2 ξ)).fun_add
    ((ps_diff_coord 1 ξ).fun_mul (ps_diff_sin 2 ξ))).const_mul (2 * k * l)

/-- Explicit coordinate partial derivatives of `pendulumSpringsConstraint` for all `j : Fin 5`. -/
@[grind =]
theorem partialDeriv_pendulumSpringsConstraint (k l : ℝ) (ξ : Fin 5 → ℝ) (j : Fin 5) :
    partialDeriv j (pendulumSpringsConstraint k l) ξ =
      (![2 * k * l * Real.cos (ξ 2), 2 * k * l * Real.sin (ξ 2),
        2 * k * l * (ξ 1 * Real.cos (ξ 2) - ξ 0 * Real.sin (ξ 2)), 0, 0] : Fin 5 → ℝ) j := by
  rw [show pendulumSpringsConstraint k l =
      fun y : Fin 5 → ℝ ↦ (2 * k * l) * (y 0 * Real.cos (y 2) + y 1 * Real.sin (y 2)) from
      funext (pendulumSpringsConstraint_def k l),
    partialDeriv_const_mul,
    partialDeriv_add j ((ps_diff_coord 0 ξ).fun_mul (ps_diff_cos 2 ξ))
      ((ps_diff_coord 1 ξ).fun_mul (ps_diff_sin 2 ξ)),
    partialDeriv_mul j (ps_diff_coord 0 ξ) (ps_diff_cos 2 ξ),
    partialDeriv_mul j (ps_diff_coord 1 ξ) (ps_diff_sin 2 ξ),
    ps_pd_coord, ps_pd_coord, ps_pd_cos, ps_pd_sin]
  rcases ps_fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]; ring)

/-- Coordinate partial derivatives of `pendulumSpringsConstraintVec`. -/
theorem partialDeriv_pendulumSpringsConstraintVec (k l : ℝ) (ξ : Fin 5 → ℝ) (α : Fin 1)
    (j : Fin 5) :
    partialDeriv j (fun y ↦ pendulumSpringsConstraintVec k l y α) ξ =
      (![2 * k * l * Real.cos (ξ 2), 2 * k * l * Real.sin (ξ 2),
        2 * k * l * (ξ 1 * Real.cos (ξ 2) - ξ 0 * Real.sin (ξ 2)), 0, 0] : Fin 5 → ℝ) j := by
  rw [Subsingleton.elim α 0,
    show (fun y ↦ pendulumSpringsConstraintVec k l y 0) = pendulumSpringsConstraint k l from
      funext (pendulumSpringsConstraintVec_zero k l)]
  exact partialDeriv_pendulumSpringsConstraint k l ξ j

/-- Gradient vector of `pendulumSpringsConstraint`. -/
theorem grad_pendulumSpringsConstraint (k l : ℝ) (ξ : Fin 5 → ℝ) :
    grad (pendulumSpringsConstraint k l) ξ =
      ![2 * k * l * Real.cos (ξ 2), 2 * k * l * Real.sin (ξ 2),
        2 * k * l * (ξ 1 * Real.cos (ξ 2) - ξ 0 * Real.sin (ξ 2)), 0, 0] := by
  ext j; rw [grad_apply, partialDeriv_pendulumSpringsConstraint]

/-- Contracting `pendulumSpringsZeroMode0 l ξ` with `∇ V^{(0)}(\xi)` cancels the gravitational
`m g l sin θ` terms identically and yields `-pendulumSpringsConstraint k l ξ`. -/
theorem zeroModeConstraint_pendulumSprings0 (m g k l d : ℝ) (ξ : Fin 5 → ℝ) :
    zeroModeConstraint (pendulumSpringsZeroMode0 l ξ) (pendulumSpringsPotential0 m g k l d) ξ =
      -pendulumSpringsConstraint k l ξ := by
  rw [zeroModeConstraint_apply, dotProduct, Fin.sum_univ_five]
  simp only [Fin.isValue, pendulumSpringsZeroMode0_apply, grad_apply,
    partialDeriv_pendulumSpringsPotential0, pendulumSpringsConstraint_apply, Matrix.cons_val]
  ring

/-- Solvability of the initial Faddeev–Jackiw equation of motion forces
`pendulumSpringsConstraint k l ξ = 0`. -/
theorem pendulumSpringsConstraint_eq_zero_of_mulVec_eq_grad {m g k l d : ℝ} {ξ w : Fin 5 → ℝ}
    (hw : (faddeevJackiwMatrix (pendulumSpringsOneForm0 l) ξ).mulVec w =
      grad (pendulumSpringsPotential0 m g k l d) ξ) :
    pendulumSpringsConstraint k l ξ = 0 := by
  have hv : (faddeevJackiwMatrix (pendulumSpringsOneForm0 l) ξ).mulVec
      (pendulumSpringsZeroMode0 l ξ) = 0 := by
    rw [faddeevJackiwMatrix_pendulumSpringsOneForm0]
    exact mulVec_pendulumSpringsSymplectic0_zeroMode0 l ξ
  have hz := zeroModeConstraint_eq_zero_of_mulVec_eq_grad hv hw
  rwa [zeroModeConstraint_pendulumSprings0, neg_eq_zero] at hz

/-- Whenever `k ≠ 0` and `l ≠ 0`, `pendulumSpringsZeroMode0 l` is not a gauge zero mode of
`(pendulumSpringsOneForm0 l, pendulumSpringsPotential0 m g k l d)`, witnessing that the kernel
generates a genuine constraint rather than a gauge symmetry. -/
theorem not_isGaugeZeroMode_pendulumSprings0 (m g : ℝ) {k l : ℝ} (hk : k ≠ 0) (hl : l ≠ 0)
    (d : ℝ) :
    ¬IsGaugeZeroMode (pendulumSpringsOneForm0 l) (pendulumSpringsPotential0 m g k l d)
      (pendulumSpringsZeroMode0 l) := by
  rw [isGaugeZeroMode_iff]; rintro ⟨_, hgrad⟩
  have h := hgrad ![1, 0, 0, 0, 0]
  rw [← zeroModeConstraint_apply, zeroModeConstraint_pendulumSprings0,
    pendulumSpringsConstraint_apply] at h
  simp only [Fin.isValue, Matrix.cons_val, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
    add_zero, neg_eq_zero] at h
  exact mul_ne_zero (mul_ne_zero two_ne_zero hk) hl h

end InitialSymplecticAndConstraint

/-! ### 4. Liao–Huang $6 \times 5$ consistency matrix and algorithm termination -/

section LiaoHuangConsistency

/-- Explicit $6 \times 5$ Liao–Huang consistency matrix $\tilde{f}^{(1)}(\xi)$ obtained by
appending the constraint gradient row $\partial \Omega^{(0)}_1 / \partial \xi$ to
`pendulumSpringsSymplectic0 l ξ`. -/
noncomputable def pendulumSpringsLiaoHuangMatrix (k l : ℝ) (ξ : Fin 5 → ℝ) :
    Matrix (Fin (5 + 1)) (Fin 5) ℝ :=
  Matrix.of (Fin.addCases (fun i j ↦ pendulumSpringsSymplectic0 l ξ i j)
    (fun _ j ↦ (![2 * k * l * Real.cos (ξ 2), 2 * k * l * Real.sin (ξ 2),
      2 * k * l * (ξ 1 * Real.cos (ξ 2) - ξ 0 * Real.sin (ξ 2)), 0, 0] : Fin 5 → ℝ) j))

theorem pendulumSpringsLiaoHuangMatrix_def (k l : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsLiaoHuangMatrix k l ξ =
      Matrix.of (Fin.addCases (fun i j ↦ pendulumSpringsSymplectic0 l ξ i j)
        (fun _ j ↦ (![2 * k * l * Real.cos (ξ 2), 2 * k * l * Real.sin (ξ 2),
          2 * k * l * (ξ 1 * Real.cos (ξ 2) - ξ 0 * Real.sin (ξ 2)), 0, 0] : Fin 5 → ℝ) j)) :=
  (rfl)

@[simp, grind =]
theorem pendulumSpringsLiaoHuangMatrix_castAdd (k l : ℝ) (ξ : Fin 5 → ℝ) (i j : Fin 5) :
    pendulumSpringsLiaoHuangMatrix k l ξ (Fin.castAdd 1 i) j =
      pendulumSpringsSymplectic0 l ξ i j := by simp [pendulumSpringsLiaoHuangMatrix]

@[simp, grind =]
theorem pendulumSpringsLiaoHuangMatrix_natAdd (k l : ℝ) (ξ : Fin 5 → ℝ) (α : Fin 1) (j : Fin 5) :
    pendulumSpringsLiaoHuangMatrix k l ξ (Fin.natAdd 5 α) j =
      (![2 * k * l * Real.cos (ξ 2), 2 * k * l * Real.sin (ξ 2),
        2 * k * l * (ξ 1 * Real.cos (ξ 2) - ξ 0 * Real.sin (ξ 2)), 0, 0] : Fin 5 → ℝ) j := by
  simp [pendulumSpringsLiaoHuangMatrix]

/-- `liaoHuangMatrix` of `(pendulumSpringsOneForm0 l, pendulumSpringsConstraintVec k l)` equals
`pendulumSpringsLiaoHuangMatrix k l`. -/
theorem liaoHuangMatrix_pendulumSprings0 (k l : ℝ) (ξ : Fin 5 → ℝ) :
    liaoHuangMatrix (pendulumSpringsOneForm0 l) (pendulumSpringsConstraintVec k l) ξ =
      pendulumSpringsLiaoHuangMatrix k l ξ := by
  ext K j; rcases ps_fin6_add_cases K with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rw [liaoHuangMatrix_castAdd, faddeevJackiwMatrix_pendulumSpringsOneForm0,
        pendulumSpringsLiaoHuangMatrix_castAdd]
    | (rw [liaoHuangMatrix_natAdd, pendulumSpringsLiaoHuangMatrix_natAdd]
       exact partialDeriv_pendulumSpringsConstraintVec k l ξ 0 j)

/-- Left zero mode $\tilde{v}^{(1)}_1(\xi) = (-l \cos\theta, -l \sin\theta, 1, 0, 0, 0)$ of
`pendulumSpringsLiaoHuangMatrix k l ξ`. -/
noncomputable def pendulumSpringsLiaoHuangMode (l : ℝ) (ξ : Fin 5 → ℝ) : Fin (5 + 1) → ℝ :=
  ![-l * Real.cos (ξ 2), -l * Real.sin (ξ 2), 1, 0, 0, 0]

theorem pendulumSpringsLiaoHuangMode_def (l : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsLiaoHuangMode l ξ = ![-l * Real.cos (ξ 2), -l * Real.sin (ξ 2), 1, 0, 0, 0] :=
  (rfl)

@[simp, grind =]
theorem pendulumSpringsLiaoHuangMode_apply (l : ℝ) (ξ : Fin 5 → ℝ) (K : Fin (5 + 1)) :
    pendulumSpringsLiaoHuangMode l ξ K =
      (![-l * Real.cos (ξ 2), -l * Real.sin (ξ 2), 1, 0, 0, 0] : Fin (5 + 1) → ℝ) K := (rfl)

/-- Physical-coordinate entries of `pendulumSpringsLiaoHuangMode` match
`pendulumSpringsZeroMode0`. -/
theorem pendulumSpringsLiaoHuangMode_castAdd (l : ℝ) (ξ : Fin 5 → ℝ) (i : Fin 5) :
    pendulumSpringsLiaoHuangMode l ξ (Fin.castAdd 1 i) = pendulumSpringsZeroMode0 l ξ i := by
  rcases ps_fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp [pendulumSpringsLiaoHuangMode_apply, pendulumSpringsZeroMode0_apply]

/-- Multiplier entry of `pendulumSpringsLiaoHuangMode` vanishes. -/
theorem pendulumSpringsLiaoHuangMode_natAdd (l : ℝ) (ξ : Fin 5 → ℝ) (α : Fin 1) :
    pendulumSpringsLiaoHuangMode l ξ (Fin.natAdd 5 α) = 0 := by
  fin_cases α; simp [pendulumSpringsLiaoHuangMode_apply]

/-- `pendulumSpringsLiaoHuangMode l ξ` is nonzero at every point `ξ`. -/
theorem pendulumSpringsLiaoHuangMode_ne_zero (l : ℝ) (ξ : Fin 5 → ℝ) :
    pendulumSpringsLiaoHuangMode l ξ ≠ 0 := by
  intro h; have h2 := congrFun h 2; simp at h2

/-- `pendulumSpringsLiaoHuangMode l ξ` lies in the left nullspace of
`pendulumSpringsLiaoHuangMatrix k l ξ` for all `k, l, ξ`. -/
theorem transpose_mulVec_pendulumSpringsLiaoHuangMatrix_mode (k l : ℝ) (ξ : Fin 5 → ℝ) :
    (pendulumSpringsLiaoHuangMatrix k l ξ).transpose.mulVec
      (pendulumSpringsLiaoHuangMode l ξ) = 0 := by
  ext j; rcases ps_fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_five, Fin.sum_univ_one,
      Matrix.transpose_apply, pendulumSpringsLiaoHuangMatrix_castAdd,
      pendulumSpringsLiaoHuangMatrix_natAdd, pendulumSpringsLiaoHuangMode_castAdd,
      pendulumSpringsLiaoHuangMode_natAdd, pendulumSpringsSymplectic0_apply,
      pendulumSpringsZeroMode0_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val,
      mul_zero, add_zero, Pi.zero_apply]; ring)

/-- Whenever `k ≠ 0`, `l ≠ 0`, and `l + ξ 0 * Real.sin (ξ 2) - ξ 1 * Real.cos (ξ 2) ≠ 0`, the left
nullspace of `pendulumSpringsLiaoHuangMatrix k l ξ` is spanned by
`pendulumSpringsLiaoHuangMode l ξ`. -/
theorem transpose_mulVec_pendulumSpringsLiaoHuangMatrix_eq_zero_iff {k l : ℝ} {ξ : Fin 5 → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hD : l + ξ 0 * Real.sin (ξ 2) - ξ 1 * Real.cos (ξ 2) ≠ 0)
    (w : Fin (5 + 1) → ℝ) :
    (pendulumSpringsLiaoHuangMatrix k l ξ).transpose.mulVec w = 0 ↔
      ∃ c : ℝ, w = c • pendulumSpringsLiaoHuangMode l ξ := by
  constructor
  · intro hw
    have h0 := congrFun hw 0; have h1 := congrFun hw 1; have h2 := congrFun hw 2
    have h3 := congrFun hw 3; have h4 := congrFun hw 4
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_five, Fin.sum_univ_one,
      Matrix.transpose_apply, pendulumSpringsLiaoHuangMatrix_castAdd,
      pendulumSpringsLiaoHuangMatrix_natAdd, pendulumSpringsSymplectic0_apply,
      show Fin.castAdd 1 (0 : Fin 5) = 0 from rfl, show Fin.castAdd 1 (1 : Fin 5) = 1 from rfl,
      show Fin.castAdd 1 (2 : Fin 5) = 2 from rfl, show Fin.castAdd 1 (3 : Fin 5) = 3 from rfl,
      show Fin.castAdd 1 (4 : Fin 5) = 4 from rfl, show Fin.natAdd 5 (0 : Fin 1) = 5 from rfl,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val, Pi.zero_apply] at h0 h1 h2 h3 h4
    have hcomb : -2 * k * l * (l + ξ 0 * Real.sin (ξ 2) - ξ 1 * Real.cos (ξ 2)) * w 5 = 0 := by
      have hcs := Real.cos_sq_add_sin_sq (ξ 2)
      linear_combination h2 - l * Real.cos (ξ 2) * h0 - l * Real.sin (ξ 2) * h1 +
        2 * k * l ^ 2 * w 5 * hcs
    have hcoeff : -2 * k * l * (l + ξ 0 * Real.sin (ξ 2) - ξ 1 * Real.cos (ξ 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hk) hl) hD
    have hw5 : w 5 = 0 := (mul_eq_zero.mp hcomb).resolve_left hcoeff
    simp only [hw5, mul_zero, add_zero] at h0 h1
    have hw3 : w 3 = 0 := by linarith
    have hw4 : w 4 = 0 := by linarith
    refine ⟨w 2, ?_⟩; ext K
    fin_cases K <;> simp [pendulumSpringsLiaoHuangMode_apply, hw3, hw4, hw5] <;> linarith
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, transpose_mulVec_pendulumSpringsLiaoHuangMatrix_mode, smul_zero]

/-- Whenever `k ≠ 0`, `l ≠ 0`, and `l + ξ 0 * Real.sin (ξ 2) - ξ 1 * Real.cos (ξ 2) ≠ 0`,
`pendulumSpringsLiaoHuangMatrix k l ξ` has full column rank `5`. -/
theorem rank_pendulumSpringsLiaoHuangMatrix {k l : ℝ} {ξ : Fin 5 → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hD : l + ξ 0 * Real.sin (ξ 2) - ξ 1 * Real.cos (ξ 2) ≠ 0) :
    (pendulumSpringsLiaoHuangMatrix k l ξ).rank = 5 := by
  rw [← Matrix.rank_transpose]
  exact ps_rank_of_ker_span_singleton (pendulumSpringsLiaoHuangMatrix k l ξ).transpose
    (transpose_mulVec_pendulumSpringsLiaoHuangMatrix_eq_zero_iff hk hl hD)
    (pendulumSpringsLiaoHuangMode_ne_zero l ξ)

/-- Contracting `pendulumSpringsLiaoHuangMode l ξ` with the Liao–Huang right-hand-side vector
`liaoHuangVec 1 (pendulumSpringsPotential0 m g k l d) ξ` reproduces
`-pendulumSpringsConstraint k l ξ`. -/
theorem dotProduct_pendulumSpringsLiaoHuangMode_liaoHuangVec (m g k l d : ℝ) (ξ : Fin 5 → ℝ) :
    dotProduct (pendulumSpringsLiaoHuangMode l ξ)
        (liaoHuangVec 1 (pendulumSpringsPotential0 m g k l d) ξ) =
      -pendulumSpringsConstraint k l ξ := by
  rw [dotProduct_liaoHuangVec]
  simp_rw [pendulumSpringsLiaoHuangMode_castAdd, ← grad_apply]
  rw [← dotProduct, ← zeroModeConstraint_apply]
  exact zeroModeConstraint_pendulumSprings0 m g k l d ξ

/-- On the constraint surface `pendulumSpringsConstraint k l ξ = 0`, contracting
`pendulumSpringsLiaoHuangMode l ξ` with `liaoHuangVec 1 (pendulumSpringsPotential0 m g k l d) ξ`
vanishes identically, so no further constraints are generated. -/
theorem dotProduct_pendulumSpringsLiaoHuangMode_liaoHuangVec_of_constraint (m g k l d : ℝ)
    {ξ : Fin 5 → ℝ} (hΩ : pendulumSpringsConstraint k l ξ = 0) :
    dotProduct (pendulumSpringsLiaoHuangMode l ξ)
      (liaoHuangVec 1 (pendulumSpringsPotential0 m g k l d) ξ) = 0 := by
  rw [dotProduct_pendulumSpringsLiaoHuangMode_liaoHuangVec, hΩ, neg_zero]

/-- Complete Liao–Huang termination: when `k ≠ 0`, `l ≠ 0`,
`l + ξ 0 * Real.sin (ξ 2) - ξ 1 * Real.cos (ξ 2) ≠ 0`, and `pendulumSpringsConstraint k l ξ = 0`,
every vector `w` in the left nullspace of `pendulumSpringsLiaoHuangMatrix k l ξ` annihilates
`liaoHuangVec 1 (pendulumSpringsPotential0 m g k l d) ξ`. -/
theorem dotProduct_liaoHuangVec_eq_zero_of_transpose_mulVec_pendulumSpringsLiaoHuangMatrix
    (m g : ℝ) {k l : ℝ} (d : ℝ) {ξ : Fin 5 → ℝ} {w : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hD : l + ξ 0 * Real.sin (ξ 2) - ξ 1 * Real.cos (ξ 2) ≠ 0)
    (hΩ : pendulumSpringsConstraint k l ξ = 0)
    (hw : (pendulumSpringsLiaoHuangMatrix k l ξ).transpose.mulVec w = 0) :
    dotProduct w (liaoHuangVec 1 (pendulumSpringsPotential0 m g k l d) ξ) = 0 := by
  obtain ⟨c, rfl⟩ :=
    (transpose_mulVec_pendulumSpringsLiaoHuangMatrix_eq_zero_iff hk hl hD w).mp hw
  rw [smul_dotProduct, dotProduct_pendulumSpringsLiaoHuangMode_liaoHuangVec_of_constraint
    m g k l d hΩ, smul_eq_mul, mul_zero]

end LiaoHuangConsistency

/-! ### 5. Barcelos-Neto–Wotzasek extended one-form and intended-domain non-vacuity -/

section ExtendedOneForm

/-- Barcelos-Neto–Wotzasek extended canonical one-form $a^{(1)}(z)$ on the 6-dimensional phase
space `z = (x, y, θ, p_x, p_y, λ) : Fin (5 + 1) → ℝ`, adjoining `pendulumSpringsConstraintVec k l`
to `pendulumSpringsOneForm0 l`. -/
noncomputable def pendulumSpringsOneForm1 (k l : ℝ) : (Fin (5 + 1) → ℝ) → Fin (5 + 1) → ℝ :=
  bnwExtendedOneForm (pendulumSpringsOneForm0 l) (pendulumSpringsConstraintVec k l)

theorem pendulumSpringsOneForm1_def (k l : ℝ) :
    pendulumSpringsOneForm1 k l =
      bnwExtendedOneForm (pendulumSpringsOneForm0 l) (pendulumSpringsConstraintVec k l) := (rfl)

theorem pendulumSpringsOneForm1_apply (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    pendulumSpringsOneForm1 k l z =
      bnwExtendedOneForm (pendulumSpringsOneForm0 l) (pendulumSpringsConstraintVec k l) z := (rfl)

@[simp, grind =]
theorem pendulumSpringsOneForm1_castAdd (k l : ℝ) (z : Fin (5 + 1) → ℝ) (i : Fin 5) :
    pendulumSpringsOneForm1 k l z (Fin.castAdd 1 i) =
      pendulumSpringsOneForm0 l (bnwPhys z) i := by
  rw [pendulumSpringsOneForm1_apply, bnwExtendedOneForm_castAdd]

@[simp, grind =]
theorem pendulumSpringsOneForm1_natAdd (k l : ℝ) (z : Fin (5 + 1) → ℝ) (α : Fin 1) :
    pendulumSpringsOneForm1 k l z (Fin.natAdd 5 α) =
      pendulumSpringsConstraintVec k l (bnwPhys z) α := by
  rw [pendulumSpringsOneForm1_apply, bnwExtendedOneForm_natAdd]

/-- Explicit 6-component tuple representation of `pendulumSpringsOneForm1 k l z`. -/
theorem pendulumSpringsOneForm1_eq_vec (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    pendulumSpringsOneForm1 k l z =
      ![z 3, z 4, z 3 * l * Real.cos (z 2) + z 4 * l * Real.sin (z 2), 0, 0,
        2 * k * l * (z 0 * Real.cos (z 2) + z 1 * Real.sin (z 2))] := by
  ext K; rcases ps_fin6_add_cases K with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [pendulumSpringsOneForm1_castAdd]; simp [bnwPhys_apply]
  · rw [pendulumSpringsOneForm1_castAdd]; simp [bnwPhys_apply]
  · rw [pendulumSpringsOneForm1_castAdd]; simp [bnwPhys_apply]
  · rw [pendulumSpringsOneForm1_castAdd]; simp [bnwPhys_apply]
  · rw [pendulumSpringsOneForm1_castAdd]; simp [bnwPhys_apply]
  · rw [pendulumSpringsOneForm1_natAdd]; simp [bnwPhys_apply]

/-- Intended-domain joint non-vacuity: positive physical parameters `m, g, k, l, d > 0` and an
explicit physical state `ξ` on the constraint surface jointly satisfy all nondegeneracy and
consistency hypotheses. -/
theorem exists_pendulumSprings_consistent_state :
    ∃ (m g k l d : ℝ) (ξ : Fin 5 → ℝ),
      0 < m ∧ 0 < g ∧ 0 < k ∧ 0 < l ∧ 0 < d ∧
      pendulumSpringsConstraint k l ξ = 0 ∧
      l + ξ 0 * Real.sin (ξ 2) - ξ 1 * Real.cos (ξ 2) ≠ 0 ∧
      (pendulumSpringsLiaoHuangMatrix k l ξ).rank = 5 ∧
      dotProduct (pendulumSpringsLiaoHuangMode l ξ)
        (liaoHuangVec 1 (pendulumSpringsPotential0 m g k l d) ξ) = 0 := by
  refine ⟨1, 98 / 10, 2, 1, 1, ![0, 2, Real.pi, 0, 3], ?_⟩
  have hΩ : pendulumSpringsConstraint 2 1 ![0, 2, Real.pi, 0, 3] = 0 := by
    simp [pendulumSpringsConstraint_apply, Real.sin_pi]
  have hD : (1 : ℝ) + (![0, 2, Real.pi, 0, 3] : Fin 5 → ℝ) 0 * Real.sin Real.pi -
      (![0, 2, Real.pi, 0, 3] : Fin 5 → ℝ) 1 * Real.cos Real.pi ≠ 0 := by
    simp [Real.sin_pi, Real.cos_pi]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hΩ, ?_, ?_, ?_⟩
  · simpa using hD
  · exact rank_pendulumSpringsLiaoHuangMatrix (by norm_num) (by norm_num) (by simpa using hD)
  · exact dotProduct_pendulumSpringsLiaoHuangMode_liaoHuangVec_of_constraint 1 (98 / 10) 2 1 1 hΩ

end ExtendedOneForm

end Papers.arxiv_2311_09407
