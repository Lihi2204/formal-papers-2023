module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne,
   "Rational extensions of an oscillator-shaped quantum well potential in a position-dependent mass
   background", arXiv:2309.11364 (rat-ext-PDM-1-copie.tex; Phys. Scr. 98 (2023) 125264),
   https://arxiv.org/abs/2309.11364.
   Original paper copyright (c) 2023 C. Quesne, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2309_11364.ScarfI
public import Papers.arxiv_2309_11364.X1Jacobi

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# $X_1$-Scarf I Rational Extension (`arXiv:2309.11364`, Section 3)

Formalizes the $X_1$-Jacobi rational extension of the Scarf I Schrödinger system on `(-π/2, π/2)`
from Section 3 of C. Quesne, *Rational extensions of an oscillator-shaped quantum well potential in
a position-dependent mass background* (`arXiv:2309.11364`,
`rat-ext-PDM-1-copie.tex`), under standard Lean axioms.

## Main declarations

* `scarfIX1Denom`, `scarfIX1Denom_pos`, `scarfIX1Denom_pos_of_lt`, `scarfIX1Rat`,
  `scarfIX1Potential`.
* `scarfIX1Norm`, `scarfIX1Norm_pos`, `scarfIX1Norm_sq`.
* `scarfIX1Wave`, `scarfIX1Wave_zero`, `contDiffAt_scarfIX1Wave`.
* `scarfIX1Seed`, `darbouxPotential_scarfIX1Seed`, `schrodingerOp_scarfIX1Seed`,
  `darbouxTransform_scarfIWave_eq_scarfIX1Wave`, `schrodingerOp_scarfIX1Wave`.
* `tendsto_scarfIX1Wave_pi_div_two`, `tendsto_scarfIX1Wave_neg_pi_div_two`.
* `integrableOn_scarfIX1Wave_mul`, `integral_scarfIX1Wave_mul_Ioo`,
  `intervalIntegral_scarfIX1Wave_mul`,
  `ae_eq_zero_on_Ioo_of_forall_integral_scarfIX1Wave_mul_eq_zero`.
* `scarfIX1_benchmark_witness`.

## Source correspondence

* `rat-ext-PDM-1-copie.tex`, Section 3, eqs. (3.1)–(3.4) and (3.7):
  `\label{eq:Scarf-ext}` (eq. (3.1)) and eq. (3.2) (`scarfIX1Potential`, `scarfIX1Rat`,
  `scarfIX1Denom`), eq. (3.3) and `\label{eq:cal-N}` (eq. (3.4)) (`scarfIX1Norm`, `scarfIX1Wave`,
  Darboux bridge, eigenvalue equations, boundary vanishing, `L²` orthonormality/completeness), and
  `\label{eq:pot-ext}` (eq. (3.7)) (`ω = a = 1`, `b = 3` benchmark `scarfIX1_benchmark_witness`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11364

open ODE Polynomial Filter MeasureTheory Set
open scoped Nat Topology

/-! ### 1. Denominator, Rational Potential, and Normalization -/

/-- The $X_1$-Scarf I denominator `2A - 1 - 2B sin u`. -/
noncomputable def scarfIX1Denom (A B u : ℝ) : ℝ := 2 * A - 1 - 2 * B * Real.sin u

/-- Definitional formula for `scarfIX1Denom`. -/
theorem scarfIX1Denom_def (A B u : ℝ) :
    scarfIX1Denom A B u = 2 * A - 1 - 2 * B * Real.sin u := by rfl

/-- Pointwise evaluation formula for `scarfIX1Denom`. -/
@[simp, grind =] theorem scarfIX1Denom_apply (A B u : ℝ) :
    scarfIX1Denom A B u = 2 * A - 1 - 2 * B * Real.sin u := by rfl

/-- Strict positivity of `scarfIX1Denom` when `|B| < A - 1 / 2`. -/
theorem scarfIX1Denom_pos {A B : ℝ} (hAB : |B| < A - 1 / 2) (u : ℝ) :
    0 < scarfIX1Denom A B u := by
  rw [scarfIX1Denom_def]
  have h1 : B * Real.sin u ≤ |B| := (le_abs_self _).trans <| by
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one u) (abs_nonneg B)
  linarith

/-- Strict positivity of `scarfIX1Denom` when `0 < B` and `B < A - 1 / 2`. -/
theorem scarfIX1Denom_pos_of_lt {A B : ℝ} (hB : 0 < B) (hAB : B < A - 1 / 2) (u : ℝ) :
    0 < scarfIX1Denom A B u := scarfIX1Denom_pos (by rwa [abs_of_pos hB]) u

/-- The rational correction `U_rat(u)` in the $X_1$-Scarf I extension. -/
noncomputable def scarfIX1Rat (A B u : ℝ) : ℝ :=
  2 * (2 * A - 1) / scarfIX1Denom A B u -
    2 * ((2 * A - 1) ^ 2 - 4 * B ^ 2) / scarfIX1Denom A B u ^ 2

/-- Definitional formula for `scarfIX1Rat`. -/
theorem scarfIX1Rat_def (A B u : ℝ) :
    scarfIX1Rat A B u = 2 * (2 * A - 1) / scarfIX1Denom A B u -
      2 * ((2 * A - 1) ^ 2 - 4 * B ^ 2) / scarfIX1Denom A B u ^ 2 := by rfl

/-- Pointwise evaluation formula for `scarfIX1Rat`. -/
@[simp, grind =] theorem scarfIX1Rat_apply (A B u : ℝ) :
    scarfIX1Rat A B u = 2 * (2 * A - 1) / scarfIX1Denom A B u -
      2 * ((2 * A - 1) ^ 2 - 4 * B ^ 2) / scarfIX1Denom A B u ^ 2 := by rfl

/-- The $X_1$-Scarf I rationally extended potential `U_ext(u) = U(u) + U_rat(u)`. -/
noncomputable def scarfIX1Potential (A B u : ℝ) : ℝ :=
  scarfIPotential A B u + scarfIX1Rat A B u

/-- Definitional formula for `scarfIX1Potential`. -/
theorem scarfIX1Potential_def (A B u : ℝ) :
    scarfIX1Potential A B u = scarfIPotential A B u + scarfIX1Rat A B u := by rfl

/-- Pointwise evaluation formula for `scarfIX1Potential`. -/
@[simp, grind =] theorem scarfIX1Potential_apply (A B u : ℝ) :
    scarfIX1Potential A B u = scarfIPotential A B u + scarfIX1Rat A B u := by rfl

/-- The `L²(-π/2, π/2)` normalization constant `\mathcal{N}_n` of the `n`-th $X_1$-Scarf I
eigenfunction. -/
noncomputable def scarfIX1Norm (A B : ℝ) (n : ℕ) : ℝ :=
  B / (2 : ℝ) ^ (A - 2) * Real.sqrt
    ((2 * A + 2 * n) * (n ! : ℝ) * Real.Gamma (2 * A + n) /
      ((A - B + n + 1 / 2) * (A + B + n + 1 / 2) *
        Real.Gamma (A - B + n - 1 / 2) * Real.Gamma (A + B + n - 1 / 2)))

/-- Definitional formula for `scarfIX1Norm`. -/
theorem scarfIX1Norm_def (A B : ℝ) (n : ℕ) :
    scarfIX1Norm A B n = B / (2 : ℝ) ^ (A - 2) * Real.sqrt
      ((2 * A + 2 * n) * (n ! : ℝ) * Real.Gamma (2 * A + n) /
        ((A - B + n + 1 / 2) * (A + B + n + 1 / 2) *
          Real.Gamma (A - B + n - 1 / 2) * Real.Gamma (A + B + n - 1 / 2))) := by rfl

private lemma scarfIX1Norm_radicand_pos {A B : ℝ} (hB : 0 < B) (hAB : 1 / 2 < A - B) (n : ℕ) :
    0 < (2 * A + 2 * n) * (n ! : ℝ) * Real.Gamma (2 * A + n) /
      ((A - B + n + 1 / 2) * (A + B + n + 1 / 2) *
        Real.Gamma (A - B + n - 1 / 2) * Real.Gamma (A + B + n - 1 / 2)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact div_pos (mul_pos (mul_pos (by linarith) (Nat.cast_pos.mpr n.factorial_pos))
    (Real.Gamma_pos_of_pos (by linarith))) (mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))

/-- Strict positivity of `scarfIX1Norm` when `0 < B` and `1 / 2 < A - B`. -/
theorem scarfIX1Norm_pos {A B : ℝ} (hB : 0 < B) (hAB : 1 / 2 < A - B) (n : ℕ) :
    0 < scarfIX1Norm A B n := by
  rw [scarfIX1Norm_def]
  exact mul_pos (div_pos hB (Real.rpow_pos_of_pos two_pos _))
    (Real.sqrt_pos.mpr (scarfIX1Norm_radicand_pos hB hAB n))

/-- Squared normalization constant `scarfIX1Norm A B n ^ 2` when `0 < B` and `1 / 2 < A - B`. -/
theorem scarfIX1Norm_sq {A B : ℝ} (hB : 0 < B) (hAB : 1 / 2 < A - B) (n : ℕ) :
    scarfIX1Norm A B n ^ 2 = B ^ 2 / (2 : ℝ) ^ (2 * A - 4) *
      ((2 * A + 2 * n) * (n ! : ℝ) * Real.Gamma (2 * A + n) /
        ((A - B + n + 1 / 2) * (A + B + n + 1 / 2) *
          Real.Gamma (A - B + n - 1 / 2) * Real.Gamma (A + B + n - 1 / 2))) := by
  rw [scarfIX1Norm_def, mul_pow, Real.sq_sqrt (scarfIX1Norm_radicand_pos hB hAB n).le, div_pow,
    show ((2 : ℝ) ^ (A - 2)) ^ 2 = (2 : ℝ) ^ (2 * A - 4) by
      rw [sq, ← Real.rpow_add two_pos]; congr 1; ring]

/-! ### 2. $X_1$-Scarf I Wavefunctions, Regularity, and Darboux Seed -/

/-- The normalized `n`-th $X_1$-Scarf I eigenfunction. -/
noncomputable def scarfIX1Wave (A B : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  scarfIX1Norm A B n * (scarfIGround A B u / scarfIX1Denom A B u) *
    (x1JacobiPoly (A - B - 1 / 2) (A + B - 1 / 2) n).eval (Real.sin u)

/-- Definitional formula for `scarfIX1Wave`. -/
theorem scarfIX1Wave_def (A B : ℝ) (n : ℕ) (u : ℝ) :
    scarfIX1Wave A B n u = scarfIX1Norm A B n * (scarfIGround A B u / scarfIX1Denom A B u) *
      (x1JacobiPoly (A - B - 1 / 2) (A + B - 1 / 2) n).eval (Real.sin u) := by rfl

/-- Degree-zero (`n = 0`) $X_1$-Scarf I wavefunction when `B ≠ 0` and `A + B - 1 / 2 ≠ 0`. -/
theorem scarfIX1Wave_zero {A B : ℝ} (hB : B ≠ 0) (hAB : A + B - 1 / 2 ≠ 0) (u : ℝ) :
    scarfIX1Wave A B 0 u = scarfIX1Norm A B 0 * (scarfIGround A B u / scarfIX1Denom A B u) *
      ((2 * A + 1 - 2 * B * Real.sin u) / (4 * B)) := by
  have hβα : A + B - 1 / 2 ≠ A - B - 1 / 2 := fun h ↦ hB (by linarith)
  have hpole : x1JacobiPole (A - B - 1 / 2) (A + B - 1 / 2) = (2 * A - 1) / (2 * B) := by
    rw [x1JacobiPole_def]; congr 1 <;> ring
  rw [scarfIX1Wave_def, x1JacobiPoly_zero hβα hAB, hpole]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  rw [show (A + B - 1 / 2) - (A - B - 1 / 2) = 2 * B by ring]; congr 1; field_simp [hB]; ring

private lemma one_sub_sin_pos {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 1 - Real.sin u := sub_pos.mpr (Real.sinPartialHomeomorph.map_source' hu).2

private lemma one_add_sin_pos {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 1 + Real.sin u := by
  have h : -1 < Real.sin u := (Real.sinPartialHomeomorph.map_source' hu).1; linarith

private lemma cos_eq_one_sub_sin_mul_one_add_sin_rpow {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos u = (1 - Real.sin u) ^ (1 / 2 : ℝ) * (1 + Real.sin u) ^ (1 / 2 : ℝ) := by
  have hsq : Real.cos u ^ 2 = (1 - Real.sin u) * (1 + Real.sin u) := by
    linarith [Real.sin_sq_add_cos_sq u]
  calc Real.cos u = (Real.cos u ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (Real.cos_pos_of_mem_Ioo hu).le]; norm_num
    _ = ((1 - Real.sin u) * (1 + Real.sin u)) ^ (1 / 2 : ℝ) := by rw [Real.rpow_two, hsq]
    _ = _ := Real.mul_rpow (one_sub_sin_pos hu).le (one_add_sin_pos hu).le

private lemma contDiffAt_poly_eval (P : ℝ[X]) {k : WithTop ℕ∞} (y : ℝ) :
    ContDiffAt ℝ k (fun t ↦ P.eval t) y :=
  P.induction_on' (fun _ _ hp hq ↦ by simpa only [eval_add] using hp.add hq) fun m a ↦ by
    simpa only [eval_monomial] using
      (contDiffAt_const.mul (contDiffAt_id.pow m) : ContDiffAt ℝ k (fun t : ℝ ↦ a * t ^ m) y)

private lemma contDiffAt_scarfIX1Denom (A B : ℝ) {k : WithTop ℕ∞} (u : ℝ) :
    ContDiffAt ℝ k (scarfIX1Denom A B) u := by
  rw [show scarfIX1Denom A B = fun t ↦ 2 * A - 1 - 2 * B * Real.sin t from
    funext (scarfIX1Denom_def A B)]
  exact contDiffAt_const.sub (contDiffAt_const.mul Real.contDiff_sin.contDiffAt)

/-- Smoothness (`C^k` for every `k`) of `scarfIX1Wave` on `(-π/2, π/2)` away from zeros of
`scarfIX1Denom`. -/
theorem contDiffAt_scarfIX1Wave (A B : ℝ) (n : ℕ) {k : WithTop ℕ∞} {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hD : scarfIX1Denom A B u ≠ 0) :
    ContDiffAt ℝ k (scarfIX1Wave A B n) u := by
  rw [show scarfIX1Wave A B n = fun t ↦ scarfIX1Norm A B n *
      (scarfIGround A B t / scarfIX1Denom A B t) *
        (x1JacobiPoly (A - B - 1 / 2) (A + B - 1 / 2) n).eval (Real.sin t) from
    funext (scarfIX1Wave_def A B n)]
  exact (contDiffAt_const.mul ((contDiffAt_scarfIGround A B hu).div
    (contDiffAt_scarfIX1Denom A B u) hD)).mul
    ((contDiffAt_poly_eval _ _).comp u Real.contDiff_sin.contDiffAt)

/-- The non-normalizable Darboux seed function generating the $X_1$-Scarf I extension from
`scarfIPotential A (B + 1)`. -/
noncomputable def scarfIX1Seed (A B u : ℝ) : ℝ :=
  (1 - Real.sin u) ^ ((A - B - 1) / 2) * (1 + Real.sin u) ^ (-(A + B) / 2) *
    scarfIX1Denom A B u

/-- Definitional formula for `scarfIX1Seed`. -/
theorem scarfIX1Seed_def (A B u : ℝ) :
    scarfIX1Seed A B u = (1 - Real.sin u) ^ ((A - B - 1) / 2) *
      (1 + Real.sin u) ^ (-(A + B) / 2) * scarfIX1Denom A B u := by rfl

private lemma scarfIX1Seed_eq_ground_mul_denom (A B : ℝ) :
    scarfIX1Seed A B = fun t ↦
      scarfIGround (-B - 1 / 2) (-(A - 1 / 2)) t * scarfIX1Denom A B t := by
  ext t; rw [scarfIX1Seed_def, scarfIGround_def,
    show (-B - 1 / 2 - -(A - 1 / 2)) / 2 = (A - B - 1) / 2 by ring,
    show (-B - 1 / 2 + -(A - 1 / 2)) / 2 = -(A + B) / 2 by ring]

private lemma hasDerivAt_scarfIGround (A B : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (scarfIGround A B) ((B - A * Real.sin u) / Real.cos u * scarfIGround A B u) u := by
  have hs1 := one_sub_sin_pos hu; have hs2 := one_add_sin_pos hu
  have hc := Real.cos_pos_of_mem_Ioo hu
  have hd1 := ((hasDerivAt_const u (1 : ℝ)).fun_sub (Real.hasDerivAt_sin u)).rpow_const
    (p := (A - B) / 2) (Or.inl hs1.ne')
  have hd2 := ((hasDerivAt_const u (1 : ℝ)).fun_add (Real.hasDerivAt_sin u)).rpow_const
    (p := (A + B) / 2) (Or.inl hs2.ne')
  rw [show scarfIGround A B = fun t ↦ (1 - Real.sin t) ^ ((A - B) / 2) *
      (1 + Real.sin t) ^ ((A + B) / 2) from funext (scarfIGround_def A B)]
  refine (hd1.fun_mul hd2).congr_deriv ?_; dsimp only
  rw [Real.rpow_sub hs1, Real.rpow_one, Real.rpow_sub hs2, Real.rpow_one]
  have hcs : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
  field_simp [hs1.ne', hs2.ne', hc.ne']; linear_combination (2 * (B - A * Real.sin u)) * hcs

private lemma deriv_scarfIGround_dual (A B : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    deriv (scarfIGround (-B - 1 / 2) (-(A - 1 / 2))) u =
      (-(2 * A - 1) + (2 * B + 1) * Real.sin u) / (2 * Real.cos u) *
        scarfIGround (-B - 1 / 2) (-(A - 1 / 2)) u ∧
    deriv (deriv (scarfIGround (-B - 1 / 2) (-(A - 1 / 2)))) u =
      (scarfIPotential A (B + 1) u - (B + 1 / 2) ^ 2) *
        scarfIGround (-B - 1 / 2) (-(A - 1 / 2)) u := by
  refine ⟨by rw [(hasDerivAt_scarfIGround (-B - 1 / 2) (-(A - 1 / 2)) hu).deriv]; congr 1; ring, ?_⟩
  have heig := schrodingerOp_scarfIGround (-B - 1 / 2) (-(A - 1 / 2)) hu
  rw [schrodingerOp_def, show scarfIPotential (-B - 1 / 2) (-(A - 1 / 2)) u =
    scarfIPotential A (B + 1) u by rw [scarfIPotential_def, scarfIPotential_def]; congr 2 <;> ring]
    at heig
  have : (-B - 1 / 2 : ℝ) ^ 2 = (B + 1 / 2) ^ 2 := by ring
  linarith

private lemma hasDerivAt_scarfIX1Denom (A B u : ℝ) :
    HasDerivAt (scarfIX1Denom A B) (-2 * B * Real.cos u) u := by
  rw [show scarfIX1Denom A B = fun t ↦ 2 * A - 1 - 2 * B * Real.sin t from
    funext (scarfIX1Denom_def A B)]
  exact ((hasDerivAt_const u (2 * A - 1)).fun_sub
    ((Real.hasDerivAt_sin u).const_mul (2 * B))).congr_deriv (by ring)

/-! ### 3. Darboux Bridge and Isospectrality -/

/-- Exact Darboux potential identity: transforming `scarfIPotential A (B + 1)` by
`scarfIX1Seed A B` produces `scarfIX1Potential A B` on `(-π/2, π/2)` whenever
`scarfIX1Denom A B u ≠ 0`. -/
theorem darbouxPotential_scarfIX1Seed (A B : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hD : scarfIX1Denom A B u ≠ 0) :
    darbouxPotential (scarfIPotential A (B + 1)) (scarfIX1Seed A B) u =
      scarfIX1Potential A B u := by
  let f₀ : ℝ → ℝ := scarfIGround (-B - 1 / 2) (-(A - 1 / 2))
  have hf₀_pos : f₀ u ≠ 0 := (scarfIGround_pos (-B - 1 / 2) (-(A - 1 / 2)) hu).ne'
  have hf₀_cd : ContDiffAt ℝ 2 f₀ u := contDiffAt_scarfIGround (-B - 1 / 2) (-(A - 1 / 2)) hu
  have hD_cd : ContDiffAt ℝ 2 (scarfIX1Denom A B) u := contDiffAt_scarfIX1Denom A B u
  have hmul_log : deriv (deriv (fun t ↦ Real.log |scarfIX1Seed A B t|)) u =
      deriv (deriv (fun t ↦ Real.log |f₀ t|)) u +
        deriv (deriv (fun t ↦ Real.log |scarfIX1Denom A B t|)) u := by
    rw [scarfIX1Seed_eq_ground_mul_denom]; exact deriv_deriv_log_abs_mul hf₀_cd hD_cd hf₀_pos hD
  obtain ⟨hf₀_d1, hf₀_d2⟩ := deriv_scarfIGround_dual A B hu
  have hlog_f₀ : deriv (deriv (fun t ↦ Real.log |f₀ t|)) u = scarfIPotential A (B + 1) u -
      (B + 1 / 2) ^ 2 - ((-(2 * A - 1) + (2 * B + 1) * Real.sin u) / (2 * Real.cos u)) ^ 2 := by
    rw [deriv_deriv_log_abs hf₀_cd hf₀_pos, hf₀_d2, hf₀_d1]; dsimp only [f₀] at hf₀_pos ⊢
    generalize scarfIGround (-B - 1 / 2) (-(A - 1 / 2)) u = g₀ at hf₀_pos ⊢
    field_simp [hf₀_pos, (Real.cos_pos_of_mem_Ioo hu).ne']
  have hD2 : deriv (deriv (scarfIX1Denom A B)) u = 2 * B * Real.sin u := by
    rw [show deriv (scarfIX1Denom A B) = fun t ↦ -2 * B * Real.cos t from
      funext fun t ↦ (hasDerivAt_scarfIX1Denom A B t).deriv]
    exact (((Real.hasDerivAt_cos u).const_mul (-2 * B)).congr_deriv (by ring)).deriv
  have hlog_D : deriv (deriv (fun t ↦ Real.log |scarfIX1Denom A B t|)) u =
      (2 * B * Real.sin u * scarfIX1Denom A B u - (-2 * B * Real.cos u) ^ 2) /
        scarfIX1Denom A B u ^ 2 := by
    rw [deriv_deriv_log_abs hD_cd hD, (hasDerivAt_scarfIX1Denom A B u).deriv, hD2]
  have hcs : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
  have hf₀_part : scarfIPotential A (B + 1) u - 2 * deriv (deriv (fun t ↦ Real.log |f₀ t|)) u =
      scarfIPotential A B u := by
    rw [hlog_f₀, scarfIPotential_def, scarfIPotential_def]
    field_simp [(Real.cos_pos_of_mem_Ioo hu).ne']; rw [hcs]; ring
  have hD_part : -2 * deriv (deriv (fun t ↦ Real.log |scarfIX1Denom A B t|)) u =
      scarfIX1Rat A B u := by
    have hD' : 2 * A - 1 - 2 * B * Real.sin u ≠ 0 := by simpa [scarfIX1Denom_def] using hD
    rw [hlog_D, scarfIX1Rat_def, scarfIX1Denom_def]; field_simp [hD']; rw [hcs]; ring
  rw [darbouxPotential_def, hmul_log, scarfIX1Potential_def]; linarith

/-- Eigenvalue equation `H_{A, B + 1} (scarfIX1Seed A B) = (B - 1 / 2)² scarfIX1Seed A B` on
`(-π/2, π/2)`. -/
theorem schrodingerOp_scarfIX1Seed (A B : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    schrodingerOp (scarfIPotential A (B + 1)) (scarfIX1Seed A B) u =
      (B - 1 / 2) ^ 2 * scarfIX1Seed A B u := by
  let f₀ : ℝ → ℝ := scarfIGround (-B - 1 / 2) (-(A - 1 / 2))
  have hf₀_cd : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ContDiffAt ℝ 2 f₀ t :=
    fun _ ht ↦ contDiffAt_scarfIGround (-B - 1 / 2) (-(A - 1 / 2)) ht
  have hev : deriv (scarfIX1Seed A B) =ᶠ[𝓝 u]
      fun t ↦ deriv f₀ t * scarfIX1Denom A B t + f₀ t * (-2 * B * Real.cos t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    rw [scarfIX1Seed_eq_ground_mul_denom]
    exact (((hf₀_cd t ht).differentiableAt (by norm_num)).hasDerivAt.fun_mul
      (hasDerivAt_scarfIX1Denom A B t)).deriv
  have hd2_seed : deriv (deriv (scarfIX1Seed A B)) u = deriv (deriv f₀) u * scarfIX1Denom A B u +
      2 * deriv f₀ u * (-2 * B * Real.cos u) + f₀ u * (2 * B * Real.sin u) := by
    have hf1 := ((hf₀_cd u hu).differentiableAt (by norm_num)).hasDerivAt
    have hf2 := (((hf₀_cd u hu).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by simp)).hasDerivAt
    have hdD2 : HasDerivAt (fun t ↦ -2 * B * Real.cos t) (2 * B * Real.sin u) u :=
      ((Real.hasDerivAt_cos u).const_mul (-2 * B)).congr_deriv (by ring)
    rw [hev.deriv_eq, (((hf2.fun_mul (hasDerivAt_scarfIX1Denom A B u)).fun_add
      (hf1.fun_mul hdD2))).deriv]; ring
  obtain ⟨hf₀_d1, hf₀_d2⟩ := deriv_scarfIGround_dual A B hu
  rw [schrodingerOp_def, hd2_seed, hf₀_d2, hf₀_d1,
    congrFun (scarfIX1Seed_eq_ground_mul_denom A B) u, scarfIX1Denom_def]
  dsimp only [f₀]; generalize scarfIGround (-B - 1 / 2) (-(A - 1 / 2)) u = g₀
  generalize scarfIPotential A (B + 1) u = U₁
  field_simp [(Real.cos_pos_of_mem_Ioo hu).ne']; ring

/-- **Exact Darboux eigenfunction bridge** (positive sign): for `0 < B`, `1 / 2 < A - B`, and
`u ∈ (-π/2, π/2)`, `darbouxTransform (scarfIX1Seed A B) (scarfIWave A (B + 1) n) u =
+ √((A + n)² - (B - 1 / 2)²) * scarfIX1Wave A B n u`. -/
theorem darbouxTransform_scarfIWave_eq_scarfIX1Wave {A B : ℝ} (hB : 0 < B)
    (hAB : 1 / 2 < A - B) (n : ℕ) {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    darbouxTransform (scarfIX1Seed A B) (scarfIWave A (B + 1) n) u =
      Real.sqrt ((A + n) ^ 2 - (B - 1 / 2) ^ 2) * scarfIX1Wave A B n u := by
  let α := A - B - 1 / 2; let β := A + B - 1 / 2; let P := jacobiPoly ℝ (α - 1) (β + 1) n
  have hDpos : 0 < scarfIX1Denom A B u := scarfIX1Denom_pos_of_lt hB (by linarith) u
  have hf₀_pos := scarfIGround_pos (-B - 1 / 2) (-(A - 1 / 2)) hu
  have hseed_ne : scarfIX1Seed A B u ≠ 0 := by
    rw [scarfIX1Seed_eq_ground_mul_denom]; exact mul_ne_zero hf₀_pos.ne' hDpos.ne'
  have hc := Real.cos_pos_of_mem_Ioo hu; have hs1 := one_sub_sin_pos hu
  have hs2 := one_add_sin_pos hu
  have hPeq : jacobiPoly ℝ (A - (B + 1) - 1 / 2) (A + (B + 1) - 1 / 2) n = P := by
    dsimp only [P, α, β]; ring_nf
  have hd_φ : deriv (scarfIWave A (B + 1) n) u = scarfINorm A (B + 1) n *
      (scarfIGround A (B + 1) u * (Real.cos u * P.derivative.eval (Real.sin u)) +
        ((B + 1 - A * Real.sin u) / Real.cos u * scarfIGround A (B + 1) u) *
          P.eval (Real.sin u)) := by
    have hφ_fn : scarfIWave A (B + 1) n = fun t ↦
        scarfINorm A (B + 1) n * scarfIGround A (B + 1) t * P.eval (Real.sin t) :=
      funext fun t ↦ by rw [scarfIWave_def, hPeq]
    have hd_P : HasDerivAt (fun t ↦ P.eval (Real.sin t))
        (P.derivative.eval (Real.sin u) * Real.cos u) u :=
      (P.hasDerivAt (Real.sin u)).comp u (Real.hasDerivAt_sin u)
    rw [hφ_fn, (((hasDerivAt_scarfIGround A (B + 1) hu).const_mul
      (scarfINorm A (B + 1) n)).fun_mul hd_P).deriv]; ring
  have hd_seed : deriv (scarfIX1Seed A B) u / scarfIX1Seed A B u =
      (-(2 * A - 1) + (2 * B + 1) * Real.sin u) / (2 * Real.cos u) -
        2 * B * Real.cos u / scarfIX1Denom A B u := by
    set f₀u := scarfIGround (-B - 1 / 2) (-(A - 1 / 2)) u
    have hhd : deriv (scarfIX1Seed A B) u =
        ((-(A - 1 / 2) - (-B - 1 / 2) * Real.sin u) / Real.cos u * f₀u) * scarfIX1Denom A B u +
          f₀u * (-2 * B * Real.cos u) := by
      rw [scarfIX1Seed_eq_ground_mul_denom]
      exact ((hasDerivAt_scarfIGround (-B - 1 / 2) (-(A - 1 / 2)) hu).fun_mul
        (hasDerivAt_scarfIX1Denom A B u)).deriv
    have hsd : scarfIX1Seed A B u = f₀u * scarfIX1Denom A B u :=
      congrFun (scarfIX1Seed_eq_ground_mul_denom A B) u
    rw [hhd, hsd]; field_simp [hf₀_pos.ne', hDpos.ne']; ring
  have hground_rel : scarfIGround A (B + 1) u * Real.cos u / (1 + Real.sin u) =
      scarfIGround A B u := by
    rw [scarfIGround_def, scarfIGround_def, cos_eq_one_sub_sin_mul_one_add_sin_rpow hu]
    have ha : (1 - Real.sin u) ^ ((A - (B + 1)) / 2) * (1 - Real.sin u) ^ (1 / 2 : ℝ) =
        (1 - Real.sin u) ^ ((A - B) / 2) := by rw [← Real.rpow_add hs1]; congr 1; ring
    have hb : (1 + Real.sin u) ^ ((A + (B + 1)) / 2) * (1 + Real.sin u) ^ (1 / 2 : ℝ) /
        (1 + Real.sin u) = (1 + Real.sin u) ^ ((A + B) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs2, ← Real.rpow_add hs2]
      congr 1; ring
    linear_combination (1 + Real.sin u) ^ ((A + (B + 1)) / 2) * (1 + Real.sin u) ^ (1 / 2 : ℝ) /
      (1 + Real.sin u) * ha + (1 - Real.sin u) ^ ((A - B) / 2) * hb
  have hD_pole : scarfIX1Denom A B u = -2 * B * (Real.sin u - x1JacobiPole α β) := by
    rw [scarfIX1Denom_def, x1JacobiPole_def]; dsimp only [α, β]
    rw [show (A + B - 1 / 2) - (A - B - 1 / 2) = 2 * B by ring]; field_simp [hB.ne']; ring
  have hx1_eval : (1 + Real.sin u) * scarfIX1Denom A B u * P.derivative.eval (Real.sin u) +
      ((β + 1) * scarfIX1Denom A B u + 2 * B * (1 + Real.sin u)) * P.eval (Real.sin u) =
      4 * B * (β + n) * (x1JacobiPoly α β n).eval (Real.sin u) := by
    have hβn : β + (n : ℝ) ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) n; dsimp only [β]; linarith
    have hx1 := congrArg (eval (Real.sin u)) (x1JacobiPoly_def α β n)
    simp only [eval_add, eval_sub, eval_mul, eval_one, eval_X, eval_C] at hx1
    change (x1JacobiPoly α β n).eval (Real.sin u) = -(1 / (2 * (β + n))) *
      ((1 + Real.sin u) * (Real.sin u - x1JacobiPole α β) * P.derivative.eval (Real.sin u) +
        ((β + 1) * (Real.sin u - x1JacobiPole α β) - (1 + Real.sin u)) * P.eval (Real.sin u)) at hx1
    rw [hD_pole]; field_simp [hβn] at hx1; linear_combination -2 * B * hx1
  have hnorm_rel : 4 * B * (β + n) * scarfINorm A (B + 1) n =
      Real.sqrt ((A + n) ^ 2 - (B - 1 / 2) ^ 2) * scarfIX1Norm A B n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hrad : 0 < (A + n) ^ 2 - (B - 1 / 2) ^ 2 := by
      rw [show (A + n) ^ 2 - (B - 1 / 2) ^ 2 = (A - B + n + 1 / 2) * (A + B + n - 1 / 2) by ring]
      exact mul_pos (by linarith) (by linarith)
    refine (sq_eq_sq₀ (mul_pos (mul_pos (mul_pos (by norm_num) hB) (by dsimp only [β]; linarith))
      (scarfINorm_pos (by linarith) (by linarith) (by linarith) n)).le
      (mul_pos (Real.sqrt_pos.mpr hrad) (scarfIX1Norm_pos hB hAB n)).le).mp ?_
    simp only [mul_pow, Real.sq_sqrt hrad.le]
    rw [scarfINorm_sq (by linarith) (by linarith) (by linarith) n, scarfIX1Norm_sq hB hAB n]
    have hG : Real.Gamma (A + (B + 1) + n + 1 / 2) =
        (A + B + n + 1 / 2) * (A + B + n - 1 / 2) * Real.Gamma (A + B + n - 1 / 2) := by
      rw [show A + (B + 1) + (n : ℝ) + 1 / 2 = (A + B + n + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by linarith), show A + B + (n : ℝ) + 1 / 2 = (A + B + n - 1 / 2) + 1
          by ring, Real.Gamma_add_one (by linarith)]; ring
    have hpow2 : (2 : ℝ) ^ (2 * A) = 16 * (2 : ℝ) ^ (2 * A - 4) := by
      nth_rw 1 [show 2 * A = (2 * A - 4) + 4 by ring]
      rw [Real.rpow_add two_pos, show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num, mul_comm]
    rw [show A - (B + 1) + (n : ℝ) + 1 / 2 = A - B + n - 1 / 2 by ring, hG, hpow2,
      show β + (n : ℝ) = A + B + n - 1 / 2 by dsimp only [β]; ring]
    field_simp [(by linarith : A - B + (n : ℝ) + 1 / 2 ≠ 0),
      (by linarith : A + B + (n : ℝ) - 1 / 2 ≠ 0), (by linarith : A + B + (n : ℝ) + 1 / 2 ≠ 0),
      (Real.rpow_pos_of_pos two_pos (2 * A - 4)).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < A - B + n - 1 / 2)).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < A + B + n - 1 / 2)).ne']; ring
  have hcs : Real.cos u ^ 2 = (1 - Real.sin u) * (1 + Real.sin u) := by
    linarith [Real.sin_sq_add_cos_sq u]
  rw [darbouxTransform_eq_sub hseed_ne, hd_φ, hd_seed, scarfIWave_def, hPeq, scarfIX1Wave_def]
  have hstep1 : scarfINorm A (B + 1) n * (scarfIGround A (B + 1) u * (Real.cos u *
      P.derivative.eval (Real.sin u)) + (B + 1 - A * Real.sin u) / Real.cos u *
        scarfIGround A (B + 1) u * P.eval (Real.sin u)) -
      ((-(2 * A - 1) + (2 * B + 1) * Real.sin u) / (2 * Real.cos u) -
        2 * B * Real.cos u / scarfIX1Denom A B u) *
        (scarfINorm A (B + 1) n * scarfIGround A (B + 1) u * P.eval (Real.sin u)) =
      scarfINorm A (B + 1) n * (scarfIGround A (B + 1) u * Real.cos u / (1 + Real.sin u) /
        scarfIX1Denom A B u) * ((1 + Real.sin u) * scarfIX1Denom A B u *
          P.derivative.eval (Real.sin u) + ((β + 1) * scarfIX1Denom A B u +
            2 * B * (1 + Real.sin u)) * P.eval (Real.sin u)) := by
    have h1 : B + 1 - A * Real.sin u - (-(2 * A - 1) + (2 * B + 1) * Real.sin u) / 2 =
        (β + 1) * (1 - Real.sin u) := by dsimp only [β]; ring
    field_simp [hc.ne', hDpos.ne', hs2.ne']; rw [hcs]
    linear_combination scarfINorm A (B + 1) n * scarfIGround A (B + 1) u *
      P.eval (Real.sin u) * (1 + Real.sin u) * scarfIX1Denom A B u * (2 * h1)
  rw [hstep1, hground_rel, hx1_eval]; dsimp only [α, β]
  linear_combination (scarfIGround A B u / scarfIX1Denom A B u *
    (x1JacobiPoly (A - B - 1 / 2) (A + B - 1 / 2) n).eval (Real.sin u)) * hnorm_rel

/-- Exact $X_1$-Scarf I Schrödinger eigenvalue equation `H_ext ϕ_n = (A + n)² ϕ_n` on
`(-π/2, π/2)` for `0 < B`, `1 / 2 < A - B`, and `n : ℕ`. -/
theorem schrodingerOp_scarfIX1Wave {A B : ℝ} (hB : 0 < B) (hAB : 1 / 2 < A - B) (n : ℕ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    schrodingerOp (scarfIX1Potential A B) (scarfIX1Wave A B n) u =
      scarfIEnergy A n * scarfIX1Wave A B n u := by
  let c : ℝ := Real.sqrt ((A + n) ^ 2 - (B - 1 / 2) ^ 2); have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc_pos : 0 < c := Real.sqrt_pos.mpr <| by
    rw [show (A + n) ^ 2 - (B - 1 / 2) ^ 2 = (A - B + n + 1 / 2) * (A + B + n - 1 / 2) by ring]
    exact mul_pos (by linarith) (by linarith)
  have hD : scarfIX1Denom A B u ≠ 0 := (scarfIX1Denom_pos_of_lt hB (by linarith) u).ne'
  have hseed_ne : scarfIX1Seed A B u ≠ 0 := by
    rw [scarfIX1Seed_eq_ground_mul_denom]
    exact mul_ne_zero (scarfIGround_pos (-B - 1 / 2) (-(A - 1 / 2)) hu).ne' hD
  have hdar := schrodingerOp_darbouxTransform (by
      rw [scarfIX1Seed_eq_ground_mul_denom]
      exact (contDiffAt_scarfIGround (-B - 1 / 2) (-(A - 1 / 2)) hu).mul
        (contDiffAt_scarfIX1Denom A B u))
    (contDiffAt_scarfIWave A (B + 1) n hu) hseed_ne
    (eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun _ ht ↦ schrodingerOp_scarfIX1Seed A B ht)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun _ ht ↦ schrodingerOp_scarfIWave A (B + 1) n ht)
  have htr_ev : darbouxTransform (scarfIX1Seed A B) (scarfIWave A (B + 1) n) =ᶠ[𝓝 u]
      fun t ↦ c * scarfIX1Wave A B n t := eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun _ ht ↦
    darbouxTransform_scarfIWave_eq_scarfIX1Wave hB hAB n ht
  rw [schrodingerOp_congr (darbouxPotential_scarfIX1Seed A B hu hD) htr_ev,
    schrodingerOp_smul, htr_ev.eq_of_nhds] at hdar
  exact mul_left_cancel₀ hc_pos.ne' (by linear_combination hdar)

/-! ### 4. Boundary Vanishing at `±π/2` -/

private lemma continuous_scarfIX1Denom (A B : ℝ) : Continuous (scarfIX1Denom A B) := by
  rw [show scarfIX1Denom A B = fun u ↦ 2 * A - 1 - 2 * B * Real.sin u from
    funext (scarfIX1Denom_def A B)]
  exact continuous_const.sub (continuous_const.mul Real.continuous_sin)

private lemma continuous_scarfIX1Wave {A B : ℝ} (hAB₁ : 0 < A - B) (hAB₂ : 0 < A + B)
    (hD : |B| < A - 1 / 2) (n : ℕ) : Continuous (scarfIX1Wave A B n) := by
  have hg : Continuous (scarfIGround A B) := by
    rw [show scarfIGround A B = fun u ↦ (1 - Real.sin u) ^ ((A - B) / 2) *
        (1 + Real.sin u) ^ ((A + B) / 2) from funext (scarfIGround_def A B)]
    exact ((continuous_const.sub Real.continuous_sin).rpow_const fun _ ↦ Or.inr (by linarith)).mul
      ((continuous_const.add Real.continuous_sin).rpow_const fun _ ↦ Or.inr (by linarith))
  rw [show scarfIX1Wave A B n = fun u ↦ scarfIX1Norm A B n *
      (scarfIGround A B u / scarfIX1Denom A B u) *
        (x1JacobiPoly (A - B - 1 / 2) (A + B - 1 / 2) n).eval (Real.sin u) from
    funext (scarfIX1Wave_def A B n)]
  exact (continuous_const.mul (hg.div (continuous_scarfIX1Denom A B)
    fun u ↦ (scarfIX1Denom_pos hD u).ne')).mul
    ((x1JacobiPoly (A - B - 1 / 2) (A + B - 1 / 2) n).continuous.comp Real.continuous_sin)

/-- Dirichlet boundary vanishing `ϕ_n(u) → 0` as `u → π/2` when `0 < A - B`, `0 < A + B`, and
`|B| < A - 1 / 2`. -/
theorem tendsto_scarfIX1Wave_pi_div_two {A B : ℝ} (hAB₁ : 0 < A - B) (hAB₂ : 0 < A + B)
    (hD : |B| < A - 1 / 2) (n : ℕ) :
    Tendsto (scarfIX1Wave A B n) (𝓝 (Real.pi / 2)) (𝓝 0) := by
  have hval : scarfIX1Wave A B n (Real.pi / 2) = 0 := by
    rw [scarfIX1Wave_def, scarfIGround_def, Real.sin_pi_div_two, sub_self,
      Real.zero_rpow (by linarith : (A - B) / 2 ≠ 0), zero_mul, zero_div, mul_zero, zero_mul]
  simpa [hval] using ((continuous_scarfIX1Wave hAB₁ hAB₂ hD n).continuousAt
    (x := Real.pi / 2)).tendsto

/-- Dirichlet boundary vanishing `ϕ_n(u) → 0` as `u → -π/2` when `0 < A - B`, `0 < A + B`, and
`|B| < A - 1 / 2`. -/
theorem tendsto_scarfIX1Wave_neg_pi_div_two {A B : ℝ} (hAB₁ : 0 < A - B) (hAB₂ : 0 < A + B)
    (hD : |B| < A - 1 / 2) (n : ℕ) :
    Tendsto (scarfIX1Wave A B n) (𝓝 (-(Real.pi / 2))) (𝓝 0) := by
  have hval : scarfIX1Wave A B n (-(Real.pi / 2)) = 0 := by
    rw [scarfIX1Wave_def, scarfIGround_def, Real.sin_neg, Real.sin_pi_div_two, add_neg_cancel,
      Real.zero_rpow (by linarith : (A + B) / 2 ≠ 0), mul_zero, zero_div, mul_zero, zero_mul]
  simpa [hval] using ((continuous_scarfIX1Wave hAB₁ hAB₂ hD n).continuousAt
    (x := -(Real.pi / 2))).tendsto

/-! ### 5. Exact `L²(-π/2, π/2)` Orthonormality and Completeness -/

private lemma cos_mul_x1JacobiWeight_sin_eq {A B : ℝ} (hB : B ≠ 0) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos u * x1JacobiWeight (A - B - 1 / 2) (A + B - 1 / 2) (Real.sin u) =
      4 * B ^ 2 * (scarfIGround A B u / scarfIX1Denom A B u) ^ 2 := by
  have h1 := one_sub_sin_pos hu; have h2 := one_add_sin_pos hu
  have hground : Real.cos u *
      ((1 - Real.sin u) ^ (A - B - 1 / 2) * (1 + Real.sin u) ^ (A + B - 1 / 2)) =
      scarfIGround A B u ^ 2 := by
    rw [cos_eq_one_sub_sin_mul_one_add_sin_rpow hu, scarfIGround_def, mul_pow]
    have ha : (1 - Real.sin u) ^ (1 / 2 : ℝ) * (1 - Real.sin u) ^ (A - B - 1 / 2) =
        ((1 - Real.sin u) ^ ((A - B) / 2)) ^ 2 := by
      rw [← Real.rpow_add h1, ← Real.rpow_two, ← Real.rpow_mul h1.le]; congr 1; ring
    have hb : (1 + Real.sin u) ^ (1 / 2 : ℝ) * (1 + Real.sin u) ^ (A + B - 1 / 2) =
        ((1 + Real.sin u) ^ ((A + B) / 2)) ^ 2 := by
      rw [← Real.rpow_add h2, ← Real.rpow_two, ← Real.rpow_mul h2.le]; congr 1; ring
    linear_combination ((1 + Real.sin u) ^ (1 / 2 : ℝ) *
      (1 + Real.sin u) ^ (A + B - 1 / 2)) * ha + ((1 - Real.sin u) ^ ((A - B) / 2)) ^ 2 * hb
  have hden : (Real.sin u - x1JacobiPole (A - B - 1 / 2) (A + B - 1 / 2)) ^ 2 =
      scarfIX1Denom A B u ^ 2 / (4 * B ^ 2) := by
    rw [x1JacobiPole_def, scarfIX1Denom_def, show (A + B - 1 / 2) - (A - B - 1 / 2) = 2 * B by ring]
    field_simp [hB]; ring
  rw [x1JacobiWeight_def, ← mul_div_assoc, hground, hden, div_pow]; field_simp [hB]

private lemma abs_cos_smul_x1JacobiIntegrand_eq {A B : ℝ} (hB : B ≠ 0) (m n : ℕ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |Real.cos u| • (scarfIX1Norm A B m * scarfIX1Norm A B n / (4 * B ^ 2) *
      (x1JacobiWeight (A - B - 1 / 2) (A + B - 1 / 2) (Real.sin u) *
        (x1JacobiPoly (A - B - 1 / 2) (A + B - 1 / 2) m).eval (Real.sin u) *
        (x1JacobiPoly (A - B - 1 / 2) (A + B - 1 / 2) n).eval (Real.sin u))) =
      scarfIX1Wave A B m u * scarfIX1Wave A B n u := by
  rw [smul_eq_mul, abs_of_pos (Real.cos_pos_of_mem_Ioo hu), scarfIX1Wave_def, scarfIX1Wave_def]
  set pm := (x1JacobiPoly (A - B - 1 / 2) (A + B - 1 / 2) m).eval (Real.sin u)
  set pn := (x1JacobiPoly (A - B - 1 / 2) (A + B - 1 / 2) n).eval (Real.sin u)
  rw [show Real.cos u * (scarfIX1Norm A B m * scarfIX1Norm A B n / (4 * B ^ 2) *
      (x1JacobiWeight (A - B - 1 / 2) (A + B - 1 / 2) (Real.sin u) * pm * pn)) =
      scarfIX1Norm A B m * scarfIX1Norm A B n / (4 * B ^ 2) * (Real.cos u *
        x1JacobiWeight (A - B - 1 / 2) (A + B - 1 / 2) (Real.sin u)) * pm * pn by ring,
    cos_mul_x1JacobiWeight_sin_eq (A := A) hB hu]; field_simp [hB]

private lemma x1Params_valid {A B : ℝ} (hB : 0 < B) (hAB : 1 / 2 < A - B) :
    0 < A - B - 1 / 2 ∧ 0 < A + B - 1 / 2 ∧ A - B - 1 / 2 ≠ A + B - 1 / 2 :=
  ⟨by linarith, by linarith, fun h ↦ by linarith⟩

/-- Integrability of `u ↦ scarfIX1Wave A B m u * scarfIX1Wave A B n u` on `(-π/2, π/2)` when
`0 < B` and `1 / 2 < A - B`. -/
theorem integrableOn_scarfIX1Wave_mul {A B : ℝ} (hB : 0 < B) (hAB : 1 / 2 < A - B) (m n : ℕ) :
    IntegrableOn (fun u ↦ scarfIX1Wave A B m u * scarfIX1Wave A B n u)
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  let α := A - B - 1 / 2; let β := A + B - 1 / 2
  obtain ⟨hα, hβ, hαβ⟩ := x1Params_valid hB hAB
  let g : ℝ → ℝ := fun x ↦ scarfIX1Norm A B m * scarfIX1Norm A B n / (4 * B ^ 2) *
    (x1JacobiWeight α β x * (x1JacobiPoly α β m).eval x * (x1JacobiPoly α β n).eval x)
  have hint_g : IntegrableOn g (Ioo (-1 : ℝ) 1) := by
    have hi := (intervalIntegrable_x1JacobiWeight_mul hα hβ hαβ
      ((x1JacobiPoly α β m).continuous.continuousOn.mul
        (x1JacobiPoly α β n).continuous.continuousOn)).const_mul
      (scarfIX1Norm A B m * scarfIX1Norm A B n / (4 * B ^ 2))
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (hi.congr fun _ _ ↦ by dsimp only [g, Pi.mul_apply]; ring)).mono_set Ioo_subset_Ioc_self
  have himg : Real.sin '' Ioo (-(Real.pi / 2)) (Real.pi / 2) = Ioo (-1 : ℝ) 1 :=
    Real.sinPartialHomeomorph.image_source_eq_target
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) Real.sinPartialHomeomorph.injOn]
    at hint_g
  exact hint_g.congr_fun (fun u hu ↦ abs_cos_smul_x1JacobiIntegrand_eq hB.ne' m n hu)
    measurableSet_Ioo

/-- Exact `L²(-π/2, π/2)` orthonormality of `scarfIX1Wave` when `0 < B` and `1 / 2 < A - B`. -/
theorem integral_scarfIX1Wave_mul_Ioo {A B : ℝ} (hB : 0 < B) (hAB : 1 / 2 < A - B) (m n : ℕ) :
    ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2), scarfIX1Wave A B m u * scarfIX1Wave A B n u =
      if m = n then 1 else 0 := by
  let S := Ioo (-(Real.pi / 2)) (Real.pi / 2); let α := A - B - 1 / 2; let β := A + B - 1 / 2
  obtain ⟨hα, hβ, hαβ⟩ := x1Params_valid hB hAB
  let g : ℝ → ℝ := fun x ↦ scarfIX1Norm A B m * scarfIX1Norm A B n / (4 * B ^ 2) *
    (x1JacobiWeight α β x * (x1JacobiPoly α β m).eval x * (x1JacobiPoly α β n).eval x)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) Real.sinPartialHomeomorph.injOn g
  have himg : Real.sin '' S = Ioo (-1 : ℝ) 1 := Real.sinPartialHomeomorph.image_source_eq_target
  change ∫ x in Real.sin '' S, g x = ∫ u in S, |Real.cos u| • g (Real.sin u) at hcov
  rw [himg] at hcov
  rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
      (abs_cos_smul_x1JacobiIntegrand_eq hB.ne' m n hu).symm,
    ← hcov, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  change ∫ x in (-1 : ℝ)..1, scarfIX1Norm A B m * scarfIX1Norm A B n / (4 * B ^ 2) *
      (x1JacobiWeight α β x * (x1JacobiPoly α β m).eval x * (x1JacobiPoly α β n).eval x) = _
  rw [intervalIntegral.integral_const_mul]; split_ifs with hmn
  · subst hmn
    rw [show (∫ x in (-1 : ℝ)..1, x1JacobiWeight α β x *
        (x1JacobiPoly α β m).eval x * (x1JacobiPoly α β m).eval x) =
        ∫ x in (-1 : ℝ)..1, x1JacobiWeight α β x * ((x1JacobiPoly α β m).eval x) ^ 2 from
      intervalIntegral.integral_congr fun x _ ↦ by ring, integral_x1JacobiPoly_sq hα hβ hαβ m,
      show scarfIX1Norm A B m * scarfIX1Norm A B m = scarfIX1Norm A B m ^ 2 by ring,
      scarfIX1Norm_sq hB hAB m]
    have hpow2 : (2 : ℝ) ^ (2 * A - 2) = 4 * (2 : ℝ) ^ (2 * A - 4) := by
      nth_rw 1 [show 2 * A - 2 = (2 * A - 4) + 2 by ring]
      rw [Real.rpow_add two_pos, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, mul_comm]
    rw [show α + β - 1 = 2 * A - 2 by dsimp only [α, β]; ring,
      show 2 * (m : ℝ) + α + β + 1 = 2 * A + 2 * m by dsimp only [α, β]; ring,
      show (m : ℝ) + α + β + 1 = 2 * A + m by dsimp only [α, β]; ring,
      show (m : ℝ) + α + 1 = A - B + m + 1 / 2 by dsimp only [α]; ring,
      show (m : ℝ) + β + 1 = A + B + m + 1 / 2 by dsimp only [β]; ring,
      show (m : ℝ) + α = A - B + m - 1 / 2 by dsimp only [α]; ring,
      show (m : ℝ) + β = A + B + m - 1 / 2 by dsimp only [β]; ring, hpow2]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    field_simp [hB.ne', (by linarith : 2 * A + 2 * (m : ℝ) ≠ 0),
      Nat.cast_ne_zero.mpr m.factorial_ne_zero, (Real.rpow_pos_of_pos two_pos (2 * A - 4)).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * A + m)).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < A - B + m - 1 / 2)).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < A + B + m - 1 / 2)).ne',
      (by linarith : A - B + (m : ℝ) + 1 / 2 ≠ 0), (by linarith : A + B + (m : ℝ) + 1 / 2 ≠ 0)]
    exact div_self (mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith))
      (Real.Gamma_pos_of_pos (by linarith)).ne') (Real.Gamma_pos_of_pos (by linarith)).ne')
  · rw [integral_x1JacobiPoly_mul_eq_zero hα hβ hαβ hmn, mul_zero]

/-- Interval-integral form of `L²(-π/2, π/2)` orthonormality of `scarfIX1Wave` when `0 < B` and
`1 / 2 < A - B`. -/
theorem intervalIntegral_scarfIX1Wave_mul {A B : ℝ} (hB : 0 < B) (hAB : 1 / 2 < A - B) (m n : ℕ) :
    ∫ u in (-(Real.pi / 2))..(Real.pi / 2), scarfIX1Wave A B m u * scarfIX1Wave A B n u =
      if m = n then 1 else 0 := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo, integral_scarfIX1Wave_mul_Ioo hB hAB m n]

/-- **Completeness of `scarfIX1Wave` in `L²(-π/2, π/2)`**: when `0 < B` and `1 / 2 < A - B`, any
`f ∈ L²(-π/2, π/2)` orthogonal to every `scarfIX1Wave A B n` vanishes Lebesgue-almost everywhere
on `(-π/2, π/2)`. -/
theorem ae_eq_zero_on_Ioo_of_forall_integral_scarfIX1Wave_mul_eq_zero {A B : ℝ} (hB : 0 < B)
    (hAB : 1 / 2 < A - B) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (-(Real.pi / 2)) (Real.pi / 2))))
    (hzero : ∀ n : ℕ,
      ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2), f u * scarfIX1Wave A B n u = 0) :
    f =ᵐ[volume.restrict (Ioo (-(Real.pi / 2)) (Real.pi / 2))] 0 := by
  let S := Ioo (-(Real.pi / 2)) (Real.pi / 2); let T := Ioo (-1 : ℝ) 1
  let α := A - B - 1 / 2; let β := A + B - 1 / 2
  obtain ⟨hα, hβ, hαβ⟩ := x1Params_valid hB hAB
  have himg : Real.sin '' S = T := Real.sinPartialHomeomorph.image_source_eq_target
  have hAB' : B < A - 1 / 2 := by linarith
  let g : ℝ → ℝ := fun x ↦
    f (Real.arcsin x) * scarfIX1Denom A B (Real.arcsin x) / scarfIGround A B (Real.arcsin x)
  have hg_meas : AEStronglyMeasurable g (volume.restrict T) := by
    let f₀ : ℝ → ℝ := hf.aestronglyMeasurable.mk f; have hae_f := hf.aestronglyMeasurable.ae_eq_mk
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae_f
    simp only [not_imp] at hae_f
    have hsub : {x | x ∈ T ∧ f (Real.arcsin x) ≠ f₀ (Real.arcsin x)} ⊆
        Real.sin '' {u | u ∈ S ∧ f u ≠ f₀ u} := fun x ⟨hxT, hxne⟩ ↦ ⟨Real.arcsin x,
      ⟨Real.sinPartialHomeomorph.map_target' hxT, hxne⟩, Real.sinPartialHomeomorph.right_inv' hxT⟩
    have hae_comp : (fun x ↦ f (Real.arcsin x)) =ᵐ[volume.restrict T]
        fun x ↦ f₀ (Real.arcsin x) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff]; simp only [not_imp]
      exact measure_mono_null hsub (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
        volume Real.differentiable_sin.differentiableOn hae_f)
    have hcomp_meas := ((hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
      Real.continuous_arcsin.measurable).stronglyMeasurable.aestronglyMeasurable).congr
      hae_comp.symm
    have hsin_arc := Real.continuous_sin.measurable.comp Real.continuous_arcsin.measurable
    have hground_meas : Measurable (fun x ↦ scarfIGround A B (Real.arcsin x)) := by
      rw [show (fun x ↦ scarfIGround A B (Real.arcsin x)) = fun x ↦ (1 - Real.sin (Real.arcsin x))
          ^ ((A - B) / 2) * (1 + Real.sin (Real.arcsin x)) ^ ((A + B) / 2) from
        funext fun x ↦ scarfIGround_def A B (Real.arcsin x)]
      exact ((measurable_const.sub hsin_arc).pow_const _).mul
        ((measurable_const.add hsin_arc).pow_const _)
    rw [show g = fun x ↦ f (Real.arcsin x) * scarfIX1Denom A B (Real.arcsin x) *
        (scarfIGround A B (Real.arcsin x))⁻¹ from funext fun x ↦ div_eq_mul_inv _ _]
    exact (hcomp_meas.mul ((continuous_scarfIX1Denom A B).measurable.comp
      Real.continuous_arcsin.measurable).stronglyMeasurable.aestronglyMeasurable).mul
      hground_meas.inv.stronglyMeasurable.aestronglyMeasurable
  have hg_int : IntegrableOn (fun x ↦ x1JacobiWeight α β x * g x ^ 2) T volume := by
    have hf_sq : IntegrableOn (fun u ↦ 4 * B ^ 2 * f u ^ 2) S volume :=
      ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).const_mul (4 * B ^ 2)
    have hcongr_sq : IntegrableOn (fun u ↦ |Real.cos u| •
        (x1JacobiWeight α β (Real.sin u) * g (Real.sin u) ^ 2)) S volume := by
      refine hf_sq.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
      have hφ := (scarfIGround_pos A B hu).ne'; have hD := (scarfIX1Denom_pos_of_lt hB hAB' u).ne'
      have harc : Real.arcsin (Real.sin u) = u := Real.sinPartialHomeomorph.left_inv' hu
      simp only [smul_eq_mul, abs_of_pos (Real.cos_pos_of_mem_Ioo hu), g, harc, div_pow, mul_pow]
      rw [← mul_assoc, cos_mul_x1JacobiWeight_sin_eq (A := A) hB.ne' hu, div_pow]
      field_simp [hφ, hD]
    rw [← himg]; exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) Real.sinPartialHomeomorph.injOn
      (fun x ↦ x1JacobiWeight α β x * g x ^ 2)).mpr hcongr_sq
  have hg_orth : ∀ n : ℕ,
      ∫ x in (-1 : ℝ)..1, g x * (x1JacobiPoly α β n).eval x * x1JacobiWeight α β x = 0 := by
    intro n; rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    change ∫ x in T, g x * (x1JacobiPoly α β n).eval x * x1JacobiWeight α β x = 0
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) Real.sinPartialHomeomorph.injOn]
    rw [show ∫ u in S, |Real.cos u| • (g (Real.sin u) * (x1JacobiPoly α β n).eval (Real.sin u) *
        x1JacobiWeight α β (Real.sin u)) = ∫ u in S, (4 * B ^ 2 / scarfIX1Norm A B n) *
          (f u * scarfIX1Wave A B n u) by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hφ := (scarfIGround_pos A B hu).ne'; have hD := (scarfIX1Denom_pos_of_lt hB hAB' u).ne'
      have hN := (scarfIX1Norm_pos hB hAB n).ne'
      have harc : Real.arcsin (Real.sin u) = u := Real.sinPartialHomeomorph.left_inv' hu
      simp only [smul_eq_mul, abs_of_pos (Real.cos_pos_of_mem_Ioo hu), g, harc]
      rw [scarfIX1Wave_def, mul_comm _ (x1JacobiWeight α β (Real.sin u)), ← mul_assoc,
        cos_mul_x1JacobiWeight_sin_eq (A := A) hB.ne' hu, div_pow]
      dsimp only [α, β]; field_simp [hφ, hD, hN], integral_const_mul, hzero n, mul_zero]
  have hg_zero := ae_eq_zero_on_Ioo_of_forall_integral_x1JacobiPoly_mul_eq_zero hα hβ hαβ
    hg_meas hg_int hg_orth
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff] at hg_zero
  simp only [Pi.zero_apply, not_imp] at hg_zero
  have hsub_S : {u | u ∈ S ∧ f u ≠ 0} ⊆ Real.arcsin '' {x | x ∈ T ∧ g x ≠ 0} := by
    rintro u ⟨huS, hfu⟩
    refine ⟨Real.sin u, ⟨Real.sinPartialHomeomorph.map_source' huS, ?_⟩,
      Real.sinPartialHomeomorph.left_inv' huS⟩
    dsimp only [g]
    rw [show Real.arcsin (Real.sin u) = u from Real.sinPartialHomeomorph.left_inv' huS]
    exact div_ne_zero (mul_ne_zero hfu (scarfIX1Denom_pos_of_lt hB hAB' u).ne')
      (scarfIGround_pos A B huS).ne'
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff]
  simp only [Pi.zero_apply, not_imp]
  exact measure_mono_null hsub_S
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (Real.differentiableOn_arcsin.mono fun x hx ↦ by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff]
        rintro (rfl | rfl) <;> linarith [hx.1.1, hx.1.2]) hg_zero)

/-! ### 6. Concrete Benchmark Witness -/

/-- Concrete benchmark witness at `A = 7 / 2`, `B = 3 / 2` (corresponding to `ω = a = 1`, `b = 3`):
verifies `0 < B < A - 1`, strict positivity of `scarfIX1Denom` on `ℝ`, exact $X_1$-Scarf I
Schrödinger eigenvalue equations for all `n : ℕ`, and unit `L²` norms for all `n : ℕ`. -/
theorem scarfIX1_benchmark_witness :
    (0 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < (7 / 2 : ℝ) - 1 ∧
      (∀ u : ℝ, 0 < scarfIX1Denom (7 / 2) (3 / 2) u) ∧
      (∀ n : ℕ, ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
        schrodingerOp (scarfIX1Potential (7 / 2) (3 / 2)) (scarfIX1Wave (7 / 2) (3 / 2) n) u =
          scarfIEnergy (7 / 2) n * scarfIX1Wave (7 / 2) (3 / 2) n u) ∧
      (∀ n : ℕ, ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        scarfIX1Wave (7 / 2) (3 / 2) n u * scarfIX1Wave (7 / 2) (3 / 2) n u = 1) :=
  ⟨by norm_num, by norm_num, fun u ↦ scarfIX1Denom_pos_of_lt (by norm_num) (by norm_num) u,
    fun n u hu ↦ schrodingerOp_scarfIX1Wave (by norm_num) (by norm_num) n hu, fun n ↦ by
      simpa using integral_scarfIX1Wave_mul_Ioo (A := 7 / 2) (B := 3 / 2)
        (by norm_num) (by norm_num) n n⟩

end Papers.arxiv_2309_11364
