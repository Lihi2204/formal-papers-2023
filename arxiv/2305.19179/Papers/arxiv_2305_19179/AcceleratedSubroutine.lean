module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Scieur, "Adaptive Quasi-Newton and
   Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates",
   arXiv:2305.19179 (v1), https://arxiv.org/abs/2305.19179. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19179.CubicSubproblem

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Accelerated Cubic Subroutine, Estimate-Sequence Minimizers, and Backtracking Termination

Formalization under standard Lean axioms of the accelerated estimate-sequence foundations and
adaptive subroutine analysis (`missingproofs.tex`, lines 351–550,
and `accelerated_algorithm_full.tex`, lines 21–42, 88–102) for Damien Scieur, *Adaptive
Quasi-Newton and Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence
Rates* (`arXiv:2305.19179v1`).

## Main declarations

* Norm-power Bregman divergence (`\label{lem:breg_norm}`): `bregman_norm_sq_eq`,
  `bregman_norm_cube_ge`, `bregman_norm_pow_ge`.
* Estimate-sequence polynomials (`\label{prop:solution_minimizer}`,
  `\label{eq:lower_bound_phi_star}`): `accelObj`, `accelRadius`, `accelMinimizer`,
  `accelMinimizer_norm_sub`, `accelMinimizer_first_order`, `accelObj_first_order`,
  `isMinOn_accelObj`, `eq_accelMinimizer_of_isMinOn`, `lower_bound_accelObj`.
* Accelerated subroutine model & backtracking acceptance (`\label{prop:condition_M}`,
  `\label{prop:cond_large_step}`, `\label{prop:termination_algo}`): `accelGamma`, `accelGammaMul`,
  `accelSubroutineMatrix`, `accelSubroutineModel`, `isSymm_accelSubroutineMatrix`,
  `exists_isMinOn_accelSubroutineModel`, `accelSubroutineModel_first_order`, `accel_condition_M`,
  `accel_condition_M_mul`, `accel_cond_large_step`, `AccelExitFlag`, `IsAccelLargeStep`,
  `IsAccelSmallStep`, `AccelExitFlag.Accepts`, `accelSubroutine_termination`,
  `exists_accelSubroutine_termination`.

## Source notes

* `missingproofs.tex:424` (and `545`, `609`, `614`) writes `\|f(x_+)\|^2` and
  `-\nabla f(x)^T D\alpha` in `\label{prop:condition_M}`, whereas
  `accelerated_algorithm_full.tex:35` and `missingproofs.tex:441` prove `\|\nabla f(x_+)\|^2` and
  `-\nabla f(x_+)^T D\alpha`; `accel_condition_M` uses `\nabla f(x_+)`.
* `accelerated_algorithm_full.tex:35` (`\label{alg:subroutine_acc}`) misprints
  `\|D\alpha\| \le (\sqrt{3} - 1)\gamma_M`, whereas `missingproofs.tex:531`
  (`\label{prop:termination_algo}`) proves `\|D\alpha\| \le 4\gamma_M / (\sqrt{3} - 1)`;
  `IsAccelSmallStep` uses `4 * \gamma / (\sqrt{3} - 1)`.
* `missingproofs.tex:511,515,523` writes `3M^2\|D\alpha\|^4/16` (instead of `M^2\|D\alpha\|^4/16`)
  and drops `3^{1/4}` when evaluating `c_2^{1/4}`; the two slips cancel, leaving
  `accel_cond_large_step` (`\label{prop:cond_large_step}`) exact.
* `accelerated_algorithm_full.tex:98` writes `\|\ell_k\|` and `\lambda_2^{(2)}` instead of
  `\|\ell_t^{(1)}\|` and `\lambda_t^{(2)}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_19179

open Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section BregmanNormPower

/-- Exact Bregman divergence of `‖·‖^2` on any real inner product space. -/
theorem bregman_norm_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    ‖x‖ ^ 2 - ‖y‖ ^ 2 - 2 * ⟪y, x - y⟫_ℝ = ‖x - y‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]
  ring

private lemma inner_norm_pow_smul_sub_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : ℕ) (u v : E) :
    (1 / (2 : ℝ) ^ m) * ‖u - v‖ ^ (m + 2) ≤ ⟪‖u‖ ^ m • u - ‖v‖ ^ m • v, u - v⟫_ℝ := by
  have hpol : 2 * ⟪‖u‖ ^ m • u - ‖v‖ ^ m • v, u - v⟫_ℝ =
      (‖u‖ ^ m + ‖v‖ ^ m) * ‖u - v‖ ^ 2 + (‖u‖ ^ m - ‖v‖ ^ m) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
    have hns : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm v u, hns]
    ring
  have hmono : 0 ≤ (‖u‖ ^ m - ‖v‖ ^ m) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
    rcases le_total ‖u‖ ‖v‖ with huv | hvu
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg u) huv m))
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg u) huv 2))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg v) hvu m))
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg v) hvu 2))
  have hconv := (convexOn_pow m (𝕜 := ℝ)).2 (Set.mem_Ici.mpr (norm_nonneg u))
    (Set.mem_Ici.mpr (norm_nonneg v)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hhalf : (‖u - v‖ / 2) ^ m ≤ 1 / 2 * ‖u‖ ^ m + 1 / 2 * ‖v‖ ^ m :=
    (pow_le_pow_left₀ (by positivity) (by linarith [norm_sub_le u v]) m).trans hconv
  have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * ‖u - v‖ ^ 2)
  have hlhs : 2 * ‖u - v‖ ^ 2 * (‖u - v‖ / 2) ^ m =
      2 * ((1 / (2 : ℝ) ^ m) * ‖u - v‖ ^ (m + 2)) := by rw [div_pow, pow_add]; ring
  have hrhs : 2 * ‖u - v‖ ^ 2 * (1 / 2 * ‖u‖ ^ m + 1 / 2 * ‖v‖ ^ m) =
      (‖u‖ ^ m + ‖v‖ ^ m) * ‖u - v‖ ^ 2 := by ring
  linarith only [hpol, hmono, hmul, hlhs, hrhs]

/-- **Bregman divergence of norm powers (`\label{lem:breg_norm}`, Nesterov 2008 Lemma 4):**
for any real inner product space `E` and any `i ≥ 2`,
`‖x‖^i - ‖y‖^i - i * ‖y‖^(i - 2) * ⟪y, x - y⟫ ≥ (1 / 2^(i - 2)) * ‖x - y‖^i`. -/
theorem bregman_norm_pow_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {i : ℕ} (hi : 2 ≤ i) (x y : E) :
    (1 / (2 : ℝ) ^ (i - 2)) * ‖x - y‖ ^ i ≤
      ‖x‖ ^ i - ‖y‖ ^ i - (i : ℝ) * ‖y‖ ^ (i - 2) * ⟪y, x - y⟫_ℝ := by
  rcases eq_or_lt_of_le hi with rfl | hi3
  · simp [bregman_norm_sq_eq x y]
  · set m : ℕ := i - 2
    have hm2 : m + 2 = i := Nat.sub_add_cancel hi
    have hi1 : (i - 1) + 1 = i := Nat.sub_add_cancel (by omega)
    have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let γ : ℝ → E := fun t ↦ y + t • (x - y)
    let g : ℝ → ℝ := fun t ↦ ‖γ t‖ ^ i
    let g' : ℝ → ℝ := fun t ↦ (i : ℝ) * ‖γ t‖ ^ m * ⟪γ t, x - y⟫_ℝ
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hg'_cont : Continuous g' :=
      ((continuous_const.mul (hγ_cont.norm.pow m)).mul (hγ_cont.inner continuous_const))
    have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      have hseg : HasDerivAt γ (x - y) t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x - y)).const_add y
      have hf : HasFDerivAt (fun z : E ↦ ‖z‖ ^ (i : ℝ))
          (((i : ℝ) * ‖γ t‖ ^ ((i : ℝ) - 2)) • innerSL ℝ (γ t)) (γ t) :=
        hasFDerivAt_norm_rpow (γ t) (by exact_mod_cast (by omega : 1 < i))
      have hg_eq : (fun s : ℝ ↦ ‖γ s‖ ^ (i : ℝ)) = g := funext fun s ↦ Real.rpow_natCast _ i
      have hd_eq : (((i : ℝ) * ‖γ t‖ ^ ((i : ℝ) - 2)) • innerSL ℝ (γ t)) (x - y) = g' t := by
        have hm_cast : (i : ℝ) - 2 = (m : ℝ) := by simp [m, Nat.cast_sub hi]
        rw [smul_apply, smul_eq_mul, innerSL_apply_apply, hm_cast, Real.rpow_natCast]
      rw [← hg_eq, ← hd_eq]
      exact hf.comp_hasDerivAt t hseg
    have hftc : ∫ t in (0 : ℝ)..1, g' t = ‖x‖ ^ i - ‖y‖ ^ i := by
      have hint : IntervalIntegrable g' MeasureTheory.volume 0 1 := hg'_cont.intervalIntegrable 0 1
      simpa [g, γ] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint
    set c₀ : ℝ := (i : ℝ) * ‖y‖ ^ m * ⟪y, x - y⟫_ℝ
    let φ : ℝ → ℝ := fun t ↦ g' t - c₀
    let ψ : ℝ → ℝ := fun t ↦ ((i : ℝ) * (1 / (2 : ℝ) ^ m) * ‖x - y‖ ^ i) * t ^ (i - 1)
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ≤ φ t := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp [ψ, φ, g', γ, c₀, zero_pow (by omega : i - 1 ≠ 0)]
      · have hseg_sub : γ t - y = t • (x - y) := by simp [γ]
        have hmono := inner_norm_pow_smul_sub_ge m (γ t) y
        rw [hseg_sub, norm_smul, Real.norm_of_nonneg ht.1, mul_pow, hm2, real_inner_smul_right,
          inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hmono
        have hφ_eq : φ t = (i : ℝ) * (‖γ t‖ ^ m * ⟪γ t, x - y⟫_ℝ - ‖y‖ ^ m * ⟪y, x - y⟫_ℝ) := by
          dsimp only [φ, g', c₀]; ring
        have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ (i : ℝ) / t)
        have hlhs : ((i : ℝ) / t) * ((1 / (2 : ℝ) ^ m) * (t ^ i * ‖x - y‖ ^ i)) = ψ t := by
          have htpow : t ^ i = t ^ (i - 1) * t := by conv_lhs => rw [← hi1, pow_succ]
          rw [htpow]; dsimp only [ψ]; field_simp [ht_pos.ne']
        have hrhs : ((i : ℝ) / t) * (t * (‖γ t‖ ^ m * ⟪γ t, x - y⟫_ℝ -
            ‖y‖ ^ m * ⟪y, x - y⟫_ℝ)) = φ t := by
          rw [hφ_eq]; field_simp [ht_pos.ne']
        linarith only [hmul, hlhs, hrhs]
    have hint_ψ : IntervalIntegrable ψ MeasureTheory.volume 0 1 :=
      (continuous_const.mul (continuous_id.pow (i - 1))).intervalIntegrable 0 1
    have hint_φ : IntervalIntegrable φ MeasureTheory.volume 0 1 :=
      (hg'_cont.sub continuous_const).intervalIntegrable 0 1
    have himono := intervalIntegral.integral_mono_on zero_le_one hint_ψ hint_φ hle
    have hψ_eval : ∫ t in (0 : ℝ)..1, ψ t = (1 / (2 : ℝ) ^ m) * ‖x - y‖ ^ i := by
      have hcast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast hi1
      dsimp only [ψ]
      rw [intervalIntegral.integral_const_mul, integral_pow, hi1, one_pow, zero_pow (by omega),
        sub_zero, hcast]
      field_simp [hi_ne]
    have hφ_eval : ∫ t in (0 : ℝ)..1, φ t = ‖x‖ ^ i - ‖y‖ ^ i - c₀ := by
      dsimp only [φ]
      rw [intervalIntegral.integral_sub (hg'_cont.intervalIntegrable 0 1) intervalIntegrable_const,
        hftc]
      simp [c₀]
    linarith only [himono, hψ_eval, hφ_eval]

/-- Cubic case `i = 3` of `\label{lem:breg_norm}`:
`‖x‖^3 - ‖y‖^3 - 3 * ‖y‖ * ⟪y, x - y⟫ ≥ (1 / 2) * ‖x - y‖^3`. -/
theorem bregman_norm_cube_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) :
    (1 / 2 : ℝ) * ‖x - y‖ ^ 3 ≤ ‖x‖ ^ 3 - ‖y‖ ^ 3 - 3 * ‖y‖ * ⟪y, x - y⟫_ℝ := by
  simpa using bregman_norm_pow_ge (by norm_num : 2 ≤ 3) x y

end BregmanNormPower

section EstimateSequencePolynomial

variable {d : ℕ}

/-- Estimate-sequence objective polynomial
`φ_t(v) = ℓ₀ + ⟪ℓ₁, v⟫ + (lam₁ / 2) * ‖v - x₀‖^2 + (lam₂ / 6) * ‖v - x₀‖^3`. -/
def accelObj (x₀ : EuclideanSpace ℝ (Fin d)) (ℓ₀ : ℝ) (ℓ₁ : EuclideanSpace ℝ (Fin d))
    (lam₁ lam₂ : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ℓ₀ + ⟪ℓ₁, v⟫_ℝ + (lam₁ / 2) * ‖v - x₀‖ ^ 2 + (lam₂ / 6) * ‖v - x₀‖ ^ 3

theorem accelObj_def (x₀ : EuclideanSpace ℝ (Fin d)) (ℓ₀ : ℝ) (ℓ₁ : EuclideanSpace ℝ (Fin d))
    (lam₁ lam₂ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ v =
      ℓ₀ + ⟪ℓ₁, v⟫_ℝ + (lam₁ / 2) * ‖v - x₀‖ ^ 2 + (lam₂ / 6) * ‖v - x₀‖ ^ 3 := rfl

@[simp, grind =]
theorem accelObj_apply (x₀ : EuclideanSpace ℝ (Fin d)) (ℓ₀ : ℝ) (ℓ₁ : EuclideanSpace ℝ (Fin d))
    (lam₁ lam₂ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ v =
      ℓ₀ + ⟪ℓ₁, v⟫_ℝ + (lam₁ / 2) * ‖v - x₀‖ ^ 2 + (lam₂ / 6) * ‖v - x₀‖ ^ 3 := rfl

/-- Optimal radius `r_t = ‖v_t - x₀‖` in `\label{prop:solution_minimizer}`
(`accelerated_algorithm_full.tex:95-99`). -/
def accelRadius (ℓ₁ : EuclideanSpace ℝ (Fin d)) (lam₁ lam₂ : ℝ) : ℝ :=
  @ite _ (0 < lam₂) (Classical.propDecidable _)
    ((-lam₁ + Real.sqrt (lam₁ ^ 2 + 2 * lam₂ * ‖ℓ₁‖)) / lam₂)
    (@ite _ (0 < lam₁) (Classical.propDecidable _) (‖ℓ₁‖ / lam₁) 0)

theorem accelRadius_def (ℓ₁ : EuclideanSpace ℝ (Fin d)) (lam₁ lam₂ : ℝ) :
    accelRadius ℓ₁ lam₁ lam₂ =
      @ite _ (0 < lam₂) (Classical.propDecidable _)
        ((-lam₁ + Real.sqrt (lam₁ ^ 2 + 2 * lam₂ * ‖ℓ₁‖)) / lam₂)
        (@ite _ (0 < lam₁) (Classical.propDecidable _) (‖ℓ₁‖ / lam₁) 0) := rfl

@[simp]
theorem accelRadius_of_pos (ℓ₁ : EuclideanSpace ℝ (Fin d)) (lam₁ : ℝ) {lam₂ : ℝ}
    (hlam₂ : 0 < lam₂) :
    accelRadius ℓ₁ lam₁ lam₂ = (-lam₁ + Real.sqrt (lam₁ ^ 2 + 2 * lam₂ * ‖ℓ₁‖)) / lam₂ := by
  simp [accelRadius_def, hlam₂]

@[simp]
theorem accelRadius_of_pos_zero (ℓ₁ : EuclideanSpace ℝ (Fin d)) {lam₁ : ℝ} (hlam₁ : 0 < lam₁) :
    accelRadius ℓ₁ lam₁ 0 = ‖ℓ₁‖ / lam₁ := by
  simp [accelRadius_def, hlam₁]

@[simp]
theorem accelRadius_zero_zero (ℓ₁ : EuclideanSpace ℝ (Fin d)) : accelRadius ℓ₁ 0 0 = 0 := by
  simp [accelRadius_def]

theorem accelRadius_nonneg (ℓ₁ : EuclideanSpace ℝ (Fin d)) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) : 0 ≤ accelRadius ℓ₁ lam₁ lam₂ := by
  rcases hlam₂.eq_or_lt with rfl | h2
  · rcases hlam₁.eq_or_lt with rfl | h1
    · rw [accelRadius_zero_zero]
    · rw [accelRadius_of_pos_zero ℓ₁ h1]; positivity
  · rw [accelRadius_of_pos ℓ₁ lam₁ h2]
    have hsq : lam₁ ≤ Real.sqrt (lam₁ ^ 2 + 2 * lam₂ * ‖ℓ₁‖) := by
      calc lam₁ = Real.sqrt (lam₁ ^ 2) := (Real.sqrt_sq hlam₁).symm
        _ ≤ Real.sqrt (lam₁ ^ 2 + 2 * lam₂ * ‖ℓ₁‖) :=
          Real.sqrt_le_sqrt (by linarith [show 0 ≤ 2 * lam₂ * ‖ℓ₁‖ by positivity])
    exact div_nonneg (by linarith) h2.le

theorem accelRadius_eq_zero_of_ell_eq_zero {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam₂ : 0 ≤ lam₂) : accelRadius (0 : EuclideanSpace ℝ (Fin d)) lam₁ lam₂ = 0 := by
  rcases hlam₂.eq_or_lt with rfl | h2
  · rcases hlam₁.eq_or_lt with rfl | h1 <;> simp [*]
  · simp [accelRadius_of_pos _ _ h2, Real.sqrt_sq hlam₁]

private lemma accelRadius_quad_eq (ℓ₁ : EuclideanSpace ℝ (Fin d)) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hpos : 0 < lam₁ ∨ 0 < lam₂ ∨ ℓ₁ = 0) :
    lam₁ * accelRadius ℓ₁ lam₁ lam₂ + (lam₂ / 2) * accelRadius ℓ₁ lam₁ lam₂ ^ 2 = ‖ℓ₁‖ := by
  rcases hlam₂.eq_or_lt with rfl | h2
  · rcases hlam₁.eq_or_lt with rfl | h1
    · rcases hpos with h | h | rfl
      · exact absurd h (lt_irrefl 0)
      · exact absurd h (lt_irrefl 0)
      · simp
    · rw [accelRadius_of_pos_zero ℓ₁ h1]; field_simp [h1.ne']; ring
  · rw [accelRadius_of_pos ℓ₁ lam₁ h2]
    set s := Real.sqrt (lam₁ ^ 2 + 2 * lam₂ * ‖ℓ₁‖)
    have hs2 : s ^ 2 = lam₁ ^ 2 + 2 * lam₂ * ‖ℓ₁‖ := Real.sq_sqrt (by positivity)
    calc lam₁ * ((-lam₁ + s) / lam₂) + lam₂ / 2 * ((-lam₁ + s) / lam₂) ^ 2
        = (s ^ 2 - lam₁ ^ 2) / (2 * lam₂) := by field_simp [h2.ne']; ring
      _ = ‖ℓ₁‖ := by rw [hs2]; field_simp [h2.ne']; ring

/-- Closed-form minimizer `v_t = x₀ - (r_t / ‖ℓ₁‖) • ℓ₁` of `accelObj`
(`\label{prop:solution_minimizer}`, defaulting to `x₀` when `ℓ₁ = 0`). -/
def accelMinimizer (x₀ ℓ₁ : EuclideanSpace ℝ (Fin d)) (lam₁ lam₂ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  x₀ - (accelRadius ℓ₁ lam₁ lam₂ / ‖ℓ₁‖) • ℓ₁

theorem accelMinimizer_def (x₀ ℓ₁ : EuclideanSpace ℝ (Fin d)) (lam₁ lam₂ : ℝ) :
    accelMinimizer x₀ ℓ₁ lam₁ lam₂ = x₀ - (accelRadius ℓ₁ lam₁ lam₂ / ‖ℓ₁‖) • ℓ₁ := rfl

@[simp]
theorem accelMinimizer_of_ell_eq_zero (x₀ : EuclideanSpace ℝ (Fin d)) (lam₁ lam₂ : ℝ) :
    accelMinimizer x₀ 0 lam₁ lam₂ = x₀ := by
  simp [accelMinimizer_def]

/-- Distance identity `‖accelMinimizer x₀ ℓ₁ lam₁ lam₂ - x₀‖ = accelRadius ℓ₁ lam₁ lam₂`. -/
theorem accelMinimizer_norm_sub (x₀ ℓ₁ : EuclideanSpace ℝ (Fin d)) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    ‖accelMinimizer x₀ ℓ₁ lam₁ lam₂ - x₀‖ = accelRadius ℓ₁ lam₁ lam₂ := by
  by_cases h0 : ℓ₁ = 0
  · simp [h0, accelRadius_eq_zero_of_ell_eq_zero hlam₁ hlam₂]
  · have hnorm_pos : 0 < ‖ℓ₁‖ := norm_pos_iff.mpr h0
    have hr := accelRadius_nonneg ℓ₁ hlam₁ hlam₂
    rw [accelMinimizer_def, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr hnorm_pos.le), div_mul_cancel₀ _ hnorm_pos.ne']

/-- `accelMinimizer` satisfies the first-order stationarity equation of `accelObj`. -/
theorem accelMinimizer_first_order (x₀ ℓ₁ : EuclideanSpace ℝ (Fin d)) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hpos : 0 < lam₁ ∨ 0 < lam₂ ∨ ℓ₁ = 0) :
    let v := accelMinimizer x₀ ℓ₁ lam₁ lam₂
    ℓ₁ + (lam₁ + (lam₂ / 2) * ‖v - x₀‖) • (v - x₀) = 0 := by
  intro v
  by_cases h0 : ℓ₁ = 0
  · simp [v, h0]
  · have hnorm_pos : 0 < ‖ℓ₁‖ := norm_pos_iff.mpr h0
    have hr_norm : ‖v - x₀‖ = accelRadius ℓ₁ lam₁ lam₂ :=
      accelMinimizer_norm_sub x₀ ℓ₁ hlam₁ hlam₂
    have hquad := accelRadius_quad_eq ℓ₁ hlam₁ hlam₂ hpos
    have hv_sub : v - x₀ = -((accelRadius ℓ₁ lam₁ lam₂ / ‖ℓ₁‖) • ℓ₁) := by
      dsimp only [v]; rw [accelMinimizer_def, sub_sub_cancel_left]
    rw [hr_norm, hv_sub, smul_neg, smul_smul, ← sub_eq_add_neg,
      show (lam₁ + lam₂ / 2 * accelRadius ℓ₁ lam₁ lam₂) * (accelRadius ℓ₁ lam₁ lam₂ / ‖ℓ₁‖) = 1
        by calc _ = (lam₁ * accelRadius ℓ₁ lam₁ lam₂ +
              lam₂ / 2 * accelRadius ℓ₁ lam₁ lam₂ ^ 2) / ‖ℓ₁‖ := by ring
          _ = ‖ℓ₁‖ / ‖ℓ₁‖ := by rw [hquad]
          _ = 1 := div_self hnorm_pos.ne',
      one_smul, sub_self]

/-- First-order optimality condition for any global minimizer `v` of `accelObj`. -/
theorem accelObj_first_order (x₀ : EuclideanSpace ℝ (Fin d)) (ℓ₀ : ℝ)
    (ℓ₁ : EuclideanSpace ℝ (Fin d)) {lam₁ lam₂ : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂) Set.univ v) :
    ℓ₁ + (lam₁ + (lam₂ / 2) * ‖v - x₀‖) • (v - x₀) = 0 := by
  set u := v - x₀
  set δ := ℓ₁ + (lam₁ + (lam₂ / 2) * ‖u‖) • u
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • δ) δ 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const δ).const_add u
  have hnorm2 : HasDerivAt (fun t : ℝ ↦ ‖u + t • δ‖ ^ 2) (2 * ⟪u, δ⟫_ℝ) 0 := by
    have hf2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (2 : ℝ))
        ((2 : ℝ) • innerSL ℝ u) (u + (0 : ℝ) • δ) := by
      simpa using hasFDerivAt_norm_rpow u (p := 2) (by norm_num)
    have hr2 : (fun t : ℝ ↦ ‖u + t • δ‖ ^ (2 : ℝ)) = fun t : ℝ ↦ ‖u + t • δ‖ ^ 2 :=
      funext fun t ↦ Real.rpow_natCast _ 2
    rw [← hr2]; refine (hf2.comp_hasDerivAt 0 hline).congr_deriv ?_; simp
  have hnorm3 : HasDerivAt (fun t : ℝ ↦ ‖u + t • δ‖ ^ 3) ((3 * ‖u‖) * ⟪u, δ⟫_ℝ) 0 := by
    have hf3 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (3 : ℝ))
        ((3 * ‖u‖) • innerSL ℝ u) (u + (0 : ℝ) • δ) := by
      simpa [show (3 : ℝ) - 2 = 1 by norm_num] using
        hasFDerivAt_norm_rpow u (p := 3) (by norm_num)
    have hr3 : (fun t : ℝ ↦ ‖u + t • δ‖ ^ (3 : ℝ)) = fun t : ℝ ↦ ‖u + t • δ‖ ^ 3 :=
      funext fun t ↦ Real.rpow_natCast _ 3
    rw [← hr3]; refine (hf3.comp_hasDerivAt 0 hline).congr_deriv ?_; simp
  have hlin : HasDerivAt (fun t : ℝ ↦ ℓ₀ + ⟪ℓ₁, v + t • δ⟫_ℝ) ⟪ℓ₁, δ⟫_ℝ 0 := by
    have heq : (fun t : ℝ ↦ ℓ₀ + ⟪ℓ₁, v + t • δ⟫_ℝ) =
        fun t : ℝ ↦ (ℓ₀ + ⟪ℓ₁, v⟫_ℝ) + t * ⟪ℓ₁, δ⟫_ℝ := funext fun t ↦ by
      rw [inner_add_right, real_inner_smul_right]; ring
    rw [heq]
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const ⟪ℓ₁, δ⟫_ℝ).const_add (ℓ₀ + ⟪ℓ₁, v⟫_ℝ))
  have hfun : (fun t : ℝ ↦ accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ (v + t • δ)) =
      fun t : ℝ ↦ (ℓ₀ + ⟪ℓ₁, v + t • δ⟫_ℝ) +
        ((lam₁ / 2) * ‖u + t • δ‖ ^ 2 + (lam₂ / 6) * ‖u + t • δ‖ ^ 3) := funext fun t ↦ by
    have hsub : (v + t • δ) - x₀ = u + t • δ := by dsimp only [u]; abel
    rw [accelObj_apply, hsub]; ring
  have hderiv_val : ⟪ℓ₁, δ⟫_ℝ + ((lam₁ / 2) * (2 * ⟪u, δ⟫_ℝ) +
      (lam₂ / 6) * ((3 * ‖u‖) * ⟪u, δ⟫_ℝ)) = ⟪δ, δ⟫_ℝ := by
    dsimp only [δ]; rw [inner_add_left, real_inner_smul_left]; ring
  have hderiv : HasDerivAt (fun t : ℝ ↦ accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ (v + t • δ)) ⟪δ, δ⟫_ℝ 0 := by
    rw [hfun, ← hderiv_val]
    exact hlin.fun_add ((hnorm2.const_mul _).fun_add (hnorm3.const_mul _))
  have hloc : IsLocalMin (fun t : ℝ ↦ accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ (v + t • δ)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hmin (Set.mem_univ (v + t • δ))
  exact inner_self_eq_zero.mp (hloc.hasDerivAt_eq_zero hderiv)

private lemma lower_bound_accelObj_of_first_order (x₀ : EuclideanSpace ℝ (Fin d)) (ℓ₀ : ℝ)
    (ℓ₁ : EuclideanSpace ℝ (Fin d)) {lam₁ lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂)
    {v : EuclideanSpace ℝ (Fin d)}
    (hfo : ℓ₁ + (lam₁ + (lam₂ / 2) * ‖v - x₀‖) • (v - x₀) = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ v + (lam₁ / 2) * ‖x - v‖ ^ 2 + (lam₂ / 12) * ‖x - v‖ ^ 3 ≤
      accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ x := by
  have hℓ₁ : ℓ₁ = -((lam₁ + (lam₂ / 2) * ‖v - x₀‖) • (v - x₀)) := eq_neg_of_add_eq_zero_left hfo
  have hinner : ⟪ℓ₁, x - v⟫_ℝ =
      -(lam₁ * ⟪v - x₀, x - v⟫_ℝ + (lam₂ / 2) * ‖v - x₀‖ * ⟪v - x₀, x - v⟫_ℝ) := by
    rw [hℓ₁, inner_neg_left, real_inner_smul_left]; ring
  have hdiff_sub : (x - x₀) - (v - x₀) = x - v := by abel
  have hb2 := bregman_norm_sq_eq (x - x₀) (v - x₀)
  have hb3 := bregman_norm_cube_ge (x - x₀) (v - x₀)
  rw [hdiff_sub] at hb2 hb3
  have hgap : accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ x - accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ v =
      (lam₁ / 2) * (‖x - x₀‖ ^ 2 - ‖v - x₀‖ ^ 2 - 2 * ⟪v - x₀, x - v⟫_ℝ) +
      (lam₂ / 6) * (‖x - x₀‖ ^ 3 - ‖v - x₀‖ ^ 3 - 3 * ‖v - x₀‖ * ⟪v - x₀, x - v⟫_ℝ) := by
    have hxv : ⟪ℓ₁, x⟫_ℝ - ⟪ℓ₁, v⟫_ℝ = ⟪ℓ₁, x - v⟫_ℝ := (inner_sub_right ℓ₁ x v).symm
    calc accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ x - accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ v
        = ⟪ℓ₁, x - v⟫_ℝ + (lam₁ / 2) * (‖x - x₀‖ ^ 2 - ‖v - x₀‖ ^ 2) +
            (lam₂ / 6) * (‖x - x₀‖ ^ 3 - ‖v - x₀‖ ^ 3) := by
          rw [accelObj_apply, accelObj_apply]; linarith only [hxv]
      _ = _ := by rw [hinner]; ring
  have hterm3 := mul_le_mul_of_nonneg_left hb3 (div_nonneg hlam₂ (by norm_num : (0 : ℝ) ≤ 6))
  rw [hb2] at hgap
  linarith only [hgap, hterm3]

/-- **Estimate-sequence quadratic-cubic growth bound (`\label{eq:lower_bound_phi_star}`):**
any global minimizer `v` of `accelObj` with `0 ≤ lam₂` satisfies
`φ(v) + (lam₁ / 2) * ‖x - v‖^2 + (lam₂ / 12) * ‖x - v‖^3 ≤ φ(x)` for all `x`. -/
theorem lower_bound_accelObj (x₀ : EuclideanSpace ℝ (Fin d)) (ℓ₀ : ℝ)
    (ℓ₁ : EuclideanSpace ℝ (Fin d)) {lam₁ lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂)
    {v : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂) Set.univ v)
    (x : EuclideanSpace ℝ (Fin d)) :
    accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ v + (lam₁ / 2) * ‖x - v‖ ^ 2 + (lam₂ / 12) * ‖x - v‖ ^ 3 ≤
      accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ x :=
  lower_bound_accelObj_of_first_order x₀ ℓ₀ ℓ₁ hlam₂
    (accelObj_first_order x₀ ℓ₀ ℓ₁ hmin) x

/-- `accelMinimizer` is a global minimizer of `accelObj` whenever `0 ≤ lam₁`, `0 ≤ lam₂`, and
`0 < lam₁ ∨ 0 < lam₂ ∨ ℓ₁ = 0` (`\label{prop:solution_minimizer}`). -/
theorem isMinOn_accelObj (x₀ : EuclideanSpace ℝ (Fin d)) (ℓ₀ : ℝ)
    (ℓ₁ : EuclideanSpace ℝ (Fin d)) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hpos : 0 < lam₁ ∨ 0 < lam₂ ∨ ℓ₁ = 0) :
    IsMinOn (accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂) Set.univ (accelMinimizer x₀ ℓ₁ lam₁ lam₂) := by
  intro x _
  have hlb := lower_bound_accelObj_of_first_order x₀ ℓ₀ ℓ₁ hlam₂
    (accelMinimizer_first_order x₀ ℓ₁ hlam₁ hlam₂ hpos) x
  have hnn : 0 ≤ (lam₁ / 2) * ‖x - accelMinimizer x₀ ℓ₁ lam₁ lam₂‖ ^ 2 +
      (lam₂ / 12) * ‖x - accelMinimizer x₀ ℓ₁ lam₁ lam₂‖ ^ 3 := by positivity
  change accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ (accelMinimizer x₀ ℓ₁ lam₁ lam₂) ≤
    accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ x
  linarith only [hlb, hnn]

/-- Uniqueness of the minimizer (`\label{prop:solution_minimizer}`): when `0 < lam₁ ∨ 0 < lam₂`,
any global minimizer of `accelObj` equals `accelMinimizer x₀ ℓ₁ lam₁ lam₂`. -/
theorem eq_accelMinimizer_of_isMinOn (x₀ : EuclideanSpace ℝ (Fin d)) (ℓ₀ : ℝ)
    (ℓ₁ : EuclideanSpace ℝ (Fin d)) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hpos : 0 < lam₁ ∨ 0 < lam₂) {v : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂) Set.univ v) :
    v = accelMinimizer x₀ ℓ₁ lam₁ lam₂ := by
  set v_star := accelMinimizer x₀ ℓ₁ lam₁ lam₂
  have hlb := lower_bound_accelObj x₀ ℓ₀ ℓ₁ hlam₂ hmin v_star
  have hle : accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ v_star ≤ accelObj x₀ ℓ₀ ℓ₁ lam₁ lam₂ v :=
    isMinOn_accelObj x₀ ℓ₀ ℓ₁ hlam₁ hlam₂ (hpos.imp_right Or.inl) (Set.mem_univ v)
  have hsum0 : (lam₁ / 2) * ‖v_star - v‖ ^ 2 + (lam₂ / 12) * ‖v_star - v‖ ^ 3 ≤ 0 := by linarith
  by_contra hne
  have hnp : 0 < ‖v_star - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hpos_sum : 0 < (lam₁ / 2) * ‖v_star - v‖ ^ 2 + (lam₂ / 12) * ‖v_star - v‖ ^ 3 := by
    rcases hpos with h1 | h2
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  linarith

end EstimateSequencePolynomial

section AccelSubroutineModel

variable {d N : ℕ}

/-- Regularization shift `γ_M = (κ_D / ‖D‖) * ((3 / 2) * ‖ε‖ + 2 * ‖(I - P) G‖ / M)`
used in the accelerated subroutine (`missingproofs.tex:420`, `accelerated_algorithm_full.tex:27`).
-/
def accelGamma (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ) : ℝ :=
  (condNumber D / ‖D‖) * ((3 / 2) * ‖ε‖ + 2 * ‖(1 - gramProj D) * G‖ / M)

theorem accelGamma_def (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N))
    (M : ℝ) :
    accelGamma D G ε M =
      (condNumber D / ‖D‖) * ((3 / 2) * ‖ε‖ + 2 * ‖(1 - gramProj D) * G‖ / M) := rfl

/-- Division-free form `‖D_†‖ * ((3 / 2) * ‖ε‖ + 2 * ‖(I - P) G‖ / M)` of `accelGamma`. -/
def accelGammaMul (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ) :
    ℝ :=
  ‖pseudoInvLeft D‖ * ((3 / 2) * ‖ε‖ + 2 * ‖(1 - gramProj D) * G‖ / M)

theorem accelGammaMul_def (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N))
    (M : ℝ) :
    accelGammaMul D G ε M =
      ‖pseudoInvLeft D‖ * ((3 / 2) * ‖ε‖ + 2 * ‖(1 - gramProj D) * G‖ / M) := rfl

theorem accelGamma_nonneg (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N))
    {M : ℝ} (hM : 0 ≤ M) : 0 ≤ accelGamma D G ε M := by
  rw [accelGamma_def]
  exact mul_nonneg (div_nonneg (condNumber_nonneg D) (norm_nonneg D)) (by positivity)

theorem accelGammaMul_nonneg (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N))
    {M : ℝ} (hM : 0 ≤ M) : 0 ≤ accelGammaMul D G ε M := by
  rw [accelGammaMul_def]; positivity

/-- When `0 < N` and `Dᵀ * D` is invertible, `accelGamma` equals `accelGammaMul`. -/
theorem accelGamma_eq_accelGammaMul {D G : Matrix (Fin d) (Fin N) ℝ} (hN : 0 < N)
    (hD : IsUnit (Dᵀ * D)) (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ) :
    accelGamma D G ε M = accelGammaMul D G ε M := by
  rw [accelGamma_def, accelGammaMul_def, condNumber_def,
    mul_div_cancel_right₀ _ (l2_opNorm_ne_zero_of_isUnit_transpose_mul_self hN hD)]

/-- Accelerated cubic subroutine Hessian matrix
`H_γ = (Gᵀ D + Dᵀ G) / 2 + (M * γ / 2) • (Dᵀ D)` (`accelerated_algorithm_full.tex:29`). -/
def accelSubroutineMatrix (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N))
    (M : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  subproblemMatrix D G ((M * accelGamma D G ε M) • (Dᵀ * D))

theorem accelSubroutineMatrix_def (D G : Matrix (Fin d) (Fin N) ℝ)
    (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ) :
    accelSubroutineMatrix D G ε M =
      subproblemMatrix D G ((M * accelGamma D G ε M) • (Dᵀ * D)) := rfl

/-- Symmetry of `accelSubroutineMatrix`. -/
theorem isSymm_accelSubroutineMatrix (D G : Matrix (Fin d) (Fin N) ℝ)
    (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ) : (accelSubroutineMatrix D G ε M).IsSymm := by
  rw [accelSubroutineMatrix_def]
  refine isSymm_subproblemMatrix D G ?_
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Cubic subspace subproblem objective minimized in `alg:subroutine_acc:30`
(`accelerated_algorithm_full.tex:30`). -/
def accelSubroutineModel (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) : ℝ :=
  cubicSubspaceModel f D (accelSubroutineMatrix D G ε M) M x α

theorem accelSubroutineModel_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) :
    accelSubroutineModel f D G ε M x α =
      cubicSubspaceModel f D (accelSubroutineMatrix D G ε M) M x α := rfl

/-- Existence of a global minimizer for `accelSubroutineModel` whenever `Dᵀ * D` is invertible
and `0 < M`. -/
theorem exists_isMinOn_accelSubroutineModel {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D G : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D))
    (ε : EuclideanSpace ℝ (Fin N)) {M : ℝ} (hM : 0 < M) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ α : EuclideanSpace ℝ (Fin N), IsMinOn (accelSubroutineModel f D G ε M x) Set.univ α := by
  set φ := accelSubroutineModel f D G ε M x
  set H := accelSubroutineMatrix D G ε M
  set k := ‖pseudoInvLeft D‖
  rcases (norm_nonneg (pseudoInvLeft D)).eq_or_lt with hk0 | hk_pos
  · refine ⟨0, fun β _ ↦ ?_⟩
    have hβ0 : ‖β‖ ≤ 0 := by simpa [← hk0] using norm_le_opNorm_pseudoInvLeft_mul hD β
    have hβ : β = 0 := norm_eq_zero.mp (le_antisymm hβ0 (norm_nonneg β))
    simp [hβ]
  · set a := ‖gradient f x‖
    set b := ((1 : ℝ) / 2) * ‖H‖ * k ^ 2
    set R₀ := max 1 ((6 / M) * (a + b + 1))
    set R := k * R₀
    have hR₀ : 1 ≤ R₀ := le_max_left _ _
    have hR : 0 ≤ R := mul_nonneg hk_pos.le (by positivity)
    have hcoercive : ∀ β : EuclideanSpace ℝ (Fin N), R < ‖β‖ → φ 0 < φ β := fun β hβR ↦ by
      set r := ‖D.toEuclideanLin β‖
      have hr_gt : R₀ < r :=
        lt_of_mul_lt_mul_left (hβR.trans_le (norm_le_opNorm_pseudoInvLeft_mul hD β)) hk_pos.le
      have hr1 : 1 < r := hR₀.trans_lt hr_gt
      have h1 : -(a * r) ≤ ⟪gradient f x, D.toEuclideanLin β⟫_ℝ := by
        linarith [(abs_le.mp (abs_real_inner_le_norm (gradient f x) (D.toEuclideanLin β))).1]
      have h2 : -(b * r ^ 2) ≤ ((1 : ℝ) / 2) * ⟪β, H.toEuclideanLin β⟫_ℝ := by
        have hβ_le : ‖β‖ ≤ k * r := norm_le_opNorm_pseudoInvLeft_mul hD β
        have hH_le : |⟪β, H.toEuclideanLin β⟫_ℝ| ≤ ‖H‖ * k ^ 2 * r ^ 2 := by
          calc |⟪β, H.toEuclideanLin β⟫_ℝ| ≤ ‖β‖ * ‖H.toEuclideanLin β‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ ‖β‖ * (‖H‖ * ‖β‖) :=
                mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le H β) (norm_nonneg β)
            _ = ‖H‖ * ‖β‖ ^ 2 := by ring
            _ ≤ ‖H‖ * (k * r) ^ 2 := by gcongr
            _ = ‖H‖ * k ^ 2 * r ^ 2 := by ring
        dsimp only [b]; linarith only [(abs_le.mp hH_le).1]
      have hφ0 : φ 0 = f x := by simp [φ, accelSubroutineModel_def, cubicSubspaceModel_def]
      have hφβ : f x - a * r - b * r ^ 2 + (M / 6) * r ^ 3 ≤ φ β := by
        dsimp only [φ]
        rw [accelSubroutineModel_def, cubicSubspaceModel_def]
        linarith only [h1, h2]
      have har : a * r ≤ a * r ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hr1] : r ≤ r ^ 2) (norm_nonneg _)
      have hMr : a + b + 1 < (M / 6) * r := by
        have hmul := mul_lt_mul_of_pos_left ((le_max_right 1 _).trans_lt hr_gt)
          (by positivity : 0 < M / 6)
        rwa [← mul_assoc, show (M / 6) * (6 / M) = 1 by field_simp [hM.ne'], one_mul] at hmul
      have hgap : 0 < (M / 6) * r ^ 3 - (a + b) * r ^ 2 := by
        have hpos1 : 0 < (M / 6) * r - (a + b) := by linarith only [hMr]
        have hpos2 : 0 < r ^ 2 := sq_pos_of_pos (by linarith)
        nlinarith
      linarith only [hφ0, hφβ, har, hgap]
    have hD_cont : Continuous (fun β : EuclideanSpace ℝ (Fin N) ↦ D.toEuclideanLin β) :=
      D.toEuclideanLin.continuous_of_finiteDimensional
    have hH_cont : Continuous (fun β : EuclideanSpace ℝ (Fin N) ↦ H.toEuclideanLin β) :=
      H.toEuclideanLin.continuous_of_finiteDimensional
    have hφ_cont : Continuous φ := by
      have heq : φ = fun β ↦ f x + ⟪gradient f x, D.toEuclideanLin β⟫_ℝ +
          ((1 : ℝ) / 2) * ⟪β, H.toEuclideanLin β⟫_ℝ + (M / 6) * ‖D.toEuclideanLin β‖ ^ 3 :=
        funext fun β ↦ by simp [φ, accelSubroutineModel_def, cubicSubspaceModel_def, H]
      rw [heq]
      exact ((continuous_const.add (continuous_const.inner hD_cont)).add
        (continuous_const.mul (continuous_id.inner hH_cont))).add
        (continuous_const.mul (hD_cont.norm.pow 3))
    obtain ⟨α, _, hα_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR⟩ hφ_cont.continuousOn
    refine ⟨α, fun β _ ↦ ?_⟩
    rcases le_or_gt ‖β‖ R with hle | hgt
    · exact hα_min (mem_closedBall_zero_iff.mpr hle)
    · exact ((hα_min (Metric.mem_closedBall_self hR)).trans_lt (hcoercive β hgt)).le

/-- First-order optimality condition for `accelSubroutineModel`. -/
theorem accelSubroutineModel_first_order {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D G : Matrix (Fin d) (Fin N) ℝ} {ε : EuclideanSpace ℝ (Fin N)} {M : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hmin : IsMinOn (accelSubroutineModel f D G ε M x) Set.univ α) :
    Dᵀ.toEuclideanLin (gradient f x) + (accelSubroutineMatrix D G ε M).toEuclideanLin α +
      ((M / 2) * ‖D.toEuclideanLin α‖) • ((Dᵀ * D).toEuclideanLin α) = 0 :=
  cubicSubspaceModel_first_order (isSymm_accelSubroutineMatrix D G ε M)
    fun β hβ ↦ by simpa only [accelSubroutineModel_def, cubicSubspaceModel_def] using hmin hβ

end AccelSubroutineModel

section AccelSubroutineConditionAndTermination

variable {d N : ℕ}

private lemma accel_subproblem_residual_le {L M : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (hM : 0 < M) (hLM : 2 * L ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hmin : IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
      (errorVector y z x) M x) Set.univ α) :
    let D := dirMatrix y z
    let G := gradDiffMatrix f y z
    let ε := errorVector y z x
    let γ := accelGamma D G ε M
    let u := D.toEuclideanLin α
    ‖(M * (γ + ‖u‖) / 2) • u + gradient f (x + u)‖ ≤
      (L / 2) * ‖u‖ ^ 2 + (M * γ / 2) * ‖u‖ := by
  intro D G ε γ u
  set Γ : Matrix (Fin N) (Fin N) ℝ := (M * γ) • (Dᵀ * D)
  have hfo := accelSubroutineModel_first_order hmin
  rw [accelSubroutineMatrix_def] at hfo
  have hopt := cor_bound_depend_gamma_cancel hf hD Γ hP hfo
  dsimp only at hopt
  have hΓ_proj : (pseudoInvLeft D)ᵀ * Γ * pseudoInvLeft D = (M * γ) • gramProj D := by
    have hL_eq : (pseudoInvLeft D)ᵀ * Dᵀ = gramProj D := by
      rw [← Matrix.transpose_mul, ← gramProj_eq_mul_pseudoInvLeft, (isSymm_gramProj D).eq]
    calc (pseudoInvLeft D)ᵀ * ((M * γ) • (Dᵀ * D)) * pseudoInvLeft D
        = (M * γ) • (((pseudoInvLeft D)ᵀ * Dᵀ) * (D * pseudoInvLeft D)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (M * γ) • (gramProj D * gramProj D) := by rw [hL_eq, ← gramProj_eq_mul_pseudoInvLeft]
      _ = (M * γ) • gramProj D := by rw [gramProj_mul_self hD]
  have hLHS :
      (((1 : ℝ) / 2) • ((pseudoInvLeft D)ᵀ * Γ * pseudoInvLeft D) +
          (M * ‖u‖ / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin u =
        (M * (γ + ‖u‖) / 2) • u := by
    rw [hΓ_proj, map_add, map_smul, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      toEuclideanLin_gramProj_dirMatrix hD α, toEuclideanLin_one_apply, smul_smul]
    change ((1 / 2) * (M * γ)) • u + (M * ‖u‖ / 2) • u = (M * (γ + ‖u‖) / 2) • u
    rw [← add_smul]; congr 1; ring
  rw [hLHS] at hopt
  have hproj := norm_one_sub_gramProj_hessian_dirMatrix_le hf hD x α
  have hMγ : (M * γ) / 2 =
      (3 * M / 4) * ‖pseudoInvLeft D‖ * ‖ε‖ + ‖(1 - gramProj D) * G‖ * ‖pseudoInvLeft D‖ := by
    dsimp only [γ]; rw [accelGamma_eq_accelGammaMul hN hD ε M, accelGammaMul_def]
    field_simp [hM.ne']; ring
  have ht2 : L * ‖pseudoInvLeft D‖ * ‖ε‖ ≤ (3 * M / 4) * ‖pseudoInvLeft D‖ * ‖ε‖ := by
    have hL34 : L ≤ 3 * M / 4 := by linarith
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hL34 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hmul : ‖u‖ * (L * ‖pseudoInvLeft D‖ * ‖ε‖ + ‖(1 - gramProj D) * G‖ * ‖pseudoInvLeft D‖) ≤
      (M * γ / 2) * ‖u‖ := by
    rw [hMγ, mul_comm _ ‖u‖]
    gcongr
  linarith only [hopt, hproj, hmul]

/-- **Subroutine descent condition (`\label{prop:condition_M}`, division-free form):**
under `2 * L ≤ M`, a minimizer `α` of `accelSubroutineModel` satisfies
`‖∇f(x_+)‖^2 ≤ M * (γ + ‖D α‖) * (-⟪∇f(x_+), D α⟫)` for `x_+ = x + D α`. -/
theorem accel_condition_M_mul {L M : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (hM : 0 < M) (hLM : 2 * L ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hmin : IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
      (errorVector y z x) M x) Set.univ α) :
    let D := dirMatrix y z
    let G := gradDiffMatrix f y z
    let ε := errorVector y z x
    let γ := accelGamma D G ε M
    let x_plus := x + D.toEuclideanLin α
    ‖gradient f x_plus‖ ^ 2 ≤
      M * (γ + ‖D.toEuclideanLin α‖) * (-⟪gradient f x_plus, D.toEuclideanLin α⟫_ℝ) := by
  intro D G ε γ x_plus
  set u := D.toEuclideanLin α
  set gPlus := gradient f x_plus
  have hres := accel_subproblem_residual_le hf hN hD hM hLM hP hmin
  set c : ℝ := M * (γ + ‖u‖) / 2
  have hc_nn : 0 ≤ c := mul_nonneg (mul_nonneg hM.le (add_nonneg
    (accelGamma_nonneg D G ε hM.le) (norm_nonneg u))) (by norm_num)
  have hrhs : (L / 2) * ‖u‖ ^ 2 + (M * γ / 2) * ‖u‖ ≤ c * ‖u‖ := by
    have ht1 : (L / 2) * ‖u‖ ^ 2 ≤ (M / 2) * ‖u‖ ^ 2 := by gcongr; linarith
    have hceq : c * ‖u‖ = (M / 2) * ‖u‖ ^ 2 + (M * γ / 2) * ‖u‖ := by dsimp only [c]; ring
    linarith only [ht1, hceq]
  have hsq : ‖c • u + gPlus‖ ^ 2 ≤ (c * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hres.trans hrhs) 2
  have hexp : ‖c • u + gPlus‖ ^ 2 = c ^ 2 * ‖u‖ ^ 2 + 2 * c * ⟪gPlus, u⟫_ℝ + ‖gPlus‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hc_nn, real_inner_smul_left,
      real_inner_comm u gPlus]; ring
  rw [hexp, mul_pow] at hsq
  have hgoal : ‖gPlus‖ ^ 2 ≤ 2 * c * (-⟪gPlus, u⟫_ℝ) := by linarith only [hsq]
  simpa [c, show 2 * (M * (γ + ‖u‖) / 2) = M * (γ + ‖u‖) by ring] using hgoal

/-- **Subroutine descent condition (`\label{prop:condition_M}`, divided form):**
repairing the `missingproofs.tex:424` typo `f(x_+)` / `∇f(x)` to `∇f(x_+)` per
`accelerated_algorithm_full.tex:35`. -/
theorem accel_condition_M {L M : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (hM : 0 < M) (hLM : 2 * L ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hmin : IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
      (errorVector y z x) M x) Set.univ α)
    (hpos : 0 < accelGamma (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M +
      ‖(dirMatrix y z).toEuclideanLin α‖) :
    let D := dirMatrix y z
    let G := gradDiffMatrix f y z
    let ε := errorVector y z x
    let γ := accelGamma D G ε M
    let x_plus := x + D.toEuclideanLin α
    ‖gradient f x_plus‖ ^ 2 / (M * (γ + ‖D.toEuclideanLin α‖)) ≤
      -⟪gradient f x_plus, D.toEuclideanLin α⟫_ℝ :=
  (div_le_iff₀ (mul_pos hM hpos)).mpr
    ((accel_condition_M_mul hf hN hD hM hLM hP hmin).trans_eq (mul_comm _ _))

private lemma four_term_amgm_inv_cube {c₁ c₂ r : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) (hr : 0 < r) :
    4 * c₂ ^ ((1 : ℝ) / 4) * (c₁ / 3) ^ ((3 : ℝ) / 4) ≤ c₁ / r + c₂ * r ^ 3 := by
  set a := c₁ / (3 * r); set b := c₂ * r ^ 3
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hpoly : 256 * a ^ 3 * b ≤ (3 * a + b) ^ 4 := by
    have hnn : 0 ≤ (b - a) ^ 2 * (b ^ 2 + 14 * a * b + 81 * a ^ 2) := by positivity
    linarith only [hnn]
  have hsum : 3 * a + b = c₁ / r + c₂ * r ^ 3 := by dsimp only [a, b]; field_simp
  have hpowL : (4 * c₂ ^ ((1 : ℝ) / 4) * (c₁ / 3) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 256 * a ^ 3 * b := by
    have hc2_eq : (c₂ ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = c₂ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc₂.le]; norm_num
    have hc1_eq : ((c₁ / 3) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = (c₁ / 3) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ c₁ / 3),
        show ((3 : ℝ) / 4) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    calc (4 * c₂ ^ ((1 : ℝ) / 4) * (c₁ / 3) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ)
        = (4 : ℝ) ^ 4 * (c₂ ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) *
            ((c₁ / 3) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by ring
      _ = 256 * c₂ * (c₁ / 3) ^ 3 := by rw [hc2_eq, hc1_eq]; norm_num
      _ = 256 * a ^ 3 * b := by dsimp only [a, b]; field_simp [hr.ne']
  rw [← hsum]
  exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) (hpowL ▸ hpoly)

/-- **Large-step cubic descent condition (`\label{prop:cond_large_step}`):**
under `2 * L ≤ M` and `γ ≤ (√3 - 1) * ‖D α‖ / 4`,
`(2 / 3^(3/4)) * (‖∇f(x_+)‖^(3/2) / √M) ≤ -⟪∇f(x_+), D α⟫`. -/
theorem accel_cond_large_step {L M : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (hM : 0 < M) (hLM : 2 * L ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hmin : IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
      (errorVector y z x) M x) Set.univ α)
    (hstep : accelGamma (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M ≤
      (Real.sqrt 3 - 1) * ‖(dirMatrix y z).toEuclideanLin α‖ / 4) :
    let D := dirMatrix y z
    let x_plus := x + D.toEuclideanLin α
    (2 / (3 : ℝ) ^ ((3 : ℝ) / 4)) * (‖gradient f x_plus‖ ^ ((3 : ℝ) / 2) / Real.sqrt M) ≤
      -⟪gradient f x_plus, D.toEuclideanLin α⟫_ℝ := by
  intro D x_plus
  set G := gradDiffMatrix f y z; set ε := errorVector y z x
  set γ := accelGamma D G ε M; set u := D.toEuclideanLin α; set gPlus := gradient f x_plus
  have hres := accel_subproblem_residual_le hf hN hD hM hLM hP hmin
  have hsplit : (M * ‖u‖ / 2) • u + gPlus =
      ((M * (γ + ‖u‖) / 2) • u + gPlus) - (M * γ / 2) • u := by
    rw [← sub_add_eq_add_sub, ← sub_smul]; congr 2; ring
  have htri : ‖(M * ‖u‖ / 2) • u + gPlus‖ ≤
      ‖(M * (γ + ‖u‖) / 2) • u + gPlus‖ + (M * γ / 2) * ‖u‖ := by
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by have := accelGamma_nonneg D G ε hM.le; positivity)]
  have hnorm_le : ‖(M * ‖u‖ / 2) • u + gPlus‖ ≤ (Real.sqrt 3 * M * ‖u‖ ^ 2) / 4 := by
    have ht1 : (L / 2) * ‖u‖ ^ 2 ≤ (M / 4) * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hsqrt : M * (‖u‖ / 4 + γ) * ‖u‖ ≤ (Real.sqrt 3 * M * ‖u‖ ^ 2) / 4 := by
      have h1 : ‖u‖ / 4 + γ ≤ Real.sqrt 3 * ‖u‖ / 4 := by linarith only [hstep]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hM.le)
        (norm_nonneg u)]
    have halg : (M / 4) * ‖u‖ ^ 2 + (M * γ / 2) * ‖u‖ + (M * γ / 2) * ‖u‖ =
        M * (‖u‖ / 4 + γ) * ‖u‖ := by ring
    linarith only [htri, hres, ht1, halg, hsqrt]
  rcases (norm_nonneg u).eq_or_lt with hu0 | hu_pos
  · have hu_vec : u = 0 := norm_eq_zero.mp hu0.symm
    have hg_eq : gPlus = 0 :=
      norm_eq_zero.mp (le_antisymm (by simpa [hu_vec] using hnorm_le) (norm_nonneg _))
    simp [gPlus, hg_eq, hu_vec]
  · have hsq : ‖(M * ‖u‖ / 2) • u + gPlus‖ ^ 2 ≤ ((Real.sqrt 3 * M * ‖u‖ ^ 2) / 4) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hexp : ‖(M * ‖u‖ / 2) • u + gPlus‖ ^ 2 =
        (M ^ 2 * ‖u‖ ^ 4) / 4 + M * ‖u‖ * ⟪gPlus, u⟫_ℝ + ‖gPlus‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
        real_inner_smul_left, real_inner_comm u gPlus]; ring
    have hrhs_sq : ((Real.sqrt 3 * M * ‖u‖ ^ 2) / 4) ^ 2 = (3 * M ^ 2 * ‖u‖ ^ 4) / 16 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hexp, hrhs_sq] at hsq
    have hinv : ‖gPlus‖ ^ 2 / (M * ‖u‖) + (M / 16) * ‖u‖ ^ 3 ≤ -⟪gPlus, u⟫_ℝ := by
      rw [div_add' _ _ _ (mul_pos hM hu_pos).ne', div_le_iff₀ (mul_pos hM hu_pos)]
      linarith only [hsq]
    have hamgm := four_term_amgm_inv_cube (c₁ := ‖gPlus‖ ^ 2 / M) (c₂ := M / 16)
      (by positivity) (by positivity) hu_pos
    have hcoeff : (2 / (3 : ℝ) ^ ((3 : ℝ) / 4)) * (‖gPlus‖ ^ ((3 : ℝ) / 2) / Real.sqrt M) =
        4 * (M / 16) ^ ((1 : ℝ) / 4) * ((‖gPlus‖ ^ 2 / M) / 3) ^ ((3 : ℝ) / 4) := by
      refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp ?_
      have h34 : ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 27 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hg4 : (‖gPlus‖ ^ ((3 : ℝ) / 2)) ^ (4 : ℕ) = ‖gPlus‖ ^ 6 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
          show ((3 : ℝ) / 2) * (4 : ℕ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
      have hs4 : (Real.sqrt M) ^ (4 : ℕ) = M ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hM.le]
      have hM4 : ((M / 16) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = M / 16 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hB3 : (((‖gPlus‖ ^ 2 / M) / 3) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) =
          ((‖gPlus‖ ^ 2 / M) / 3) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((3 : ℝ) / 4) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      rw [mul_pow, div_pow, div_pow, mul_pow, mul_pow, h34, hg4, hs4, hM4, hB3]
      field_simp [hM.ne']; ring
    conv_rhs at hamgm => rw [div_div]
    linarith only [hcoeff, hamgm, hinv]

/-- Exit flag returned by `alg:subroutine_acc` (`accelerated_algorithm_full.tex:32-37`). -/
inductive AccelExitFlag : Type
  | largeStep : AccelExitFlag
  | smallStep : AccelExitFlag
  deriving DecidableEq, Repr

/-- Large-step acceptance condition (`accelerated_algorithm_full.tex:32`). -/
def IsAccelLargeStep (f : EuclideanSpace ℝ (Fin d) → ℝ) (D : Matrix (Fin d) (Fin N) ℝ)
    (M : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) : Prop :=
  let x_plus := x + D.toEuclideanLin α
  0 < M ∧
    (2 / (3 : ℝ) ^ ((3 : ℝ) / 4)) * (‖gradient f x_plus‖ ^ ((3 : ℝ) / 2) / Real.sqrt M) ≤
      -⟪gradient f x_plus, D.toEuclideanLin α⟫_ℝ

theorem isAccelLargeStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (D : Matrix (Fin d) (Fin N) ℝ)
    (M : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) :
    IsAccelLargeStep f D M x α =
      (0 < M ∧
        (2 / (3 : ℝ) ^ ((3 : ℝ) / 4)) *
            (‖gradient f (x + D.toEuclideanLin α)‖ ^ ((3 : ℝ) / 2) / Real.sqrt M) ≤
          -⟪gradient f (x + D.toEuclideanLin α), D.toEuclideanLin α⟫_ℝ) := rfl

@[simp, grind =]
theorem isAccelLargeStep_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {D : Matrix (Fin d) (Fin N) ℝ}
    {M : ℝ} {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)} :
    IsAccelLargeStep f D M x α ↔
      0 < M ∧
        (2 / (3 : ℝ) ^ ((3 : ℝ) / 4)) *
            (‖gradient f (x + D.toEuclideanLin α)‖ ^ ((3 : ℝ) / 2) / Real.sqrt M) ≤
          -⟪gradient f (x + D.toEuclideanLin α), D.toEuclideanLin α⟫_ℝ := Iff.rfl

/-- Repaired small-step acceptance condition (`\label{prop:termination_algo}`,
`missingproofs.tex:531`): uses `‖D α‖ ≤ 4 * γ / (√3 - 1)` (correcting the misprinted
`(\sqrt{3} - 1) γ` in `alg:subroutine_acc:35`) and division-free gradient decrease. -/
def IsAccelSmallStep (f : EuclideanSpace ℝ (Fin d) → ℝ) (D G : Matrix (Fin d) (Fin N) ℝ)
    (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) : Prop :=
  let x_plus := x + D.toEuclideanLin α
  let γ := accelGamma D G ε M
  0 < M ∧
    ‖gradient f x_plus‖ ^ 2 ≤
      M * (γ + ‖D.toEuclideanLin α‖) * (-⟪gradient f x_plus, D.toEuclideanLin α⟫_ℝ) ∧
    ‖D.toEuclideanLin α‖ ≤ 4 * γ / (Real.sqrt 3 - 1)

theorem isAccelSmallStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (D G : Matrix (Fin d) (Fin N) ℝ)
    (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) :
    IsAccelSmallStep f D G ε M x α =
      (0 < M ∧
        ‖gradient f (x + D.toEuclideanLin α)‖ ^ 2 ≤
          M * (accelGamma D G ε M + ‖D.toEuclideanLin α‖) *
            (-⟪gradient f (x + D.toEuclideanLin α), D.toEuclideanLin α⟫_ℝ) ∧
        ‖D.toEuclideanLin α‖ ≤ 4 * accelGamma D G ε M / (Real.sqrt 3 - 1)) := rfl

@[simp, grind =]
theorem isAccelSmallStep_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D G : Matrix (Fin d) (Fin N) ℝ} {ε : EuclideanSpace ℝ (Fin N)} {M : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)} :
    IsAccelSmallStep f D G ε M x α ↔
      0 < M ∧
        ‖gradient f (x + D.toEuclideanLin α)‖ ^ 2 ≤
          M * (accelGamma D G ε M + ‖D.toEuclideanLin α‖) *
            (-⟪gradient f (x + D.toEuclideanLin α), D.toEuclideanLin α⟫_ℝ) ∧
        ‖D.toEuclideanLin α‖ ≤ 4 * accelGamma D G ε M / (Real.sqrt 3 - 1) := Iff.rfl

/-- Equivalence between `IsAccelSmallStep` and the divided inequality when `0 < γ + ‖D α‖`. -/
theorem isAccelSmallStep_iff_div {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D G : Matrix (Fin d) (Fin N) ℝ} {ε : EuclideanSpace ℝ (Fin N)} {M : ℝ} (hM : 0 < M)
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hpos : 0 < accelGamma D G ε M + ‖D.toEuclideanLin α‖) :
    IsAccelSmallStep f D G ε M x α ↔
      ‖gradient f (x + D.toEuclideanLin α)‖ ^ 2 /
          (M * (accelGamma D G ε M + ‖D.toEuclideanLin α‖)) ≤
        -⟪gradient f (x + D.toEuclideanLin α), D.toEuclideanLin α⟫_ℝ ∧
      ‖D.toEuclideanLin α‖ ≤ 4 * accelGamma D G ε M / (Real.sqrt 3 - 1) := by
  rw [isAccelSmallStep_iff, and_iff_right hM, div_le_iff₀ (mul_pos hM hpos),
    mul_comm (-⟪gradient f (x + D.toEuclideanLin α), D.toEuclideanLin α⟫_ℝ)]

/-- Acceptance predicate dispatched by `AccelExitFlag`. -/
def AccelExitFlag.Accepts (flag : AccelExitFlag) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) : Prop :=
  match flag with
  | .largeStep => IsAccelLargeStep f D M x α
  | .smallStep => IsAccelSmallStep f D G ε M x α

@[simp, grind =]
theorem AccelExitFlag.accepts_largeStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) :
    AccelExitFlag.largeStep.Accepts f D G ε M x α ↔ IsAccelLargeStep f D M x α := Iff.rfl

@[simp, grind =]
theorem AccelExitFlag.accepts_smallStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) :
    AccelExitFlag.smallStep.Accepts f D G ε M x α ↔ IsAccelSmallStep f D G ε M x α := Iff.rfl

private lemma sqrt_three_sub_one_pos : 0 < Real.sqrt 3 - 1 := by
  have h : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

/-- Once `2 * L ≤ M` (with `0 < M`, `0 < N`, `IsUnit (Dᵀ * D)`, `ReqProjectorGrad`), every
minimizer step of `accelSubroutineModel` satisfies `IsAccelLargeStep ∨ IsAccelSmallStep`. -/
theorem isAccelLargeStep_or_isAccelSmallStep_of_two_mul_le {L M : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    {y z : Fin N → EuclideanSpace ℝ (Fin d)} (hN : 0 < N)
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (hM : 0 < M) (hLM : 2 * L ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} {α : EuclideanSpace ℝ (Fin N)}
    (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hmin : IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
      (errorVector y z x) M x) Set.univ α) :
    IsAccelLargeStep f (dirMatrix y z) M x α ∨
      IsAccelSmallStep f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x α := by
  set D := dirMatrix y z; set G := gradDiffMatrix f y z; set ε := errorVector y z x
  rcases le_total (accelGamma D G ε M) ((Real.sqrt 3 - 1) * ‖D.toEuclideanLin α‖ / 4)
      with hle | hge
  · exact Or.inl (isAccelLargeStep_iff.mpr ⟨hM, accel_cond_large_step hf hN hD hM hLM hP hmin hle⟩)
  · refine Or.inr (isAccelSmallStep_iff.mpr ⟨hM, accel_condition_M_mul hf hN hD hM hLM hP hmin, ?_⟩)
    exact (le_div_iff₀ sqrt_three_sub_one_pos).mpr (by linarith only [hge])

/-- **Termination and smoothness bound (`\label{prop:termination_algo}`):**
given any sequence `α k` of minimizers at doubling parameters `(2 : ℝ) ^ k * M₀` (`0 < M₀`),
backtracking terminates at the least accepted step `k` with `M_out < max (2 * M₀) (4 * L)`,
and `M_out < 4 * L` whenever `M₀ ≤ 2 * L` and `0 < L`. If it exits with `.smallStep`, then
`‖D α‖ ≤ 4 * γ_M / (√3 - 1)`. -/
theorem accelSubroutine_termination {L M₀ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z))
    {x : EuclideanSpace ℝ (Fin d)} (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hM₀ : 0 < M₀) (α : ℕ → EuclideanSpace ℝ (Fin N))
    (hmin : ∀ k : ℕ, IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
      (errorVector y z x) ((2 : ℝ) ^ k * M₀) x) Set.univ (α k)) :
    ∃ (k : ℕ) (flag : AccelExitFlag),
      let D := dirMatrix y z
      let G := gradDiffMatrix f y z
      let ε := errorVector y z x
      let M_out := (2 : ℝ) ^ k * M₀
      0 < M_out ∧
      flag.Accepts f D G ε M_out x (α k) ∧
      (∀ j < k, ¬ IsAccelLargeStep f D ((2 : ℝ) ^ j * M₀) x (α j) ∧
        ¬ IsAccelSmallStep f D G ε ((2 : ℝ) ^ j * M₀) x (α j)) ∧
      M_out < max (2 * M₀) (4 * L) ∧
      (M₀ ≤ 2 * L → 0 < L → M_out < 4 * L) ∧
      (flag = .smallStep →
        ‖D.toEuclideanLin (α k)‖ ≤ 4 * accelGamma D G ε M_out / (Real.sqrt 3 - 1)) := by
  classical
  set D := dirMatrix y z; set G := gradDiffMatrix f y z; set ε := errorVector y z x
  let P : ℕ → Prop := fun j ↦
    IsAccelLargeStep f D ((2 : ℝ) ^ j * M₀) x (α j) ∨
      IsAccelSmallStep f D G ε ((2 : ℝ) ^ j * M₀) x (α j)
  have hstep_ok : ∀ j : ℕ, 2 * L ≤ (2 : ℝ) ^ j * M₀ → P j := fun j hj ↦
    isAccelLargeStep_or_isAccelSmallStep_of_two_mul_le hf hN hD (by positivity) hj hP (hmin j)
  have hex : ∃ j : ℕ, P j := by
    let m : ℕ := Nat.ceil (2 * L / M₀)
    have hm_lt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have hpow : 2 * L ≤ (2 : ℝ) ^ m * M₀ := by
      have := mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans hm_lt.le) hM₀.le
      rwa [div_mul_cancel₀ _ hM₀.ne'] at this
    exact ⟨m, hstep_ok m hpow⟩
  set k : ℕ := Nat.find hex with hk_eq
  have hk_spec : P k := Nat.find_spec hex
  have hk_min : ∀ j < k, ¬ IsAccelLargeStep f D ((2 : ℝ) ^ j * M₀) x (α j) ∧
      ¬ IsAccelSmallStep f D G ε ((2 : ℝ) ^ j * M₀) x (α j) := fun j hj ↦
    not_or.mp (Nat.find_min hex (hk_eq ▸ hj))
  have hbounds : (2 : ℝ) ^ k * M₀ < max (2 * M₀) (4 * L) ∧
      (M₀ ≤ 2 * L → 0 < L → (2 : ℝ) ^ k * M₀ < 4 * L) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0, pow_zero, one_mul]
      exact ⟨lt_max_of_lt_left (by linarith), fun h1 h2 ↦ by linarith⟩
    · have hprev := Nat.find_min hex (hk_eq ▸ Nat.sub_lt hk_pos Nat.zero_lt_one)
      have hk'_lt : (2 : ℝ) ^ (k - 1) * M₀ < 2 * L :=
        lt_of_not_ge fun hge ↦ hprev (hstep_ok (k - 1) hge)
      have hk_4L : (2 : ℝ) ^ k * M₀ < 4 * L := by
        have hk_eq1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
        conv_lhs => rw [hk_eq1, pow_succ', mul_assoc]
        linarith only [hk'_lt]
      exact ⟨lt_max_of_lt_right hk_4L, fun _ _ ↦ hk_4L⟩
  rcases hk_spec with hlarge | hsmall
  · refine ⟨k, .largeStep, by positivity, ?_, hk_min, hbounds.1, hbounds.2, fun h ↦ ?_⟩
    · simpa only [AccelExitFlag.accepts_largeStep] using hlarge
    · cases h
  · refine ⟨k, .smallStep, by positivity, ?_, hk_min, hbounds.1, hbounds.2, fun _ ↦ ?_⟩
    · simpa only [AccelExitFlag.accepts_smallStep] using hsmall
    · exact ((isAccelSmallStep_iff).mp hsmall).2.2

/-- Non-vacuous existence form of `accelSubroutine_termination`: constructs a sequence of global
minimizers at every doubling step via `exists_isMinOn_accelSubroutineModel`. -/
theorem exists_accelSubroutine_termination {L M₀ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z))
    {x : EuclideanSpace ℝ (Fin d)} (hP : ReqProjectorGrad f (dirMatrix y z) x)
    (hM₀ : 0 < M₀) :
    ∃ (k : ℕ) (flag : AccelExitFlag) (α_out : EuclideanSpace ℝ (Fin N)),
      let D := dirMatrix y z
      let G := gradDiffMatrix f y z
      let ε := errorVector y z x
      let M_out := (2 : ℝ) ^ k * M₀
      0 < M_out ∧
      IsMinOn (accelSubroutineModel f D G ε M_out x) Set.univ α_out ∧
      flag.Accepts f D G ε M_out x α_out ∧
      M_out < max (2 * M₀) (4 * L) ∧
      (M₀ ≤ 2 * L → 0 < L → M_out < 4 * L) ∧
      (flag = .smallStep →
        ‖D.toEuclideanLin α_out‖ ≤ 4 * accelGamma D G ε M_out / (Real.sqrt 3 - 1)) := by
  have hex : ∀ k : ℕ, ∃ αk : EuclideanSpace ℝ (Fin N),
      IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
        (errorVector y z x) ((2 : ℝ) ^ k * M₀) x) Set.univ αk := fun k ↦
    exists_isMinOn_accelSubroutineModel hD (errorVector y z x) (by positivity) x
  choose α hmin using hex
  obtain ⟨k, flag, hM, hacc, _, hlt, h4L, hsmall⟩ :=
    accelSubroutine_termination hf hN hD hP hM₀ α hmin
  exact ⟨k, flag, α k, hM, hmin k, hacc, hlt, h4L, hsmall⟩

end AccelSubroutineConditionAndTermination

end Papers.arxiv_2305_19179
