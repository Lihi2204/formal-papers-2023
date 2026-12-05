module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Burgarth, Paolo Facchi, Robin
   Hillier, Marilena Ligabò, "Taming the Rotating Wave Approximation", arXiv:2301.02269 (v1),
   https://arxiv.org/abs/2301.02269v1, DOI: https://doi.org/10.22331/q-2024-02-21-1262. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02269.UpperLowerBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Fock-State RWA Error Bounds, Optimal Time, and `1 / 6` Operator-Norm Lower Bound

Formalizes the interaction-picture trigonometric form of `H₁(t)`, Section 2.3 (Fock-state error
upper/lower bounds, optimal time `t_*`, exact evaluation `fockLowerAtOpt`, simplified asymptotic
bounds, and two-sided error sandwich), and the main-text `1 / 6` operator-norm lower bound (`lb`)
of Burgarth–Facchi–Hillier–Ligabò (`arXiv:2301.02269v1`), under standard Lean axioms.

## Main declarations

- **Interaction-picture trigonometric identity**:
  - `Papers.arxiv_2301_02269.H1Core_eq_trig`
- **Fock-state upper and lower bounds (Section 2.3)**:
  - `Papers.arxiv_2301_02269.fock_upper_bound`,
    `Papers.arxiv_2301_02269.fock_upper_bound_evol`,
    `Papers.arxiv_2301_02269.fock_lower_bound`,
    `Papers.arxiv_2301_02269.fock_lower_bound_evol`
- **Optimal time `t_*` & exact evaluation**:
  - `Papers.arxiv_2301_02269.fockOptTime`, `Papers.arxiv_2301_02269.fockOptTime_def`,
    `Papers.arxiv_2301_02269.fockLowerAtOpt`, `Papers.arxiv_2301_02269.fockLowerAtOpt_def`,
    `Papers.arxiv_2301_02269.fockOptTime_mem_Icc`,
    `Papers.arxiv_2301_02269.fockLowerExpr_le_at_opt`,
    `Papers.arxiv_2301_02269.fockLowerExpr_at_opt_eq`,
    `Papers.arxiv_2301_02269.fockLowerAtOpt_eq_div_add`,
    `Papers.arxiv_2301_02269.fock_lower_bound_at_opt`,
    `Papers.arxiv_2301_02269.fock_lower_bound_evol_at_opt`
- **Simplified Fock bounds & two-sided error sandwich**:
  - `Papers.arxiv_2301_02269.fockLowerAtOpt_ge_simplified`,
    `Papers.arxiv_2301_02269.fock_lower_bound_simplified_at_opt`,
    `Papers.arxiv_2301_02269.fock_lower_bound_simplified`,
    `Papers.arxiv_2301_02269.fock_linear_upper_bound`,
    `Papers.arxiv_2301_02269.fock_linear_upper_bound_iSup`,
    `Papers.arxiv_2301_02269.fock_error_sandwich`,
    `Papers.arxiv_2301_02269.fock_error_sandwich_U2_sub_U1`
- **Operator-norm `1 / 6` lower bound**:
  - `Papers.arxiv_2301_02269.opNorm_rwa_sub_sup_ge_one_sixth`,
    `Papers.arxiv_2301_02269.exists_time_opNorm_evolH_sub_evolHRWA_ge_one_sixth`

## Source correspondence

Formalizes `RWA_22_12_31_arXiv7.tex` (`arXiv:2301.02269v1`):
- Main text, Eq. `lb` (`lines 308–310`) and Eq. `lowerbound2` (`lines 318–322`): short-time
  operator-norm lower bound `‖e^{-itH} - e^{-itH_RWA}‖ ≥ 1 / 6` and Fock-state error sandwich.
- Appendix, Section 1.1 (`line 394`): trigonometric expansion of `H₁(t)`.
- Appendix, Section 2.3 (`lines 715–748`, Eqs. `lowerbound`, `time`, `loweratto`, `lowerbound1`,
  `lowerbound4`): Fock-state bounds, optimal time `t_*`, and `n → ∞` limit.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02269

open Filter MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace TensorProduct Topology

/-! ### 1. Interaction-Picture Trigonometric Form of `H₁(t)` -/

/-- Interaction-picture trigonometric form of `H₁(t)` on `SpinBosonCore`
(`RWA_22_12_31_arXiv7.tex:394`). -/
theorem H1Core_eq_trig (lam ω Ω t : ℝ) :
    H1Core lam ω Ω t =
      (((Ω - ω) / 2 : ℝ) : ℂ) • coreTensorOp sigmaZ (.id ℂ _) +
        (lam : ℂ) • coreTensorOp
          ((Real.cos (t * ω) : ℂ) • sigmaX - (Real.sin (t * ω) : ℂ) • sigmaY)
          (Complex.exp (-(Complex.I * (t : ℂ) * (ω : ℂ))) • annihilCLM +
            Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) • createCLM) := by
  set θ : ℝ := t * ω
  set E : ℂ := Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))
  set Em : ℂ := Complex.exp (-(Complex.I * (t : ℂ) * (ω : ℂ)))
  have hE : E = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    dsimp only [E, θ]
    rw [show Complex.I * (t : ℂ) * (ω : ℂ) = ((t * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hEm : Em = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    dsimp only [Em, θ]
    rw [show -(Complex.I * (t : ℂ) * (ω : ℂ)) = ((-(t * ω) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have h2E : Complex.exp (2 * Complex.I * (t : ℂ) * (ω : ℂ)) = E * E := by
    dsimp only [E]; rw [← Complex.exp_add]; congr 1; ring
  have h2Em : Complex.exp (-(2 * Complex.I * (t : ℂ) * (ω : ℂ))) = Em * Em := by
    dsimp only [Em]; rw [← Complex.exp_add]; congr 1; ring
  have hEEm : E * Em = 1 := by
    dsimp only [E, Em]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hEmE : Em * E = 1 := by
    dsimp only [E, Em]; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hspin : (Real.cos θ : ℂ) • sigmaX - (Real.sin θ : ℂ) • sigmaY =
      Em • sigmaMinus + E • sigmaPlus := by
    apply clm_fin2_ext
    · simp only [sub_apply, add_apply, smul_apply, sigmaX_e₁, sigmaY_e₁, sigmaMinus_e₁,
        sigmaPlus_e₁, smul_zero, add_zero, hEm, smul_smul]
      module
    · simp only [sub_apply, add_apply, smul_apply, sigmaX_e₂, sigmaY_e₂, sigmaMinus_e₂,
        sigmaPlus_e₂, smul_zero, zero_add, smul_neg, sub_neg_eq_add, hE, smul_smul]
      module
  rw [hspin]
  apply TensorProduct.ext'; intro v ψ
  rw [euclidean_fin2_decomp v, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul']
  simp only [LinearMap.add_apply, LinearMap.smul_apply, H1Core_tmul, coreTensorOp_tmul,
    ContinuousLinearMap.id_apply, add_apply, smul_apply, sigmaZ_e₁, sigmaZ_e₂,
    sigmaPlus_e₁, sigmaPlus_e₂, sigmaMinus_e₁, sigmaMinus_e₂, TensorProduct.zero_tmul,
    TensorProduct.tmul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    smul_zero, zero_add, add_zero, map_add, map_smul, smul_add, smul_smul]
  rw [h2E, h2Em, show E * (v.ofLp 0 * Em) = (E * Em) * v.ofLp 0 by ring, hEEm,
    show Em * (v.ofLp 1 * E) = (Em * E) * v.ofLp 1 by ring, hEmE]
  simp only [← TensorProduct.smul_tmul']
  module

/-! ### 2. Section 2.3 Fock-State Upper and Lower Bounds -/

/-- Section 2.3 Fock-state upper bound (`RWA_22_12_31_arXiv7.tex:718–720`, `Δ = 0`). -/
theorem fock_upper_bound (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (j : Fin 2) (n : ℕ)
    (t : ℝ) :
    ‖(U2 lam 0 t - U1 lam ω ω t) (fockState j n)‖ ≤
      (lam * Real.sqrt ((n : ℝ) + 2) / ω) * (1 + 3 * |t| * lam * Real.sqrt ((n : ℝ) + 3)) := by
  have hub := upper_bound lam ω ω hlam hω (fockCore j n) t
  rw [sub_self, norm_numberAddTwoSqrtOp_fockCore, norm_numberAddTwoThreeSqrtOp_fockCore,
    coreToHilbert_fockCore, abs_zero, zero_mul, zero_add, Real.sqrt_mul (by positivity)] at hub
  refine hub.trans_eq ?_
  ring

/-- Evolution-operator form of `fock_upper_bound` (`e^{-it H_RWA} - e^{-it H}` at `Ω = ω`). -/
theorem fock_upper_bound_evol (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (j : Fin 2) (n : ℕ)
    (t : ℝ) :
    ‖(evolHRWA lam ω ω t - evolH lam ω ω t) (fockState j n)‖ ≤
      (lam * Real.sqrt ((n : ℝ) + 2) / ω) * (1 + 3 * |t| * lam * Real.sqrt ((n : ℝ) + 3)) := by
  rw [sub_apply, norm_evolHRWA_sub_evolH, sub_self]
  exact fock_upper_bound lam ω hlam hω j n t

/-- Section 2.3 Fock-state lower bound (`RWA_22_12_31_arXiv7.tex:724–725`, Eq. `lowerbound`,
`Δ = 0`, `n > 0`, `0 ≤ t ≤ π / ω`). -/
theorem fock_lower_bound (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (j : Fin 2)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / ω) :
    (lam / ω) * Real.sin (t * ω) * Real.sqrt ((n : ℝ) - 1) -
        (3 * lam ^ 2 / ω ^ 2) * (1 - Real.cos (t * ω)) *
          Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) ≤
      ‖(U2 lam 0 t - U1 lam ω ω t) (fockState j n)‖ := by
  have hlb := lower_bound lam ω ω hlam hω (fockCore j n) ht0 htpi
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmax : max ((n : ℝ) - 1) 0 = (n : ℝ) - 1 := max_eq_left (by linarith)
  rw [sub_self, norm_numberSubOnePosSqrtOp_fockCore, hmax, norm_numberAddTwoSqrtOp_fockCore,
    norm_numberAddTwoThreeSqrtOp_fockCore, coreToHilbert_fockCore, abs_zero, zero_mul,
    zero_add] at hlb
  refine le_trans (le_of_eq ?_) hlb
  ring

/-- Evolution-operator form of `fock_lower_bound` (`e^{-it H_RWA} - e^{-it H}` at `Ω = ω`). -/
theorem fock_lower_bound_evol (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (j : Fin 2)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / ω) :
    (lam / ω) * Real.sin (t * ω) * Real.sqrt ((n : ℝ) - 1) -
        (3 * lam ^ 2 / ω ^ 2) * (1 - Real.cos (t * ω)) *
          Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) ≤
      ‖(evolHRWA lam ω ω t - evolH lam ω ω t) (fockState j n)‖ := by
  rw [sub_apply, norm_evolHRWA_sub_evolH, sub_self]
  exact fock_lower_bound lam ω hlam hω j hn ht0 htpi

/-! ### 3. Optimal Time `t_*`, Maximality, and Exact Evaluation `loweratto` -/

/-- Optimal time `t_*` maximizing the Fock lower-bound expression on `[0, π / ω]`
(`RWA_22_12_31_arXiv7.tex:729`, Eq. `time`). -/
noncomputable def fockOptTime (lam ω : ℝ) (n : ℕ) : ℝ :=
  Real.arccos
    (3 * lam /
      Real.sqrt (9 * lam ^ 2 + ((n : ℝ) - 1) * ω ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))) /
    ω

/-- Definitional unfolding of `fockOptTime`. -/
theorem fockOptTime_def (lam ω : ℝ) (n : ℕ) :
    fockOptTime lam ω n =
      Real.arccos
        (3 * lam /
          Real.sqrt (9 * lam ^ 2 + ((n : ℝ) - 1) * ω ^ 2 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))) /
        ω := by
  rfl

/-- Exact Fock lower-bound value at `t_*` as a function of `g = λ / ω` and `n`
(`RWA_22_12_31_arXiv7.tex:733`, Eq. `loweratto`). -/
noncomputable def fockLowerAtOpt (g : ℝ) (n : ℕ) : ℝ :=
  g * (9 * g ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) -
      3 * g * Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3) *
        (9 * g ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) + ((n : ℝ) - 1))) +
      ((n : ℝ) - 1)) /
    Real.sqrt (9 * g ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) + ((n : ℝ) - 1))

/-- Definitional unfolding of `fockLowerAtOpt`. -/
theorem fockLowerAtOpt_def (g : ℝ) (n : ℕ) :
    fockLowerAtOpt g n =
      g * (9 * g ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) -
          3 * g * Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3) *
            (9 * g ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) + ((n : ℝ) - 1))) +
          ((n : ℝ) - 1)) /
        Real.sqrt (9 * g ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) + ((n : ℝ) - 1)) := by
  rfl

/-- `fockOptTime lam ω n` lies in `[0, π / ω]` for `λ, ω > 0` and `n > 0`. -/
theorem fockOptTime_mem_Icc (lam ω : ℝ) (_hlam : 0 < lam) (hω : 0 < ω) {n : ℕ}
    (_hn : 0 < n) :
    fockOptTime lam ω n ∈ Set.Icc 0 (Real.pi / ω) := by
  rw [fockOptTime_def]
  exact ⟨div_nonneg (Real.arccos_nonneg _) hω.le,
    div_le_div_of_nonneg_right (Real.arccos_le_pi _) hω.le⟩

private theorem fockOptTime_arg_eq (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω)
    {n : ℕ} (_hn : 0 < n) :
    let g := lam / ω
    let K := ((n : ℝ) + 2) * ((n : ℝ) + 3)
    let D := 9 * g ^ 2 * K + ((n : ℝ) - 1)
    3 * lam /
        Real.sqrt (9 * lam ^ 2 + ((n : ℝ) - 1) * ω ^ 2 / K) =
      3 * g * Real.sqrt K / Real.sqrt D := by
  intro g K D
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hrad : 9 * lam ^ 2 + ((n : ℝ) - 1) * ω ^ 2 / K = (ω ^ 2 / K) * D := by
    dsimp only [g, D]
    field_simp [hω.ne', hKpos.ne']
  have hsq : Real.sqrt (9 * lam ^ 2 + ((n : ℝ) - 1) * ω ^ 2 / K) =
      (ω / Real.sqrt K) * Real.sqrt D := by
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg ω),
      Real.sqrt_sq hω.le]
  rw [hsq]
  have hsqrtK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
  dsimp only [g]
  field_simp [hω.ne', hsqrtK]

private theorem fockLower_params_pos (g : ℝ) (hg : 0 < g) {n : ℕ} (hn : 0 < n) :
    0 < ((n : ℝ) + 2) * ((n : ℝ) + 3) ∧
      0 ≤ (n : ℝ) - 1 ∧
      0 < 9 * g ^ 2 * (((n : ℝ) + 2) * ((n : ℝ) + 3)) + ((n : ℝ) - 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hK : 0 < ((n : ℝ) + 2) * ((n : ℝ) + 3) := by positivity
  have hm : 0 ≤ (n : ℝ) - 1 := by linarith
  exact ⟨hK, hm, by positivity⟩

/-- Exact evaluation of the Section 2.3 lower-bound expression at `t_*` (`loweratto`). -/
theorem fockLowerExpr_at_opt_eq (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω)
    {n : ℕ} (hn : 0 < n) :
    (lam / ω) * Real.sin (fockOptTime lam ω n * ω) * Real.sqrt ((n : ℝ) - 1) -
        (3 * lam ^ 2 / ω ^ 2) * (1 - Real.cos (fockOptTime lam ω n * ω)) *
          Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) =
      fockLowerAtOpt (lam / ω) n := by
  set g : ℝ := lam / ω
  set K : ℝ := ((n : ℝ) + 2) * ((n : ℝ) + 3)
  set m : ℝ := (n : ℝ) - 1
  set D : ℝ := 9 * g ^ 2 * K + m
  have hg : 0 < g := div_pos hlam hω
  obtain ⟨(hKpos : 0 < K), (hm : 0 ≤ m), (hDpos : 0 < D)⟩ := fockLower_params_pos g hg hn
  have hsqrtD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
  set u : ℝ := 3 * g * Real.sqrt K / Real.sqrt D
  have hθ : fockOptTime lam ω n * ω = Real.arccos u := by
    rw [fockOptTime_def, div_mul_cancel₀ _ hω.ne', fockOptTime_arg_eq lam ω hlam hω hn]
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp only [u]
    rw [div_le_one hsqrtD_pos]
    have hsq : (3 * g * Real.sqrt K) ^ 2 ≤ D := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hKpos.le]
      dsimp only [D]; nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  have hcos : Real.cos (fockOptTime lam ω n * ω) = u := by
    rw [hθ, Real.cos_arccos (by linarith) hu1]
  have h1sub : 1 - u ^ 2 = m / D := by
    dsimp only [u]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hKpos.le, Real.sq_sqrt hDpos.le]
    dsimp only [D]
    field_simp [hDpos.ne']
    ring
  have hsin : Real.sin (fockOptTime lam ω n * ω) = Real.sqrt m / Real.sqrt D := by
    rw [hθ, Real.sin_arccos, h1sub, Real.sqrt_div hm]
  rw [hsin, hcos, fockLowerAtOpt_def]
  have hsqrtKD : Real.sqrt (K * D) = Real.sqrt K * Real.sqrt D := Real.sqrt_mul hKpos.le D
  have hm_sq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm
  have hD_sq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hDpos.le
  dsimp only [u]
  rw [show 9 * g ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) + ((n : ℝ) - 1) = D by
      dsimp only [D, K, m]; ring,
    show ((n : ℝ) + 2) * ((n : ℝ) + 3) * D = K * D by rfl, hsqrtKD]
  calc g * (Real.sqrt m / Real.sqrt D) * Real.sqrt m -
        (3 * lam ^ 2 / ω ^ 2) * (1 - 3 * g * Real.sqrt K / Real.sqrt D) * Real.sqrt K
      = (g * (Real.sqrt m * Real.sqrt m) + 9 * g ^ 3 * (Real.sqrt K * Real.sqrt K)) /
          Real.sqrt D - 3 * g ^ 2 * Real.sqrt K := by
        dsimp only [g]; field_simp [hω.ne', hsqrtD_pos.ne']
        ring
    _ = (g * m + 9 * g ^ 3 * K) / Real.sqrt D - 3 * g ^ 2 * (Real.sqrt K * Real.sqrt D) /
          Real.sqrt D := by
        rw [hm_sq, Real.mul_self_sqrt hKpos.le]
        field_simp [hsqrtD_pos.ne']
    _ = g * (9 * g ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) -
          3 * g * (Real.sqrt K * Real.sqrt D) + ((n : ℝ) - 1)) / Real.sqrt D := by
        dsimp only [K, m]; ring

/-- Maximality of `t_*`: for all `t : ℝ`, the Section 2.3 lower-bound expression is bounded
above by its value at `fockOptTime lam ω n`. -/
theorem fockLowerExpr_le_at_opt (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω)
    {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (lam / ω) * Real.sin (t * ω) * Real.sqrt ((n : ℝ) - 1) -
        (3 * lam ^ 2 / ω ^ 2) * (1 - Real.cos (t * ω)) *
          Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) ≤
      (lam / ω) * Real.sin (fockOptTime lam ω n * ω) * Real.sqrt ((n : ℝ) - 1) -
        (3 * lam ^ 2 / ω ^ 2) * (1 - Real.cos (fockOptTime lam ω n * ω)) *
          Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  set g : ℝ := lam / ω
  set K : ℝ := ((n : ℝ) + 2) * ((n : ℝ) + 3)
  set m : ℝ := (n : ℝ) - 1
  set D : ℝ := 9 * g ^ 2 * K + m
  have hg : 0 < g := div_pos hlam hω
  obtain ⟨(hKpos : 0 < K), (hm : 0 ≤ m), (hDpos : 0 < D)⟩ := fockLower_params_pos g hg hn
  set A : ℝ := g * Real.sqrt m
  set B : ℝ := 3 * g ^ 2 * Real.sqrt K
  have hAB : A ^ 2 + B ^ 2 = g ^ 2 * D := by
    dsimp only [A, B, D]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm, Real.sq_sqrt hKpos.le]
    ring
  have hopt : fockLowerAtOpt g n = Real.sqrt (A ^ 2 + B ^ 2) - B := by
    rw [hAB, Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le, fockLowerAtOpt_def]
    have hsqrtKD : Real.sqrt (K * D) = Real.sqrt K * Real.sqrt D := Real.sqrt_mul hKpos.le D
    have hD_sq : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
    have hD_self : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hDpos.le
    rw [show 9 * g ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) + ((n : ℝ) - 1) = D by
        dsimp only [D, K, m]; ring,
      show ((n : ℝ) + 2) * ((n : ℝ) + 3) * D = K * D by rfl, hsqrtKD]
    field_simp [hD_sq]
    rw [show Real.sqrt D * (g * Real.sqrt D - B) =
        g * (Real.sqrt D * Real.sqrt D) - Real.sqrt D * B by ring, hD_self]
    dsimp only [B, D, K, m]; ring
  rw [fockLowerExpr_at_opt_eq lam ω hlam hω hn, hopt]
  have htrig : (A * Real.sin (t * ω) + B * Real.cos (t * ω)) ^ 2 ≤ A ^ 2 + B ^ 2 := by
    have hid : (A * Real.sin (t * ω) + B * Real.cos (t * ω)) ^ 2 +
        (A * Real.cos (t * ω) - B * Real.sin (t * ω)) ^ 2 =
        (A ^ 2 + B ^ 2) * (Real.sin (t * ω) ^ 2 + Real.cos (t * ω) ^ 2) := by ring
    rw [Real.sin_sq_add_cos_sq, mul_one] at hid
    linarith [sq_nonneg (A * Real.cos (t * ω) - B * Real.sin (t * ω))]
  have hle := Real.le_sqrt_of_sq_le htrig
  calc (lam / ω) * Real.sin (t * ω) * Real.sqrt ((n : ℝ) - 1) -
        (3 * lam ^ 2 / ω ^ 2) * (1 - Real.cos (t * ω)) *
          Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3))
      = A * Real.sin (t * ω) + B * Real.cos (t * ω) - B := by
        dsimp only [A, B, g, K, m]; ring
    _ ≤ Real.sqrt (A ^ 2 + B ^ 2) - B := sub_le_sub_right hle B

/-- Rationalized-denominator form of `fockLowerAtOpt`. -/
theorem fockLowerAtOpt_eq_div_add (g : ℝ) (hg : 0 < g) {n : ℕ} (hn : 0 < n) :
    fockLowerAtOpt g n =
      g * ((n : ℝ) - 1) /
        (Real.sqrt (9 * g ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) + ((n : ℝ) - 1)) +
          3 * g * Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
  set K : ℝ := ((n : ℝ) + 2) * ((n : ℝ) + 3)
  set m : ℝ := (n : ℝ) - 1
  set D : ℝ := 9 * g ^ 2 * K + m
  obtain ⟨(hKpos : 0 < K), _, (hDpos : 0 < D)⟩ := fockLower_params_pos g hg hn
  have hsqrtD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  have hden : 0 < Real.sqrt D + 3 * g * Real.sqrt K := by positivity
  have hD_self : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hDpos.le
  have hK_self : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hKpos.le
  rw [fockLowerAtOpt_def]
  rw [show 9 * g ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) + ((n : ℝ) - 1) = D by
      dsimp only [D, K, m]; ring,
    show ((n : ℝ) + 2) * ((n : ℝ) + 3) * D = K * D by rfl, Real.sqrt_mul hKpos.le D]
  field_simp [hsqrtD.ne', hden.ne']
  dsimp only [D, K, m] at hD_self hK_self ⊢
  linear_combination (-3 * g * Real.sqrt K) * hD_self + (-9 * g ^ 2 * Real.sqrt D) * hK_self

/-- Lower bound evaluated at the optimal time `t_*` (`U₂ - U₁` form). -/
theorem fock_lower_bound_at_opt (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (j : Fin 2)
    {n : ℕ} (hn : 0 < n) :
    fockLowerAtOpt (lam / ω) n ≤
      ‖(U2 lam 0 (fockOptTime lam ω n) - U1 lam ω ω (fockOptTime lam ω n)) (fockState j n)‖ := by
  have hmem := fockOptTime_mem_Icc lam ω hlam hω hn
  rw [← fockLowerExpr_at_opt_eq lam ω hlam hω hn]
  exact fock_lower_bound lam ω hlam hω j hn hmem.1 hmem.2

/-- Lower bound evaluated at the optimal time `t_*` (`e^{-it H_RWA} - e^{-it H}` form). -/
theorem fock_lower_bound_evol_at_opt (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (j : Fin 2)
    {n : ℕ} (hn : 0 < n) :
    fockLowerAtOpt (lam / ω) n ≤
      ‖(evolHRWA lam ω ω (fockOptTime lam ω n) - evolH lam ω ω (fockOptTime lam ω n))
        (fockState j n)‖ := by
  rw [sub_apply, norm_evolHRWA_sub_evolH, sub_self]
  exact fock_lower_bound_at_opt lam ω hlam hω j hn

/-! ### 4. Simplified Fock Lower & Upper Bounds (`lowerbound1`, `lowerbound4`, `lowerbound2`) -/

/-- Exact algebraic lower bound on `fockLowerAtOpt g n` (`RWA_22_12_31_arXiv7.tex:739`):
`1 / 6 - 1 / (216 g² n) - 7 / (12 n) ≤ fockLowerAtOpt g n` for all `g > 0`, `n > 0`. -/
theorem fockLowerAtOpt_ge_simplified (g : ℝ) (hg : 0 < g) {n : ℕ} (hn : 0 < n) :
    1 / 6 - 1 / (216 * g ^ 2 * (n : ℝ)) - 7 / (12 * (n : ℝ)) ≤ fockLowerAtOpt g n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set K : ℝ := ((n : ℝ) + 2) * ((n : ℝ) + 3)
  set m : ℝ := (n : ℝ) - 1
  set ε : ℝ := m / (9 * g ^ 2 * K)
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hm : 0 ≤ m := by dsimp only [m]; linarith
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
  have hD : 9 * g ^ 2 * K + m = 9 * g ^ 2 * K * (1 + ε) := by
    dsimp only [ε]; field_simp [hg.ne', hKpos.ne']
  have hsqrtD : Real.sqrt (9 * g ^ 2 * K + m) = 3 * g * Real.sqrt K * Real.sqrt (1 + ε) := by
    rw [hD, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hg.le,
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hopt_eq : fockLowerAtOpt g n = m / (3 * Real.sqrt K * (Real.sqrt (1 + ε) + 1)) := by
    rw [fockLowerAtOpt_eq_div_add g hg hn,
      show 9 * g ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) + ((n : ℝ) - 1) =
        9 * g ^ 2 * K + m by dsimp only [K, m]; ring,
      hsqrtD]
    change g * m / (3 * g * Real.sqrt K * Real.sqrt (1 + ε) + 3 * g * Real.sqrt K) = _
    field_simp [hg.ne']
  have hsqrt_le : Real.sqrt (1 + ε) ≤ 1 + ε / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ε]
  have hrec : 1 / 2 - ε / 8 ≤ 1 / (Real.sqrt (1 + ε) + 1) := by
    have h1 : 1 / (2 + ε / 2) ≤ 1 / (Real.sqrt (1 + ε) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / 2 - ε / 8 ≤ 1 / (2 + ε / 2) := by
      rw [← sub_nonneg]
      have hid : 1 / (2 + ε / 2) - (1 / 2 - ε / 8) = ε ^ 2 / (8 * (4 + ε)) := by
        field_simp [show (2 + ε / 2 : ℝ) ≠ 0 by linarith, show (4 + ε : ℝ) ≠ 0 by linarith]
        ring
      rw [hid]; positivity
    exact h2.trans h1
  have hstep1 : m / (3 * Real.sqrt K) * (1 / 2 - ε / 8) ≤ fockLowerAtOpt g n := by
    have hden1 : Real.sqrt (1 + ε) + 1 ≠ 0 := by positivity
    rw [hopt_eq,
      show m / (3 * Real.sqrt K * (Real.sqrt (1 + ε) + 1)) =
        m / (3 * Real.sqrt K) * (1 / (Real.sqrt (1 + ε) + 1)) by
          field_simp [hsqrtK_pos.ne', hden1]]
    exact mul_le_mul_of_nonneg_left hrec (by positivity)
  have hstep2 : m / (3 * Real.sqrt K) * (1 / 2 - ε / 8) =
      m / (6 * Real.sqrt K) - m ^ 2 / (216 * g ^ 2 * (K * Real.sqrt K)) := by
    dsimp only [ε]; field_simp [hg.ne', hsqrtK_pos.ne']; ring
  have hsqrtK_le : Real.sqrt K ≤ (n : ℝ) + 5 / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    dsimp only [K]; nlinarith
  have hterm1 : 1 / 6 - 7 / (12 * (n : ℝ)) ≤ m / (6 * Real.sqrt K) := by
    have h1 : m / (6 * ((n : ℝ) + 5 / 2)) ≤ m / (6 * Real.sqrt K) :=
      div_le_div_of_nonneg_left hm (by positivity) (by linarith)
    have h2 : 1 / 6 - 7 / (12 * (n : ℝ)) ≤ m / (6 * ((n : ℝ) + 5 / 2)) := by
      rw [← sub_nonneg]
      have hid : m / (6 * ((n : ℝ) + 5 / 2)) - (1 / 6 - 7 / (12 * (n : ℝ))) =
          105 / (12 * (n : ℝ) * (6 * (n : ℝ) + 15)) := by
        dsimp only [m]
        field_simp [hn_pos.ne', show (n : ℝ) + 5 / 2 ≠ 0 by linarith,
          show 6 * (n : ℝ) + 15 ≠ 0 by linarith]
        ring
      rw [hid]; positivity
    exact h2.trans h1
  have hterm2 : m ^ 2 / (216 * g ^ 2 * (K * Real.sqrt K)) ≤ 1 / (216 * g ^ 2 * (n : ℝ)) := by
    have hn_le_sqrtK : (n : ℝ) ≤ Real.sqrt K := by
      rw [Real.le_sqrt' hn_pos]; dsimp only [K]; nlinarith
    have hm_sq : m ^ 2 ≤ (n : ℝ) ^ 2 := by
      dsimp only [m]; nlinarith
    have hK3 : (n : ℝ) ^ 3 ≤ K * Real.sqrt K := by
      have hnsq : (n : ℝ) ^ 2 ≤ K := by dsimp only [K]; nlinarith
      calc (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * (n : ℝ) := by ring
        _ ≤ K * Real.sqrt K := mul_le_mul hnsq hn_le_sqrtK hn_pos.le (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc m ^ 2 * (216 * g ^ 2 * (n : ℝ))
        ≤ (n : ℝ) ^ 2 * (216 * g ^ 2 * (n : ℝ)) := by gcongr
      _ = 216 * g ^ 2 * (n : ℝ) ^ 3 := by ring
      _ ≤ 216 * g ^ 2 * (K * Real.sqrt K) := by gcongr
      _ = 1 * (216 * g ^ 2 * (K * Real.sqrt K)) := by ring
  rw [hstep2] at hstep1
  linarith

/-- Simplified Fock lower bound evaluated at the optimal time `t_*`. -/
theorem fock_lower_bound_simplified_at_opt (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω)
    (j : Fin 2) {n : ℕ} (hn : 0 < n) :
    1 / 6 - 1 / (216 * (lam / ω) ^ 2 * (n : ℝ)) - 7 / (12 * (n : ℝ)) ≤
      ‖(evolHRWA lam ω ω (fockOptTime lam ω n) - evolH lam ω ω (fockOptTime lam ω n))
        (fockState j n)‖ :=
  (fockLowerAtOpt_ge_simplified (lam / ω) (div_pos hlam hω) hn).trans
    (fock_lower_bound_evol_at_opt lam ω hlam hω j hn)

private theorem bddAbove_fockError (lam ω Ω : ℝ) (j : Fin 2) (n : ℕ) :
    BddAbove (Set.range fun t : Set.Icc 0 (Real.pi / ω) ↦
      ‖(evolHRWA lam ω Ω t - evolH lam ω Ω t) (fockState j n)‖) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [sub_apply]
  calc ‖evolHRWA lam ω Ω t (fockState j n) - evolH lam ω Ω t (fockState j n)‖
      ≤ ‖evolHRWA lam ω Ω t (fockState j n)‖ + ‖evolH lam ω Ω t (fockState j n)‖ :=
        norm_sub_le _ _
    _ = ‖fockState j n‖ + ‖fockState j n‖ := by rw [norm_evolHRWA, norm_evolH]
    _ = 2 := by rw [norm_fockState]; norm_num

/-- Simplified Fock lower bound over `t ∈ [0, π / ω]` (`RWA_22_12_31_arXiv7.tex:739`, Eq.
`lowerbound1`). -/
theorem fock_lower_bound_simplified (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (j : Fin 2)
    {n : ℕ} (hn : 0 < n) :
    1 / 6 - 1 / (216 * (lam / ω) ^ 2 * (n : ℝ)) - 7 / (12 * (n : ℝ)) ≤
      ⨆ t : Set.Icc 0 (Real.pi / ω),
        ‖(evolHRWA lam ω ω t - evolH lam ω ω t) (fockState j n)‖ := by
  have hmem := fockOptTime_mem_Icc lam ω hlam hω hn
  exact (fock_lower_bound_simplified_at_opt lam ω hlam hω j hn).trans
    (le_ciSup (bddAbove_fockError lam ω ω j n) ⟨fockOptTime lam ω n, hmem⟩)

/-- Linearized Fock upper bound on `[0, π / ω]`: `‖(e^{-it H_RWA} - e^{-it H}) Φ_{j,n}‖ ≤
5 (λ / ω) √(n + 3)`. -/
theorem fock_linear_upper_bound (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (j : Fin 2) (n : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / ω)) :
    ‖(evolHRWA lam ω ω t - evolH lam ω ω t) (fockState j n)‖ ≤
      5 * (lam / ω) * Real.sqrt ((n : ℝ) + 3) := by
  set g : ℝ := lam / ω
  set s : ℝ := Real.sqrt ((n : ℝ) + 3)
  by_cases hgs : g * s ≤ 2 / 5
  · have hub := fock_upper_bound_evol lam ω hlam hω j n t
    have ht0 : 0 ≤ t := ht.1
    have htpi : t ≤ Real.pi / ω := ht.2
    have htabs : |t| * lam ≤ 3.15 * g := by
      rw [abs_of_nonneg ht0]
      calc t * lam ≤ (Real.pi / ω) * lam := mul_le_mul_of_nonneg_right htpi hlam.le
        _ = Real.pi * g := by dsimp only [g]; ring
        _ ≤ 3.15 * g := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (div_pos hlam hω).le
    have hfac : 1 + 3 * |t| * lam * s ≤ 5 := by
      calc 1 + 3 * |t| * lam * s
          = 1 + 3 * (|t| * lam) * s := by ring
        _ ≤ 1 + 3 * (3.15 * g) * s := by gcongr
        _ = 1 + 9.45 * (g * s) := by ring
        _ ≤ 1 + 9.45 * (2 / 5) := by gcongr
        _ ≤ 5 := by norm_num
    have hsq23 : Real.sqrt ((n : ℝ) + 2) ≤ s := Real.sqrt_le_sqrt (by linarith)
    have hcoeff : lam * Real.sqrt ((n : ℝ) + 2) / ω ≤ g * s := by
      rw [show lam * Real.sqrt ((n : ℝ) + 2) / ω = g * Real.sqrt ((n : ℝ) + 2) by
        dsimp only [g]; ring]
      exact mul_le_mul_of_nonneg_left hsq23 (div_pos hlam hω).le
    calc ‖(evolHRWA lam ω ω t - evolH lam ω ω t) (fockState j n)‖
        ≤ (lam * Real.sqrt ((n : ℝ) + 2) / ω) * (1 + 3 * |t| * lam * s) := hub
      _ ≤ (g * s) * 5 := mul_le_mul hcoeff hfac (by positivity) (by positivity)
      _ = 5 * (lam / ω) * Real.sqrt ((n : ℝ) + 3) := by dsimp only [g, s]; ring
  · have hgs_ge : 2 / 5 ≤ g * s := le_of_not_ge hgs
    rw [sub_apply]
    calc ‖evolHRWA lam ω ω t (fockState j n) - evolH lam ω ω t (fockState j n)‖
        ≤ ‖evolHRWA lam ω ω t (fockState j n)‖ + ‖evolH lam ω ω t (fockState j n)‖ :=
          norm_sub_le _ _
      _ = ‖fockState j n‖ + ‖fockState j n‖ := by rw [norm_evolHRWA, norm_evolH]
      _ = 2 := by rw [norm_fockState]; norm_num
      _ = 5 * (2 / 5) := by norm_num
      _ ≤ 5 * (g * s) := mul_le_mul_of_nonneg_left hgs_ge (by norm_num)
      _ = 5 * (lam / ω) * Real.sqrt ((n : ℝ) + 3) := by dsimp only [g, s]; ring

/-- Supremum form of `fock_linear_upper_bound` over `t ∈ [0, π / ω]`. -/
theorem fock_linear_upper_bound_iSup (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω)
    (j : Fin 2) (n : ℕ) :
    (⨆ t : Set.Icc 0 (Real.pi / ω),
        ‖(evolHRWA lam ω ω t - evolH lam ω ω t) (fockState j n)‖) ≤
      5 * (lam / ω) * Real.sqrt ((n : ℝ) + 3) := by
  have : Nonempty (Set.Icc 0 (Real.pi / ω)) :=
    ⟨⟨0, le_rfl, div_nonneg Real.pi_pos.le hω.le⟩⟩
  exact ciSup_le fun t ↦ fock_linear_upper_bound lam ω hlam hω j n t.2

/-- Two-sided Fock-state RWA error sandwich (`RWA_22_12_31_arXiv7.tex:321, 742`, Eqs.
`lowerbound2` and `lowerbound4`, evolution-operator form). -/
theorem fock_error_sandwich (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (j : Fin 2)
    {n : ℕ} (hn : 0 < n) :
    1 / 6 - 1 / (216 * (lam / ω) ^ 2 * (n : ℝ)) - 7 / (12 * (n : ℝ)) ≤
        (⨆ t : Set.Icc 0 (Real.pi / ω),
          ‖(evolHRWA lam ω ω t - evolH lam ω ω t) (fockState j n)‖) ∧
      (⨆ t : Set.Icc 0 (Real.pi / ω),
          ‖(evolHRWA lam ω ω t - evolH lam ω ω t) (fockState j n)‖) ≤
        5 * (lam / ω) * Real.sqrt ((n : ℝ) + 3) :=
  ⟨fock_lower_bound_simplified lam ω hlam hω j hn,
    fock_linear_upper_bound_iSup lam ω hlam hω j n⟩

/-- Two-sided Fock-state RWA error sandwich in interaction-picture `U₂(t) - U₁(t)` form
(`RWA_22_12_31_arXiv7.tex:742`, Eq. `lowerbound4`). -/
theorem fock_error_sandwich_U2_sub_U1 (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) (j : Fin 2)
    {n : ℕ} (hn : 0 < n) :
    1 / 6 - 1 / (216 * (lam / ω) ^ 2 * (n : ℝ)) - 7 / (12 * (n : ℝ)) ≤
        (⨆ t : Set.Icc 0 (Real.pi / ω),
          ‖(U2 lam 0 t - U1 lam ω ω t) (fockState j n)‖) ∧
      (⨆ t : Set.Icc 0 (Real.pi / ω),
          ‖(U2 lam 0 t - U1 lam ω ω t) (fockState j n)‖) ≤
        5 * (lam / ω) * Real.sqrt ((n : ℝ) + 3) := by
  have heq : (fun t : Set.Icc 0 (Real.pi / ω) ↦
        ‖(U2 lam 0 t - U1 lam ω ω t) (fockState j n)‖) =
      fun t : Set.Icc 0 (Real.pi / ω) ↦
        ‖(evolHRWA lam ω ω t - evolH lam ω ω t) (fockState j n)‖ := by
    ext t
    rw [sub_apply, sub_apply, norm_evolHRWA_sub_evolH, sub_self]
  rw [heq]
  exact fock_error_sandwich lam ω hlam hω j hn

/-! ### 5. Operator-Norm Lower Bound `1 / 6` (Eq. `lb`) -/

private theorem bddAbove_opNorm_diff (lam ω Ω : ℝ) :
    BddAbove (Set.range fun t : Set.Icc 0 (Real.pi / ω) ↦
      ‖evolH lam ω Ω t - evolHRWA lam ω Ω t‖) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun Ψ ↦ ?_
  rw [sub_apply]
  calc ‖evolH lam ω Ω t Ψ - evolHRWA lam ω Ω t Ψ‖
      ≤ ‖evolH lam ω Ω t Ψ‖ + ‖evolHRWA lam ω Ω t Ψ‖ := norm_sub_le _ _
    _ = ‖Ψ‖ + ‖Ψ‖ := by rw [norm_evolH, norm_evolHRWA]
    _ = 2 * ‖Ψ‖ := by ring

/-- Supremum operator-norm lower bound `1 / 6 ≤ ⨆ t ∈ [0, π / ω], ‖e^{-itH} - e^{-itH_RWA}‖`
at resonance `Ω = ω`, deduced directly from `fock_lower_bound_simplified` as `n → ∞`
(`RWA_22_12_31_arXiv7.tex:745–748`). -/
theorem opNorm_rwa_sub_sup_ge_one_sixth (lam ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω) :
    (1 / 6 : ℝ) ≤
      ⨆ t : Set.Icc 0 (Real.pi / ω), ‖evolH lam ω ω t - evolHRWA lam ω ω t‖ := by
  set S : ℝ := ⨆ t : Set.Icc 0 (Real.pi / ω), ‖evolH lam ω ω t - evolHRWA lam ω ω t‖
  have hbd : ∀ n : ℕ, 0 < n →
      1 / 6 - 1 / (216 * (lam / ω) ^ 2 * (n : ℝ)) - 7 / (12 * (n : ℝ)) ≤ S := by
    intro n hn
    have hsup : (⨆ t : Set.Icc 0 (Real.pi / ω),
          ‖(evolHRWA lam ω ω t - evolH lam ω ω t) (fockState 0 n)‖) ≤ S := by
      have : Nonempty (Set.Icc 0 (Real.pi / ω)) :=
        ⟨⟨0, le_rfl, div_nonneg Real.pi_pos.le hω.le⟩⟩
      refine ciSup_le fun t ↦ ?_
      have hle : ‖(evolHRWA lam ω ω t - evolH lam ω ω t) (fockState 0 n)‖ ≤
          ‖evolH lam ω ω t - evolHRWA lam ω ω t‖ := by
        rw [sub_apply, norm_sub_rev, ← sub_apply]
        have h := ContinuousLinearMap.le_opNorm (evolH lam ω ω t - evolHRWA lam ω ω t)
          (fockState 0 n)
        rwa [norm_fockState, mul_one] at h
      exact hle.trans (le_ciSup (bddAbove_opNorm_diff lam ω ω) t)
    exact (fock_lower_bound_simplified lam ω hlam hω 0 hn).trans hsup
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦
        1 / 6 - 1 / (216 * (lam / ω) ^ 2 * (n : ℝ)) - 7 / (12 * (n : ℝ)))
      atTop (𝓝 (1 / 6 : ℝ)) := by
    have heq : (fun n : ℕ ↦
          1 / 6 - 1 / (216 * (lam / ω) ^ 2 * (n : ℝ)) - 7 / (12 * (n : ℝ))) =
        fun n : ℕ ↦ 1 / 6 - (1 / (216 * (lam / ω) ^ 2)) * (n : ℝ)⁻¹ - (7 / 12) * (n : ℝ)⁻¹ := by
      ext n; ring
    rw [heq]
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)).sub (tendsto_const_nhds.mul hinv)
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun n hn ↦ hbd n hn⟩)

private theorem coreU2Flow_fockCore_zero (lam Δ s : ℝ) (n : ℕ) :
    coreU2Flow lam Δ s (fockCore 0 n) =
      u2CoeffA lam Δ s n • fockCore 0 n + u2CoeffB lam Δ s n • fockCore 1 (n + 1) := by
  apply coreToHilbert_injective
  rw [coreToHilbert_coreU2Flow, coreToHilbert_fockCore, U2_fockState_zero, map_add, map_smul,
    map_smul, coreToHilbert_fockCore, coreToHilbert_fockCore]

private theorem norm_sq_add_three_hermite (k₁ k₂ k₃ : ℕ) (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃)
    (h23 : k₂ ≠ k₃) (c₁ c₂ c₃ : ℂ) :
    ‖c₁ • TauCeti.hermiteFunctionLp ℂ k₁ + c₂ • TauCeti.hermiteFunctionLp ℂ k₂ +
        c₃ • TauCeti.hermiteFunctionLp ℂ k₃‖ ^ 2 =
      ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 + ‖c₃‖ ^ 2 := by
  have horth12 :
      ⟪c₁ • TauCeti.hermiteFunctionLp ℂ k₁, c₂ • TauCeti.hermiteFunctionLp ℂ k₂⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, TauCeti.inner_hermiteFunctionLp]
    simp [h12]
  have horth13 :
      ⟪c₁ • TauCeti.hermiteFunctionLp ℂ k₁, c₃ • TauCeti.hermiteFunctionLp ℂ k₃⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, TauCeti.inner_hermiteFunctionLp]
    simp [h13]
  have horth23 :
      ⟪c₂ • TauCeti.hermiteFunctionLp ℂ k₂, c₃ • TauCeti.hermiteFunctionLp ℂ k₃⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, TauCeti.inner_hermiteFunctionLp]
    simp [h23]
  have horth_sum : ⟪c₁ • TauCeti.hermiteFunctionLp ℂ k₁ + c₂ • TauCeti.hermiteFunctionLp ℂ k₂,
      c₃ • TauCeti.hermiteFunctionLp ℂ k₃⟫_ℂ = 0 := by
    rw [inner_add_left, horth13, horth23, add_zero]
  rw [norm_add_sq (𝕜 := ℂ), horth_sum, map_zero, mul_zero, add_zero,
    norm_add_sq (𝕜 := ℂ), horth12, map_zero, mul_zero, add_zero,
    norm_smul, norm_smul, norm_smul, TauCeti.norm_hermiteFunctionLp,
    TauCeti.norm_hermiteFunctionLp, TauCeti.norm_hermiteFunctionLp, mul_one, mul_one, mul_one]

private theorem norm_sq_e1_add_e2_tmul' (f g : L2C) :
    ‖e₁ ⊗ₜ[ℂ] f + e₂ ⊗ₜ[ℂ] g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  have horth : ⟪e₁ ⊗ₜ[ℂ] f, e₂ ⊗ₜ[ℂ] g⟫_ℂ = 0 := by
    rw [TensorProduct.inner_tmul, inner_e₁_e₂, zero_mul]
  rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero, TensorProduct.norm_tmul,
    TensorProduct.norm_tmul, norm_e₁, norm_e₂, one_mul, one_mul]

private theorem norm_u2Coeff_sq_zero' (lam Δ s : ℝ) (n : ℕ) :
    ‖u2CoeffA lam Δ s n‖ ^ 2 + ‖u2CoeffB lam Δ s n‖ ^ 2 = 1 := by
  have hU := norm_U2 lam Δ s (fockState 0 n)
  rw [norm_fockState] at hU
  have hsq : ‖U2 lam Δ s (fockState 0 n)‖ ^ 2 = 1 := by rw [hU, one_pow]
  rw [U2_fockState_zero] at hsq
  have horth :
      ⟪u2CoeffA lam Δ s n • fockState 0 n, u2CoeffB lam Δ s n • fockState 1 (n + 1)⟫_ℂ = 0 := by
    rw [spinBoson_inner_smul_left, spinBoson_inner_smul_right,
      (orthonormal_iff_ite.mp orthonormal_fockState) (0, n) (1, n + 1)]
    simp
  rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero, norm_smul, norm_smul,
    norm_fockState, norm_fockState, mul_one, mul_one] at hsq
  exact hsq

private theorem fockCore_zero_eq (n : ℕ) : fockCore 0 n = e₁ ⊗ₜ[ℂ] hermiteSchwartzC n := by
  rw [fockCore_def]
  congr 1; ext i; fin_cases i <;> simp

private theorem fockCore_one_eq (n : ℕ) : fockCore 1 n = e₂ ⊗ₜ[ℂ] hermiteSchwartzC n := by
  rw [fockCore_def]
  congr 1; ext i; fin_cases i <;> simp

private theorem norm_XCore_coreU2Flow_fockCore_zero_le (lam ω Ω s : ℝ) (hlam : 0 ≤ lam)
    (hω : 0 < ω) {n : ℕ} (hn : 2 ≤ n) :
    ‖coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s (fockCore 0 n)))‖ ≤
      (lam * |Real.sin (s * ω)| / ω) *
        (|Ω - ω| * Real.sqrt ((n : ℝ) + 2) +
          lam * Real.sqrt 3 * Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
  set Δ : ℝ := Ω - ω
  set a : ℂ := u2CoeffA lam Δ s n
  set b : ℂ := u2CoeffB lam Δ s n
  set E : ℂ := Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ))
  set Em : ℂ := Complex.exp (-(Complex.I * (s : ℂ) * (ω : ℂ)))
  have hE_norm : ‖E‖ = 1 := by
    dsimp only [E]
    rw [show Complex.I * (s : ℂ) * (ω : ℂ) = Complex.I * ((s * ω : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hEm_norm : ‖Em‖ = 1 := by
    dsimp only [Em]
    rw [show -(Complex.I * (s : ℂ) * (ω : ℂ)) = Complex.I * ((-(s * ω) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal]
  set T₁ : SpinBosonH :=
    e₁ ⊗ₜ[ℂ] (-(E * b) • toL2CLM (createCLM (hermiteSchwartzC (n + 1)))) +
      e₂ ⊗ₜ[ℂ] ((Em * a) • toL2CLM (annihilCLM (hermiteSchwartzC n)))
  set v₁ : L2C :=
    (a * E) • toL2CLM (createCLM (createCLM (hermiteSchwartzC n))) -
      (a * Em) • toL2CLM (annihilCLM (annihilCLM (hermiteSchwartzC n))) -
      (a * E) • toL2CLM (numberCLM (hermiteSchwartzC n))
  set v₂ : L2C :=
    -((b * E) • toL2CLM (createCLM (createCLM (hermiteSchwartzC (n + 1))))) +
      (b * Em) • toL2CLM (annihilCLM (annihilCLM (hermiteSchwartzC (n + 1)))) -
      (b * Em) • toL2CLM (annihilCLM (createCLM (hermiteSchwartzC (n + 1))))
  set T₂ : SpinBosonH := e₁ ⊗ₜ[ℂ] v₁ + e₂ ⊗ₜ[ℂ] v₂
  have hXeq : coreToHilbert (XCore lam ω Ω s (coreU2Flow lam Δ s (fockCore 0 n))) =
      (-((lam * Real.sin (s * ω) / ω : ℝ) : ℂ)) • ((Δ : ℂ) • T₁ + (lam : ℂ) • T₂) := by
    rw [XCore_eq lam ω Ω s, coreU2Flow_fockCore_zero, fockCore_zero_eq, fockCore_one_eq]
    dsimp only [T₁, T₂, v₁, v₂, E, Em, Δ, a, b]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, sub_apply,
      add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, coreTensorOp_tmul,
      map_add, map_sub, map_smul, map_neg, sigmaPlus_e₁, sigmaPlus_e₂, sigmaMinus_e₁,
      sigmaMinus_e₂, projPlus_e₁, projPlus_e₂, projMinus_e₁, projMinus_e₂,
      TensorProduct.zero_tmul, smul_zero, zero_add, sub_zero, neg_zero, add_zero,
      coreToHilbert_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      TensorProduct.tmul_neg]
    module
  have hT1_bd : ‖T₁‖ ≤ Real.sqrt ((n : ℝ) + 2) := by
    have hsq : ‖T₁‖ ^ 2 ≤ (Real.sqrt ((n : ℝ) + 2)) ^ 2 := by
      dsimp only [T₁]
      rw [norm_sq_e1_add_e2_tmul']
      simp only [createCLM_hermiteSchwartzC, annihilCLM_hermiteSchwartzC, map_smul,
        toL2CLM_hermiteSchwartzC, smul_smul, norm_smul, norm_mul, norm_neg, hE_norm, hEm_norm,
        one_mul, TauCeti.norm_hermiteFunctionLp, mul_one, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, Nat.cast_add, Nat.cast_one]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      have hab := norm_u2Coeff_sq_zero' lam Δ s n
      change ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 at hab
      nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hv1_sq : ‖v₁‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 * (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    have hv1_eq : v₁ =
        (a * E * ((Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 2) : ℝ) : ℂ)) •
            TauCeti.hermiteFunctionLp ℂ (n + 2) +
          (-(a * Em * ((Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) - 1) : ℝ) : ℂ))) •
            TauCeti.hermiteFunctionLp ℂ (n - 2) +
          (-(a * E * (n : ℂ))) • TauCeti.hermiteFunctionLp ℂ n := by
      dsimp only [v₁]
      simp only [createCLM_hermiteSchwartzC, annihilCLM_hermiteSchwartzC,
        numberCLM_hermiteSchwartzC, map_smul, toL2CLM_hermiteSchwartzC, Nat.cast_add,
        Nat.cast_one, hsub1_cast]
      rw [show n - 1 - 1 = n - 2 by omega, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
      push_cast
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul]
      simp only [smul_smul]
      refine congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring)))
        (congrArg (· • _) (by ring))
    rw [hv1_eq, norm_sq_add_three_hermite (n + 2) (n - 2) n (by omega) (by omega) (by omega)]
    simp only [norm_neg, norm_mul, hE_norm, hEm_norm, mul_one, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]
    have hpoly : ((n : ℝ) + 1) * ((n : ℝ) + 2) + (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) ^ 2 ≤
        3 * (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by nlinarith
    nlinarith [sq_nonneg ‖a‖]
  have hv2_sq : ‖v₂‖ ^ 2 ≤ 3 * ‖b‖ ^ 2 * (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    have hv2_eq : v₂ =
        (-(b * E * ((Real.sqrt ((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 3) : ℝ) : ℂ))) •
            TauCeti.hermiteFunctionLp ℂ (n + 3) +
          (b * Em * ((Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n : ℝ) : ℝ) : ℂ)) •
            TauCeti.hermiteFunctionLp ℂ (n - 1) +
          (-(b * Em * (((n : ℝ) + 2 : ℝ) : ℂ))) • TauCeti.hermiteFunctionLp ℂ (n + 1) := by
      dsimp only [v₂]
      simp only [createCLM_hermiteSchwartzC, annihilCLM_hermiteSchwartzC,
        map_smul, toL2CLM_hermiteSchwartzC, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      have hsq2 : Real.sqrt ((n : ℝ) + 2) * Real.sqrt ((n : ℝ) + 2) = (n : ℝ) + 2 :=
        Real.mul_self_sqrt (by positivity)
      have hc : (Real.sqrt ((n : ℝ) + 2) : ℂ) * (Real.sqrt ((n : ℝ) + 2) : ℂ) =
          (((n : ℝ) + 2 : ℝ) : ℂ) := by exact_mod_cast hsq2
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
        show (n : ℝ) + 2 + 1 = (n : ℝ) + 3 by ring, sub_eq_add_neg, ← neg_smul, ← neg_smul]
      simp only [smul_smul]
      push_cast
      refine congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring)))
        (congrArg (· • _) ?_)
      rw [hc]; push_cast; ring
    rw [hv2_eq,
      norm_sq_add_three_hermite (n + 3) (n - 1) (n + 1) (by omega) (by omega) (by omega)]
    simp only [norm_neg, norm_mul, hE_norm, hEm_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hpoly : ((n : ℝ) + 2) * ((n : ℝ) + 3) + ((n : ℝ) + 1) * (n : ℝ) + ((n : ℝ) + 2) ^ 2 ≤
        3 * (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by nlinarith
    nlinarith [sq_nonneg ‖b‖]
  have hT2_bd : ‖T₂‖ ≤ Real.sqrt 3 * Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    have hsq : ‖T₂‖ ^ 2 ≤ (Real.sqrt 3 * Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3))) ^ 2 := by
      dsimp only [T₂]
      rw [norm_sq_e1_add_e2_tmul', mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity)]
      have hab := norm_u2Coeff_sq_zero' lam Δ s n
      change ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 at hab
      calc ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2
          ≤ 3 * ‖a‖ ^ 2 * (((n : ℝ) + 2) * ((n : ℝ) + 3)) +
              3 * ‖b‖ ^ 2 * (((n : ℝ) + 2) * ((n : ℝ) + 3)) := add_le_add hv1_sq hv2_sq
        _ = 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2) * (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by ring
        _ = 3 * (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by rw [hab, mul_one]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [hXeq, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg hlam, abs_of_pos hω]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖(Δ : ℂ) • T₁ + (lam : ℂ) • T₂‖
      ≤ ‖(Δ : ℂ) • T₁‖ + ‖(lam : ℂ) • T₂‖ := norm_add_le _ _
    _ = |Δ| * ‖T₁‖ + lam * ‖T₂‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hlam]
    _ ≤ |Δ| * Real.sqrt ((n : ℝ) + 2) +
          lam * (Real.sqrt 3 * Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by gcongr
    _ = |Ω - ω| * Real.sqrt ((n : ℝ) + 2) +
          lam * Real.sqrt 3 * Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
        dsimp only [Δ]; ring

private theorem integral_sin_mul_omega' (ω t : ℝ) (hω : ω ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.sin (s * ω) = (1 - Real.cos (t * ω)) / ω := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ ↦ -(Real.cos (x * ω) / ω)) (Real.sin (s * ω)) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ ↦ x * ω) ω s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const ω
    have hcos := (Real.hasDerivAt_cos (s * ω)).comp s hlin
    have hdiv : HasDerivAt (fun x : ℝ ↦ -(Real.cos (x * ω) / ω))
        (-(-Real.sin (s * ω) * ω / ω)) s :=
      (hcos.div_const ω).neg
    exact hdiv.congr_deriv (by field_simp [hω])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 t)
  rw [hftc, zero_mul, Real.cos_zero]
  ring

private theorem fockCore_zero_lower_bound (lam ω Ω : ℝ) (hlam : 0 < lam) (hω : 0 < ω)
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / ω) :
    (lam / ω) * Real.sin (t * ω) * Real.sqrt ((n : ℝ) - 1) -
        (lam / ω ^ 2) * (1 - Real.cos (t * ω)) *
          (|Ω - ω| * Real.sqrt ((n : ℝ) + 2) +
            lam * Real.sqrt 3 * Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3))) ≤
      ‖(evolH lam ω Ω t - evolHRWA lam ω Ω t) (fockState 0 n)‖ := by
  rw [sub_apply, norm_evolH_sub_evolHRWA, ← coreToHilbert_fockCore, ← sub_apply,
    U2_sub_U1_eq_intparts lam ω Ω hω.ne' (fockCore 0 n) t]
  set B : ℝ := |Ω - ω| * Real.sqrt ((n : ℝ) + 2) +
    lam * Real.sqrt 3 * Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3))
  have hB : 0 ≤ B := by positivity
  set v₁ : SpinBosonH :=
    -(Complex.I) • coreToHilbert (S21Core lam ω t (coreU2Flow lam (Ω - ω) t (fockCore 0 n)))
  set v₂ : SpinBosonH := ∫ s in (0 : ℝ)..t, U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
    (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s (fockCore 0 n)))))
  have hrev : ‖v₁‖ - ‖v₂‖ ≤ ‖v₁ + v₂‖ := by
    have := norm_sub_le (v₁ + v₂) v₂
    rw [add_sub_cancel_right] at this
    linarith
  have htω0 : 0 ≤ t * ω := mul_nonneg ht0 hω.le
  have htωpi : t * ω ≤ Real.pi := (le_div_iff₀ hω).mp htpi
  have hsin_t : 0 ≤ Real.sin (t * ω) := Real.sin_nonneg_of_nonneg_of_le_pi htω0 htωpi
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hmax : max ((n : ℝ) - 1) 0 = (n : ℝ) - 1 := max_eq_left (by linarith)
  have hv1 : (lam / ω) * Real.sin (t * ω) * Real.sqrt ((n : ℝ) - 1) ≤ ‖v₁‖ := by
    dsimp only [v₁]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    have hge := norm_S21Core_coreU2Flow_ge lam ω (Ω - ω) t hlam.le hω hsin_t (fockCore 0 n)
    rwa [norm_numberSubOnePosSqrtOp_fockCore, hmax] at hge
  have hv2 : ‖v₂‖ ≤ (lam / ω ^ 2) * (1 - Real.cos (t * ω)) * B := by
    have hcontX : Continuous (fun s : ℝ ↦
        ‖U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
          (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s (fockCore 0 n)))))‖) := by
      have heq : (fun s : ℝ ↦
            ‖U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
              (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s (fockCore 0 n)))))‖) =
          fun s : ℝ ↦
            ‖coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s (fockCore 0 n)))‖ := by
        ext s; rw [norm_U1, U1_adjoint, ContinuousLinearMap.comp_apply, norm_evolH, norm_evolH0]
      rw [heq]
      exact continuous_norm.comp
        (continuous_coreToHilbert_XCore_coreU2Flow lam ω Ω (fockCore 0 n))
    have hcontSin : Continuous (fun s : ℝ ↦ ((lam / ω) * B) * Real.sin (s * ω)) :=
      continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))
    calc ‖v₂‖
        ≤ ∫ s in (0 : ℝ)..t, ‖U1 lam ω Ω t ((U1 lam ω Ω s).adjoint
            (coreToHilbert (XCore lam ω Ω s (coreU2Flow lam (Ω - ω) s (fockCore 0 n)))))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht0
      _ ≤ ∫ s in (0 : ℝ)..t, ((lam / ω) * B) * Real.sin (s * ω) := by
          refine intervalIntegral.integral_mono_on ht0 (hcontX.intervalIntegrable 0 t)
            (hcontSin.intervalIntegrable 0 t) fun s hs ↦ ?_
          rw [norm_U1, U1_adjoint, ContinuousLinearMap.comp_apply, norm_evolH, norm_evolH0]
          have hs_sin : 0 ≤ Real.sin (s * ω) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hs.1 hω.le)
              ((mul_le_mul_of_nonneg_right hs.2 hω.le).trans htωpi)
          have hbd := norm_XCore_coreU2Flow_fockCore_zero_le lam ω Ω s hlam.le hω hn
          rw [abs_of_nonneg hs_sin] at hbd
          exact hbd.trans_eq (by dsimp only [B]; ring)
      _ = ((lam / ω) * B) * ∫ s in (0 : ℝ)..t, Real.sin (s * ω) :=
          intervalIntegral.integral_const_mul _ _
      _ = ((lam / ω) * B) * ((1 - Real.cos (t * ω)) / ω) := by
          rw [integral_sin_mul_omega' ω t hω.ne']
      _ = (lam / ω ^ 2) * (1 - Real.cos (t * ω)) * B := by ring
  linarith

/-- Main-text short-time operator-norm lower bound (`RWA_22_12_31_arXiv7.tex:308–310`, Eq. `lb`):
for ALL `λ, ω > 0` and ALL `Ω ∈ ℝ`, there exists `t ∈ [0, π / ω]` such that
`1 / 6 ≤ ‖e^{-it H} - e^{-it H_RWA}‖`. -/
theorem exists_time_opNorm_evolH_sub_evolHRWA_ge_one_sixth (lam ω Ω : ℝ)
    (hlam : 0 < lam) (hω : 0 < ω) :
    ∃ t ∈ Set.Icc 0 (Real.pi / ω), (1 / 6 : ℝ) ≤ ‖evolH lam ω Ω t - evolHRWA lam ω Ω t‖ := by
  set g : ℝ := lam / ω
  have hg : 0 < g := div_pos hlam hω
  let A : ℕ → ℝ := fun n ↦ g * Real.sqrt ((n : ℝ) - 1)
  let B : ℕ → ℝ := fun n ↦
    g * ((|Ω - ω| / ω) * Real.sqrt ((n : ℝ) + 2) +
      g * Real.sqrt 3 * Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 3)))
  let L : ℕ → ℝ := fun n ↦ (A n) ^ 2 / (Real.sqrt ((A n) ^ 2 + (B n) ^ 2) + B n)
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hA2_lim : Tendsto (fun n : ℕ ↦ (A n) ^ 2 / (n : ℝ)) atTop (𝓝 (g ^ 2)) := by
    have hev : (fun n : ℕ ↦ (A n) ^ 2 / (n : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦ g ^ 2 * (1 - (n : ℝ)⁻¹) :=
      eventually_atTop.mpr ⟨2, fun n hn ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        dsimp only [A]
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        field_simp [hn_pos.ne']⟩
    refine Tendsto.congr' hev.symm ?_
    simpa using (tendsto_const_nhds (x := g ^ 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  have hA_lim : Tendsto (fun n : ℕ ↦ A n / (n : ℝ)) atTop (𝓝 0) := by
    have hrad : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      have hev : (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ) ^ 2) =ᶠ[atTop]
          fun n : ℕ ↦ (n : ℝ)⁻¹ - ((n : ℝ)⁻¹) ^ 2 :=
        eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          field_simp [hn_pos.ne']⟩
      refine Tendsto.congr' hev.symm ?_
      simpa using hinv.sub (hinv.pow 2)
    have hev : (fun n : ℕ ↦ A n / (n : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦ g * Real.sqrt (((n : ℝ) - 1) / (n : ℝ) ^ 2) :=
      eventually_atTop.mpr ⟨2, fun n hn ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        dsimp only [A]
        rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn_pos.le]
        ring⟩
    refine Tendsto.congr' hev.symm ?_
    simpa using (tendsto_const_nhds (x := g)).mul hrad.sqrt
  have hB_lim : Tendsto (fun n : ℕ ↦ B n / (n : ℝ)) atTop (𝓝 (g ^ 2 * Real.sqrt 3)) := by
    have hrad1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      have hev : (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ) ^ 2) =ᶠ[atTop]
          fun n : ℕ ↦ (n : ℝ)⁻¹ + 2 * ((n : ℝ)⁻¹) ^ 2 :=
        eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          field_simp [hn_pos.ne']⟩
      refine Tendsto.congr' hev.symm ?_
      simpa using hinv.add ((tendsto_const_nhds (x := (2 : ℝ))).mul (hinv.pow 2))
    have hrad2 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2) * ((n : ℝ) + 3)) / (n : ℝ) ^ 2)
        atTop (𝓝 1) := by
      have hev : (fun n : ℕ ↦ (((n : ℝ) + 2) * ((n : ℝ) + 3)) / (n : ℝ) ^ 2) =ᶠ[atTop]
          fun n : ℕ ↦ (1 + 2 * (n : ℝ)⁻¹) * (1 + 3 * (n : ℝ)⁻¹) :=
        eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          field_simp [hn_pos.ne']⟩
      refine Tendsto.congr' hev.symm ?_
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (3 : ℝ))).mul hinv))
    have hev : (fun n : ℕ ↦ B n / (n : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦ g * ((|Ω - ω| / ω) * Real.sqrt (((n : ℝ) + 2) / (n : ℝ) ^ 2) +
          g * Real.sqrt 3 * Real.sqrt ((((n : ℝ) + 2) * ((n : ℝ) + 3)) / (n : ℝ) ^ 2)) :=
      eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        dsimp only [B]
        rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_div' _ (sq_nonneg _),
          Real.sqrt_sq hn_pos.le]
        ring⟩
    refine Tendsto.congr' hev.symm ?_
    have ht := (tendsto_const_nhds (x := g)).mul
      (((tendsto_const_nhds (x := |Ω - ω| / ω)).mul hrad1.sqrt).add
        ((tendsto_const_nhds (x := g * Real.sqrt 3)).mul hrad2.sqrt))
    simpa [Real.sqrt_zero, Real.sqrt_one, sq, mul_assoc] using ht
  have hL_lim : Tendsto L atTop (𝓝 (1 / (2 * Real.sqrt 3))) := by
    have hden_lim : Tendsto (fun n : ℕ ↦
          Real.sqrt ((A n / (n : ℝ)) ^ 2 + (B n / (n : ℝ)) ^ 2) + B n / (n : ℝ))
        atTop (𝓝 (2 * (g ^ 2 * Real.sqrt 3))) := by
      have hsq_lim : Tendsto (fun n : ℕ ↦ (A n / (n : ℝ)) ^ 2 + (B n / (n : ℝ)) ^ 2)
          atTop (𝓝 ((g ^ 2 * Real.sqrt 3) ^ 2)) := by
        simpa using (hA_lim.pow 2).add (hB_lim.pow 2)
      have hsqrt_lim := hsq_lim.sqrt
      rw [Real.sqrt_sq (by positivity)] at hsqrt_lim
      simpa [two_mul] using hsqrt_lim.add hB_lim
    have hden_ne : 2 * (g ^ 2 * Real.sqrt 3) ≠ 0 := by positivity
    have hq_lim := hA2_lim.div hden_lim hden_ne
    have hval : g ^ 2 / (2 * (g ^ 2 * Real.sqrt 3)) = 1 / (2 * Real.sqrt 3) := by
      field_simp [hg.ne']
    rw [hval] at hq_lim
    have hev : L =ᶠ[atTop] fun n : ℕ ↦
        (A n ^ 2 / (n : ℝ)) /
          (Real.sqrt ((A n / (n : ℝ)) ^ 2 + (B n / (n : ℝ)) ^ 2) + B n / (n : ℝ)) :=
      eventually_atTop.mpr ⟨2, fun n hn ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        dsimp only [L]
        have hsq : Real.sqrt ((A n / (n : ℝ)) ^ 2 + (B n / (n : ℝ)) ^ 2) =
            Real.sqrt (A n ^ 2 + B n ^ 2) / (n : ℝ) := by
          rw [show (A n / (n : ℝ)) ^ 2 + (B n / (n : ℝ)) ^ 2 =
                (A n ^ 2 + B n ^ 2) / (n : ℝ) ^ 2 by ring,
            Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn_pos.le]
        rw [hsq]
        field_simp [hn_pos.ne']⟩
    exact hq_lim.congr' hev.symm
  have hlt_sixth : (1 / 6 : ℝ) < 1 / (2 * Real.sqrt 3) := by
    rw [one_div_lt_one_div (by norm_num) (by positivity)]
    have hsq : (2 * Real.sqrt 3) ^ 2 < (6 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hev_ge := (hL_lim.eventually (Ioi_mem_nhds hlt_sixth)).and (eventually_ge_atTop 2)
  obtain ⟨N, hLN, hN2⟩ := hev_ge.exists
  have hApos : 0 < A N := by
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    dsimp only [A]; exact mul_pos hg (Real.sqrt_pos.mpr (by linarith))
  have hBpos : 0 < B N := by
    dsimp only [B]
    have hKpos : 0 < ((N : ℝ) + 2) * ((N : ℝ) + 3) := by positivity
    positivity
  set R : ℝ := Real.sqrt (A N ^ 2 + B N ^ 2)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  set u : ℝ := B N / R
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp only [u]
    rw [div_le_one hRpos]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (A N)])
  set t : ℝ := Real.arccos u / ω
  have ht_mem : t ∈ Set.Icc 0 (Real.pi / ω) :=
    ⟨div_nonneg (Real.arccos_nonneg u) hω.le,
      div_le_div_of_nonneg_right (Real.arccos_le_pi u) hω.le⟩
  have hcos : Real.cos (t * ω) = u := by
    rw [show t * ω = Real.arccos u from div_mul_cancel₀ _ hω.ne',
      Real.cos_arccos (by linarith) hu1]
  have h1u2 : 1 - u ^ 2 = (A N) ^ 2 / R ^ 2 := by
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hRpos.ne']
    ring
  have hsin : Real.sin (t * ω) = A N / R := by
    rw [show t * ω = Real.arccos u from div_mul_cancel₀ _ hω.ne',
      Real.sin_arccos, h1u2, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hApos.le, Real.sqrt_sq hRpos.le]
  have heval : A N * Real.sin (t * ω) - B N * (1 - Real.cos (t * ω)) = L N := by
    have hR2 : R ^ 2 = A N ^ 2 + B N ^ 2 := Real.sq_sqrt (by positivity)
    have hRB : R + B N ≠ 0 := by positivity
    rw [hsin, hcos]
    dsimp only [L, u]
    calc A N * (A N / R) - B N * (1 - B N / R)
        = (A N ^ 2 + B N ^ 2) / R - B N := by ring
      _ = R ^ 2 / R - B N := by rw [hR2]
      _ = R - B N := by field_simp [hRpos.ne']
      _ = (R ^ 2 - B N ^ 2) / (R + B N) := by field_simp [hRB]; ring
      _ = A N ^ 2 / (R + B N) := by rw [hR2]; ring
  have hlb := fockCore_zero_lower_bound lam ω Ω hlam hω hN2 ht_mem.1 ht_mem.2
  have hAB_match :
      (lam / ω) * Real.sin (t * ω) * Real.sqrt ((N : ℝ) - 1) -
          (lam / ω ^ 2) * (1 - Real.cos (t * ω)) *
            (|Ω - ω| * Real.sqrt ((N : ℝ) + 2) +
              lam * Real.sqrt 3 * Real.sqrt (((N : ℝ) + 2) * ((N : ℝ) + 3))) =
        A N * Real.sin (t * ω) - B N * (1 - Real.cos (t * ω)) := by
    dsimp only [A, B, g]; ring
  rw [hAB_match] at hlb
  have hop := ContinuousLinearMap.le_opNorm (evolH lam ω Ω t - evolHRWA lam ω Ω t)
    (fockState 0 N)
  rw [norm_fockState, mul_one] at hop
  exact ⟨t, ht_mem, hLN.le.trans (heval.symm.trans_le (hlb.trans hop))⟩

end Papers.arxiv_2301_02269
