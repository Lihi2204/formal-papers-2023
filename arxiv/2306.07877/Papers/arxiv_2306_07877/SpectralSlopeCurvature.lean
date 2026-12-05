module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Goldwurm, Marco Vignati,
   "Large deviation properties for pattern statistics in primitive rational models",
   arXiv:2306.07877, https://arxiv.org/abs/2306.07877, DOI:
   https://doi.org/10.1016/j.tcs.2024.115055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07877.PerronFrobenius

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-Perron Slope and Strict Curvature Positivity

This module formalizes the first- and second-order spectral invariants `β(t)` and `γ(t)` and
strict variance positivity `γ(t) > 0` from Section 4 and Section 5 of Massimiliano Goldwurm and
Marco Vignati, *Large deviation properties for pattern statistics in primitive rational models*
(`arXiv:2306.07877`):

1. **Log-Perron slope `β(t)`** (`logPerronSlope`):
   for an admissible linear representation `R` with primitive total matrix `A + B`:
   - `logPerronSlope t = deriv R.perronEig t / R.perronEig t` equals
     `(v_t' (e^t A) u_t) / (v_t' (e^t A + B) u_t)` (`logPerronSlope_eq_dotProduct`) and lies
     strictly in `(0, 1)` for every `t : ℝ` (`logPerronSlope_mem_Ioo`).
2. **Log-Perron curvature `γ(t) = β'(t) > 0`** (`logPerronCurvature`):
   - `logPerronCurvature t = deriv R.logPerronSlope t` equals
     `y''(t)/y(t) - (y'(t)/y(t))^2` (`logPerronCurvature_eq_deriv_deriv_perronEig`).
   - Via an exact sum-of-squares identity along a normalized real-analytic Perron eigenvector
     branch, we prove `γ(t) ≥ 0` and rule out `γ(t) = 0` using primitivity of `A + B` and
     `0 < β(t) < 1`, establishing `0 < logPerronCurvature t` unconditionally for all `t : ℝ`
     (`logPerronCurvature_pos`), and hence strict monotonicity `StrictMono R.logPerronSlope`
     (`strictMono_logPerronSlope`).

## Main declarations

* `RationalLinearRep.logPerronSlope`, `RationalLinearRep.logPerronSlope_def`,
  `RationalLinearRep.analyticAt_logPerronSlope`, `RationalLinearRep.logPerronSlope_eq_dotProduct`,
  `RationalLinearRep.logPerronSlope_mem_Ioo`
* `RationalLinearRep.logPerronCurvature`, `RationalLinearRep.logPerronCurvature_def`,
  `RationalLinearRep.analyticAt_logPerronCurvature`,
  `RationalLinearRep.logPerronCurvature_eq_deriv_deriv_perronEig`,
  `RationalLinearRep.logPerronCurvature_pos`, `RationalLinearRep.strictMono_logPerronSlope`

## Source correspondence

Corresponds to Section 4 (lines 433–438) and Section 5 (lines 478–525, equations
`\label{betadit2}`) of `main.tex`:
* First-order slope `β(t)`:
  `logPerronSlope`, `logPerronSlope_eq_dotProduct`, `logPerronSlope_mem_Ioo`.
* Second-order curvature `γ(t) > 0` (`\label{gammaditipos}`, item 2)):
  `logPerronCurvature`, `logPerronCurvature_eq_deriv_deriv_perronEig`, `logPerronCurvature_pos`,
  `strictMono_logPerronSlope`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Topology
open scoped BigOperators

namespace Papers.arxiv_2306_07877.RationalLinearRep

variable {m : ℕ} (R : RationalLinearRep m)

/-! ### 1. Log-Perron Slope `β(t)` and Strict Positivity of `γ(t) = β'(t)` -/

section SlopeAndCurvature

/-- The log-Perron slope `β(t) = y'(t) / y(t)` for `y(t) = R.perronEig t`. -/
noncomputable def logPerronSlope (t : ℝ) : ℝ :=
  deriv R.perronEig t / R.perronEig t

theorem logPerronSlope_def (t : ℝ) :
    R.logPerronSlope t = deriv R.perronEig t / R.perronEig t := rfl

/-- `R.logPerronSlope` is real-analytic at every `t : ℝ`. -/
theorem analyticAt_logPerronSlope (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t : ℝ) : AnalyticAt ℝ R.logPerronSlope t :=
  (R.analyticAt_perronEig hR hprim t).deriv.div (R.analyticAt_perronEig hR hprim t)
    (R.perronEig_pos hR hprim t).ne'

/-- Exact eigenvector ratio formula `\label{betadit2}`:
`β(t) = (v_t' (e^t A) u_t) / (v_t' (e^t A + B) u_t)`. -/
theorem logPerronSlope_eq_dotProduct (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    {t : ℝ} {u v : Fin m → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hvu : v ⬝ᵥ u = 1)
    (hMu : R.realWeightedMatrix t *ᵥ u = R.perronEig t • u)
    (hvM : v ᵥ* R.realWeightedMatrix t = R.perronEig t • v) :
    R.logPerronSlope t =
      (v ⬝ᵥ ((Real.exp t • R.matA) *ᵥ u)) / (v ⬝ᵥ (R.realWeightedMatrix t *ᵥ u)) := by
  have hden : v ⬝ᵥ (R.realWeightedMatrix t *ᵥ u) = R.perronEig t := by
    rw [hMu, dotProduct_smul, smul_eq_mul, hvu, mul_one]
  rw [logPerronSlope_def, R.deriv_perronEig_eq hR hprim hu hv hvu hMu hvM, hden]

private lemma exists_pos_entry_of_ne_zero {M : Matrix (Fin m) (Fin m) ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) (hne : M ≠ 0) : ∃ i j : Fin m, 0 < M i j := by
  have hex : ∃ i j : Fin m, M i j ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hne (Matrix.ext hnone)
  obtain ⟨i₀, j₀, hij⟩ := hex
  exact ⟨i₀, j₀, lt_of_le_of_ne (hnn i₀ j₀) hij.symm⟩

/-- Strict bounds `\label{betadit3}`: `0 < β(t) < 1` for every `t : ℝ`. -/
theorem logPerronSlope_mem_Ioo (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t : ℝ) : R.logPerronSlope t ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨u, v, hu, hv, hvu, hMu, hvM⟩ := R.exists_perronEigenvectors hR hprim t
  rw [R.logPerronSlope_eq_dotProduct hR hprim hu hv hvu hMu hvM]
  have hsum : v ⬝ᵥ (R.realWeightedMatrix t *ᵥ u) =
      v ⬝ᵥ ((Real.exp t • R.matA) *ᵥ u) + v ⬝ᵥ (R.matB *ᵥ u) := by
    rw [realWeightedMatrix_def, Matrix.add_mulVec, dotProduct_add]
  have hA_pos : 0 < v ⬝ᵥ ((Real.exp t • R.matA) *ᵥ u) := by
    obtain ⟨i₀, j₀, hij_pos⟩ := exists_pos_entry_of_ne_zero R.matA_nonneg hR.matA_ne_zero
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ ↦
      mul_nonneg (hv i).le (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (Real.exp_pos t).le (R.matA_nonneg i j)) (hu j).le))
      (Finset.mem_univ i₀))
    exact mul_pos (hv i₀) (lt_of_lt_of_le (mul_pos (mul_pos (Real.exp_pos t) hij_pos) (hu j₀))
      (Finset.single_le_sum (fun j _ ↦
        mul_nonneg (mul_nonneg (Real.exp_pos t).le (R.matA_nonneg i₀ j)) (hu j).le)
        (Finset.mem_univ j₀)))
  have hB_pos : 0 < v ⬝ᵥ (R.matB *ᵥ u) := by
    obtain ⟨i₀, j₀, hij_pos⟩ := exists_pos_entry_of_ne_zero R.matB_nonneg hR.matB_ne_zero
    simp only [dotProduct, Matrix.mulVec]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ ↦
      mul_nonneg (hv i).le (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (R.matB_nonneg i j) (hu j).le)) (Finset.mem_univ i₀))
    exact mul_pos (hv i₀) (lt_of_lt_of_le (mul_pos hij_pos (hu j₀))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (R.matB_nonneg i₀ j) (hu j).le)
        (Finset.mem_univ j₀)))
  rw [hsum]
  exact ⟨div_pos hA_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- The log-Perron curvature `γ(t) = β'(t)`. -/
noncomputable def logPerronCurvature (t : ℝ) : ℝ :=
  deriv R.logPerronSlope t

theorem logPerronCurvature_def (t : ℝ) :
    R.logPerronCurvature t = deriv R.logPerronSlope t := rfl

/-- `R.logPerronCurvature` is real-analytic at every `t : ℝ`. -/
theorem analyticAt_logPerronCurvature (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t : ℝ) : AnalyticAt ℝ R.logPerronCurvature t :=
  (R.analyticAt_logPerronSlope hR hprim t).deriv

/-- Derivative formula `\label{gammaditipos}`:
`γ(t) = y''(t) / y(t) - (y'(t) / y(t)) ^ 2`. -/
theorem logPerronCurvature_eq_deriv_deriv_perronEig (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (t : ℝ) :
    R.logPerronCurvature t =
      deriv (deriv R.perronEig) t / R.perronEig t - (deriv R.perronEig t / R.perronEig t) ^ 2 := by
  have hy_an := R.analyticAt_perronEig hR hprim t
  have hy_pos := R.perronEig_pos hR hprim t
  have hdiv : HasDerivAt (fun s ↦ deriv R.perronEig s / R.perronEig s)
      ((deriv (deriv R.perronEig) t * R.perronEig t - deriv R.perronEig t * deriv R.perronEig t) /
        R.perronEig t ^ 2) t :=
    hy_an.deriv.differentiableAt.hasDerivAt.div hy_an.differentiableAt.hasDerivAt hy_pos.ne'
  rw [logPerronCurvature_def, show R.logPerronSlope = fun s ↦ deriv R.perronEig s / R.perronEig s
    from rfl, hdiv.deriv]
  field_simp [hy_pos.ne']

private lemma logPerronCurvature_eq_sum_sq (hR : R.IsAdmissible)
    (hprim : R.totalMatrix.IsPrimitive) (t₀ : ℝ) :
    ∃ (u v g : Fin m → ℝ),
      (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ v ⬝ᵥ u = 1 ∧
      R.logPerronCurvature t₀ =
        (R.perronEig t₀)⁻¹ *
          (∑ i : Fin m, ∑ j : Fin m,
            v i * (Real.exp t₀ * R.matA i j) * u j *
              (1 - R.logPerronSlope t₀ + g j - g i) ^ 2 +
           ∑ i : Fin m, ∑ j : Fin m,
            v i * R.matB i j * u j *
              (-R.logPerronSlope t₀ + g j - g i) ^ 2) := by
  have : Nonempty (Fin m) := hR.nonempty_fin
  obtain ⟨δ, _, uC, _, _, _, hδ, _, _, _, hu_an, _, hprop, hy_real, hu_real, _⟩ :=
    R.exists_holomorphic_perron_branch hR hprim t₀
  have hprim₀ := R.isPrimitive_realWeightedMatrix hprim t₀
  have hy_pos : 0 < R.perronEig t₀ := R.perronEig_pos hR hprim t₀
  obtain ⟨u₀, v₀, hu₀_pos, hv₀_pos, hvu₀, hMu₀, hvM₀⟩ := R.exists_perronEigenvectors hR hprim t₀
  let uR : ℝ → Fin m → ℝ := fun t i ↦ (uC (t : ℂ) i).re
  have huR_an : AnalyticAt ℝ uR t₀ :=
    AnalyticAt.pi fun i ↦
      ((analyticAt_pi_iff.mp (hu_an (t₀ : ℂ) (Metric.mem_ball_self hδ)) i)).re_ofReal
  have hy_an_at := R.analyticAt_perronEig hR hprim t₀
  have hy_ev_an : ∀ᶠ t : ℝ in 𝓝 t₀, AnalyticAt ℝ R.perronEig t := hy_an_at.eventually_analyticAt
  have hev_eig : (fun t ↦ R.realWeightedMatrix t *ᵥ uR t) =ᶠ[𝓝 t₀]
      fun t ↦ R.perronEig t • uR t := by
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
    have hmem : (t : ℂ) ∈ Metric.ball (t₀ : ℂ) δ := by
      simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using ht
    have hRu := (hprop (t : ℂ) hmem).2.2.1
    have huy := hy_real t hmem
    have hur := (hu_real t hmem).1
    ext i
    have hi := congrArg Complex.re (congrFun hRu i)
    have huC_eq : uC (t : ℂ) = Complex.ofReal ∘ uR t := funext fun j ↦
      Complex.ext rfl (hur j).2
    rw [R.complexWeightedMatrix_ofReal t, huy, huC_eq] at hi
    simpa [Matrix.mulVec, dotProduct] using hi
  obtain ⟨c, hc_eq⟩ :=
    hprim₀.isIrreducible.exists_eq_smul_of_mulVec_eq_smul hu₀_pos hMu₀ hev_eig.self_of_nhds
  have hc_pos : 0 < c := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin m)›
    have hcu : uR t₀ i₀ = c * u₀ i₀ := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hc_eq i₀
    have hur₀ := (hu_real t₀ (Metric.mem_ball_self hδ)).1 i₀
    exact pos_of_mul_pos_left (by simpa [uR, ← hcu] using hur₀.1) (hu₀_pos i₀).le
  let dotFun : ℝ → ℝ := fun t ↦ v₀ ⬝ᵥ uR t
  have hdot_an : AnalyticAt ℝ dotFun t₀ := by
    simp only [dotFun, dotProduct]
    exact Finset.analyticAt_fun_sum _ fun i _ ↦
      analyticAt_const.mul ((analyticAt_pi_iff.mp huR_an) i)
  have hdot_0 : dotFun t₀ = c := by
    simp only [dotFun, hc_eq, dotProduct_smul, smul_eq_mul, hvu₀, mul_one]
  let uN : ℝ → Fin m → ℝ := fun t i ↦ (dotFun t)⁻¹ * uR t i
  have huN_an : AnalyticAt ℝ uN t₀ :=
    AnalyticAt.pi fun i ↦
      (hdot_an.inv (by rw [hdot_0]; exact hc_pos.ne')).mul ((analyticAt_pi_iff.mp huR_an) i)
  have huN_diff : DifferentiableAt ℝ uN t₀ := huN_an.differentiableAt
  have huN'_diff : DifferentiableAt ℝ (deriv uN) t₀ := huN_an.deriv.differentiableAt
  have huN_ev_diff : ∀ᶠ t : ℝ in 𝓝 t₀, DifferentiableAt ℝ uN t :=
    huN_an.eventually_analyticAt.mono fun t ht ↦ ht.differentiableAt
  have huN₀ : uN t₀ = u₀ := by
    ext i
    have hi := congrFun hc_eq i
    simp only [uN, hdot_0, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  have hdot_uN_ev : (fun t ↦ v₀ ⬝ᵥ uN t) =ᶠ[𝓝 t₀] fun _ ↦ (1 : ℝ) := by
    have hdot_ne : ∀ᶠ t in 𝓝 t₀, dotFun t ≠ 0 :=
      hdot_an.continuousAt.eventually_ne (by rw [hdot_0]; exact hc_pos.ne')
    filter_upwards [hdot_ne] with t hdt
    simp only [uN, dotProduct]
    calc ∑ i : Fin m, v₀ i * ((dotFun t)⁻¹ * uR t i)
        = (dotFun t)⁻¹ * ∑ i : Fin m, v₀ i * uR t i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 := inv_mul_cancel₀ hdt
  have hev_uN_eig : (fun t ↦ R.realWeightedMatrix t *ᵥ uN t) =ᶠ[𝓝 t₀]
      fun t ↦ R.perronEig t • uN t := by
    filter_upwards [hev_eig] with t ht
    ext i
    have hi := congrFun ht i
    simp only [uN, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi ⊢
    calc ∑ j : Fin m, R.realWeightedMatrix t i j * ((dotFun t)⁻¹ * uR t j)
        = (dotFun t)⁻¹ * ∑ j : Fin m, R.realWeightedMatrix t i j * uR t j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = R.perronEig t * ((dotFun t)⁻¹ * uR t i) := by rw [hi]; ring
  have hv₀_uN' : v₀ ⬝ᵥ deriv uN t₀ = 0 := by
    have hd : HasDerivAt (fun t ↦ v₀ ⬝ᵥ uN t) (v₀ ⬝ᵥ deriv uN t₀) t₀ := by
      simp only [dotProduct]
      exact HasDerivAt.fun_sum fun i _ ↦
        ((hasDerivAt_pi.mp huN_diff.hasDerivAt) i).const_mul (v₀ i)
    exact hd.unique ((hasDerivAt_const t₀ (1 : ℝ)).congr_of_eventuallyEq hdot_uN_ev)
  have hv₀_uN'' : v₀ ⬝ᵥ deriv (deriv uN) t₀ = 0 := by
    have hdot_uN'_ev : (fun t ↦ v₀ ⬝ᵥ deriv uN t) =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hdot_uN_ev.deriv, huN_ev_diff] with t ht hdt
      have hd : HasDerivAt (fun s ↦ v₀ ⬝ᵥ uN s) (v₀ ⬝ᵥ deriv uN t) t := by
        simp only [dotProduct]
        exact HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_pi.mp hdt.hasDerivAt) i).const_mul (v₀ i)
      rw [← hd.deriv, ht, deriv_const]
    have hd2 : HasDerivAt (fun t ↦ v₀ ⬝ᵥ deriv uN t) (v₀ ⬝ᵥ deriv (deriv uN) t₀) t₀ := by
      simp only [dotProduct]
      exact HasDerivAt.fun_sum fun i _ ↦
        ((hasDerivAt_pi.mp huN'_diff.hasDerivAt) i).const_mul (v₀ i)
    exact hd2.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hdot_uN'_ev)
  have hd1_ev :
      (fun t ↦ (Real.exp t • R.matA) *ᵥ uN t + R.realWeightedMatrix t *ᵥ deriv uN t) =ᶠ[𝓝 t₀]
      fun t ↦ deriv R.perronEig t • uN t + R.perronEig t • deriv uN t := by
    filter_upwards [hev_uN_eig.deriv, hy_ev_an, huN_ev_diff] with t ht hyt hut
    ext i
    have hti : deriv (fun s ↦ (R.realWeightedMatrix s *ᵥ uN s) i) t =
        deriv (fun s ↦ (R.perronEig s • uN s) i) t := by
      have hL_f : DifferentiableAt ℝ (fun s ↦ R.realWeightedMatrix s *ᵥ uN s) t := by
        rw [differentiableAt_pi]
        intro k
        simp only [Matrix.mulVec, dotProduct, realWeightedMatrix_def, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        exact DifferentiableAt.fun_sum fun j _ ↦
          (((Real.differentiable_exp.differentiableAt).mul_const (R.matA k j)).add_const _).mul
            ((differentiableAt_pi.mp hut) j)
      have hR_f : DifferentiableAt ℝ (fun s ↦ R.perronEig s • uN s) t :=
        hyt.differentiableAt.smul hut
      have h1 := congrFun ht i
      exact ((hasDerivAt_pi.mp hL_f.hasDerivAt) i).deriv.trans
        (h1.trans ((hasDerivAt_pi.mp hR_f.hasDerivAt) i).deriv.symm)
    have hL_i : HasDerivAt (fun s ↦ (R.realWeightedMatrix s *ᵥ uN s) i)
        (((Real.exp t • R.matA) *ᵥ uN t) i + (R.realWeightedMatrix t *ᵥ deriv uN t) i) t := by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
        ← Finset.sum_add_distrib]
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have h1 : HasDerivAt (fun s ↦ R.realWeightedMatrix s i j) (Real.exp t * R.matA i j) t := by
        have heq : (fun s ↦ R.realWeightedMatrix s i j) =
            fun s ↦ Real.exp s * R.matA i j + R.matB i j := funext fun s ↦ by
          simp [realWeightedMatrix_def]
        rw [heq]
        simpa using ((Real.hasDerivAt_exp t).mul_const (R.matA i j)).add_const (R.matB i j)
      simpa [add_comm] using h1.fun_mul ((hasDerivAt_pi.mp hut.hasDerivAt) j)
    have hR_i : HasDerivAt (fun s ↦ (R.perronEig s • uN s) i)
        (deriv R.perronEig t * uN t i + R.perronEig t * deriv uN t i) t := by
      simpa [add_comm, mul_comm] using
        (hyt.differentiableAt.hasDerivAt).fun_mul ((hasDerivAt_pi.mp hut.hasDerivAt) i)
    exact hL_i.deriv.symm.trans (hti.trans hR_i.deriv)
  have hd2_at : ∀ i : Fin m,
      ((Real.exp t₀ • R.matA) *ᵥ uN t₀) i + 2 * ((Real.exp t₀ • R.matA) *ᵥ deriv uN t₀) i +
        (R.realWeightedMatrix t₀ *ᵥ deriv (deriv uN) t₀) i =
      deriv (deriv R.perronEig) t₀ * uN t₀ i + 2 * deriv R.perronEig t₀ * deriv uN t₀ i +
        R.perronEig t₀ * deriv (deriv uN) t₀ i := by
    intro i
    have hL1 : HasDerivAt (fun s ↦ ((Real.exp s • R.matA) *ᵥ uN s) i)
        (((Real.exp t₀ • R.matA) *ᵥ uN t₀) i +
          ((Real.exp t₀ • R.matA) *ᵥ deriv uN t₀) i) t₀ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
        ← Finset.sum_add_distrib]
      exact HasDerivAt.fun_sum fun j _ ↦ by
        simpa [add_comm] using
          ((Real.hasDerivAt_exp t₀).mul_const (R.matA i j)).fun_mul
            ((hasDerivAt_pi.mp huN_diff.hasDerivAt) j)
    have hL2 : HasDerivAt (fun s ↦ (R.realWeightedMatrix s *ᵥ deriv uN s) i)
        (((Real.exp t₀ • R.matA) *ᵥ deriv uN t₀) i +
          (R.realWeightedMatrix t₀ *ᵥ deriv (deriv uN) t₀) i) t₀ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
        ← Finset.sum_add_distrib]
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have h1 : HasDerivAt (fun s ↦ R.realWeightedMatrix s i j) (Real.exp t₀ * R.matA i j) t₀ := by
        have heq : (fun s ↦ R.realWeightedMatrix s i j) =
            fun s ↦ Real.exp s * R.matA i j + R.matB i j := funext fun s ↦ by
          simp [realWeightedMatrix_def]
        rw [heq]
        simpa using ((Real.hasDerivAt_exp t₀).mul_const (R.matA i j)).add_const (R.matB i j)
      simpa [add_comm] using h1.fun_mul ((hasDerivAt_pi.mp huN'_diff.hasDerivAt) j)
    have hR1 : HasDerivAt (fun s ↦ (deriv R.perronEig s • uN s) i)
        (deriv (deriv R.perronEig) t₀ * uN t₀ i + deriv R.perronEig t₀ * deriv uN t₀ i) t₀ := by
      simpa [add_comm, mul_comm] using
        hy_an_at.deriv.differentiableAt.hasDerivAt.fun_mul
          ((hasDerivAt_pi.mp huN_diff.hasDerivAt) i)
    have hR2 : HasDerivAt (fun s ↦ (R.perronEig s • deriv uN s) i)
        (deriv R.perronEig t₀ * deriv uN t₀ i +
          R.perronEig t₀ * deriv (deriv uN) t₀ i) t₀ := by
      simpa [add_comm, mul_comm] using
        hy_an_at.differentiableAt.hasDerivAt.fun_mul ((hasDerivAt_pi.mp huN'_diff.hasDerivAt) i)
    have hev_i : (fun s ↦ ((Real.exp s • R.matA) *ᵥ uN s) i +
          (R.realWeightedMatrix s *ᵥ deriv uN s) i) =ᶠ[𝓝 t₀]
        fun s ↦ (deriv R.perronEig s • uN s) i + (R.perronEig s • deriv uN s) i :=
      hd1_ev.mono fun s hs ↦ congrFun hs i
    have heq := (hL1.fun_add hL2).deriv.symm.trans (hev_i.deriv_eq.trans (hR1.fun_add hR2).deriv)
    linarith
  have h1_at : (Real.exp t₀ • R.matA) *ᵥ u₀ + R.realWeightedMatrix t₀ *ᵥ deriv uN t₀ =
      deriv R.perronEig t₀ • u₀ + R.perronEig t₀ • deriv uN t₀ := by
    simpa [huN₀] using hd1_ev.self_of_nhds
  have hy''_eq : deriv (deriv R.perronEig) t₀ =
      v₀ ⬝ᵥ ((Real.exp t₀ • R.matA) *ᵥ u₀) +
        2 * (v₀ ⬝ᵥ ((Real.exp t₀ • R.matA) *ᵥ deriv uN t₀)) := by
    have h2_vec : (Real.exp t₀ • R.matA) *ᵥ u₀ + (2 : ℝ) • ((Real.exp t₀ • R.matA) *ᵥ deriv uN t₀) +
        R.realWeightedMatrix t₀ *ᵥ deriv (deriv uN) t₀ =
        deriv (deriv R.perronEig) t₀ • u₀ + (2 * deriv R.perronEig t₀) • deriv uN t₀ +
        R.perronEig t₀ • deriv (deriv uN) t₀ := by
      ext i
      have hi := hd2_at i
      rw [huN₀] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      exact hi
    have hdot := congrArg (fun w ↦ v₀ ⬝ᵥ w) h2_vec
    have hv_M_du2 : v₀ ⬝ᵥ (R.realWeightedMatrix t₀ *ᵥ deriv (deriv uN) t₀) =
        R.perronEig t₀ * (v₀ ⬝ᵥ deriv (deriv uN) t₀) := by
      rw [Matrix.dotProduct_mulVec, hvM₀, smul_dotProduct, smul_eq_mul]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hv_M_du2, hv₀_uN', hv₀_uN'',
      hvu₀, mul_zero, mul_one, add_zero] at hdot
    linarith
  set y₀ : ℝ := R.perronEig t₀
  set β : ℝ := R.logPerronSlope t₀
  let u' : Fin m → ℝ := deriv uN t₀
  let g : Fin m → ℝ := fun i ↦ u' i / u₀ i
  have hy₀_ne : y₀ ≠ 0 := hy_pos.ne'
  have hβ_mul : y₀ * β = deriv R.perronEig t₀ := by
    rw [show β = deriv R.perronEig t₀ / y₀ from rfl, mul_div_cancel₀ _ hy₀_ne]
  have hy'_eq : deriv R.perronEig t₀ = v₀ ⬝ᵥ ((Real.exp t₀ • R.matA) *ᵥ u₀) :=
    R.deriv_perronEig_eq hR hprim hu₀_pos hv₀_pos hvu₀ hMu₀ hvM₀
  have hγ_eq : R.logPerronCurvature t₀ =
      β + 2 * y₀⁻¹ * (v₀ ⬝ᵥ ((Real.exp t₀ • R.matA) *ᵥ u')) - β ^ 2 := by
    rw [R.logPerronCurvature_eq_deriv_deriv_perronEig hR hprim t₀]
    change deriv (deriv R.perronEig) t₀ / y₀ - (deriv R.perronEig t₀ / y₀) ^ 2 = _
    rw [hy''_eq, ← hy'_eq, ← hβ_mul]
    field_simp [hy₀_ne]
    ring
  refine ⟨u₀, v₀, g, hu₀_pos, hv₀_pos, hvu₀, ?_⟩
  rw [hγ_eq]
  have hu'_eq_ug : ∀ i : Fin m, u₀ i * g i = u' i := fun i ↦ mul_div_cancel₀ _ (hu₀_pos i).ne'
  have hMu_coord : ∀ i : Fin m,
      ∑ j : Fin m, R.realWeightedMatrix t₀ i j * u₀ j = y₀ * u₀ i := fun i ↦ congrFun hMu₀ i
  have hvM_coord : ∀ j : Fin m,
      ∑ i : Fin m, v₀ i * R.realWeightedMatrix t₀ i j = y₀ * v₀ j := fun j ↦ by
    simpa [Matrix.vecMul, dotProduct] using congrFun hvM₀ j
  have hS1_sum : ∑ i : Fin m, ∑ j : Fin m, v₀ i * (Real.exp t₀ * R.matA i j) * u₀ j =
      y₀ * β := by
    rw [hβ_mul, hy'_eq]
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hS_total : ∑ i : Fin m, ∑ j : Fin m, v₀ i * R.realWeightedMatrix t₀ i j * u₀ j = y₀ := by
    calc ∑ i : Fin m, ∑ j : Fin m, v₀ i * R.realWeightedMatrix t₀ i j * u₀ j
        = ∑ i : Fin m, v₀ i * ∑ j : Fin m, R.realWeightedMatrix t₀ i j * u₀ j :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin m, v₀ i * (y₀ * u₀ i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hMu_coord i]
      _ = y₀ * (v₀ ⬝ᵥ u₀) := by
          rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = y₀ := by rw [hvu₀, mul_one]
  have hAu_sum : ∑ i : Fin m, ∑ j : Fin m,
      v₀ i * (Real.exp t₀ * R.matA i j) * u₀ j * (g j - g i) =
      v₀ ⬝ᵥ ((Real.exp t₀ • R.matA) *ᵥ u') -
        ∑ i : Fin m, v₀ i * ((Real.exp t₀ • R.matA) *ᵥ u₀) i * g i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        calc v₀ i * (Real.exp t₀ * R.matA i j) * u₀ j * g j
            = v₀ i * (Real.exp t₀ * R.matA i j * (u₀ j * g j)) := by ring
          _ = v₀ i * (Real.exp t₀ * R.matA i j * u' j) := by rw [hu'_eq_ug j]
    · simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hM_cross : ∑ i : Fin m, ∑ j : Fin m,
      v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * (g j - g i) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have ht1 : ∑ i : Fin m, ∑ j : Fin m, v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * g j =
        y₀ * (v₀ ⬝ᵥ u') := by
      rw [Finset.sum_comm]
      calc ∑ j : Fin m, ∑ i : Fin m, v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * g j
          = ∑ j : Fin m, (∑ i : Fin m, v₀ i * R.realWeightedMatrix t₀ i j) * (u₀ j * g j) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ j : Fin m, (y₀ * v₀ j) * u' j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hvM_coord j, hu'_eq_ug j]
        _ = y₀ * (v₀ ⬝ᵥ u') := by
            rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have ht2 : ∑ i : Fin m, ∑ j : Fin m, v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * g i =
        y₀ * (v₀ ⬝ᵥ u') := by
      calc ∑ i : Fin m, ∑ j : Fin m, v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * g i
          = ∑ i : Fin m, v₀ i * (∑ j : Fin m, R.realWeightedMatrix t₀ i j * u₀ j) * g i :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : Fin m, v₀ i * (y₀ * u₀ i) * g i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hMu_coord i]
        _ = y₀ * ∑ i : Fin m, v₀ i * (u₀ i * g i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = y₀ * (v₀ ⬝ᵥ u') := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [hu'_eq_ug i]
    rw [ht1, ht2, sub_self]
  have h1_coord : ∀ i : Fin m,
      y₀ * u' i - (R.realWeightedMatrix t₀ *ᵥ u') i =
      ((Real.exp t₀ • R.matA) *ᵥ u₀) i - y₀ * β * u₀ i := fun i ↦ by
    have hi := congrFun h1_at i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [← hβ_mul] at hi
    linarith
  have hM_sq : ∑ i : Fin m, ∑ j : Fin m,
      v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * (g j - g i) ^ 2 =
      2 * ∑ i : Fin m, v₀ i * ((Real.exp t₀ • R.matA) *ᵥ u₀) i * g i := by
    have hexp : ∀ i j : Fin m,
        v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * (g j - g i) ^ 2 =
        v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * g j ^ 2 +
        v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * g i ^ 2 -
        2 * (v₀ i * (R.realWeightedMatrix t₀ i j * u' j) * g i) := fun i j ↦ by
      calc v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * (g j - g i) ^ 2
          = v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * g j ^ 2 +
            v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * g i ^ 2 -
            2 * (v₀ i * (R.realWeightedMatrix t₀ i j * (u₀ j * g j)) * g i) := by ring
        _ = _ := by rw [hu'_eq_ug j]
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : ∑ i : Fin m, ∑ j : Fin m, v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * g j ^ 2 =
        y₀ * ∑ j : Fin m, v₀ j * u' j * g j := by
      rw [Finset.sum_comm]
      calc ∑ j : Fin m, ∑ i : Fin m, v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * g j ^ 2
          = ∑ j : Fin m, (∑ i : Fin m, v₀ i * R.realWeightedMatrix t₀ i j) *
              (u₀ j * g j) * g j :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ j : Fin m, (y₀ * v₀ j) * u' j * g j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hvM_coord j, hu'_eq_ug j]
        _ = y₀ * ∑ j : Fin m, v₀ j * u' j * g j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hb : ∑ i : Fin m, ∑ j : Fin m, v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * g i ^ 2 =
        y₀ * ∑ i : Fin m, v₀ i * u' i * g i := by
      calc ∑ i : Fin m, ∑ j : Fin m, v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * g i ^ 2
          = ∑ i : Fin m, v₀ i * (∑ j : Fin m, R.realWeightedMatrix t₀ i j * u₀ j) * g i ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : Fin m, v₀ i * (y₀ * u₀ i) * g i ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hMu_coord i]
        _ = y₀ * ∑ i : Fin m, v₀ i * (u₀ i * g i) * g i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = y₀ * ∑ i : Fin m, v₀ i * u' i * g i := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [hu'_eq_ug i]
    have hc : ∑ i : Fin m, ∑ j : Fin m, 2 * (v₀ i * (R.realWeightedMatrix t₀ i j * u' j) * g i) =
        2 * ∑ i : Fin m, v₀ i * (R.realWeightedMatrix t₀ *ᵥ u') i * g i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [ha, hb, hc]
    calc y₀ * ∑ j : Fin m, v₀ j * u' j * g j + y₀ * ∑ i : Fin m, v₀ i * u' i * g i -
            2 * ∑ i : Fin m, v₀ i * (R.realWeightedMatrix t₀ *ᵥ u') i * g i
        = 2 * ∑ i : Fin m, v₀ i * (y₀ * u' i - (R.realWeightedMatrix t₀ *ᵥ u') i) * g i := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 2 * ∑ i : Fin m, v₀ i * (((Real.exp t₀ • R.matA) *ᵥ u₀) i - y₀ * β * u₀ i) * g i := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [h1_coord i]
      _ = 2 * (∑ i : Fin m, v₀ i * ((Real.exp t₀ • R.matA) *ᵥ u₀) i * g i -
            y₀ * β * (v₀ ⬝ᵥ u')) := by
          congr 1
          have hsep : ∑ i : Fin m, v₀ i * (((Real.exp t₀ • R.matA) *ᵥ u₀) i -
                y₀ * β * u₀ i) * g i =
              ∑ i : Fin m, v₀ i * ((Real.exp t₀ • R.matA) *ᵥ u₀) i * g i -
                y₀ * β * ∑ i : Fin m, v₀ i * (u₀ i * g i) := by
            simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsep]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ by rw [hu'_eq_ug i]
      _ = 2 * ∑ i : Fin m, v₀ i * ((Real.exp t₀ • R.matA) *ᵥ u₀) i * g i := by
          rw [hv₀_uN', mul_zero, sub_zero]
  have hcombine :
      ∑ i : Fin m, ∑ j : Fin m,
        v₀ i * (Real.exp t₀ * R.matA i j) * u₀ j * (1 - β + g j - g i) ^ 2 +
      ∑ i : Fin m, ∑ j : Fin m,
        v₀ i * R.matB i j * u₀ j * (-β + g j - g i) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m,
        v₀ i * (Real.exp t₀ * R.matA i j) * u₀ j * (1 + 2 * (-β + (g j - g i))) +
      ∑ i : Fin m, ∑ j : Fin m,
        v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * (-β + (g j - g i)) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = _ + v₀ i * (Real.exp t₀ * R.matA i j + R.matB i j) * u₀ j * _
    ring
  rw [hcombine]
  have hpart1 :
      ∑ i : Fin m, ∑ j : Fin m,
        v₀ i * (Real.exp t₀ * R.matA i j) * u₀ j * (1 + 2 * (-β + (g j - g i))) =
      y₀ * β - 2 * y₀ * β ^ 2 + 2 * (v₀ ⬝ᵥ ((Real.exp t₀ • R.matA) *ᵥ u')) -
        2 * ∑ i : Fin m, v₀ i * ((Real.exp t₀ • R.matA) *ᵥ u₀) i * g i := by
    have hpt : ∀ i j : Fin m,
        v₀ i * (Real.exp t₀ * R.matA i j) * u₀ j * (1 + 2 * (-β + (g j - g i))) =
        (1 - 2 * β) * (v₀ i * (Real.exp t₀ * R.matA i j) * u₀ j) +
        2 * (v₀ i * (Real.exp t₀ * R.matA i j) * u₀ j * (g j - g i)) := fun i j ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hS1_sum, hAu_sum]
    ring
  have hpart2 :
      ∑ i : Fin m, ∑ j : Fin m,
        v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * (-β + (g j - g i)) ^ 2 =
      y₀ * β ^ 2 + 2 * ∑ i : Fin m, v₀ i * ((Real.exp t₀ • R.matA) *ᵥ u₀) i * g i := by
    have hpt : ∀ i j : Fin m,
        v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * (-β + (g j - g i)) ^ 2 =
        β ^ 2 * (v₀ i * R.realWeightedMatrix t₀ i j * u₀ j) +
        (-2 * β) * (v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * (g j - g i)) +
        v₀ i * R.realWeightedMatrix t₀ i j * u₀ j * (g j - g i) ^ 2 := fun i j ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hS_total, hM_cross, hM_sq]
    ring
  rw [hpart1, hpart2]
  field_simp [hy₀_ne]
  ring

/-- Nonnegativity of `γ(t) = β'(t)` on `ℝ`. -/
theorem logPerronCurvature_nonneg (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t : ℝ) : 0 ≤ R.logPerronCurvature t := by
  obtain ⟨u, v, g, hu, hv, _, hγ⟩ := R.logPerronCurvature_eq_sum_sq hR hprim t
  rw [hγ]
  have hy_pos : 0 < R.perronEig t := R.perronEig_pos hR hprim t
  refine mul_nonneg (inv_nonneg.mpr hy_pos.le) (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hv i).le
        (mul_nonneg (Real.exp_pos t).le (R.matA_nonneg i j))) (hu j).le) (sq_nonneg _)
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hv i).le (R.matB_nonneg i j)) (hu j).le) (sq_nonneg _)

/-- **Strict variance positivity**: `γ(t) = β'(t) > 0` for all `t : ℝ`
whenever `(ξ, A, B, η)` is admissible and `A + B` is primitive. -/
theorem logPerronCurvature_pos (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive)
    (t : ℝ) : 0 < R.logPerronCurvature t := by
  refine lt_of_le_of_ne (R.logPerronCurvature_nonneg hR hprim t) fun hzero ↦ ?_
  obtain ⟨u, v, g, hu, hv, _, hγ⟩ := R.logPerronCurvature_eq_sum_sq hR hprim t
  have hy_pos : 0 < R.perronEig t := R.perronEig_pos hR hprim t
  have hsum_zero :
      (∑ i : Fin m, ∑ j : Fin m,
        v i * (Real.exp t * R.matA i j) * u j * (1 - R.logPerronSlope t + g j - g i) ^ 2 +
       ∑ i : Fin m, ∑ j : Fin m,
        v i * R.matB i j * u j * (-R.logPerronSlope t + g j - g i) ^ 2) = 0 := by
    have h1 : (R.perronEig t)⁻¹ * _ = 0 := hγ.symm.trans hzero.symm
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hy_pos.ne')
  have htermA_nn : ∀ i j : Fin m,
      0 ≤ v i * (Real.exp t * R.matA i j) * u j *
        (1 - R.logPerronSlope t + g j - g i) ^ 2 := fun i j ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hv i).le
      (mul_nonneg (Real.exp_pos t).le (R.matA_nonneg i j))) (hu j).le) (sq_nonneg _)
  have htermB_nn : ∀ i j : Fin m,
      0 ≤ v i * R.matB i j * u j * (-R.logPerronSlope t + g j - g i) ^ 2 := fun i j ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hv i).le (R.matB_nonneg i j)) (hu j).le) (sq_nonneg _)
  have hA_zero : ∑ i : Fin m, ∑ j : Fin m,
      v i * (Real.exp t * R.matA i j) * u j * (1 - R.logPerronSlope t + g j - g i) ^ 2 = 0 :=
    le_antisymm (by
      have hB_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
          v i * R.matB i j * u j * (-R.logPerronSlope t + g j - g i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ htermB_nn i j
      linarith)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ htermA_nn i j)
  have hB_zero : ∑ i : Fin m, ∑ j : Fin m,
      v i * R.matB i j * u j * (-R.logPerronSlope t + g j - g i) ^ 2 = 0 := by linarith
  have hA_edge : ∀ i j : Fin m, 0 < R.matA i j →
      g j - g i = R.logPerronSlope t - 1 := fun i j hij ↦ by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ htermA_nn a b).mp hA_zero i (Finset.mem_univ i)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ htermA_nn i b).mp hi0 j
      (Finset.mem_univ j)
    have hc_pos : 0 < v i * (Real.exp t * R.matA i j) * u j :=
      mul_pos (mul_pos (hv i) (mul_pos (Real.exp_pos t) hij)) (hu j)
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left hc_pos.ne')]
  have hB_edge : ∀ i j : Fin m, 0 < R.matB i j →
      g j - g i = R.logPerronSlope t := fun i j hij ↦ by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ htermB_nn a b).mp hB_zero i (Finset.mem_univ i)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ htermB_nn i b).mp hi0 j
      (Finset.mem_univ j)
    have hc_pos : 0 < v i * R.matB i j * u j := mul_pos (mul_pos (hv i) hij) (hu j)
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left hc_pos.ne')]
  have hwalk : ∀ n : ℕ, ∀ i j : Fin m, 0 < (R.totalMatrix ^ n) i j →
      ∃ k : ℕ, k ≤ n ∧ g j - g i = (n : ℝ) * R.logPerronSlope t - (k : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro i j hij
      by_cases heq : i = j
      · subst heq; exact ⟨0, le_rfl, by simp⟩
      · simp [Matrix.one_apply_ne heq] at hij
    | succ n ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply] at hij
      have hnonneg : ∀ l : Fin m, 0 ≤ (R.totalMatrix ^ n) i l * R.totalMatrix l j := fun l ↦
        mul_nonneg (Matrix.pow_apply_nonneg R.totalMatrix_nonneg n i l) (R.totalMatrix_nonneg l j)
      have hex_l : ∃ l : Fin m, 0 < (R.totalMatrix ^ n) i l * R.totalMatrix l j := by
        by_contra hnone
        push Not at hnone
        have hs0 : ∑ l : Fin m, (R.totalMatrix ^ n) i l * R.totalMatrix l j = 0 :=
          Finset.sum_eq_zero fun l _ ↦ le_antisymm (hnone l) (hnonneg l)
        linarith
      obtain ⟨l, hl_pos⟩ := hex_l
      obtain ⟨k, hkn, hgk⟩ := ih i l (pos_of_mul_pos_left hl_pos (R.totalMatrix_nonneg l j))
      have hl2 : 0 < R.totalMatrix l j :=
        pos_of_mul_pos_right hl_pos (Matrix.pow_apply_nonneg R.totalMatrix_nonneg n i l)
      rw [totalMatrix_def, Matrix.add_apply] at hl2
      have hAB : 0 < R.matA l j ∨ 0 < R.matB l j := by
        by_contra hnone
        push Not at hnone
        linarith [le_antisymm hnone.1 (R.matA_nonneg l j), le_antisymm hnone.2 (R.matB_nonneg l j)]
      rcases hAB with hA | hB
      · refine ⟨k + 1, Nat.add_le_add_right hkn 1, ?_⟩
        push_cast; linarith [hA_edge l j hA]
      · refine ⟨k, hkn.trans (Nat.le_succ n), ?_⟩
        push_cast; linarith [hB_edge l j hB]
  have hprim' : R.totalMatrix.IsPrimitive := hprim
  obtain ⟨_, N, hN_pos, hN⟩ := (hprim : R.totalMatrix.IsPrimitive)
  obtain ⟨i₀⟩ := hR.nonempty_fin
  have hN1_diag : 0 < (R.totalMatrix ^ (N + 1)) i₀ i₀ := by
    rw [pow_succ, Matrix.mul_apply]
    have hex_col : ∃ l : Fin m, 0 < R.totalMatrix l i₀ := by
      have hkp : 0 < (R.totalMatrix ^ N) i₀ i₀ := hN i₀ i₀
      by_contra hnone
      push Not at hnone
      have hcol0 : ∀ l : Fin m, R.totalMatrix l i₀ = 0 := fun l ↦
        le_antisymm (hnone l) (R.totalMatrix_nonneg l i₀)
      obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
      rw [pow_succ, Matrix.mul_apply] at hkp
      have hs0 : ∑ l : Fin m, (R.totalMatrix ^ N') i₀ l * R.totalMatrix l i₀ = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [hcol0 l, mul_zero]
      linarith
    obtain ⟨l, hl⟩ := hex_col
    exact lt_of_lt_of_le (mul_pos (hN i₀ l) hl)
      (Finset.single_le_sum (fun x _ ↦
        mul_nonneg (Matrix.pow_apply_nonneg R.totalMatrix_nonneg N i₀ x)
          (R.totalMatrix_nonneg x i₀)) (Finset.mem_univ l))
  obtain ⟨k₁, _, hk₁⟩ := hwalk N i₀ i₀ (hN i₀ i₀)
  obtain ⟨k₂, _, hk₂⟩ := hwalk (N + 1) i₀ i₀ hN1_diag
  have hβ_eq : R.logPerronSlope t = (k₂ : ℝ) - (k₁ : ℝ) := by
    push_cast at hk₂; linarith
  have hβ_mem := R.logPerronSlope_mem_Ioo hR hprim' t
  rw [hβ_eq] at hβ_mem
  have hk_lt : k₁ < k₂ := by exact_mod_cast (by linarith [hβ_mem.1] : (k₁ : ℝ) < (k₂ : ℝ))
  have hk_lt2 : k₂ < k₁ + 1 := by
    exact_mod_cast (by linarith [hβ_mem.2] : (k₂ : ℝ) < (k₁ : ℝ) + 1)
  omega

/-- `β(t) = R.logPerronSlope t` is strictly increasing on `ℝ` (Section 5, line 517). -/
theorem strictMono_logPerronSlope (hR : R.IsAdmissible) (hprim : R.totalMatrix.IsPrimitive) :
    StrictMono R.logPerronSlope :=
  strictMono_of_deriv_pos fun t ↦ R.logPerronCurvature_pos hR hprim t

end SlopeAndCurvature


end Papers.arxiv_2306_07877.RationalLinearRep
