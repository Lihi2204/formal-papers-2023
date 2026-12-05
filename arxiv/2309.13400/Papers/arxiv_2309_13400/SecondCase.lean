module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Garra, Francesco Maltese, "A note
   on nonlinear diffusive equations on Poincar\'e half plane", arXiv:2309.13400,
   https://arxiv.org/abs/2309.13400. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13400.RadialHyperbolic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Nonlinear Diffusive Equations on the Poincaré Half-Plane: Second Invariant-Subspace Case

Formalizes Subsection 2.2 ("The second case") of Garra and Maltese (`arXiv:2309.13400`),
treating the quadratic diffusion equation
$$\widehat{O}_t u(\eta, t) = u\,\Delta_H u =
  \frac{u}{\sinh \eta} \frac{\partial}{\partial \eta}
  \left(\sinh \eta \frac{\partial u}{\partial \eta}\right)$$
on the Poincaré half-plane via the three-dimensional invariant subspace
$W^3 = \langle 1, \ln(\sinh \eta), \ln(\tanh(\eta / 2)) \rangle$:

1. **Theorem 2 (`theorem_two_invariant_subspace_solution`)**: reduction of
   $\widehat{O}_t u = u\,\Delta_H u$ for
   $u(\eta, t) = f_1(t)\ln(\sinh \eta) + f_2(t)\ln(\tanh(\eta / 2)) + f_3(t)$ to the
   decoupled system $\widehat{O}_t f_1 = f_1^2$, $\widehat{O}_t f_2 = f_1 f_2$,
   $\widehat{O}_t f_3 = f_1 f_3$ (together with bundled linear-operator form
   `theorem_two_linearMap_solution` and invariant-subspace connection
   `theorem_two_invariant_subspace_remark`).
2. **Classical time-derivative specialization (`classical_second_case_solution`)**: explicit
   blow-up/rational solution
   $u(\eta, t) = \frac{\ln(\sinh \eta)}{t_0 - t} + c_1 \frac{\ln(\tanh(\eta / 2))}{t_0 - t} +
   \frac{c_2}{t_0 - t}$ for $t \neq t_0$ and $\eta > 0$, plus its 2D lifting to `UpperHalfPlane`
   via `ModularForm.hyperbolicLaplacian` (`classical_second_case_solution_upperHalfPlane`).
3. **Non-vacuity witness (`theorem_two_nonvacuity`)**.

## Source correspondence

- `main.tex` (arXiv:2309.13400, Subsection 2.2):
  - Theorem `\label{top}` (`main.tex:224-265`): `theorem_two_invariant_subspace_solution`,
    `theorem_two_linearMap_solution`.
  - Remark (`main.tex:266-268`): `theorem_two_invariant_subspace_remark`.
  - Classical equation (2.21) and solution (2.22) (`main.tex:272-282`):
    `classical_second_case_solution`, `classical_second_case_solution_upperHalfPlane`.
-/

public section

open Filter Set
open scoped ContDiff Real Topology UpperHalfPlane

namespace Papers.arxiv_2309_13400

/-! ### Theorem 2: Invariant-Subspace Exact Solutions for $\widehat{O}_t u = u\,\Delta_H u$ -/

/-- **Theorem 2 (`\label{top}`, `main.tex:224-242`)**: For any linear time-operator $\widehat{O}_t$
acting on $t$, the quadratic hyperbolic diffusion equation $\widehat{O}_t u = u\,\Delta_H u$
admits the exact solution
$$u(\eta, t) = f_1(t)\ln(\sinh \eta) + f_2(t)\ln\left(\tanh\frac{\eta}{2}\right) + f_3(t)$$
whenever $\widehat{O}_t f_1(t) = f_1(t)^2$, $\widehat{O}_t f_2(t) = f_1(t) f_2(t)$, and
$\widehat{O}_t f_3(t) = f_1(t) f_3(t)$. -/
theorem theorem_two_invariant_subspace_solution
    (O : (ℝ → ℝ) → ℝ → ℝ) (f₁ f₂ f₃ : ℝ → ℝ) (t : ℝ)
    (hO : ∀ a₁ a₂ a₃ : ℝ,
      O (fun s ↦ a₁ * f₁ s + a₂ * f₂ s + a₃ * f₃ s) t =
        a₁ * O f₁ t + a₂ * O f₂ t + a₃ * O f₃ t)
    (hf₁ : O f₁ t = f₁ t ^ 2)
    (hf₂ : O f₂ t = f₁ t * f₂ t)
    (hf₃ : O f₃ t = f₁ t * f₃ t)
    {η : ℝ} (hη : 0 < η) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      f₁ s * Real.log (Real.sinh ξ) + f₂ s * Real.log (Real.tanh (ξ / 2)) + f₃ s
    O (u η) t = u η t * radialHyperbolicLaplacian (fun ξ ↦ u ξ t) η := by
  intro u
  have hlhs : O (u η) t =
      Real.log (Real.sinh η) * O f₁ t +
        Real.log (Real.tanh (η / 2)) * O f₂ t + O f₃ t := by
    have hu_eq : u η = fun s ↦
        Real.log (Real.sinh η) * f₁ s + Real.log (Real.tanh (η / 2)) * f₂ s + 1 * f₃ s := by
      ext s
      simp only [u]
      ring
    rw [hu_eq, hO (Real.log (Real.sinh η)) (Real.log (Real.tanh (η / 2))) 1, one_mul]
  have hlap : radialHyperbolicLaplacian (fun ξ ↦ u ξ t) η = f₁ t :=
    radialHyperbolicLaplacian_second_case_comb (f₁ t) (f₂ t) (f₃ t) hη
  rw [hlhs, hlap, hf₁, hf₂, hf₃]
  dsimp only [u]
  ring

/-- Bundled $\mathbb{R}$-linear-operator specialization of Theorem 2. -/
theorem theorem_two_linearMap_solution
    (O : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (f₁ f₂ f₃ : ℝ → ℝ) (t : ℝ)
    (hf₁ : O f₁ t = f₁ t ^ 2)
    (hf₂ : O f₂ t = f₁ t * f₂ t)
    (hf₃ : O f₃ t = f₁ t * f₃ t)
    {η : ℝ} (hη : 0 < η) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      f₁ s * Real.log (Real.sinh ξ) + f₂ s * Real.log (Real.tanh (ξ / 2)) + f₃ s
    O (u η) t = u η t * radialHyperbolicLaplacian (fun ξ ↦ u ξ t) η := by
  refine theorem_two_invariant_subspace_solution (fun g s ↦ O g s) f₁ f₂ f₃ t
    (fun a₁ a₂ a₃ ↦ ?_) hf₁ hf₂ hf₃ hη
  have hlin : (fun s ↦ a₁ * f₁ s + a₂ * f₂ s + a₃ * f₃ s) =
      a₁ • f₁ + a₂ • f₂ + a₃ • f₃ := by
    ext s
    simp [smul_eq_mul]
  rw [hlin, map_add, map_add, map_smul, map_smul, map_smul]
  simp [smul_eq_mul]

/-- **Remark (`main.tex:266-268`)**: At every time $t$, the spatial profile of Theorem 2 belongs
to the three-dimensional invariant subspace $W^3 = \langle 1, \ln(\sinh \eta),
\ln(\tanh(\eta / 2)) \rangle$, and $u \mapsto u\,\Delta_H u$ preserves $W^3$. -/
theorem theorem_two_invariant_subspace_remark (f₁ f₂ f₃ : ℝ → ℝ) (t : ℝ) :
    let uSlice : Set.Ioi (0 : ℝ) → ℝ := fun η ↦
      f₁ t * Real.log (Real.sinh η.1) + f₂ t * Real.log (Real.tanh (η.1 / 2)) + f₃ t
    uSlice ∈ hyperbolicInvariantSubspace ∧
      (fun η : Set.Ioi (0 : ℝ) ↦
        uSlice η * radialHyperbolicLaplacian (extendByZeroIoi uSlice) η.1) ∈
          hyperbolicInvariantSubspace := by
  intro uSlice
  have hu : uSlice ∈ hyperbolicInvariantSubspace :=
    mem_hyperbolicInvariantSubspace_iff.mpr ⟨f₃ t, f₁ t, f₂ t, fun _ ↦ rfl⟩
  exact ⟨hu, mul_radialHyperbolicLaplacian_mem_hyperbolicInvariantSubspace hu⟩

/-! ### Classical First-Order Time-Derivative Case (`\label{aaf}`) -/

private lemma hasDerivAt_inv_sub_left (t₀ t : ℝ) (ht : t ≠ t₀) :
    HasDerivAt (fun s : ℝ ↦ (t₀ - s)⁻¹) ((t₀ - t)⁻¹ ^ 2) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ t₀ - s) (-1) t := by
    simpa using ((hasDerivAt_const t t₀).fun_sub (hasDerivAt_id t))
  have hne : t₀ - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hinv := hsub.inv hne
  refine hinv.congr_deriv ?_
  field_simp [hne]

/-- **Classical nonlinear diffusive equation (`\label{aaf}`, `main.tex:272-282`)**: For any
constants $t_0, c_1, c_2 \in \mathbb{R}$, every $t \neq t_0$, and every $\eta > 0$,
$$u(\eta, t) = \frac{\ln(\sinh \eta)}{t_0 - t} + c_1 \frac{\ln(\tanh(\eta / 2))}{t_0 - t} +
  \frac{c_2}{t_0 - t}$$
satisfies $\partial_t u(\eta, t) = u(\eta, t)\,\Delta_H u(\eta, t)$. -/
theorem classical_second_case_solution
    (t₀ c₁ c₂ : ℝ) {t : ℝ} (ht : t ≠ t₀) {η : ℝ} (hη : 0 < η) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      Real.log (Real.sinh ξ) / (t₀ - s) +
        c₁ * (Real.log (Real.tanh (ξ / 2)) / (t₀ - s)) + c₂ / (t₀ - s)
    deriv (u η) t = u η t * radialHyperbolicLaplacian (fun ξ ↦ u ξ t) η := by
  let f₁ : ℝ → ℝ := fun s ↦ (t₀ - s)⁻¹
  let f₂ : ℝ → ℝ := fun s ↦ c₁ * (t₀ - s)⁻¹
  let f₃ : ℝ → ℝ := fun s ↦ c₂ * (t₀ - s)⁻¹
  have hf1_d : DifferentiableAt ℝ f₁ t := (hasDerivAt_inv_sub_left t₀ t ht).differentiableAt
  have hf2_d : DifferentiableAt ℝ f₂ t := hf1_d.const_mul c₁
  have hf3_d : DifferentiableAt ℝ f₃ t := hf1_d.const_mul c₂
  have hf₁ : deriv f₁ t = f₁ t ^ 2 := (hasDerivAt_inv_sub_left t₀ t ht).deriv
  have hf₂ : deriv f₂ t = f₁ t * f₂ t := by
    have hd : HasDerivAt f₂ (c₁ * (t₀ - t)⁻¹ ^ 2) t :=
      (hasDerivAt_inv_sub_left t₀ t ht).const_mul c₁
    rw [hd.deriv]
    dsimp only [f₁, f₂]
    ring
  have hf₃ : deriv f₃ t = f₁ t * f₃ t := by
    have hd : HasDerivAt f₃ (c₂ * (t₀ - t)⁻¹ ^ 2) t :=
      (hasDerivAt_inv_sub_left t₀ t ht).const_mul c₂
    rw [hd.deriv]
    dsimp only [f₁, f₃]
    ring
  have hO : ∀ a₁ a₂ a₃ : ℝ,
      deriv (fun s ↦ a₁ * f₁ s + a₂ * f₂ s + a₃ * f₃ s) t =
        a₁ * deriv f₁ t + a₂ * deriv f₂ t + a₃ * deriv f₃ t := by
    intro a₁ a₂ a₃
    have h1 := (hf1_d.hasDerivAt.const_mul a₁).fun_add (hf2_d.hasDerivAt.const_mul a₂)
    have h2 := h1.fun_add (hf3_d.hasDerivAt.const_mul a₃)
    rw [h2.deriv, hf1_d.hasDerivAt.deriv, hf2_d.hasDerivAt.deriv, hf3_d.hasDerivAt.deriv]
  have hthm := theorem_two_invariant_subspace_solution (fun g s ↦ deriv g s) f₁ f₂ f₃ t
    hO hf₁ hf₂ hf₃ hη
  have hu_eq : ∀ ξ s : ℝ, Real.log (Real.sinh ξ) / (t₀ - s) +
        c₁ * (Real.log (Real.tanh (ξ / 2)) / (t₀ - s)) + c₂ / (t₀ - s) =
      f₁ s * Real.log (Real.sinh ξ) + f₂ s * Real.log (Real.tanh (ξ / 2)) + f₃ s := by
    intro ξ s
    dsimp only [f₁, f₂, f₃]
    ring
  dsimp only at hthm ⊢
  simp_rw [hu_eq]
  exact hthm

/-- **Poincaré half-plane 2D realization of `classical_second_case_solution`**: lifting the
explicit radial solution along $z \mapsto \mathrm{dist}(z, z_0)$ on `UpperHalfPlane` (`ℍ`)
solves $\partial_t U(z, t) = -U(z, t)\,\Delta_{\mathbb{H}} U(z, t)$ for $z \neq z_0$ and
$t \neq t_0$. -/
theorem classical_second_case_solution_upperHalfPlane
    (t₀ c₁ c₂ : ℝ) {t : ℝ} (ht : t ≠ t₀) (z₀ z : ℍ) (hne : z ≠ z₀) :
    let u : ℝ → ℝ → ℝ := fun ξ s ↦
      Real.log (Real.sinh ξ) / (t₀ - s) +
        c₁ * (Real.log (Real.tanh (ξ / 2)) / (t₀ - s)) + c₂ / (t₀ - s)
    let U : ℍ → ℝ → ℂ := fun w s ↦ (u (dist w z₀) s : ℂ)
    (deriv (fun s ↦ u (dist z z₀) s) t : ℂ) =
      -(U z t * ModularForm.hyperbolicLaplacian (fun w ↦ U w t) z) := by
  intro u U
  have hη : 0 < dist z z₀ := dist_pos.mpr hne
  have hg_c2 : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ (u ξ t : ℂ)) (dist z z₀) := by
    have hsinh_c : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ Real.log (Real.sinh ξ)) (dist z z₀) :=
      (Real.contDiff_sinh.contDiffAt.log (Real.sinh_pos_iff.mpr hη).ne')
    have htanh_c : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ Real.tanh (ξ / 2)) (dist z z₀) := by
      have hdiv : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ ξ / 2) (dist z z₀) :=
        contDiffAt_id.div_const 2
      have hsin : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ Real.sinh (ξ / 2)) (dist z z₀) :=
        Real.contDiff_sinh.contDiffAt.comp (dist z z₀) hdiv
      have hcos : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ Real.cosh (ξ / 2)) (dist z z₀) :=
        Real.contDiff_cosh.contDiffAt.comp (dist z z₀) hdiv
      have hfun : (fun ξ : ℝ ↦ Real.tanh (ξ / 2)) =
          fun ξ : ℝ ↦ Real.sinh (ξ / 2) / Real.cosh (ξ / 2) := by
        ext ξ
        exact Real.tanh_eq_sinh_div_cosh (ξ / 2)
      rw [hfun]
      exact hsin.div hcos (Real.cosh_pos _).ne'
    have htan_pos : 0 < Real.tanh (dist z z₀ / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (half_pos hη)) (Real.cosh_pos _)
    have hlog_tanh : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ Real.log (Real.tanh (ξ / 2))) (dist z z₀) :=
      htanh_c.log htan_pos.ne'
    have hu_c : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ u ξ t) (dist z z₀) :=
      ((hsinh_c.div_const _).add (contDiffAt_const.mul (hlog_tanh.div_const _))).add
        contDiffAt_const
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp (dist z z₀) hu_c
  have hbridge := hyperbolicLaplacian_comp_dist_eq_neg_radialHyperbolicLaplacian z₀ z hne hg_c2
  have hlap_eq : radialHyperbolicLaplacian (fun ξ : ℝ ↦ (u ξ t : ℂ)) (dist z z₀) =
      ((radialHyperbolicLaplacian (fun ξ ↦ u ξ t) (dist z z₀) : ℝ) : ℂ) := by
    have h1 : radialHyperbolicLaplacian (fun ξ : ℝ ↦ (u ξ t : ℂ)) (dist z z₀) =
        (((Real.sinh (dist z z₀))⁻¹ *
          deriv (fun ξ ↦ Real.sinh ξ * deriv (fun r ↦ u r t) ξ) (dist z z₀) : ℝ) : ℂ) := by
      rw [radialHyperbolicLaplacian_complex_eq]
      have hd1 : (fun ξ : ℝ ↦ (Real.sinh ξ : ℂ) * deriv (fun r : ℝ ↦ (u r t : ℂ)) ξ) =
          fun ξ : ℝ ↦ ((Real.sinh ξ * deriv (fun r ↦ u r t) ξ : ℝ) : ℂ) := by
        ext ξ
        have hc : (fun r : ℝ ↦ (u r t : ℂ)) = Complex.ofRealCLM ∘ fun r ↦ u r t := rfl
        rw [hc]
        by_cases hd : DifferentiableAt ℝ (fun r ↦ u r t) ξ
        · rw [(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hd.hasDerivAt).deriv]
          simp [Complex.ofReal_mul]
        · have hnd : ¬DifferentiableAt ℝ (Complex.ofRealCLM ∘ fun r ↦ u r t) ξ := by
            intro hcd
            have hre := Complex.reCLM.differentiableAt.comp ξ hcd
            exact hd (by simpa only [Function.comp_def, Complex.reCLM_apply,
              Complex.ofRealCLM_apply, Complex.ofReal_re] using hre)
          rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd,
            mul_zero, mul_zero, Complex.ofReal_zero]
      rw [hd1]
      have hc2 : (fun ξ : ℝ ↦ ((Real.sinh ξ * deriv (fun r ↦ u r t) ξ : ℝ) : ℂ)) =
          Complex.ofRealCLM ∘ fun ξ ↦ Real.sinh ξ * deriv (fun r ↦ u r t) ξ := rfl
      rw [hc2]
      by_cases hd2 : DifferentiableAt ℝ (fun ξ ↦ Real.sinh ξ * deriv (fun r ↦ u r t) ξ)
          (dist z z₀)
      · rw [(Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (dist z z₀) hd2.hasDerivAt).deriv]
        simp [Complex.ofReal_inv, Complex.ofReal_mul]
      · have hnd2 : ¬DifferentiableAt ℝ (Complex.ofRealCLM ∘
            fun ξ ↦ Real.sinh ξ * deriv (fun r ↦ u r t) ξ) (dist z z₀) := by
          intro hcd
          have hre := Complex.reCLM.differentiableAt.comp (dist z z₀) hcd
          exact hd2 (by simpa only [Function.comp_def, Complex.reCLM_apply,
            Complex.ofRealCLM_apply, Complex.ofReal_re] using hre)
        rw [deriv_zero_of_not_differentiableAt hd2, deriv_zero_of_not_differentiableAt hnd2,
          mul_zero, mul_zero, Complex.ofReal_zero]
    rw [h1, radialHyperbolicLaplacian_real_eq]
  have hd_t : DifferentiableAt ℝ (fun s ↦ u (dist z z₀) s) t := by
    have hinv : DifferentiableAt ℝ (fun s : ℝ ↦ (t₀ - s)⁻¹) t :=
      (hasDerivAt_inv_sub_left t₀ t ht).differentiableAt
    have hu_fun : (fun s ↦ u (dist z z₀) s) = fun s ↦
        Real.log (Real.sinh (dist z z₀)) * (t₀ - s)⁻¹ +
          c₁ * (Real.log (Real.tanh (dist z z₀ / 2)) * (t₀ - s)⁻¹) + c₂ * (t₀ - s)⁻¹ := by
      ext s
      simp only [u, div_eq_mul_inv]
    rw [hu_fun]
    exact ((hinv.const_mul _).add ((hinv.const_mul _).const_mul c₁)).add (hinv.const_mul c₂)
  have hdt_c : deriv (fun s ↦ (u (dist z z₀) s : ℂ)) t =
      ((deriv (fun s ↦ u (dist z z₀) s) t : ℝ) : ℂ) := by
    simpa [Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd_t.hasDerivAt).deriv
  have hsol := classical_second_case_solution t₀ c₁ c₂ ht hη
  dsimp only [U]
  rw [hdt_c, hbridge, hlap_eq, mul_neg, neg_neg, ← Complex.ofReal_mul]
  exact congrArg (fun x : ℝ ↦ (x : ℂ)) hsol

/-! ### Non-Vacuity Witness for Theorem 2 -/

/-- Non-vacuity witness showing that the classical solution of Theorem 2 is nontrivial on
$(0, \infty) \times (\mathbb{R} \setminus \{t_0\})$. -/
theorem theorem_two_nonvacuity :
    ∃ (t₀ c₁ c₂ t η : ℝ), t ≠ t₀ ∧ 0 < η ∧
      let u : ℝ → ℝ → ℝ := fun ξ s ↦
        Real.log (Real.sinh ξ) / (t₀ - s) +
          c₁ * (Real.log (Real.tanh (ξ / 2)) / (t₀ - s)) + c₂ / (t₀ - s)
      u η t ≠ 0 ∧ deriv (u η) t = u η t * radialHyperbolicLaplacian (fun ξ ↦ u ξ t) η := by
  refine ⟨1, 0, 1, 0, 1, zero_ne_one, zero_lt_one, ?_⟩
  refine ⟨?_, classical_second_case_solution 1 0 1 zero_ne_one zero_lt_one⟩
  have hsinh_gt : 1 < Real.sinh 1 := by
    have h0 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h1 : Real.exp (-1) < 1 := by
      rw [Real.exp_neg]
      exact inv_lt_one_of_one_lt₀ h0
    have hexp_ge : 2.7 < Real.exp 1 := by
      have h4 := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
        pow_zero, pow_one] at h4
      norm_num at h4
      linarith
    have hexp_neg_lt : Real.exp (-1) < 0.4 := by
      rw [Real.exp_neg]
      have : (2.7 : ℝ)⁻¹ < 0.4 := by norm_num
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2.7) hexp_ge.le]
    rw [Real.sinh_eq]
    linarith
  have hlog_pos : 0 < Real.log (Real.sinh 1) := Real.log_pos hsinh_gt
  simp only [sub_zero, div_one, zero_mul, add_zero]
  linarith

end Papers.arxiv_2309_13400
