module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jingcheng Lu and Eitan Tadmor, "Revisting high-resolution schemes with van Albada slope limiter",
arXiv:2304.00437 (v2), https://arxiv.org/abs/2304.00437. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2304_00437.SemiDiscreteTVD

/-!
# Fully Discrete Forward Euler and SSPRK3 MUSCL–van Albada TVD Stability

Formalization of the fully discrete non-staggered MUSCL–van Albada Forward Euler and strong
stability preserving Runge–Kutta (SSPRK3) TVD theory from Section 3.2.2 of Lu and Tadmor
(arXiv:2304.00437v2):

1. **Fully discrete Forward Euler MUSCL–van Albada step on `ℤ` and literal-index refutation**:
   `musclVanAlbadaFEStep`, identification with `forwardEulerStep` applied to `musclVanAlbadaRHS`,
   Harten incremental decomposition `musclVanAlbadaFEStep_eq_hartenIncremental`, bounded-TV
   preservation `hasBoundedDiscreteTV_musclVanAlbadaFEStep`, TVD inequality
   `discreteTotalVariation_musclVanAlbadaFEStep_le`, pointwise discrete maximum principle
   `mem_Icc_musclVanAlbadaFEStep` under $\lambda (1 + \sqrt{2}/2)(L_1 + L_2) \le 1$,
   specializations to the central-upwind (KNP) and Rusanov numerical fluxes, and the Case-1
   counterexample `not_tvd_musclFE_literal_index_typo` refuting the literal repeated-index typo
   $u^+_{j+1/2} := \bar{u}^n_j - \frac{1}{2} u'_{j+1}$ in `\label{eq:MUSCL FE}`.
2. **Infinite-lattice `ℤ` Gottlieb–Shu–Osher SSP & SSPRK3 TVD stability**:
   subadditivity and scaling of `discreteTotalVariation` (`hasBoundedDiscreteTV_smul`,
   `discreteTotalVariation_smul`, `discreteTotalVariation_add_le`), invariant-subset SSP stage
   bounds (`hasBoundedDiscreteTV_of_shuOsherStages`, `discreteTotalVariation_le_of_shuOsherStages`),
   and 3-stage 3rd-order SSPRK3 TVD stability on `ℤ`
   (`discreteTotalVariation_musclVanAlbada_ssprk3_le`,
   `discreteTotalVariation_centralUpwind_vanAlbada_ssprk3_le`,
   `discreteTotalVariation_rusanov_vanAlbada_ssprk3_le`,
   `discreteTotalVariation_centralUpwind_vanAlbada_ssprk3_witness`).
3. **Periodic Forward Euler and optimal 3-stage 3rd-order SSPRK3 TVD stability on `Fin N`**:
   `musclVanAlbadaFEStepPeriodic`, identification with `forwardEulerStep` applied to
   `musclVanAlbadaRHSPeriodic`, periodic Forward Euler TVD stability
   `periodicTotalVariation_musclVanAlbadaFEStep_le`, and stagewise plus final-step strong stability
   for the 3-stage 3rd-order Shu–Osher SSPRK3 method
   (`periodicTotalVariation_musclVanAlbada_ssprk3_le`), specialized to central-upwind and Rusanov
   fluxes.

## Main declarations

- `Papers.arxiv_2304_00437`: `musclVanAlbadaFEStep`, `musclVanAlbadaFEStep_def`,
  `musclVanAlbadaFEStep_apply`, `musclVanAlbadaFEStep_const`,
  `musclVanAlbadaFEStep_eq_forwardEulerStep`, `musclVanAlbadaFEStep_eq_hartenIncremental`,
  `hasBoundedDiscreteTV_musclVanAlbadaFEStep`, `discreteTotalVariation_musclVanAlbadaFEStep_le`,
  `mem_Icc_musclVanAlbadaFEStep`, `discreteTotalVariation_musclVanAlbadaFEStep_centralUpwind_le`,
  `discreteTotalVariation_musclVanAlbadaFEStep_rusanov_le`,
  `not_tvd_musclFE_literal_index_typo`, `hasBoundedDiscreteTV_smul`,
  `discreteTotalVariation_smul`, `discreteTotalVariation_add_le`,
  `hasBoundedDiscreteTV_of_shuOsherStages`, `discreteTotalVariation_le_of_shuOsherStages`,
  `discreteTotalVariation_musclVanAlbada_ssprk3_le`,
  `discreteTotalVariation_centralUpwind_vanAlbada_ssprk3_le`,
  `discreteTotalVariation_rusanov_vanAlbada_ssprk3_le`, `musclVanAlbadaFEStepPeriodic`,
  `musclVanAlbadaFEStepPeriodic_def`, `musclVanAlbadaFEStepPeriodic_apply`,
  `musclVanAlbadaFEStepPeriodic_const`, `musclVanAlbadaFEStepPeriodic_eq_forwardEulerStep`,
  `periodicTotalVariation_musclVanAlbadaFEStep_le`,
  `periodicTotalVariation_musclVanAlbada_ssprk3_le`,
  `periodicTotalVariation_centralUpwind_vanAlbada_ssprk3_le`,
  `periodicTotalVariation_rusanov_vanAlbada_ssprk3_le`,
  `discreteTotalVariation_musclVanAlbadaFEStep_sin_witness`,
  `discreteTotalVariation_centralUpwind_vanAlbada_ssprk3_witness`,
  `periodicTotalVariation_centralUpwind_vanAlbada_ssprk3_witness`.

## Source correspondence

Corresponds to `Lu+Tadmor-VA_limiter-r.tex` (arXiv:2304.00437v2),
Section 3.2.2 (`\label{eq:MUSCL FE}` and its SSP Runge–Kutta extension):
- Infinite-lattice Forward Euler MUSCL–van Albada TVD, maximum principle, and literal-index typo
  counterexample: `musclVanAlbadaFEStep`, `musclVanAlbadaFEStep_eq_forwardEulerStep`,
  `musclVanAlbadaFEStep_eq_hartenIncremental`, `hasBoundedDiscreteTV_musclVanAlbadaFEStep`,
  `discreteTotalVariation_musclVanAlbadaFEStep_le`, `mem_Icc_musclVanAlbadaFEStep`,
  `discreteTotalVariation_musclVanAlbadaFEStep_centralUpwind_le`,
  `discreteTotalVariation_musclVanAlbadaFEStep_rusanov_le`,
  `not_tvd_musclFE_literal_index_typo`, `discreteTotalVariation_musclVanAlbadaFEStep_sin_witness`.
- Infinite-lattice Gottlieb–Shu–Osher SSP & SSPRK3 TVD stability on `ℤ`:
  `hasBoundedDiscreteTV_smul`, `discreteTotalVariation_smul`, `discreteTotalVariation_add_le`,
  `hasBoundedDiscreteTV_of_shuOsherStages`, `discreteTotalVariation_le_of_shuOsherStages`,
  `discreteTotalVariation_musclVanAlbada_ssprk3_le`,
  `discreteTotalVariation_centralUpwind_vanAlbada_ssprk3_le`,
  `discreteTotalVariation_rusanov_vanAlbada_ssprk3_le`,
  `discreteTotalVariation_centralUpwind_vanAlbada_ssprk3_witness`.
- Periodic Forward Euler and 3-stage 3rd-order Shu–Osher SSPRK3 TVD stability:
  `musclVanAlbadaFEStepPeriodic`, `musclVanAlbadaFEStepPeriodic_eq_forwardEulerStep`,
  `periodicTotalVariation_musclVanAlbadaFEStep_le`,
  `periodicTotalVariation_musclVanAlbada_ssprk3_le`,
  `periodicTotalVariation_centralUpwind_vanAlbada_ssprk3_le`,
  `periodicTotalVariation_rusanov_vanAlbada_ssprk3_le`,
  `periodicTotalVariation_centralUpwind_vanAlbada_ssprk3_witness`.

## Source notes

In Section 3.2.2 (`\label{eq:MUSCL FE}`, `Lu+Tadmor-VA_limiter-r.tex:640`), the sentence
immediately following `\label{eq:MUSCL FE}` writes
$u^+_{j+1/2} := \bar{u}^n_j - \frac{1}{2} u'_{j+1}$ (repeating index $j$ instead of $j + 1$).
Matching `\label{eq:MUSCL reconstruction}`, the formalization uses
$u^+_{j+1/2} = \bar{u}^n_{j+1} - \frac{1}{2} u'_{j+1}$ and states explicitly the CFL condition
$\lambda (1 + \sqrt{2}/2)(L_1 + L_2) \le 1$ needed for Forward Euler and SSPRK3 TVD stability,
while `not_tvd_musclFE_literal_index_typo` explicitly refutes TVD stability for the literal
repeated-index formula under the same CFL condition.
-/

@[expose] public section

namespace Papers.arxiv_2304_00437

open NumericalAnalysis (periodicNext periodicPrev periodicTotalVariation)
open NumericalAnalysis.FiniteVolume

section FullyDiscreteAndSSPRK3

/-- Fully discrete non-staggered Forward Euler step for the generalized scalar MUSCL scheme with
van Albada slope limiter on `ℤ`. -/
noncomputable def musclVanAlbadaFEStep (F : ℝ → ℝ → ℝ) (lam : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  u j - lam * (F (musclReconLeftState u (vanAlbadaSlope u) j)
    (musclReconRightState u (vanAlbadaSlope u) j) -
    F (musclReconLeftState u (vanAlbadaSlope u) (j - 1))
      (musclReconRightState u (vanAlbadaSlope u) (j - 1)))

theorem musclVanAlbadaFEStep_def (F : ℝ → ℝ → ℝ) (lam : ℝ) (u : ℤ → ℝ) :
    musclVanAlbadaFEStep F lam u = fun j ↦ u j - lam *
      (F (musclReconLeftState u (vanAlbadaSlope u) j)
        (musclReconRightState u (vanAlbadaSlope u) j) -
      F (musclReconLeftState u (vanAlbadaSlope u) (j - 1))
        (musclReconRightState u (vanAlbadaSlope u) (j - 1))) := rfl

@[simp, grind =] theorem musclVanAlbadaFEStep_apply (F : ℝ → ℝ → ℝ) (lam : ℝ) (u : ℤ → ℝ)
    (j : ℤ) : musclVanAlbadaFEStep F lam u j = u j - lam *
      (F (musclReconLeftState u (vanAlbadaSlope u) j)
        (musclReconRightState u (vanAlbadaSlope u) j) -
      F (musclReconLeftState u (vanAlbadaSlope u) (j - 1))
        (musclReconRightState u (vanAlbadaSlope u) (j - 1))) := rfl

/-- A spatially constant state is preserved by `musclVanAlbadaFEStep` on `ℤ`. -/
theorem musclVanAlbadaFEStep_const (F : ℝ → ℝ → ℝ) (lam c : ℝ) (j : ℤ) :
    musclVanAlbadaFEStep F lam (fun _ ↦ c) j = c := by
  simp [musclVanAlbadaFEStep_apply, musclReconLeftState_def, musclReconRightState_def]

/-- Identification of `musclVanAlbadaFEStep F (dt / dx)` with `forwardEulerStep` applied to the
semi-discrete operator `musclVanAlbadaRHS F dx`. -/
theorem musclVanAlbadaFEStep_eq_forwardEulerStep (F : ℝ → ℝ → ℝ) (dt dx : ℝ) (u : ℤ → ℝ) :
    musclVanAlbadaFEStep F (dt / dx) u = forwardEulerStep (musclVanAlbadaRHS F dx) dt u := by
  funext j
  rw [musclVanAlbadaFEStep_apply, forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, musclVanAlbadaRHS_apply]
  ring

/-- Harten incremental decomposition of `musclVanAlbadaFEStep` on `ℤ`. -/
theorem musclVanAlbadaFEStep_eq_hartenIncremental (F : ℝ → ℝ → ℝ) (lam : ℝ) (u : ℤ → ℝ)
    (j : ℤ) :
    musclVanAlbadaFEStep F lam u j =
      u j + (lam * musclIncD F u j) * (u (j + 1) - u j) -
        (lam * musclIncC F u (j - 1)) * (u j - u (j - 1)) := by
  have hinc := musclVanAlbadaRHS_eq_incremental F 1 u j
  rw [musclVanAlbadaRHS_apply, one_div_one, neg_one_mul] at hinc
  rw [musclVanAlbadaFEStep_apply]; linear_combination lam * hinc

private lemma muscl_fe_cfl_le_one {L₁ L₂ lam : ℝ} (hlam : 0 ≤ lam)
    (hcfl : lam * (1 + Real.sqrt 2 / 2) * (L₁ + L₂) ≤ 1)
    {c d : ℝ} (hc : c ≤ (1 + Real.sqrt 2 / 2) * L₁) (hd : d ≤ (1 + Real.sqrt 2 / 2) * L₂) :
    lam * d + lam * c ≤ 1 := by
  linarith [mul_le_mul_of_nonneg_left hd hlam, mul_le_mul_of_nonneg_left hc hlam]

/-- Preservation of bounded discrete total variation by `musclVanAlbadaFEStep` under the CFL
condition $\lambda (1 + \sqrt{2}/2)(L_1 + L_2) \le 1$. -/
theorem hasBoundedDiscreteTV_musclVanAlbadaFEStep {F : ℝ → ℝ → ℝ} {L₁ L₂ lam : ℝ}
    (hlam : 0 ≤ lam)
    (hF_mono : ∀ v, Monotone (fun w ↦ F w v)) (hF_anti : ∀ u, Antitone (fun w ↦ F u w))
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (hcfl : lam * (1 + Real.sqrt 2 / 2) * (L₁ + L₂) ≤ 1)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (musclVanAlbadaFEStep F lam u) :=
  hasBoundedDiscreteTV_of_hartenIncremental hu (musclVanAlbadaFEStep_eq_hartenIncremental F lam u)
    (fun j ↦ mul_nonneg hlam (musclIncD_nonneg hF_anti u j))
    (fun j ↦ mul_nonneg hlam (musclIncC_nonneg hF_mono u j))
    (fun j ↦ muscl_fe_cfl_le_one hlam hcfl (musclIncC_le hLip₁ u j) (musclIncD_le hLip₂ u j))

/-- Fully discrete Forward Euler TVD stability of the generalized MUSCL–van Albada scheme on `ℤ`
under $\lambda \ge 0$ and $\lambda (1 + \sqrt{2}/2)(L_1 + L_2) \le 1$. -/
theorem discreteTotalVariation_musclVanAlbadaFEStep_le {F : ℝ → ℝ → ℝ} {L₁ L₂ lam : ℝ}
    (hlam : 0 ≤ lam)
    (hF_mono : ∀ v, Monotone (fun w ↦ F w v)) (hF_anti : ∀ u, Antitone (fun w ↦ F u w))
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (hcfl : lam * (1 + Real.sqrt 2 / 2) * (L₁ + L₂) ≤ 1)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (musclVanAlbadaFEStep F lam u) ≤ discreteTotalVariation u :=
  discreteTotalVariation_le_of_hartenIncremental hu
    (musclVanAlbadaFEStep_eq_hartenIncremental F lam u)
    (fun j ↦ mul_nonneg hlam (musclIncD_nonneg hF_anti u j))
    (fun j ↦ mul_nonneg hlam (musclIncC_nonneg hF_mono u j))
    (fun j ↦ muscl_fe_cfl_le_one hlam hcfl (musclIncC_le hLip₁ u j) (musclIncD_le hLip₂ u j))

/-- Pointwise discrete maximum principle for `musclVanAlbadaFEStep` on `ℤ` under
$\lambda (1 + \sqrt{2}/2)(L_1 + L_2) \le 1$. -/
theorem mem_Icc_musclVanAlbadaFEStep {F : ℝ → ℝ → ℝ} {L₁ L₂ lam m M : ℝ}
    (hlam : 0 ≤ lam)
    (hF_mono : ∀ v, Monotone (fun w ↦ F w v)) (hF_anti : ∀ u, Antitone (fun w ↦ F u w))
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (hcfl : lam * (1 + Real.sqrt 2 / 2) * (L₁ + L₂) ≤ 1)
    {u : ℤ → ℝ} (hu_bdd : ∀ k : ℤ, m ≤ u k ∧ u k ≤ M) (j : ℤ) :
    m ≤ musclVanAlbadaFEStep F lam u j ∧ musclVanAlbadaFEStep F lam u j ≤ M :=
  mem_Icc_of_hartenIncremental (musclVanAlbadaFEStep_eq_hartenIncremental F lam u)
    (fun k ↦ mul_nonneg hlam (musclIncD_nonneg hF_anti u k))
    (fun k ↦ mul_nonneg hlam (musclIncC_nonneg hF_mono u k))
    (fun k ↦ muscl_fe_cfl_le_one hlam hcfl (musclIncC_le hLip₁ u (k - 1))
      (musclIncD_le hLip₂ u k)) hu_bdd j

/-- Fully discrete Forward Euler TVD stability for the central-upwind (KNP) MUSCL–van Albada
scheme on `ℤ` under $\lambda (1 + \sqrt{2}/2)(a^+ - a^-) \le 1$. -/
theorem discreteTotalVariation_musclVanAlbadaFEStep_centralUpwind_le
    {f df : ℝ → ℝ} {aNeg aPos lam : ℝ}
    (hlam : 0 ≤ lam) (haNeg : aNeg ≤ 0) (haPos : 0 ≤ aPos) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos)
    (hcfl : lam * (1 + Real.sqrt 2 / 2) * (aPos - aNeg) ≤ 1)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (musclVanAlbadaFEStep (centralUpwindFlux f aNeg aPos) lam u) ≤
      discreteTotalVariation u :=
  discreteTotalVariation_musclVanAlbadaFEStep_le hlam
    (centralUpwindFlux_monotone_left haPos hlt hf hbound)
    (centralUpwindFlux_antitone_right haNeg hlt hf hbound)
    (fun w₁ w₂ v ↦ abs_centralUpwindFlux_sub_left_le haPos hlt hf hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_centralUpwindFlux_sub_right_le haNeg hlt hf hbound x w₁ w₂)
    (by linarith) hu

/-- Fully discrete Forward Euler TVD stability for the Rusanov MUSCL–van Albada scheme on `ℤ`
under $\lambda (2 + \sqrt{2}) a \le 1$. -/
theorem discreteTotalVariation_musclVanAlbadaFEStep_rusanov_le
    {f df : ℝ → ℝ} {a lam : ℝ} (hlam : 0 ≤ lam)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, |df x| ≤ a)
    (hcfl : lam * (2 + Real.sqrt 2) * a ≤ 1)
    {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (musclVanAlbadaFEStep (rusanovFlux f a) lam u) ≤
      discreteTotalVariation u :=
  discreteTotalVariation_musclVanAlbadaFEStep_le hlam
    (rusanovFlux_monotone_left hf hbound) (rusanovFlux_antitone_right hf hbound)
    (fun w₁ w₂ v ↦ abs_rusanovFlux_sub_left_le hf hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_rusanovFlux_sub_right_le hf hbound x w₁ w₂) (by linarith) hu

/-- Case-1 counterexample refuting the literal repeated-index typo
$u^+_{j+1/2} := \bar{u}^n_j - \frac{1}{2} u'_{j+1}$ in the sentence following
`\label{eq:MUSCL FE}` (`Lu+Tadmor-VA_limiter-r.tex:640`): for the monotone-antitone,
consistent Lipschitz flux `F := fun _ v ↦ -v` (`L₁ = 0`, `L₂ = 1`), CFL ratio `lam := 1 / 2`
(satisfying `(1 / 2) * (1 + √2 / 2) * (0 + 1) ≤ 1`), and the unit impulse `u₀`
(`discreteTotalVariation u₀ = 2`), the literal-typo update `uTypo` has
`discreteTotalVariation uTypo = 4 > discreteTotalVariation u₀`. -/
theorem not_tvd_musclFE_literal_index_typo :
    let F : ℝ → ℝ → ℝ := fun _ v ↦ -v
    let lam : ℝ := 1 / 2
    let u₀ : ℤ → ℝ := fun j ↦ if j = 0 then (1 : ℝ) else 0
    let uTypo : ℤ → ℝ := fun j ↦
      u₀ j - lam *
        (F (musclReconLeftState u₀ (vanAlbadaSlope u₀) j)
            (u₀ j - (1 / 2 : ℝ) * vanAlbadaSlope u₀ (j + 1)) -
          F (musclReconLeftState u₀ (vanAlbadaSlope u₀) (j - 1))
            (u₀ (j - 1) - (1 / 2 : ℝ) * vanAlbadaSlope u₀ j))
    (∀ v, Monotone (fun w ↦ F w v)) ∧
      (∀ u, Antitone (fun w ↦ F u w)) ∧
      (∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ 0 * |w₁ - w₂|) ∧
      (∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ 1 * |w₁ - w₂|) ∧
      (∀ u, F u u = -u) ∧
      0 ≤ lam ∧
      lam * (1 + Real.sqrt 2 / 2) * (0 + 1) ≤ 1 ∧
      HasBoundedDiscreteTV u₀ ∧
      discreteTotalVariation u₀ = 2 ∧
      HasBoundedDiscreteTV uTypo ∧
      discreteTotalVariation uTypo = 4 ∧
      discreteTotalVariation u₀ < discreteTotalVariation uTypo := by
  intro F lam u₀ uTypo
  have hmono : ∀ v, Monotone (fun w ↦ F w v) := fun _ _ _ _ ↦ le_rfl
  have hanti : ∀ u, Antitone (fun w ↦ F u w) := fun _ _ _ h ↦ neg_le_neg h
  have hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ 0 * |w₁ - w₂| := fun _ _ _ ↦ by simp [F]
  have hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ 1 * |w₁ - w₂| := fun _ w₁ w₂ ↦ by
    dsimp only [F]
    rw [show (-w₁ - -w₂ : ℝ) = -(w₁ - w₂) by ring, abs_neg, one_mul]
  have hcons : ∀ u, F u u = -u := fun _ ↦ rfl
  have hlam : 0 ≤ lam := by norm_num [lam]
  have hsqrt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hcfl : lam * (1 + Real.sqrt 2 / 2) * (0 + 1) ≤ 1 := by dsimp only [lam]; linarith
  have hva : ∀ j : ℤ, vanAlbadaSlope u₀ j = 0 := fun j ↦ by
    rw [vanAlbadaSlope_def]
    by_cases hj0 : j = 0
    · subst hj0; simp [u₀, vanAlbada_def]
    · by_cases hj1 : j = 1
      · subst hj1; simp [u₀]
      · have hjm1 : j - 1 ≠ 0 := by omega
        simp [u₀, hj0, hjm1]
  have huTypo_eq :
      uTypo = fun j : ℤ ↦ if j = 0 then (3 / 2 : ℝ) else if j = 1 then -1 / 2 else 0 := by
    funext j
    dsimp only [uTypo, F, lam]
    simp_rw [hva]
    by_cases hj0 : j = 0
    · subst hj0; simp [u₀]; norm_num
    · by_cases hj1 : j = 1
      · subst hj1; simp [u₀]; norm_num
      · have hjm1 : j - 1 ≠ 0 := by omega
        simp [u₀, hj0, hj1, hjm1]
  have hbdd_typo : HasBoundedDiscreteTV uTypo := by
    rw [huTypo_eq]
    refine summable_of_ne_finset_zero (s := {(-1 : ℤ), 0, 1}) fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj_ne0 : j ≠ 0 := hj.2.1
    have hj_ne1 : j ≠ 1 := hj.2.2
    have hj1_ne0 : j + 1 ≠ 0 := by omega
    have hj1_ne1 : j + 1 ≠ 1 := by omega
    simp [hj_ne0, hj_ne1, hj1_ne0, hj1_ne1]
  have htv_typo : discreteTotalVariation uTypo = 4 := by
    rw [discreteTotalVariation_def, huTypo_eq, tsum_eq_sum (s := {(-1 : ℤ), 0, 1})]
    · simp; norm_num
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj_ne0 : j ≠ 0 := hj.2.1
      have hj_ne1 : j ≠ 1 := hj.2.2
      have hj1_ne0 : j + 1 ≠ 0 := by omega
      have hj1_ne1 : j + 1 ≠ 1 := by omega
      simp [hj_ne0, hj_ne1, hj1_ne0, hj1_ne1]
  refine ⟨hmono, hanti, hLip₁, hLip₂, hcons, hlam, hcfl,
    hasBoundedDiscreteTV_indicator_zero, discreteTotalVariation_indicator_zero,
    hbdd_typo, htv_typo, ?_⟩
  rw [discreteTotalVariation_indicator_zero, htv_typo]
  norm_num

/-- Periodic Forward Euler step for the generalized scalar MUSCL–van Albada scheme on `Fin N`. -/
noncomputable def musclVanAlbadaFEStepPeriodic {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ) (lam : ℝ)
    (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  u j - lam * (F (musclReconLeftStatePeriodic u (vanAlbadaSlopePeriodic u) j)
    (musclReconRightStatePeriodic u (vanAlbadaSlopePeriodic u) j) -
    F (musclReconLeftStatePeriodic u (vanAlbadaSlopePeriodic u) (periodicPrev j))
      (musclReconRightStatePeriodic u (vanAlbadaSlopePeriodic u) (periodicPrev j)))

theorem musclVanAlbadaFEStepPeriodic_def {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ) (lam : ℝ)
    (u : Fin N → ℝ) :
    musclVanAlbadaFEStepPeriodic F lam u = fun j ↦ u j - lam *
      (F (musclReconLeftStatePeriodic u (vanAlbadaSlopePeriodic u) j)
        (musclReconRightStatePeriodic u (vanAlbadaSlopePeriodic u) j) -
      F (musclReconLeftStatePeriodic u (vanAlbadaSlopePeriodic u) (periodicPrev j))
        (musclReconRightStatePeriodic u (vanAlbadaSlopePeriodic u) (periodicPrev j))) := rfl

@[simp, grind =] theorem musclVanAlbadaFEStepPeriodic_apply {N : ℕ} [NeZero N]
    (F : ℝ → ℝ → ℝ) (lam : ℝ) (u : Fin N → ℝ) (j : Fin N) :
    musclVanAlbadaFEStepPeriodic F lam u j = u j - lam *
      (F (musclReconLeftStatePeriodic u (vanAlbadaSlopePeriodic u) j)
        (musclReconRightStatePeriodic u (vanAlbadaSlopePeriodic u) j) -
      F (musclReconLeftStatePeriodic u (vanAlbadaSlopePeriodic u) (periodicPrev j))
        (musclReconRightStatePeriodic u (vanAlbadaSlopePeriodic u) (periodicPrev j))) := rfl

/-- A spatially constant state is preserved by `musclVanAlbadaFEStepPeriodic` on `Fin N`. -/
theorem musclVanAlbadaFEStepPeriodic_const {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ) (lam c : ℝ)
    (j : Fin N) : musclVanAlbadaFEStepPeriodic F lam (fun _ ↦ c) j = c := by
  simp [musclVanAlbadaFEStepPeriodic_apply]

/-- Identification of `musclVanAlbadaFEStepPeriodic F (dt / dx)` with `forwardEulerStep`
applied to `musclVanAlbadaRHSPeriodic F dx`. -/
theorem musclVanAlbadaFEStepPeriodic_eq_forwardEulerStep {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ)
    (dt dx : ℝ) (u : Fin N → ℝ) :
    musclVanAlbadaFEStepPeriodic F (dt / dx) u =
      forwardEulerStep (musclVanAlbadaRHSPeriodic F dx) dt u := by
  funext j
  rw [musclVanAlbadaFEStepPeriodic_apply, forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, musclVanAlbadaRHSPeriodic_apply]
  ring

/-- Fully discrete Forward Euler TVD stability of the generalized MUSCL–van Albada scheme on
`Fin N` under $\lambda \ge 0$ and $\lambda (1 + \sqrt{2}/2)(L_1 + L_2) \le 1$. -/
theorem periodicTotalVariation_musclVanAlbadaFEStep_le {N : ℕ} [NeZero N]
    {F : ℝ → ℝ → ℝ} {L₁ L₂ lam : ℝ} (hlam : 0 ≤ lam)
    (hF_mono : ∀ v, Monotone (fun w ↦ F w v)) (hF_anti : ∀ u, Antitone (fun w ↦ F u w))
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (hcfl : lam * (1 + Real.sqrt 2 / 2) * (L₁ + L₂) ≤ 1)
    (u : Fin N → ℝ) :
    periodicTotalVariation (musclVanAlbadaFEStepPeriodic F lam u) ≤
      periodicTotalVariation u := by
  refine NumericalAnalysis.periodicTotalVariation_le_of_hartenIncremental
    (C := fun j ↦ lam * musclIncDPeriodic F u j)
    (D := fun j ↦ lam * musclIncCPeriodic F u j)
    (fun j ↦ ?_)
    (fun j ↦ mul_nonneg hlam (musclIncDPeriodic_nonneg hF_anti u j))
    (fun j ↦ mul_nonneg hlam (musclIncCPeriodic_nonneg hF_mono u j))
    (fun j ↦ muscl_fe_cfl_le_one hlam hcfl
      (musclIncCPeriodic_le hLip₁ u j) (musclIncDPeriodic_le hLip₂ u j))
  have hinc := musclVanAlbadaRHSPeriodic_eq_incremental F 1 u j
  rw [musclVanAlbadaRHSPeriodic_apply, one_div_one, neg_one_mul] at hinc
  rw [musclVanAlbadaFEStepPeriodic_apply]
  linear_combination lam * hinc

/-- Optimal 3-stage 3rd-order Shu–Osher SSPRK3 TVD stability for the generalized MUSCL–van Albada
scheme on `Fin N`: under `0 ≤ dt`, `0 < dx`, and `(dt / dx) * (1 + √2 / 2) * (L₁ + L₂) ≤ 1`,
every stage `0 ≤ i ≤ 3` (and in particular `i = 3`) preserves `periodicTotalVariation`. -/
theorem periodicTotalVariation_musclVanAlbada_ssprk3_le {N : ℕ} [NeZero N]
    {F : ℝ → ℝ → ℝ} {L₁ L₂ dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hF_mono : ∀ v, Monotone (fun w ↦ F w v)) (hF_anti : ∀ u, Antitone (fun w ↦ F u w))
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (hcfl : (dt / dx) * (1 + Real.sqrt 2 / 2) * (L₁ + L₂) ≤ 1) (u₀ : Fin N → ℝ) :
    (∀ i ≤ 3, periodicTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHSPeriodic F dx) dt u₀ i) ≤ periodicTotalVariation u₀) ∧
      periodicTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHSPeriodic F dx) dt u₀ 3) ≤ periodicTotalVariation u₀ := by
  have hL₁ : 0 ≤ L₁ := by simpa using (abs_nonneg (F 1 0 - F 0 0)).trans (hLip₁ 1 0 0)
  have hL₂ : 0 ≤ L₂ := by simpa using (abs_nonneg (F 0 1 - F 0 0)).trans (hLip₂ 0 1 0)
  have hFE : ∀ τ ∈ Set.Icc 0 dt, ∀ u : Fin N → ℝ,
      periodicTotalVariation (forwardEulerStep (musclVanAlbadaRHSPeriodic F dx) τ u) ≤
        periodicTotalVariation u := by
    intro τ hτ u
    rw [← musclVanAlbadaFEStepPeriodic_eq_forwardEulerStep]
    have hτ_cfl : (τ / dx) * (1 + Real.sqrt 2 / 2) * (L₁ + L₂) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hτ.2 hdx.le)
        (show 0 ≤ (1 + Real.sqrt 2 / 2) * (L₁ + L₂) by positivity)
      linarith
    exact periodicTotalVariation_musclVanAlbadaFEStep_le (div_nonneg hτ.1 hdx.le)
      hF_mono hF_anti hLip₁ hLip₂ hτ_cfl u
  exact shuOsherRK3_strong_stability u₀ convexOn_periodicTotalVariation hFE hdt le_rfl

/-- SSPRK3 TVD stability for the central-upwind (KNP) MUSCL–van Albada scheme on `Fin N` under
`(dt / dx) * (1 + Real.sqrt 2 / 2) * (aPos - aNeg) ≤ 1`. -/
theorem periodicTotalVariation_centralUpwind_vanAlbada_ssprk3_le {N : ℕ} [NeZero N]
    {f df : ℝ → ℝ} {aNeg aPos dt dx : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (haNeg : aNeg ≤ 0) (haPos : 0 ≤ aPos) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos)
    (hcfl : (dt / dx) * (1 + Real.sqrt 2 / 2) * (aPos - aNeg) ≤ 1) (u₀ : Fin N → ℝ) :
    (∀ i ≤ 3, periodicTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHSPeriodic (centralUpwindFlux f aNeg aPos) dx) dt u₀ i) ≤
        periodicTotalVariation u₀) ∧
      periodicTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHSPeriodic (centralUpwindFlux f aNeg aPos) dx) dt u₀ 3) ≤
        periodicTotalVariation u₀ :=
  periodicTotalVariation_musclVanAlbada_ssprk3_le hdt hdx
    (centralUpwindFlux_monotone_left haPos hlt hf hbound)
    (centralUpwindFlux_antitone_right haNeg hlt hf hbound)
    (fun w₁ w₂ v ↦ abs_centralUpwindFlux_sub_left_le haPos hlt hf hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_centralUpwindFlux_sub_right_le haNeg hlt hf hbound x w₁ w₂)
    (by linarith) u₀

/-- SSPRK3 TVD stability for the Rusanov MUSCL–van Albada scheme on `Fin N` under
`(dt / dx) * (2 + Real.sqrt 2) * a ≤ 1`. -/
theorem periodicTotalVariation_rusanov_vanAlbada_ssprk3_le {N : ℕ} [NeZero N]
    {f df : ℝ → ℝ} {a dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, |df x| ≤ a)
    (hcfl : (dt / dx) * (2 + Real.sqrt 2) * a ≤ 1) (u₀ : Fin N → ℝ) :
    (∀ i ≤ 3, periodicTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHSPeriodic (rusanovFlux f a) dx) dt u₀ i) ≤ periodicTotalVariation u₀) ∧
      periodicTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHSPeriodic (rusanovFlux f a) dx) dt u₀ 3) ≤ periodicTotalVariation u₀ :=
  periodicTotalVariation_musclVanAlbada_ssprk3_le hdt hdx
    (rusanovFlux_monotone_left hf hbound) (rusanovFlux_antitone_right hf hbound)
    (fun w₁ w₂ v ↦ abs_rusanovFlux_sub_left_le hf hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_rusanovFlux_sub_right_le hf hbound x w₁ w₂) (by linarith) u₀

/-- Non-degenerate intended-domain witness on `ℤ`: with nonlinear flux `Real.sin`, central-upwind
flux `centralUpwindFlux Real.sin (-1) 1`, CFL ratio `lam = 1 / 4`, and the discrete Heaviside
step `j ↦ if 0 ≤ j then 1 else 0`, the initial discrete total variation is `1` and a single
Forward Euler MUSCL–van Albada step preserves bounded discrete total variation with `TV ≤ 1`. -/
theorem discreteTotalVariation_musclVanAlbadaFEStep_sin_witness :
    let u₀ : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    discreteTotalVariation u₀ = 1 ∧
      HasBoundedDiscreteTV
        (musclVanAlbadaFEStep (centralUpwindFlux Real.sin (-1) 1) (1 / 4) u₀) ∧
      discreteTotalVariation
          (musclVanAlbadaFEStep (centralUpwindFlux Real.sin (-1) 1) (1 / 4) u₀) ≤
        1 := by
  intro u₀
  have hderiv : ∀ x : ℝ, HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin
  have hbound : ∀ x : ℝ, -1 ≤ Real.cos x ∧ Real.cos x ≤ 1 :=
    fun x ↦ ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  have hsqrt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hcfl : (1 / 4 : ℝ) * (1 + Real.sqrt 2 / 2) * (1 - (-1)) ≤ 1 := by linarith
  have hbdd : HasBoundedDiscreteTV
      (musclVanAlbadaFEStep (centralUpwindFlux Real.sin (-1) 1) (1 / 4) u₀) :=
    hasBoundedDiscreteTV_musclVanAlbadaFEStep (by norm_num)
      (centralUpwindFlux_monotone_left (by norm_num) (by norm_num) hderiv hbound)
      (centralUpwindFlux_antitone_right (by norm_num) (by norm_num) hderiv hbound)
      (fun w₁ w₂ v ↦
        abs_centralUpwindFlux_sub_left_le (by norm_num) (by norm_num) hderiv hbound w₁ w₂ v)
      (fun x w₁ w₂ ↦
        abs_centralUpwindFlux_sub_right_le (by norm_num) (by norm_num) hderiv hbound x w₁ w₂)
      (by linarith) hasBoundedDiscreteTV_unitStep
  have htv := discreteTotalVariation_musclVanAlbadaFEStep_centralUpwind_le (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hderiv hbound hcfl hasBoundedDiscreteTV_unitStep
  refine ⟨discreteTotalVariation_unitStep, hbdd, ?_⟩
  simpa [discreteTotalVariation_unitStep] using htv

/-- Non-degenerate intended-domain witness on `Fin 4`: with `f = Real.sin`, central-upwind flux
`centralUpwindFlux Real.sin (-1) 1`, `dt = 1 / 4`, `dx = 1`, and the periodic impulse profile
`u₀ : Fin 4 → ℝ := fun j ↦ if j = 0 then 1 else 0`, we have `0 < periodicTotalVariation u₀` and
both stagewise and final SSPRK3 TVD bounds hold. -/
theorem periodicTotalVariation_centralUpwind_vanAlbada_ssprk3_witness :
    let u₀ : Fin 4 → ℝ := fun j ↦ if j = 0 then 1 else 0
    0 < periodicTotalVariation u₀ ∧
      (∀ i ≤ 3, periodicTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (musclVanAlbadaRHSPeriodic (centralUpwindFlux Real.sin (-1) 1) 1) (1 / 4) u₀ i) ≤
          periodicTotalVariation u₀) ∧
      periodicTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (musclVanAlbadaRHSPeriodic (centralUpwindFlux Real.sin (-1) 1) 1) (1 / 4) u₀ 3) ≤
          periodicTotalVariation u₀ := by
  intro u₀
  have htv0 : periodicTotalVariation u₀ = 2 := by
    have hp0 : periodicNext (0 : Fin 4) = 1 := by ext; simp
    have hp1 : periodicNext (1 : Fin 4) = 2 := by ext; simp
    have hp2 : periodicNext (2 : Fin 4) = 3 := by ext; simp
    have hp3 : periodicNext (3 : Fin 4) = 0 := by ext; simp
    rw [NumericalAnalysis.periodicTotalVariation_def, Fin.sum_univ_four, hp0, hp1, hp2, hp3]
    simp [u₀]; norm_num
  have hderiv : ∀ x : ℝ, HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin
  have hbound : ∀ x : ℝ, -1 ≤ Real.cos x ∧ Real.cos x ≤ 1 :=
    fun x ↦ ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  have hsqrt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hcfl : ((1 / 4 : ℝ) / 1) * (1 + Real.sqrt 2 / 2) * (1 - (-1)) ≤ 1 := by linarith
  exact ⟨by linarith, periodicTotalVariation_centralUpwind_vanAlbada_ssprk3_le (N := 4)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) hderiv hbound hcfl u₀⟩

/-! ### Infinite-Lattice `ℤ` Gottlieb–Shu–Osher SSP & SSPRK3 TVD Stability -/

private lemma discreteTotalVariation_zero : discreteTotalVariation (0 : ℤ → ℝ) = 0 := by
  rw [show (0 : ℤ → ℝ) = fun _ ↦ 0 from rfl, discreteTotalVariation_const]

private lemma hasBoundedDiscreteTV_add_int {u v : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) (hv : HasBoundedDiscreteTV v) :
    HasBoundedDiscreteTV (u + v) :=
  (hu.add hv).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun j ↦ by
    rw [Pi.add_apply, Pi.add_apply,
      show u (j + 1) + v (j + 1) - (u j + v j) = (u (j + 1) - u j) + (v (j + 1) - v j) by ring]
    exact abs_add_le _ _

/-- Scalar multiplication preserves `HasBoundedDiscreteTV` on `ℤ`. -/
theorem hasBoundedDiscreteTV_smul (c : ℝ) {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (c • u) := by
  rw [hasBoundedDiscreteTV_iff]
  have hfun : (fun j : ℤ ↦ |(c • u) (j + 1) - (c • u) j|) =
      fun j : ℤ ↦ |c| * |u (j + 1) - u j| := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  rw [hfun]
  exact hu.mul_left |c|

/-- Positive homogeneity of `discreteTotalVariation` under scalar multiplication on `ℤ`:
`discreteTotalVariation (c • u) = |c| * discreteTotalVariation u`. -/
theorem discreteTotalVariation_smul (c : ℝ) (u : ℤ → ℝ) :
    discreteTotalVariation (c • u) = |c| * discreteTotalVariation u := by
  rw [discreteTotalVariation_def, discreteTotalVariation_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]

/-- Subadditivity of `discreteTotalVariation` on sequences of bounded discrete total variation on
`ℤ`. -/
theorem discreteTotalVariation_add_le {u v : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) (hv : HasBoundedDiscreteTV v) :
    discreteTotalVariation (u + v) ≤ discreteTotalVariation u + discreteTotalVariation v := by
  have huv : HasBoundedDiscreteTV (u + v) := hasBoundedDiscreteTV_add_int hu hv
  rw [discreteTotalVariation_def, discreteTotalVariation_def, discreteTotalVariation_def,
    ← Summable.tsum_add hu hv]
  refine Summable.tsum_le_tsum (fun j ↦ ?_) huv (hu.add hv)
  rw [Pi.add_apply, Pi.add_apply,
    show u (j + 1) + v (j + 1) - (u j + v j) = (u (j + 1) - u j) + (v (j + 1) - v j) by ring]
  exact abs_add_le _ _

private lemma hasBoundedDiscreteTV_sum {ι : Type*} (s : Finset ι) (w : ι → ℤ → ℝ)
    (hw : ∀ k ∈ s, HasBoundedDiscreteTV (w k)) :
    HasBoundedDiscreteTV (∑ k ∈ s, w k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasBoundedDiscreteTV_add_int (hw a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hw k (Finset.mem_insert_of_mem hk))

private lemma discreteTotalVariation_sum_le {ι : Type*} (s : Finset ι) (w : ι → ℤ → ℝ)
    (hw : ∀ k ∈ s, HasBoundedDiscreteTV (w k)) :
    discreteTotalVariation (∑ k ∈ s, w k) ≤ ∑ k ∈ s, discreteTotalVariation (w k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discreteTotalVariation_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (discreteTotalVariation_add_le (hw a (Finset.mem_insert_self a s))
      (hasBoundedDiscreteTV_sum s w fun k hk ↦ hw k (Finset.mem_insert_of_mem hk))).trans
      (add_le_add le_rfl (ih fun k hk ↦ hw k (Finset.mem_insert_of_mem hk)))

/-- Preservation of `HasBoundedDiscreteTV` across all stages `0 ≤ i ≤ s` of a Shu–Osher
Runge–Kutta method on `ℤ` whenever forward Euler preserves `HasBoundedDiscreteTV` for
`τ ∈ Set.Icc 0 τ_FE` and the stage CFL condition `Δt * β_{ik} ≤ τ_FE * α_{ik}` holds. -/
theorem hasBoundedDiscreteTV_of_shuOsherStages {L : (ℤ → ℝ) → (ℤ → ℝ)} {α β : ℕ → ℕ → ℝ}
    {τ_FE Δt : ℝ} {s : ℕ} {u₀ : ℤ → ℝ} (hu₀ : HasBoundedDiscreteTV u₀)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : ℤ → ℝ,
      HasBoundedDiscreteTV u → HasBoundedDiscreteTV (forwardEulerStep L τ u))
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k)
    (hΔt : 0 ≤ Δt) (hcfl : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, Δt * β i k ≤ τ_FE * α i k) :
    ∀ i ≤ s, HasBoundedDiscreteTV (shuOsherStages α β L Δt u₀ i) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simpa using hu₀
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      rw [shuOsherStages_succ]
      refine hasBoundedDiscreteTV_sum Finset.univ _ fun k _ ↦ ?_
      have huk : HasBoundedDiscreteTV (shuOsherStages α β L Δt u₀ k) :=
        ih k k.2 ((Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hi))
      by_cases hα0 : α (m + 1) k = 0
      · have hΔβ0 : Δt * β (m + 1) k = 0 := le_antisymm
          (by simpa [hα0] using hcfl (m + 1) hm1 hi k)
          (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k))
        simp [hα0, hΔβ0]
      · have hα_pos : 0 < α (m + 1) k :=
          lt_of_le_of_ne (hα_nonneg (m + 1) hm1 hi k) (Ne.symm hα0)
        set τ : ℝ := Δt * β (m + 1) k / α (m + 1) k
        have hτ_mem : τ ∈ Set.Icc 0 τ_FE :=
          ⟨div_nonneg (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k)) hα_pos.le,
            (div_le_iff₀ hα_pos).mpr (hcfl (m + 1) hm1 hi k)⟩
        have hterm_eq : α (m + 1) k • shuOsherStages α β L Δt u₀ k +
            (Δt * β (m + 1) k) • L (shuOsherStages α β L Δt u₀ k) =
            α (m + 1) k • forwardEulerStep L τ (shuOsherStages α β L Δt u₀ k) := by
          simp only [τ, forwardEulerStep_apply, smul_add, smul_smul, mul_div_cancel₀ _ hα0]
        rw [hterm_eq]
        exact hasBoundedDiscreteTV_smul (α (m + 1) k) (hFE τ hτ_mem _ huk)

/-- Gottlieb–Shu–Osher strong stability preserving TVD bound on `ℤ`: on the convex invariant
subset `{u : ℤ → ℝ | HasBoundedDiscreteTV u}`, if forward Euler preserves `HasBoundedDiscreteTV`
and diminishes `discreteTotalVariation` for `τ ∈ Set.Icc 0 τ_FE`, then every stage
`0 ≤ i ≤ s` of a Shu–Osher method satisfies
`discreteTotalVariation (shuOsherStages α β L Δt u₀ i) ≤ discreteTotalVariation u₀`. -/
theorem discreteTotalVariation_le_of_shuOsherStages {L : (ℤ → ℝ) → (ℤ → ℝ)} {α β : ℕ → ℕ → ℝ}
    {τ_FE Δt : ℝ} {s : ℕ} {u₀ : ℤ → ℝ} (hu₀ : HasBoundedDiscreteTV u₀)
    (hFE_bdd : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : ℤ → ℝ,
      HasBoundedDiscreteTV u → HasBoundedDiscreteTV (forwardEulerStep L τ u))
    (hFE_tv : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : ℤ → ℝ,
      HasBoundedDiscreteTV u →
      discreteTotalVariation (forwardEulerStep L τ u) ≤ discreteTotalVariation u)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k)
    (hΔt : 0 ≤ Δt) (hcfl : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, Δt * β i k ≤ τ_FE * α i k) :
    ∀ i ≤ s, discreteTotalVariation (shuOsherStages α β L Δt u₀ i) ≤ discreteTotalVariation u₀ := by
  have hstage_bdd : ∀ i ≤ s, HasBoundedDiscreteTV (shuOsherStages α β L Δt u₀ i) :=
    hasBoundedDiscreteTV_of_shuOsherStages hu₀ hFE_bdd hα_nonneg hβ_nonneg hΔt hcfl
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      let w : Fin (m + 1) → ℤ → ℝ := fun k ↦
        α (m + 1) k • shuOsherStages α β L Δt u₀ k +
          (Δt * β (m + 1) k) • L (shuOsherStages α β L Δt u₀ k)
      have hw_bdd : ∀ k : Fin (m + 1), HasBoundedDiscreteTV (w k) := fun k ↦ by
        have hk_le : (k : ℕ) ≤ s := (Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hi)
        have huk : HasBoundedDiscreteTV (shuOsherStages α β L Δt u₀ k) := hstage_bdd k hk_le
        by_cases hα0 : α (m + 1) k = 0
        · have hΔβ0 : Δt * β (m + 1) k = 0 := le_antisymm
            (by simpa [hα0] using hcfl (m + 1) hm1 hi k)
            (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k))
          simp [w, hα0, hΔβ0]
        · have hα_pos : 0 < α (m + 1) k :=
            lt_of_le_of_ne (hα_nonneg (m + 1) hm1 hi k) (Ne.symm hα0)
          set τ : ℝ := Δt * β (m + 1) k / α (m + 1) k
          have hτ_mem : τ ∈ Set.Icc 0 τ_FE :=
            ⟨div_nonneg (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k)) hα_pos.le,
              (div_le_iff₀ hα_pos).mpr (hcfl (m + 1) hm1 hi k)⟩
          have hterm_eq :
              w k = α (m + 1) k • forwardEulerStep L τ (shuOsherStages α β L Δt u₀ k) := by
            simp only [w, τ, forwardEulerStep_apply, smul_add, smul_smul, mul_div_cancel₀ _ hα0]
          rw [hterm_eq]
          exact hasBoundedDiscreteTV_smul (α (m + 1) k) (hFE_bdd τ hτ_mem _ huk)
      have hw_tv : ∀ k : Fin (m + 1),
          discreteTotalVariation (w k) ≤ α (m + 1) k * discreteTotalVariation u₀ := fun k ↦ by
        have hk_le : (k : ℕ) ≤ s := (Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hi)
        have huk : HasBoundedDiscreteTV (shuOsherStages α β L Δt u₀ k) := hstage_bdd k hk_le
        by_cases hα0 : α (m + 1) k = 0
        · have hΔβ0 : Δt * β (m + 1) k = 0 := le_antisymm
            (by simpa [hα0] using hcfl (m + 1) hm1 hi k)
            (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k))
          simp [w, hα0, hΔβ0, discreteTotalVariation_zero]
        · have hα_pos : 0 < α (m + 1) k :=
            lt_of_le_of_ne (hα_nonneg (m + 1) hm1 hi k) (Ne.symm hα0)
          set τ : ℝ := Δt * β (m + 1) k / α (m + 1) k
          have hτ_mem : τ ∈ Set.Icc 0 τ_FE :=
            ⟨div_nonneg (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k)) hα_pos.le,
              (div_le_iff₀ hα_pos).mpr (hcfl (m + 1) hm1 hi k)⟩
          have hterm_eq :
              w k = α (m + 1) k • forwardEulerStep L τ (shuOsherStages α β L Δt u₀ k) := by
            simp only [w, τ, forwardEulerStep_apply, smul_add, smul_smul, mul_div_cancel₀ _ hα0]
          rw [hterm_eq, discreteTotalVariation_smul, abs_of_pos hα_pos]
          exact mul_le_mul_of_nonneg_left
            ((hFE_tv τ hτ_mem _ huk).trans (ih k k.2 hk_le)) hα_pos.le
      rw [shuOsherStages_succ]
      refine (discreteTotalVariation_sum_le Finset.univ w fun k _ ↦ hw_bdd k).trans ?_
      refine (Finset.sum_le_sum fun k _ ↦ hw_tv k).trans_eq ?_
      rw [← Finset.sum_mul, hα_sum (m + 1) hm1 hi, one_mul]

private lemma shuOsherRK3_coeff_bounds (i k : ℕ) :
    0 ≤ shuOsherRK3Alpha i k ∧ 0 ≤ shuOsherRK3Beta i k ∧
      shuOsherRK3Beta i k ≤ shuOsherRK3Alpha i k := by
  match i, k with
  | 1, 0 => change 0 ≤ (1 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1; norm_num
  | 2, 0 => change 0 ≤ (3 / 4 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 3 / 4; norm_num
  | 2, 1 => change 0 ≤ (1 / 4 : ℝ) ∧ 0 ≤ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 1 / 4; norm_num
  | 3, 0 => change 0 ≤ (1 / 3 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 / 3; norm_num
  | 3, 1 => change 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0; norm_num
  | 3, 2 => change 0 ≤ (2 / 3 : ℝ) ∧ 0 ≤ (2 / 3 : ℝ) ∧ (2 / 3 : ℝ) ≤ 2 / 3; norm_num
  | 0, _ | 1, _ + 1 | 2, _ + 2 | 3, _ + 3 | _ + 4, _ =>
    change 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0; norm_num

private lemma shuOsherRK3Alpha_row_sum {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    (∑ k : Fin i, shuOsherRK3Alpha i k) = 1 := by
  interval_cases i
  · rw [Fin.sum_univ_one]
    change (1 : ℝ) = 1
    rfl
  · rw [Fin.sum_univ_two]
    change (3 / 4 : ℝ) + 1 / 4 = 1
    norm_num
  · rw [Fin.sum_univ_three]
    change (1 / 3 : ℝ) + 0 + 2 / 3 = 1
    norm_num

/-- Optimal 3-stage 3rd-order Shu–Osher SSPRK3 TVD stability for the generalized MUSCL–van
Albada scheme on `ℤ`: under `0 ≤ dt`, `0 < dx`, and
`(dt / dx) * (1 + √2 / 2) * (L₁ + L₂) ≤ 1`, every stage `0 ≤ i ≤ 3` (and in particular `i = 3`)
preserves `HasBoundedDiscreteTV` and diminishes `discreteTotalVariation`. -/
theorem discreteTotalVariation_musclVanAlbada_ssprk3_le
    {F : ℝ → ℝ → ℝ} {L₁ L₂ dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hF_mono : ∀ v, Monotone (fun w ↦ F w v)) (hF_anti : ∀ u, Antitone (fun w ↦ F u w))
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (hcfl : (dt / dx) * (1 + Real.sqrt 2 / 2) * (L₁ + L₂) ≤ 1)
    {u₀ : ℤ → ℝ} (hu₀ : HasBoundedDiscreteTV u₀) :
    (∀ i ≤ 3,
      HasBoundedDiscreteTV (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS F dx) dt u₀ i) ∧
      discreteTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS F dx) dt u₀ i) ≤ discreteTotalVariation u₀) ∧
      HasBoundedDiscreteTV (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS F dx) dt u₀ 3) ∧
      discreteTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS F dx) dt u₀ 3) ≤ discreteTotalVariation u₀ := by
  have hL₁ : 0 ≤ L₁ := by simpa using (abs_nonneg (F 1 0 - F 0 0)).trans (hLip₁ 1 0 0)
  have hL₂ : 0 ≤ L₂ := by simpa using (abs_nonneg (F 0 1 - F 0 0)).trans (hLip₂ 0 1 0)
  have hτ_cfl : ∀ τ ∈ Set.Icc 0 dt, (τ / dx) * (1 + Real.sqrt 2 / 2) * (L₁ + L₂) ≤ 1 := by
    intro τ hτ
    have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hτ.2 hdx.le)
      (show 0 ≤ (1 + Real.sqrt 2 / 2) * (L₁ + L₂) by positivity)
    linarith
  have hFE_bdd : ∀ τ ∈ Set.Icc 0 dt, ∀ u : ℤ → ℝ,
      HasBoundedDiscreteTV u →
      HasBoundedDiscreteTV (forwardEulerStep (musclVanAlbadaRHS F dx) τ u) := by
    intro τ hτ u hu
    rw [← musclVanAlbadaFEStep_eq_forwardEulerStep]
    exact hasBoundedDiscreteTV_musclVanAlbadaFEStep (div_nonneg hτ.1 hdx.le)
      hF_mono hF_anti hLip₁ hLip₂ (hτ_cfl τ hτ) hu
  have hFE_tv : ∀ τ ∈ Set.Icc 0 dt, ∀ u : ℤ → ℝ,
      HasBoundedDiscreteTV u →
      discreteTotalVariation (forwardEulerStep (musclVanAlbadaRHS F dx) τ u) ≤
        discreteTotalVariation u := by
    intro τ hτ u hu
    rw [← musclVanAlbadaFEStep_eq_forwardEulerStep]
    exact discreteTotalVariation_musclVanAlbadaFEStep_le (div_nonneg hτ.1 hdx.le)
      hF_mono hF_anti hLip₁ hLip₂ (hτ_cfl τ hτ) hu
  have hα_nn : ∀ i, 1 ≤ i → i ≤ 3 → ∀ k : Fin i, 0 ≤ shuOsherRK3Alpha i k :=
    fun i _ _ k ↦ (shuOsherRK3_coeff_bounds i k).1
  have hβ_nn : ∀ i, 1 ≤ i → i ≤ 3 → ∀ k : Fin i, 0 ≤ shuOsherRK3Beta i k :=
    fun i _ _ k ↦ (shuOsherRK3_coeff_bounds i k).2.1
  have hcfl_stage : ∀ i, 1 ≤ i → i ≤ 3 → ∀ k : Fin i,
      dt * shuOsherRK3Beta i k ≤ dt * shuOsherRK3Alpha i k :=
    fun i _ _ k ↦ mul_le_mul_of_nonneg_left (shuOsherRK3_coeff_bounds i k).2.2 hdt
  have hbdd_all := hasBoundedDiscreteTV_of_shuOsherStages hu₀ hFE_bdd hα_nn hβ_nn hdt hcfl_stage
  have htv_all := discreteTotalVariation_le_of_shuOsherStages hu₀ hFE_bdd hFE_tv
    hα_nn (fun _ hi1 hi3 ↦ shuOsherRK3Alpha_row_sum hi1 hi3) hβ_nn hdt hcfl_stage
  exact ⟨fun i hi ↦ ⟨hbdd_all i hi, htv_all i hi⟩, hbdd_all 3 le_rfl, htv_all 3 le_rfl⟩

/-- SSPRK3 TVD stability for the central-upwind (KNP) MUSCL–van Albada scheme on `ℤ` under
`(dt / dx) * (1 + Real.sqrt 2 / 2) * (aPos - aNeg) ≤ 1`. -/
theorem discreteTotalVariation_centralUpwind_vanAlbada_ssprk3_le
    {f df : ℝ → ℝ} {aNeg aPos dt dx : ℝ}
    (hdt : 0 ≤ dt) (hdx : 0 < dx) (haNeg : aNeg ≤ 0) (haPos : 0 ≤ aPos) (hlt : aNeg < aPos)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, aNeg ≤ df x ∧ df x ≤ aPos)
    (hcfl : (dt / dx) * (1 + Real.sqrt 2 / 2) * (aPos - aNeg) ≤ 1)
    {u₀ : ℤ → ℝ} (hu₀ : HasBoundedDiscreteTV u₀) :
    (∀ i ≤ 3,
      HasBoundedDiscreteTV (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS (centralUpwindFlux f aNeg aPos) dx) dt u₀ i) ∧
      discreteTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS (centralUpwindFlux f aNeg aPos) dx) dt u₀ i) ≤
        discreteTotalVariation u₀) ∧
      HasBoundedDiscreteTV (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS (centralUpwindFlux f aNeg aPos) dx) dt u₀ 3) ∧
      discreteTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS (centralUpwindFlux f aNeg aPos) dx) dt u₀ 3) ≤
        discreteTotalVariation u₀ :=
  discreteTotalVariation_musclVanAlbada_ssprk3_le hdt hdx
    (centralUpwindFlux_monotone_left haPos hlt hf hbound)
    (centralUpwindFlux_antitone_right haNeg hlt hf hbound)
    (fun w₁ w₂ v ↦ abs_centralUpwindFlux_sub_left_le haPos hlt hf hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_centralUpwindFlux_sub_right_le haNeg hlt hf hbound x w₁ w₂)
    (by linarith) hu₀

/-- SSPRK3 TVD stability for the Rusanov MUSCL–van Albada scheme on `ℤ` under
`(dt / dx) * (2 + Real.sqrt 2) * a ≤ 1`. -/
theorem discreteTotalVariation_rusanov_vanAlbada_ssprk3_le
    {f df : ℝ → ℝ} {a dt dx : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hf : ∀ x, HasDerivAt f (df x) x) (hbound : ∀ x, |df x| ≤ a)
    (hcfl : (dt / dx) * (2 + Real.sqrt 2) * a ≤ 1)
    {u₀ : ℤ → ℝ} (hu₀ : HasBoundedDiscreteTV u₀) :
    (∀ i ≤ 3,
      HasBoundedDiscreteTV (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS (rusanovFlux f a) dx) dt u₀ i) ∧
      discreteTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS (rusanovFlux f a) dx) dt u₀ i) ≤
        discreteTotalVariation u₀) ∧
      HasBoundedDiscreteTV (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS (rusanovFlux f a) dx) dt u₀ 3) ∧
      discreteTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS (rusanovFlux f a) dx) dt u₀ 3) ≤
        discreteTotalVariation u₀ :=
  discreteTotalVariation_musclVanAlbada_ssprk3_le hdt hdx
    (rusanovFlux_monotone_left hf hbound) (rusanovFlux_antitone_right hf hbound)
    (fun w₁ w₂ v ↦ abs_rusanovFlux_sub_left_le hf hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_rusanovFlux_sub_right_le hf hbound x w₁ w₂) (by linarith) hu₀

/-- Non-degenerate intended-domain SSPRK3 witness on `ℤ`: with nonlinear flux `Real.sin`,
central-upwind flux `centralUpwindFlux Real.sin (-1) 1`, `dt = 1 / 4`, `dx = 1`, and the discrete
Heaviside step `j ↦ if 0 ≤ j then 1 else 0`, the initial discrete total variation is `1`, all
SSPRK3 stages `0 ≤ i ≤ 3` preserve `HasBoundedDiscreteTV`, and `discreteTotalVariation ≤ 1` holds
at every stage and at the final SSPRK3 step. -/
theorem discreteTotalVariation_centralUpwind_vanAlbada_ssprk3_witness :
    let u₀ : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    discreteTotalVariation u₀ = 1 ∧
      (∀ i ≤ 3,
        HasBoundedDiscreteTV (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (musclVanAlbadaRHS (centralUpwindFlux Real.sin (-1) 1) 1) (1 / 4) u₀ i) ∧
        discreteTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (musclVanAlbadaRHS (centralUpwindFlux Real.sin (-1) 1) 1) (1 / 4) u₀ i) ≤ 1) ∧
      HasBoundedDiscreteTV (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS (centralUpwindFlux Real.sin (-1) 1) 1) (1 / 4) u₀ 3) ∧
      discreteTotalVariation (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (musclVanAlbadaRHS (centralUpwindFlux Real.sin (-1) 1) 1) (1 / 4) u₀ 3) ≤ 1 := by
  intro u₀
  have hderiv : ∀ x : ℝ, HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin
  have hbound : ∀ x : ℝ, -1 ≤ Real.cos x ∧ Real.cos x ≤ 1 :=
    fun x ↦ ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  have hsqrt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hcfl : ((1 / 4 : ℝ) / 1) * (1 + Real.sqrt 2 / 2) * (1 - (-1)) ≤ 1 := by linarith
  have hssprk := discreteTotalVariation_centralUpwind_vanAlbada_ssprk3_le (by norm_num) one_pos
    (by norm_num) (by norm_num) (by norm_num) hderiv hbound hcfl hasBoundedDiscreteTV_unitStep
  rw [discreteTotalVariation_unitStep] at hssprk
  exact ⟨discreteTotalVariation_unitStep, hssprk⟩

end FullyDiscreteAndSSPRK3

end Papers.arxiv_2304_00437
