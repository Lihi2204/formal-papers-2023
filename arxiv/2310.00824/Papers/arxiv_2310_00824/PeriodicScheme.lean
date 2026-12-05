module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Lili Ju, Zhonghua Qiao,
   "Energy-Dissipative Spectral Renormalization Exponential Integrator Method for Gradient Flow
   Problems", arXiv:2310.00824, https://arxiv.org/abs/2310.00824, DOI:
   https://doi.org/10.1137/23m158190x. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00824.PeriodicDuhamel

/-!
# Periodic TDSR-ETD Schemes, Discrete Energy & Mass Laws, Picard Iteration, and Adaptive Stepping

This module formalizes the fully discrete periodic Fourier spectral TDSR-ETD schemes (both
unenforced $\theta = 0$ and $\theta$-enforced), their discrete modified energy dissipation,
consistency, boundedness equivalence, and $(R^n)^2$ coercivity laws, the periodic $H^{-1}$
Cahn--Hilliard specialization with discrete mass conservation, Algorithm 1 Picard iteration
decoupling and solvability, and the energy-variation adaptive time-stepping selector from Sections
2.1 and 4.2 of Dianming Hou, Lili Ju, and Zhonghua Qiao, *Energy-Dissipative Spectral
Renormalization Exponential Integrator Method for Gradient Flow Problems* (`arXiv:2310.00824`,
`ETD-TDSR.tex`).

## Main declarations

* **Fully discrete periodic TDSR-ETD schemes ($L^2$ Allen--Cahn and $H^{-1}$ Cahn--Hilliard)**:
  * `modifiedTDSREnergy`, `fourierBoxLift`, `IsPeriodicTDSRETDStep`, `IsAllenCahnTDSRETDStep`,
    `periodicCHDiscreteChemPot`, `IsPeriodicCahnHilliardTDSRETDStep`.
* **Discrete energy dissipation, boundedness equivalence, mass conservation, and coercivity**:
  * `energy_le_of_isPeriodicTDSRETDStep_zero`, `modifiedTDSREnergy_le_of_isPeriodicTDSRETDStep`,
    `modifiedTDSREnergy_antitone_of_step`, `abs_modifiedTDSREnergy_sub_le`,
    `bddAbove_energy_of_bddAbove_modifiedTDSREnergy`,
    `bddAbove_energy_iff_bddAbove_modifiedTDSREnergy_of_bdd`,
    `bddAbove_energy_and_modified_of_dissipative`, `factor_sq_le_of_dissipative`.
  * `periodicCahnHilliard_modifiedEnergy_le_of_step`,
    `periodicCahnHilliard_periodicMean_eq_of_step`, `periodicCahnHilliard_integral_eq_of_step`.
* **Algorithm 1 Picard decoupling, adaptive time-stepping, and nontrivial witnesses**:
  * `IsPicardScalarStep`, `IsPicardModeStep`, `IsPicardStep`,
    `isPicardStep_self_iff_isPeriodicTDSRETDStep`,
    `exists_nonneg_picardScalarRoot_of_theta_pos`,
    `not_exists_picardScalarRoot_theta_zero_of_ne`, `existsUnique_picardModeStep_of_ne_zero`.
  * `adaptiveTimeStep`, `le_adaptiveTimeStep`, `adaptiveTimeStep_pos`, `adaptiveTimeStep_le`,
    `adaptiveTimeStep_antitone_abs`, `adaptiveTimeStep_eq_min_of_large_rate`.
  * `exists_isPeriodicTDSRETDStep_backward_of_mode`,
    `exists_isPeriodicTDSRETDStep_and_not_witness`, `exists_isPicardStep_and_not_witness`.

## Source correspondence

* `ETD-TDSR.tex`:
  * Section 2.1, Remark (lines 230--292):
    `modifiedTDSREnergy`, `IsPeriodicTDSRETDStep`, `IsAllenCahnTDSRETDStep`,
    `energy_le_of_isPeriodicTDSRETDStep_zero`,
    `modifiedTDSREnergy_le_of_isPeriodicTDSRETDStep`, `modifiedTDSREnergy_antitone_of_step`,
    `abs_modifiedTDSREnergy_sub_le`, `bddAbove_energy_iff_bddAbove_modifiedTDSREnergy_of_bdd`,
    `factor_sq_le_of_dissipative`.
  * Section 2.1, Algorithm 1 (lines 295--312):
    `IsPicardScalarStep`, `IsPicardModeStep`, `IsPicardStep`,
    `isPicardStep_self_iff_isPeriodicTDSRETDStep`,
    `exists_nonneg_picardScalarRoot_of_theta_pos`,
    `not_exists_picardScalarRoot_theta_zero_of_ne`, `existsUnique_picardModeStep_of_ne_zero`.
  * Section 4.2 & Section 4.2.1, `\label{adp}` (lines 714--755):
    `adaptiveTimeStep`, `IsPeriodicCahnHilliardTDSRETDStep`,
    `periodicCahnHilliard_modifiedEnergy_le_of_step`,
    `periodicCahnHilliard_periodicMean_eq_of_step`, `periodicCahnHilliard_integral_eq_of_step`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric NumericalAnalysis Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_00824

/-! ### 1. Fully Discrete Periodic TDSR-ETD Scheme ($L^2$ Allen--Cahn & $H^{-1}$ Cahn--Hilliard) -/

section DiscreteSchemeDefs

/-- Modified discrete TDSR energy $\widetilde{E}_\theta(R, \phi) = E[\phi] + \theta (R^2 - 1)$
incorporating the scalar renormalization factor $R \in \mathbb{R}$ with enforcing parameter
$\theta \in \mathbb{R}$ (`\eqref{equ1}`, line 289). -/
def modifiedTDSREnergy {V : Type*} (E : V → ℝ) (θ R : ℝ) (φ : V) : ℝ :=
  E φ + θ * (R ^ 2 - 1)

/-- Definitional unfolding of `modifiedTDSREnergy`. -/
theorem modifiedTDSREnergy_def {V : Type*} (E : V → ℝ) (θ R : ℝ) (φ : V) :
    modifiedTDSREnergy E θ R φ = E φ + θ * (R ^ 2 - 1) := by rfl

@[simp, grind =]
theorem modifiedTDSREnergy_zero_theta {V : Type*} (E : V → ℝ) (R : ℝ) (φ : V) :
    modifiedTDSREnergy E 0 R φ = E φ := by simp [modifiedTDSREnergy_def]

@[simp, grind =]
theorem modifiedTDSREnergy_one_factor {V : Type*} (E : V → ℝ) (θ : ℝ) (φ : V) :
    modifiedTDSREnergy E θ 1 φ = E φ := by simp [modifiedTDSREnergy_def]

/-- Smooth trigonometric polynomial lift $\Pi_{FS} v \in H^m_{\mathrm{per}}([0, L]^d)$ of any
$v \in L^2([0, L]^d)$ truncated to `fourierBoxModes d N`. -/
def fourierBoxLift (d : ℕ) (L : ℝ) [Fact (0 < L)] (m N : ℕ)
    (v : Lp ℝ 2 (periodicBoxMeasure d L)) : PeriodicSobolev d L m :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ if k ∈ fourierBoxModes d N then torusCosCoeff v k else 0)
    (fun k ↦ if k ∈ fourierBoxModes d N then torusSinCoeff v k else 0)
    (fun k ↦ by
      by_cases hk : k ∈ fourierBoxModes d N
      · simp [hk, neg_mem_fourierBoxModes.2 hk]
      · simp [hk, mt neg_mem_fourierBoxModes.1 hk])
    (fun k ↦ by
      by_cases hk : k ∈ fourierBoxModes d N
      · simp [hk, neg_mem_fourierBoxModes.2 hk]
      · simp [hk, mt neg_mem_fourierBoxModes.1 hk])
    (summable_of_ne_finset_zero (s := fourierBoxModes d N) fun k hk ↦ by simp [hk])

@[simp]
theorem torusCosCoeff_fourierBoxLift {d : ℕ} {L : ℝ} [Fact (0 < L)] {m N : ℕ}
    (v : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusCosCoeff (fourierBoxLift d L m N v).val k =
      if k ∈ fourierBoxModes d N then torusCosCoeff v k else 0 := by
  unfold fourierBoxLift
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

@[simp]
theorem torusSinCoeff_fourierBoxLift {d : ℕ} {L : ℝ} [Fact (0 < L)] {m N : ℕ}
    (v : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusSinCoeff (fourierBoxLift d L m N v).val k =
      if k ∈ fourierBoxModes d N then torusSinCoeff v k else 0 := by
  unfold fourierBoxLift
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Underlying $L^2$ representative `(fourierBoxLift d L m N v).val` equals `fourierBoxProjL2`. -/
theorem val_fourierBoxLift {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m N : ℕ}
    (v : Lp ℝ 2 (periodicBoxMeasure d L)) :
    (fourierBoxLift d L m N v).val = fourierBoxProjL2 d L N v := by
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_) <;> simp

/-- `PeriodicSobolev.toL2` of `fourierBoxLift` equals `fourierBoxProjL2`. -/
theorem toL2_fourierBoxLift {d : ℕ} {L : ℝ} [Fact (0 < L)] {m N : ℕ}
    (v : Lp ℝ 2 (periodicBoxMeasure d L)) :
    PeriodicSobolev.toL2 (fourierBoxLift d L m N v) = fourierBoxProjL2 d L N v := by
  rw [PeriodicSobolev.toL2_apply, val_fourierBoxLift]

variable (d : ℕ) (L : ℝ) [Fact (0 < L)] (m N : ℕ) {r : ℕ}
  (lam : (Fin d → ℤ) → ℝ)
  (Nop : PeriodicSobolev d L m → Lp ℝ 2 (periodicBoxMeasure d L))
  (E D : PeriodicSobolev d L m → ℝ)
  (θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
  (R_prev R_next : ℝ) (ψ_prev ψ_next : PeriodicSobolev d L m)
  (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L m)

/-- **Fully discrete $(r + 1)$-th order periodic Fourier spectral TDSR-ETD step predicate** from
$(R^n, \psi_N^n)$ to $(R^{n+1}, \psi_N^{n+1})$ over $[t_n, t_n + \tau_1]$ with multistep history
`(R_past, ψ_past)` (`Fin r → _`), unifying the unenforced ($\theta = 0$, `\eqref{full-ds}`) and
$\theta$-enforced (`\eqref{full-ds-enf}`) coupled schemes:
1. Spectral trial-space membership $\Pi_{FS} \psi_N^{n+1} = \psi_N^{n+1}$;
2. Modewise ETD-AM cosine and sine equations for every $k \in \{-N, \dots, N\}^d$;
3. Clamped discrete modified-energy dissipation balance. -/
def IsPeriodicTDSRETDStep : Prop :=
  fourierBoxProj d L m N ψ_next = ψ_next ∧
    (∀ k ∈ fourierBoxModes d N,
      (R_next * torusCosCoeff ψ_next.val k =
        Real.exp (τ₁ * lam k) * (R_prev * torusCosCoeff ψ_prev.val k) -
          etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦
            torusCosCoeff (Nop (((Fin.cons R_next R_past : Fin (r + 1) → ℝ) j) •
              ((Fin.cons ψ_next ψ_past : Fin (r + 1) → _) j))) k)) ∧
      (R_next * torusSinCoeff ψ_next.val k =
        Real.exp (τ₁ * lam k) * (R_prev * torusSinCoeff ψ_prev.val k) -
          etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦
            torusSinCoeff (Nop (((Fin.cons R_next R_past : Fin (r + 1) → ℝ) j) •
              ((Fin.cons ψ_next ψ_past : Fin (r + 1) → _) j))) k))) ∧
    E (R_next • ψ_next) - E (R_prev • ψ_prev) + θ * (R_next ^ 2 - R_prev ^ 2) =
      -max (etdScalarQuad tₙ (tₙ + τ₁) nodes
        (fun j ↦ D (((Fin.cons R_next R_past : Fin (r + 1) → ℝ) j) •
          ((Fin.cons ψ_next ψ_past : Fin (r + 1) → _) j)))) 0

/-- Definitional unfolding of `IsPeriodicTDSRETDStep`. -/
theorem isPeriodicTDSRETDStep_def :
    IsPeriodicTDSRETDStep d L m N lam Nop E D θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
        R_past ψ_past =
      (fourierBoxProj d L m N ψ_next = ψ_next ∧
        (∀ k ∈ fourierBoxModes d N,
          (R_next * torusCosCoeff ψ_next.val k =
            Real.exp (τ₁ * lam k) * (R_prev * torusCosCoeff ψ_prev.val k) -
              etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦
                torusCosCoeff (Nop (((Fin.cons R_next R_past : Fin (r + 1) → ℝ) j) •
                  ((Fin.cons ψ_next ψ_past : Fin (r + 1) → _) j))) k)) ∧
          (R_next * torusSinCoeff ψ_next.val k =
            Real.exp (τ₁ * lam k) * (R_prev * torusSinCoeff ψ_prev.val k) -
              etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦
                torusSinCoeff (Nop (((Fin.cons R_next R_past : Fin (r + 1) → ℝ) j) •
                  ((Fin.cons ψ_next ψ_past : Fin (r + 1) → _) j))) k))) ∧
        E (R_next • ψ_next) - E (R_prev • ψ_prev) + θ * (R_next ^ 2 - R_prev ^ 2) =
          -max (etdScalarQuad tₙ (tₙ + τ₁) nodes
            (fun j ↦ D (((Fin.cons R_next R_past : Fin (r + 1) → ℝ) j) •
              ((Fin.cons ψ_next ψ_past : Fin (r + 1) → _) j)))) 0) := by rfl

@[simp, grind =]
theorem isPeriodicTDSRETDStep_iff :
    IsPeriodicTDSRETDStep d L m N lam Nop E D θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
        R_past ψ_past ↔
      fourierBoxProj d L m N ψ_next = ψ_next ∧
        (∀ k ∈ fourierBoxModes d N,
          (R_next * torusCosCoeff ψ_next.val k =
            Real.exp (τ₁ * lam k) * (R_prev * torusCosCoeff ψ_prev.val k) -
              etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦
                torusCosCoeff (Nop (((Fin.cons R_next R_past : Fin (r + 1) → ℝ) j) •
                  ((Fin.cons ψ_next ψ_past : Fin (r + 1) → _) j))) k)) ∧
          (R_next * torusSinCoeff ψ_next.val k =
            Real.exp (τ₁ * lam k) * (R_prev * torusSinCoeff ψ_prev.val k) -
              etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦
                torusSinCoeff (Nop (((Fin.cons R_next R_past : Fin (r + 1) → ℝ) j) •
                  ((Fin.cons ψ_next ψ_past : Fin (r + 1) → _) j))) k))) ∧
        E (R_next • ψ_next) - E (R_prev • ψ_prev) + θ * (R_next ^ 2 - R_prev ^ 2) =
          -max (etdScalarQuad tₙ (tₙ + τ₁) nodes
            (fun j ↦ D (((Fin.cons R_next R_past : Fin (r + 1) → ℝ) j) •
              ((Fin.cons ψ_next ψ_past : Fin (r + 1) → _) j)))) 0 := by rfl

end DiscreteSchemeDefs

section AllenCahnAndCahnHilliardDiscreteSchemes

/-- Concrete specialization of `IsPeriodicTDSRETDStep` on `PeriodicSobolev d L 2` to the periodic
$L^2$ Allen--Cahn Ginzburg--Landau gradient flow (`\eqref{full-ds-enf}`, lines 281--286) with
interfacial width `ε`, stabilizing parameter `s`, bulk potential `F`, and $L^2$ bulk derivative
map `fOp`. -/
def IsAllenCahnTDSRETDStep (d : ℕ) (L : ℝ) [Fact (0 < L)] (N : ℕ) {r : ℕ}
    (ε s : ℝ) (F : ℝ → ℝ)
    (fOp : Lp ℝ 2 (periodicBoxMeasure d L) → Lp ℝ 2 (periodicBoxMeasure d L))
    (θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev R_next : ℝ) (ψ_prev ψ_next : PeriodicSobolev d L 2)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 2) : Prop :=
  IsPeriodicTDSRETDStep d L 2 N (allenCahnSymbol L ε s)
    (fun φ ↦ fOp (PeriodicSobolev.toL2 φ) - s • PeriodicSobolev.toL2 φ)
    (fun φ ↦ ginzburgLandauEnergy d L ε F (PeriodicSobolev.toLower (by omega) φ))
    (fun φ ↦ ‖chemicalPotentialL2 d L ε φ (fOp (PeriodicSobolev.toL2 φ))‖ ^ 2)
    θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past

/-- Definitional unfolding of `IsAllenCahnTDSRETDStep`. -/
theorem isAllenCahnTDSRETDStep_def (d : ℕ) (L : ℝ) [Fact (0 < L)] (N : ℕ) {r : ℕ}
    (ε s : ℝ) (F : ℝ → ℝ)
    (fOp : Lp ℝ 2 (periodicBoxMeasure d L) → Lp ℝ 2 (periodicBoxMeasure d L))
    (θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev R_next : ℝ) (ψ_prev ψ_next : PeriodicSobolev d L 2)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 2) :
    IsAllenCahnTDSRETDStep d L N ε s F fOp θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
        R_past ψ_past =
      IsPeriodicTDSRETDStep d L 2 N (allenCahnSymbol L ε s)
        (fun φ ↦ fOp (PeriodicSobolev.toL2 φ) - s • PeriodicSobolev.toL2 φ)
        (fun φ ↦ ginzburgLandauEnergy d L ε F (PeriodicSobolev.toLower (by omega) φ))
        (fun φ ↦ ‖chemicalPotentialL2 d L ε φ (fOp (PeriodicSobolev.toL2 φ))‖ ^ 2)
        θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past := by rfl

/-- Discrete periodic Cahn--Hilliard chemical potential
$\mu_N(\phi) = -\varepsilon^2 \Delta \phi + \Pi_{FS} f(\phi) \in H^1_{\mathrm{per}}([0, L]^d)$ for
$\phi \in H^3_{\mathrm{per}}([0, L]^d)$ (`ETD-TDSR.tex`, Section 4.2.1, line 742). -/
def periodicCHDiscreteChemPot (d : ℕ) (L : ℝ) [Fact (0 < L)] (N : ℕ) (ε : ℝ)
    (fOp : Lp ℝ 2 (periodicBoxMeasure d L) → Lp ℝ 2 (periodicBoxMeasure d L))
    (φ : PeriodicSobolev d L 3) : PeriodicSobolev d L 1 :=
  -(ε ^ 2) • periodicLaplacianL d L 1 φ + fourierBoxLift d L 1 N (fOp (PeriodicSobolev.toL2 φ))

/-- Definitional unfolding of `periodicCHDiscreteChemPot`. -/
theorem periodicCHDiscreteChemPot_def (d : ℕ) (L : ℝ) [Fact (0 < L)] (N : ℕ) (ε : ℝ)
    (fOp : Lp ℝ 2 (periodicBoxMeasure d L) → Lp ℝ 2 (periodicBoxMeasure d L))
    (φ : PeriodicSobolev d L 3) :
    periodicCHDiscreteChemPot d L N ε fOp φ =
      -(ε ^ 2) • periodicLaplacianL d L 1 φ +
        fourierBoxLift d L 1 N (fOp (PeriodicSobolev.toL2 φ)) := by rfl

/-- Concrete specialization of `IsPeriodicTDSRETDStep` on `PeriodicSobolev d L 3` to the periodic
$H^{-1}$ Cahn--Hilliard gradient flow $\partial_t \phi = \Delta(-\varepsilon^2 \Delta \phi +
f(\phi))$ (`ETD-TDSR.tex`, Section 4.2.1, lines 741--745) with symbol `cahnHilliardSymbol L ε s`,
Laplacian nonlinear forcing $-\Delta \Pi_{FS}(f(\phi) - s\phi)$, and $H^{-1}$ Dirichlet dissipation
$\|\nabla \mu_N(\phi)\|_{L^2}^2$. -/
def IsPeriodicCahnHilliardTDSRETDStep (d : ℕ) (L : ℝ) [Fact (0 < L)] (N : ℕ) {r : ℕ}
    (ε s : ℝ) (F : ℝ → ℝ)
    (fOp : Lp ℝ 2 (periodicBoxMeasure d L) → Lp ℝ 2 (periodicBoxMeasure d L))
    (θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev R_next : ℝ) (ψ_prev ψ_next : PeriodicSobolev d L 3)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 3) : Prop :=
  IsPeriodicTDSRETDStep d L 3 N (cahnHilliardSymbol L ε s)
    (fun φ ↦ -PeriodicSobolev.toL2 (periodicLaplacianL d L 0
      (fourierBoxLift d L 2 N (fOp (PeriodicSobolev.toL2 φ) - s • PeriodicSobolev.toL2 φ))))
    (fun φ ↦ ginzburgLandauEnergy d L ε F (PeriodicSobolev.toLower (by omega) φ))
    (fun φ ↦ periodicGradEnergy d L (periodicCHDiscreteChemPot d L N ε fOp φ))
    θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past

/-- Definitional unfolding of `IsPeriodicCahnHilliardTDSRETDStep`. -/
theorem isPeriodicCahnHilliardTDSRETDStep_def (d : ℕ) (L : ℝ) [Fact (0 < L)] (N : ℕ) {r : ℕ}
    (ε s : ℝ) (F : ℝ → ℝ)
    (fOp : Lp ℝ 2 (periodicBoxMeasure d L) → Lp ℝ 2 (periodicBoxMeasure d L))
    (θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev R_next : ℝ) (ψ_prev ψ_next : PeriodicSobolev d L 3)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L 3) :
    IsPeriodicCahnHilliardTDSRETDStep d L N ε s F fOp θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
        R_past ψ_past =
      IsPeriodicTDSRETDStep d L 3 N (cahnHilliardSymbol L ε s)
        (fun φ ↦ -PeriodicSobolev.toL2 (periodicLaplacianL d L 0
          (fourierBoxLift d L 2 N (fOp (PeriodicSobolev.toL2 φ) - s • PeriodicSobolev.toL2 φ))))
        (fun φ ↦ ginzburgLandauEnergy d L ε F (PeriodicSobolev.toLower (by omega) φ))
        (fun φ ↦ periodicGradEnergy d L (periodicCHDiscreteChemPot d L N ε fOp φ))
        θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next R_past ψ_past := by rfl

end AllenCahnAndCahnHilliardDiscreteSchemes

/-! ### 2. Discrete Energy Dissipation, Boundedness, Coercivity, and Mass Conservation -/

section DiscreteEnergyAndMassLaws

/-- **Unenforced ($\theta = 0$) discrete energy dissipation law** (`ETD-TDSR.tex`, line 257): any
solution step of `IsPeriodicTDSRETDStep` at $\theta = 0$ satisfies
$E[R^{n+1}\psi_N^{n+1}] \le E[R^n\psi_N^n]$. -/
theorem energy_le_of_isPeriodicTDSRETDStep_zero {d : ℕ} {L : ℝ} [Fact (0 < L)] {m N r : ℕ}
    {lam : (Fin d → ℤ) → ℝ} {Nop : PeriodicSobolev d L m → Lp ℝ 2 (periodicBoxMeasure d L)}
    {E D : PeriodicSobolev d L m → ℝ} {tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ}
    {R_prev R_next : ℝ} {ψ_prev ψ_next : PeriodicSobolev d L m}
    {R_past : Fin r → ℝ} {ψ_past : Fin r → PeriodicSobolev d L m}
    (hstep : IsPeriodicTDSRETDStep d L m N lam Nop E D 0 tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    E (R_next • ψ_next) ≤ E (R_prev • ψ_prev) := by
  have hbal := hstep.2.2
  have hmax : 0 ≤ max (etdScalarQuad tₙ (tₙ + τ₁) nodes
      (fun j ↦ D (((Fin.cons R_next R_past : Fin (r + 1) → ℝ) j) •
        ((Fin.cons ψ_next ψ_past : Fin (r + 1) → _) j)))) 0 := le_max_right _ _
  linarith

/-- **Modified discrete energy dissipation law** (`\eqref{equ1}`, line 289): for **every** enforcing
parameter $\theta \in \mathbb{R}$, any solution step of `IsPeriodicTDSRETDStep` satisfies
`modifiedTDSREnergy E θ R_next (R_next • ψ_next) ≤
modifiedTDSREnergy E θ R_prev (R_prev • ψ_prev)`. -/
theorem modifiedTDSREnergy_le_of_isPeriodicTDSRETDStep {d : ℕ} {L : ℝ} [Fact (0 < L)] {m N r : ℕ}
    {lam : (Fin d → ℤ) → ℝ} {Nop : PeriodicSobolev d L m → Lp ℝ 2 (periodicBoxMeasure d L)}
    {E D : PeriodicSobolev d L m → ℝ} {θ tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ}
    {R_prev R_next : ℝ} {ψ_prev ψ_next : PeriodicSobolev d L m}
    {R_past : Fin r → ℝ} {ψ_past : Fin r → PeriodicSobolev d L m}
    (hstep : IsPeriodicTDSRETDStep d L m N lam Nop E D θ tₙ τ₁ nodes R_prev R_next ψ_prev ψ_next
      R_past ψ_past) :
    modifiedTDSREnergy E θ R_next (R_next • ψ_next) ≤
      modifiedTDSREnergy E θ R_prev (R_prev • ψ_prev) := by
  rw [modifiedTDSREnergy_def, modifiedTDSREnergy_def]
  have hbal := hstep.2.2
  have hmax : 0 ≤ max (etdScalarQuad tₙ (tₙ + τ₁) nodes
      (fun j ↦ D (((Fin.cons R_next R_past : Fin (r + 1) → ℝ) j) •
        ((Fin.cons ψ_next ψ_past : Fin (r + 1) → _) j)))) 0 := le_max_right _ _
  linarith

/-- Multi-step monotonicity: if every step decreases `modifiedTDSREnergy`, then the sequence
`n ↦ modifiedTDSREnergy E θ (R n) (φ n)` is antitone on `ℕ`. -/
theorem modifiedTDSREnergy_antitone_of_step {V : Type*} {E : V → ℝ} {θ : ℝ} {R : ℕ → ℝ}
    {φ : ℕ → V}
    (hstep : ∀ n,
      modifiedTDSREnergy E θ (R (n + 1)) (φ (n + 1)) ≤ modifiedTDSREnergy E θ (R n) (φ n)) :
    Antitone (fun n ↦ modifiedTDSREnergy E θ (R n) (φ n)) :=
  antitone_nat_of_succ_le hstep

/-- **$(r + 1)$-th order consistency of the modified discrete energy** (`ETD-TDSR.tex`, line 291):
whenever $|R - 1| \le C \tau^{r+1}$, the discrepancy between `modifiedTDSREnergy E θ R φ` and the
original energy `E φ` is at most $|\theta| (2 + C \tau^{r+1}) (C \tau^{r+1})$. -/
theorem abs_modifiedTDSREnergy_sub_le {V : Type*} (E : V → ℝ) (θ R : ℝ) (φ : V) {C τ : ℝ}
    {r : ℕ} (hR : |R - 1| ≤ C * τ ^ (r + 1)) :
    |modifiedTDSREnergy E θ R φ - E φ| ≤
      |θ| * (2 + C * τ ^ (r + 1)) * (C * τ ^ (r + 1)) := by
  have hδ : 0 ≤ C * τ ^ (r + 1) := (abs_nonneg _).trans hR
  have hsum : |R + 1| ≤ 2 + C * τ ^ (r + 1) :=
    (show |R + 1| = |(R - 1) + 2| by ring_nf) ▸
      (abs_add_le _ _).trans (by norm_num; linarith)
  calc |modifiedTDSREnergy E θ R φ - E φ|
      = |θ| * |R + 1| * |R - 1| := by
          rw [modifiedTDSREnergy_def, show E φ + θ * (R ^ 2 - 1) - E φ = θ * ((R + 1) * (R - 1)) by
            ring, abs_mul, abs_mul, mul_assoc]
    _ ≤ |θ| * (2 + C * τ ^ (r + 1)) * (C * τ ^ (r + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum (abs_nonneg θ)) hR (abs_nonneg _)
            (mul_nonneg (abs_nonneg θ) (by linarith))

/-- For $0 \le \theta$, upper boundedness of `{modifiedTDSREnergy E θ (R n) (φ n)}` unconditionally
implies upper boundedness of `{E (φ n)}`. -/
theorem bddAbove_energy_of_bddAbove_modifiedTDSREnergy {V : Type*} {E : V → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) {R : ℕ → ℝ} {φ : ℕ → V}
    (hbdd : BddAbove (Set.range fun n ↦ modifiedTDSREnergy E θ (R n) (φ n))) :
    BddAbove (Set.range fun n ↦ E (φ n)) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M + θ, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn : modifiedTDSREnergy E θ (R n) (φ n) ≤ M := hM ⟨n, rfl⟩
  rw [modifiedTDSREnergy_def] at hn
  linarith [mul_nonneg hθ (sq_nonneg (R n))]

/-- Under a uniform bound $|R^n| \le M_R$, `{E (φ n)}` is bounded from above if and only if
`{modifiedTDSREnergy E θ (R n) (φ n)}` is bounded from above (`ETD-TDSR.tex`, line 291). -/
theorem bddAbove_energy_iff_bddAbove_modifiedTDSREnergy_of_bdd {V : Type*} {E : V → ℝ} (θ : ℝ)
    {R : ℕ → ℝ} {φ : ℕ → V} {M_R : ℝ} (hR : ∀ n, |R n| ≤ M_R) :
    BddAbove (Set.range fun n ↦ E (φ n)) ↔
      BddAbove (Set.range fun n ↦ modifiedTDSREnergy E θ (R n) (φ n)) := by
  have hterm (n : ℕ) : |θ * ((R n) ^ 2 - 1)| ≤ |θ| * (M_R ^ 2 + 1) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg θ)
    have hsq : (R n) ^ 2 ≤ M_R ^ 2 := by
      rw [← sq_abs (R n)]; exact pow_le_pow_left₀ (abs_nonneg _) (hR n) 2
    exact (abs_sub _ _).trans (by norm_num; linarith [sq_nonneg (R n)])
  constructor <;> rintro ⟨M, hM⟩ <;> refine ⟨M + |θ| * (M_R ^ 2 + 1), ?_⟩ <;> rintro _ ⟨n, rfl⟩
  · have hn : E (φ n) ≤ M := hM ⟨n, rfl⟩
    have ht := (le_abs_self _).trans (hterm n)
    dsimp only; rw [modifiedTDSREnergy_def]; linarith
  · have hn : modifiedTDSREnergy E θ (R n) (φ n) ≤ M := hM ⟨n, rfl⟩
    have ht := (neg_le_abs _).trans (hterm n)
    rw [modifiedTDSREnergy_def] at hn; dsimp only; linarith

/-- Along any dissipative trajectory of `modifiedTDSREnergy` with $0 \le \theta$, both `{E (φ n)}`
and `{modifiedTDSREnergy E θ (R n) (φ n)}` are unconditionally bounded from above. -/
theorem bddAbove_energy_and_modified_of_dissipative {V : Type*} {E : V → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    {R : ℕ → ℝ} {φ : ℕ → V}
    (hdiss : ∀ n,
      modifiedTDSREnergy E θ (R (n + 1)) (φ (n + 1)) ≤ modifiedTDSREnergy E θ (R n) (φ n)) :
    BddAbove (Set.range fun n ↦ modifiedTDSREnergy E θ (R n) (φ n)) ∧
      BddAbove (Set.range fun n ↦ E (φ n)) ∧
      (BddAbove (Set.range fun n ↦ E (φ n)) ↔
        BddAbove (Set.range fun n ↦ modifiedTDSREnergy E θ (R n) (φ n))) := by
  have hant := modifiedTDSREnergy_antitone_of_step hdiss
  have hmod : BddAbove (Set.range fun n ↦ modifiedTDSREnergy E θ (R n) (φ n)) :=
    ⟨modifiedTDSREnergy E θ (R 0) (φ 0), by rintro _ ⟨n, rfl⟩; exact hant (Nat.zero_le n)⟩
  have horig := bddAbove_energy_of_bddAbove_modifiedTDSREnergy hθ hmod
  exact ⟨hmod, horig, ⟨fun _ ↦ hmod, fun _ ↦ horig⟩⟩

/-- **Uniform coercivity bound on $(R^n)^2$ for $0 < \theta$**: when $0 < \theta$ and $E$ is
bounded below by $c_{\min}$, along any dissipative trajectory of `modifiedTDSREnergy` the squared
renormalization factor satisfies
$(R^n)^2 \le 1 + (\widetilde{E}_\theta(R^0, \phi^0) - c_{\min}) / \theta$ for all
$n \in \mathbb{N}$. -/
theorem factor_sq_le_of_dissipative {V : Type*} {E : V → ℝ} {θ c_min : ℝ} (hθ : 0 < θ)
    (hE_low : ∀ u, c_min ≤ E u) {R : ℕ → ℝ} {φ : ℕ → V}
    (hdiss : ∀ n,
      modifiedTDSREnergy E θ (R (n + 1)) (φ (n + 1)) ≤ modifiedTDSREnergy E θ (R n) (φ n))
    (n : ℕ) :
    (R n) ^ 2 ≤ 1 + (modifiedTDSREnergy E θ (R 0) (φ 0) - c_min) / θ := by
  have hle : modifiedTDSREnergy E θ (R n) (φ n) ≤ modifiedTDSREnergy E θ (R 0) (φ 0) :=
    modifiedTDSREnergy_antitone_of_step hdiss (Nat.zero_le n)
  rw [modifiedTDSREnergy_def] at hle
  have hdiv : (R n) ^ 2 - 1 ≤ (modifiedTDSREnergy E θ (R 0) (φ 0) - c_min) / θ :=
    (le_div_iff₀ hθ).2 (by linarith [hE_low (φ n)])
  linarith

/-- Modified discrete energy dissipation for the periodic $H^{-1}$ Cahn--Hilliard scheme
`IsPeriodicCahnHilliardTDSRETDStep`. -/
theorem periodicCahnHilliard_modifiedEnergy_le_of_step {d : ℕ} {L : ℝ} [Fact (0 < L)] {N r : ℕ}
    {ε s : ℝ} {F : ℝ → ℝ}
    {fOp : Lp ℝ 2 (periodicBoxMeasure d L) → Lp ℝ 2 (periodicBoxMeasure d L)}
    {θ tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ}
    {R_prev R_next : ℝ} {ψ_prev ψ_next : PeriodicSobolev d L 3}
    {R_past : Fin r → ℝ} {ψ_past : Fin r → PeriodicSobolev d L 3}
    (hstep : IsPeriodicCahnHilliardTDSRETDStep d L N ε s F fOp θ tₙ τ₁ nodes R_prev R_next
      ψ_prev ψ_next R_past ψ_past) :
    modifiedTDSREnergy
        (fun φ : PeriodicSobolev d L 3 ↦
          ginzburgLandauEnergy d L ε F (PeriodicSobolev.toLower (by omega) φ))
        θ R_next (R_next • ψ_next) ≤
      modifiedTDSREnergy
        (fun φ : PeriodicSobolev d L 3 ↦
          ginzburgLandauEnergy d L ε F (PeriodicSobolev.toLower (by omega) φ))
        θ R_prev (R_prev • ψ_prev) :=
  modifiedTDSREnergy_le_of_isPeriodicTDSRETDStep hstep

/-- **Exact discrete spatial mean conservation** for the periodic $H^{-1}$ Cahn--Hilliard scheme
`IsPeriodicCahnHilliardTDSRETDStep`. -/
theorem periodicCahnHilliard_periodicMean_eq_of_step {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {N r : ℕ} {ε s : ℝ} {F : ℝ → ℝ}
    {fOp : Lp ℝ 2 (periodicBoxMeasure d L) → Lp ℝ 2 (periodicBoxMeasure d L)}
    {θ tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ}
    {R_prev R_next : ℝ} {ψ_prev ψ_next : PeriodicSobolev d L 3}
    {R_past : Fin r → ℝ} {ψ_past : Fin r → PeriodicSobolev d L 3}
    (hstep : IsPeriodicCahnHilliardTDSRETDStep d L N ε s F fOp θ tₙ τ₁ nodes R_prev R_next
      ψ_prev ψ_next R_past ψ_past) :
    periodicMean (R_next • ψ_next).val = periodicMean (R_prev • ψ_prev).val := by
  have hk0 := (hstep.2.1 0 (zero_mem_fourierBoxModes d N)).1
  have hquad0 : etdModeQuad tₙ (tₙ + τ₁) (cahnHilliardSymbol L ε s (0 : Fin d → ℤ)) nodes
      (fun j ↦ torusCosCoeff
        ((fun φ ↦ -PeriodicSobolev.toL2 (periodicLaplacianL d L 0 (fourierBoxLift d L 2 N
            (fOp (PeriodicSobolev.toL2 φ) - s • PeriodicSobolev.toL2 φ))))
          (((Fin.cons R_next R_past : Fin (r + 1) → ℝ) j) •
            ((Fin.cons ψ_next ψ_past : Fin (r + 1) → _) j))) 0) = 0 := by
    rw [etdModeQuad_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only
    rw [torusCosCoeff_neg_periodic hL.out, PeriodicSobolev.toL2_apply,
      torusCosCoeff_periodicLaplacianL, periodicFreqSq_zero, zero_mul, neg_zero, neg_zero,
      mul_zero]
  rw [hquad0, cahnHilliardSymbol_zero_mode, mul_zero, Real.exp_zero, one_mul, sub_zero] at hk0
  rw [periodicMean_def, periodicMean_def, PeriodicSobolev.val_smul, PeriodicSobolev.val_smul,
    torusCosCoeff_smul_periodic hL.out, torusCosCoeff_smul_periodic hL.out]
  exact hk0

/-- **Exact discrete total mass conservation** $\int_{[0, L]^d} R^{n+1}\psi_N^{n+1} =
\int_{[0, L]^d} R^n\psi_N^n$ for the periodic $H^{-1}$ Cahn--Hilliard scheme
`IsPeriodicCahnHilliardTDSRETDStep`. -/
theorem periodicCahnHilliard_integral_eq_of_step {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {N r : ℕ} {ε s : ℝ} {F : ℝ → ℝ}
    {fOp : Lp ℝ 2 (periodicBoxMeasure d L) → Lp ℝ 2 (periodicBoxMeasure d L)}
    {θ tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ}
    {R_prev R_next : ℝ} {ψ_prev ψ_next : PeriodicSobolev d L 3}
    {R_past : Fin r → ℝ} {ψ_past : Fin r → PeriodicSobolev d L 3}
    (hstep : IsPeriodicCahnHilliardTDSRETDStep d L N ε s F fOp θ tₙ τ₁ nodes R_prev R_next
      ψ_prev ψ_next R_past ψ_past) :
    ∫ x, (R_next • ψ_next).val x ∂(periodicBoxMeasure d L) =
      ∫ x, (R_prev • ψ_prev).val x ∂(periodicBoxMeasure d L) := by
  have hm := periodicCahnHilliard_periodicMean_eq_of_step hstep
  rw [periodicMean_eq_inv_mul_integral hL.out, periodicMean_eq_inv_mul_integral hL.out] at hm
  exact mul_left_cancel₀ (inv_ne_zero (pow_pos hL.out d).ne') hm

end DiscreteEnergyAndMassLaws

/-! ### 3. Algorithm 1: Picard Iteration Decoupling and Solvability -/

section PicardScalarDefs

variable {V : Type*} [SMul ℝ V] (E D : V → ℝ) {r : ℕ}
  (θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
  (R_prev : ℝ) (ψ_prev : V) (R_past : Fin r → ℝ) (ψ_past : Fin r → V)
  (R_m : ℝ) (ψ_m : V) (R_m1 : ℝ)

/-- **Algorithm 1, Step (i)** (`ETD-TDSR.tex`, lines 298--302): scalar nonlinear Picard equation
determining $R^{n+1,(m+1)}$ (`R_m1`) from frozen spatial profile $\psi_N^{n+1,(m)}$ (`ψ_m`) and
frozen dissipation quadrature. -/
def IsPicardScalarStep : Prop :=
  E (R_m1 • ψ_m) + θ * R_m1 ^ 2 =
    E (R_prev • ψ_prev) + θ * R_prev ^ 2 -
      max (etdScalarQuad tₙ (tₙ + τ₁) nodes
        (fun j ↦ D (((Fin.cons R_m R_past : Fin (r + 1) → ℝ) j) •
          ((Fin.cons ψ_m ψ_past : Fin (r + 1) → V) j)))) 0

/-- Definitional unfolding of `IsPicardScalarStep`. -/
theorem isPicardScalarStep_def :
    IsPicardScalarStep E D θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 =
      (E (R_m1 • ψ_m) + θ * R_m1 ^ 2 =
        E (R_prev • ψ_prev) + θ * R_prev ^ 2 -
          max (etdScalarQuad tₙ (tₙ + τ₁) nodes
            (fun j ↦ D (((Fin.cons R_m R_past : Fin (r + 1) → ℝ) j) •
              ((Fin.cons ψ_m ψ_past : Fin (r + 1) → V) j)))) 0) := by rfl

@[simp, grind =]
theorem isPicardScalarStep_iff :
    IsPicardScalarStep E D θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 ↔
      E (R_m1 • ψ_m) + θ * R_m1 ^ 2 =
        E (R_prev • ψ_prev) + θ * R_prev ^ 2 -
          max (etdScalarQuad tₙ (tₙ + τ₁) nodes
            (fun j ↦ D (((Fin.cons R_m R_past : Fin (r + 1) → ℝ) j) •
              ((Fin.cons ψ_m ψ_past : Fin (r + 1) → V) j)))) 0 := by rfl

end PicardScalarDefs

section PicardModeDefs

variable (d : ℕ) (L : ℝ) [Fact (0 < L)] (m N : ℕ) {r : ℕ}
  (lam : (Fin d → ℤ) → ℝ)
  (Nop : PeriodicSobolev d L m → Lp ℝ 2 (periodicBoxMeasure d L))

/-- **Algorithm 1, Step (ii)** (`ETD-TDSR.tex`, lines 303--308): decoupled modewise linear system
determining $\psi_N^{n+1,(m+1)}$ (`ψ_m1`) using updated $R^{n+1,(m+1)}$ (`R_m1`) paired with
$\psi_N^{n+1,(m)}$ (`ψ_m`) inside the leading nonlinear quadrature node. -/
def IsPicardModeStep (tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L m)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L m)
    (ψ_m : PeriodicSobolev d L m) (R_m1 : ℝ) (ψ_m1 : PeriodicSobolev d L m) : Prop :=
  fourierBoxProj d L m N ψ_m1 = ψ_m1 ∧
    ∀ k ∈ fourierBoxModes d N,
      (R_m1 * torusCosCoeff ψ_m1.val k =
        Real.exp (τ₁ * lam k) * (R_prev * torusCosCoeff ψ_prev.val k) -
          etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦
            torusCosCoeff (Nop (((Fin.cons R_m1 R_past : Fin (r + 1) → ℝ) j) •
              ((Fin.cons ψ_m ψ_past : Fin (r + 1) → _) j))) k)) ∧
      (R_m1 * torusSinCoeff ψ_m1.val k =
        Real.exp (τ₁ * lam k) * (R_prev * torusSinCoeff ψ_prev.val k) -
          etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦
            torusSinCoeff (Nop (((Fin.cons R_m1 R_past : Fin (r + 1) → ℝ) j) •
              ((Fin.cons ψ_m ψ_past : Fin (r + 1) → _) j))) k))

/-- Definitional unfolding of `IsPicardModeStep`. -/
theorem isPicardModeStep_def (tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L m)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L m)
    (ψ_m : PeriodicSobolev d L m) (R_m1 : ℝ) (ψ_m1 : PeriodicSobolev d L m) :
    IsPicardModeStep d L m N lam Nop tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past ψ_m R_m1 ψ_m1 =
      (fourierBoxProj d L m N ψ_m1 = ψ_m1 ∧
        ∀ k ∈ fourierBoxModes d N,
          (R_m1 * torusCosCoeff ψ_m1.val k =
            Real.exp (τ₁ * lam k) * (R_prev * torusCosCoeff ψ_prev.val k) -
              etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦
                torusCosCoeff (Nop (((Fin.cons R_m1 R_past : Fin (r + 1) → ℝ) j) •
                  ((Fin.cons ψ_m ψ_past : Fin (r + 1) → _) j))) k)) ∧
          (R_m1 * torusSinCoeff ψ_m1.val k =
            Real.exp (τ₁ * lam k) * (R_prev * torusSinCoeff ψ_prev.val k) -
              etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦
                torusSinCoeff (Nop (((Fin.cons R_m1 R_past : Fin (r + 1) → ℝ) j) •
                  ((Fin.cons ψ_m ψ_past : Fin (r + 1) → _) j))) k))) := by rfl

@[simp, grind =]
theorem isPicardModeStep_iff (tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L m)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L m)
    (ψ_m : PeriodicSobolev d L m) (R_m1 : ℝ) (ψ_m1 : PeriodicSobolev d L m) :
    IsPicardModeStep d L m N lam Nop tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past ψ_m R_m1 ψ_m1 ↔
      fourierBoxProj d L m N ψ_m1 = ψ_m1 ∧
        ∀ k ∈ fourierBoxModes d N,
          (R_m1 * torusCosCoeff ψ_m1.val k =
            Real.exp (τ₁ * lam k) * (R_prev * torusCosCoeff ψ_prev.val k) -
              etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦
                torusCosCoeff (Nop (((Fin.cons R_m1 R_past : Fin (r + 1) → ℝ) j) •
                  ((Fin.cons ψ_m ψ_past : Fin (r + 1) → _) j))) k)) ∧
          (R_m1 * torusSinCoeff ψ_m1.val k =
            Real.exp (τ₁ * lam k) * (R_prev * torusSinCoeff ψ_prev.val k) -
              etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦
                torusSinCoeff (Nop (((Fin.cons R_m1 R_past : Fin (r + 1) → ℝ) j) •
                  ((Fin.cons ψ_m ψ_past : Fin (r + 1) → _) j))) k)) := by rfl

/-- **Algorithm 1 Picard iteration relation** mapping $(R^{n+1,(m)}, \psi_N^{n+1,(m)})$ to
$(R^{n+1,(m+1)}, \psi_N^{n+1,(m+1)})$ via decoupled Steps (i) and (ii). -/
def IsPicardStep (E D : PeriodicSobolev d L m → ℝ) (θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L m)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L m)
    (R_m : ℝ) (ψ_m : PeriodicSobolev d L m) (R_m1 : ℝ) (ψ_m1 : PeriodicSobolev d L m) : Prop :=
  IsPicardScalarStep E D θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 ∧
    IsPicardModeStep d L m N lam Nop tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past ψ_m R_m1 ψ_m1

/-- Definitional unfolding of `IsPicardStep`. -/
theorem isPicardStep_def (E D : PeriodicSobolev d L m → ℝ) (θ tₙ τ₁ : ℝ)
    (nodes : Fin (r + 1) → ℝ) (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L m)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L m)
    (R_m : ℝ) (ψ_m : PeriodicSobolev d L m) (R_m1 : ℝ) (ψ_m1 : PeriodicSobolev d L m) :
    IsPicardStep d L m N lam Nop E D θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 ψ_m1 =
      (IsPicardScalarStep E D θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 ∧
        IsPicardModeStep d L m N lam Nop tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past ψ_m R_m1 ψ_m1) :=
  by rfl

@[simp, grind =]
theorem isPicardStep_iff (E D : PeriodicSobolev d L m → ℝ) (θ tₙ τ₁ : ℝ)
    (nodes : Fin (r + 1) → ℝ) (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L m)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L m)
    (R_m : ℝ) (ψ_m : PeriodicSobolev d L m) (R_m1 : ℝ) (ψ_m1 : PeriodicSobolev d L m) :
    IsPicardStep d L m N lam Nop E D θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 ψ_m1 ↔
      IsPicardScalarStep E D θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 ∧
        IsPicardModeStep d L m N lam Nop tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past ψ_m R_m1 ψ_m1 :=
  by rfl

/-- **Picard fixed-point equivalence**: $(R_*, \psi_*)$ is a fixed point of Algorithm 1
(`IsPicardStep ... R_star ψ_star R_star ψ_star`) if and only if $(R_*, \psi_*)$ solves the fully
discrete coupled periodic TDSR-ETD system `IsPeriodicTDSRETDStep`. -/
theorem isPicardStep_self_iff_isPeriodicTDSRETDStep (E D : PeriodicSobolev d L m → ℝ)
    (θ tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ) (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L m)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L m)
    (R_star : ℝ) (ψ_star : PeriodicSobolev d L m) :
    IsPicardStep d L m N lam Nop E D θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_star ψ_star
        R_star ψ_star ↔
      IsPeriodicTDSRETDStep d L m N lam Nop E D θ tₙ τ₁ nodes R_prev R_star ψ_prev ψ_star
        R_past ψ_past := by
  rw [isPicardStep_iff, isPicardScalarStep_iff, isPicardModeStep_iff, isPeriodicTDSRETDStep_iff]
  exact ⟨fun ⟨hsc, hproj, hmodes⟩ ↦ ⟨hproj, hmodes, by linarith⟩,
    fun ⟨hproj, hmodes, hbal⟩ ↦ ⟨by linarith, hproj, hmodes⟩⟩

end PicardModeDefs

section PicardSolvability

/-- **Existence of a nonnegative scalar root in Algorithm 1 Step (i) for $0 < \theta$**: if
$0 < \theta$, the ray energy $R \mapsto E(R \cdot \psi_m)$ is continuous and bounded below by
$c_{\min}$ on $[0, \infty)$, and $E(0)$ does not exceed the Step (i) right-hand side, then there
exists $R_{m+1} \ge 0$ satisfying `IsPicardScalarStep`. -/
theorem exists_nonneg_picardScalarRoot_of_theta_pos {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {E D : V → ℝ} {r : ℕ} {θ c_min tₙ τ₁ : ℝ} (hθ : 0 < θ) {nodes : Fin (r + 1) → ℝ}
    {R_prev : ℝ} {ψ_prev : V} {R_past : Fin r → ℝ} {ψ_past : Fin r → V}
    {R_m : ℝ} {ψ_m : V}
    (hcont : ContinuousOn (fun R : ℝ ↦ E (R • ψ_m)) (Set.Ici 0))
    (hlow : ∀ R : ℝ, 0 ≤ R → c_min ≤ E (R • ψ_m))
    (h0 : E 0 ≤ E (R_prev • ψ_prev) + θ * R_prev ^ 2 -
      max (etdScalarQuad tₙ (tₙ + τ₁) nodes
        (fun j ↦ D (((Fin.cons R_m R_past : Fin (r + 1) → ℝ) j) •
          ((Fin.cons ψ_m ψ_past : Fin (r + 1) → V) j)))) 0) :
    ∃ R_m1 ≥ 0, IsPicardScalarStep E D θ tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m ψ_m R_m1 := by
  set rhs : ℝ := E (R_prev • ψ_prev) + θ * R_prev ^ 2 -
    max (etdScalarQuad tₙ (tₙ + τ₁) nodes
      (fun j ↦ D (((Fin.cons R_m R_past : Fin (r + 1) → ℝ) j) •
        ((Fin.cons ψ_m ψ_past : Fin (r + 1) → V) j)))) 0
  let g : ℝ → ℝ := fun R ↦ E (R • ψ_m) + θ * R ^ 2
  let B : ℝ := max 1 ((rhs - c_min) / θ)
  have h1B : 1 ≤ B := le_max_left _ _
  have h0B : 0 ≤ B := zero_le_one.trans h1B
  have hg_cont : ContinuousOn g (Set.Icc 0 B) :=
    (hcont.mono Set.Icc_subset_Ici_self).add (continuousOn_const.mul (continuousOn_id.pow 2))
  have hg0 : g 0 ≤ rhs := by simpa [g, zero_smul] using h0
  have hgB : rhs ≤ g B := by
    have hdiv_le : (rhs - c_min) / θ ≤ B := le_max_right _ _
    have h1 : rhs - c_min ≤ θ * B := by
      have hm := mul_le_mul_of_nonneg_left hdiv_le hθ.le
      rwa [mul_div_cancel₀ _ hθ.ne'] at hm
    have hmul : rhs - c_min ≤ θ * B ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left (by nlinarith : B ≤ B ^ 2) hθ.le)
    dsimp only [g]
    linarith [hlow B h0B]
  obtain ⟨R_m1, hR_mem, hR_eq⟩ := intermediate_value_Icc h0B hg_cont ⟨hg0, hgB⟩
  exact ⟨R_m1, hR_mem.1, hR_eq⟩

/-- **Non-existence contrast at $\theta = 0$**: when $\theta = 0$ and $\psi_m = 0$, if
$E(0) \ne E(R^n \psi_N^n) - \max(\mathcal{I}_2^r, 0)$, Step (i) admits **no** scalar solution
$R_{m+1} \in \mathbb{R}$. -/
theorem not_exists_picardScalarRoot_theta_zero_of_ne {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {E D : V → ℝ} {r : ℕ} {tₙ τ₁ : ℝ} {nodes : Fin (r + 1) → ℝ}
    {R_prev : ℝ} {ψ_prev : V} {R_past : Fin r → ℝ} {ψ_past : Fin r → V} {R_m : ℝ}
    (hne : E 0 ≠ E (R_prev • ψ_prev) -
      max (etdScalarQuad tₙ (tₙ + τ₁) nodes
        (fun j ↦ D (((Fin.cons R_m R_past : Fin (r + 1) → ℝ) j) •
          ((Fin.cons (0 : V) ψ_past : Fin (r + 1) → V) j)))) 0) :
    ¬ ∃ R_m1 : ℝ,
      IsPicardScalarStep E D 0 tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past R_m 0 R_m1 := by
  rintro ⟨R_m1, hsol⟩
  rw [isPicardScalarStep_iff, smul_zero, zero_mul, add_zero, zero_mul, add_zero] at hsol
  exact hne hsol

private theorem etdModeQuad_neg_vals {r : ℕ} (t₀ t₁ lam : ℝ) (nodes : Fin (r + 1) → ℝ)
    (vals : Fin (r + 1) → ℝ) :
    etdModeQuad t₀ t₁ lam nodes (fun j ↦ -vals j) = -etdModeQuad t₀ t₁ lam nodes vals := by
  simp [etdModeQuad_def, mul_neg, Finset.sum_neg_distrib]

/-- **Unique linear solvability of Algorithm 1 Step (ii) for $R^{n+1,(m+1)} \ne 0$**: whenever
$R_{m+1} \ne 0$ and the linear symbol `lam` is even on `fourierBoxModes d N`, there exists a
**unique** $\psi_{m+1} \in H^m_{\mathrm{per}}([0, L]^d)$ satisfying `IsPicardModeStep`. -/
theorem existsUnique_picardModeStep_of_ne_zero (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m N : ℕ)
    {r : ℕ} {lam : (Fin d → ℤ) → ℝ} (hlam : ∀ k ∈ fourierBoxModes d N, lam (-k) = lam k)
    (Nop : PeriodicSobolev d L m → Lp ℝ 2 (periodicBoxMeasure d L))
    (tₙ τ₁ : ℝ) (nodes : Fin (r + 1) → ℝ)
    (R_prev : ℝ) (ψ_prev : PeriodicSobolev d L m)
    (R_past : Fin r → ℝ) (ψ_past : Fin r → PeriodicSobolev d L m)
    (ψ_m : PeriodicSobolev d L m) {R_m1 : ℝ} (hR : R_m1 ≠ 0) :
    ∃! ψ_m1 : PeriodicSobolev d L m,
      IsPicardModeStep d L m N lam Nop tₙ τ₁ nodes R_prev ψ_prev R_past ψ_past ψ_m R_m1 ψ_m1 := by
  let nl (j : Fin (r + 1)) : Lp ℝ 2 (periodicBoxMeasure d L) :=
    Nop (((Fin.cons R_m1 R_past : Fin (r + 1) → ℝ) j) •
      ((Fin.cons ψ_m ψ_past : Fin (r + 1) → _) j))
  let c : (Fin d → ℤ) → ℝ := fun k ↦
    if k ∈ fourierBoxModes d N then
      R_m1⁻¹ * (Real.exp (τ₁ * lam k) * (R_prev * torusCosCoeff ψ_prev.val k) -
        etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦ torusCosCoeff (nl j) k))
    else 0
  let s : (Fin d → ℤ) → ℝ := fun k ↦
    if k ∈ fourierBoxModes d N then
      R_m1⁻¹ * (Real.exp (τ₁ * lam k) * (R_prev * torusSinCoeff ψ_prev.val k) -
        etdModeQuad tₙ (tₙ + τ₁) (lam k) nodes (fun j ↦ torusSinCoeff (nl j) k))
    else 0
  have hc_even (k : Fin d → ℤ) : c (-k) = c k := by
    by_cases hk : k ∈ fourierBoxModes d N
    · have hnk : -k ∈ fourierBoxModes d N := neg_mem_fourierBoxModes.2 hk
      simp only [c, hk, hnk, ↓reduceIte, hlam k hk, torusCosCoeff_neg]
    · have hnk : -k ∉ fourierBoxModes d N := mt neg_mem_fourierBoxModes.1 hk
      simp only [c, hk, hnk, ↓reduceIte]
  have hs_odd (k : Fin d → ℤ) : s (-k) = -s k := by
    by_cases hk : k ∈ fourierBoxModes d N
    · have hnk : -k ∈ fourierBoxModes d N := neg_mem_fourierBoxModes.2 hk
      simp only [s, hk, hnk, ↓reduceIte, hlam k hk, torusSinCoeff_neg, etdModeQuad_neg_vals]
      ring
    · have hnk : -k ∉ fourierBoxModes d N := mt neg_mem_fourierBoxModes.1 hk
      simp only [s, hk, hnk, ↓reduceIte, neg_zero]
  have hsum : Summable fun k : Fin d → ℤ ↦ (1 + periodicFreqSq L k) ^ m * (c k ^ 2 + s k ^ 2) :=
    summable_of_ne_finset_zero (s := fourierBoxModes d N) fun k hk ↦ by
      simp only [c, s, hk, ↓reduceIte]; ring
  let ψ_m1 : PeriodicSobolev d L m := PeriodicSobolev.ofRealFourierCoeffs c s hc_even hs_odd hsum
  refine ⟨ψ_m1, ?_, fun ψ' hψ' ↦ ?_⟩
  · dsimp only
    rw [isPicardModeStep_iff]
    refine ⟨?_, fun k hk ↦ ⟨?_, ?_⟩⟩
    · apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [torusCosCoeff_fourierBoxProj, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
        by_cases hk : k ∈ fourierBoxModes d N <;> simp only [c, hk, ↓reduceIte]
      · rw [torusSinCoeff_fourierBoxProj, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
        by_cases hk : k ∈ fourierBoxModes d N <;> simp only [s, hk, ↓reduceIte]
    · rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
      simp only [c, hk, ↓reduceIte]; exact mul_inv_cancel_left₀ hR _
    · rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
      simp only [s, hk, ↓reduceIte]; exact mul_inv_cancel_left₀ hR _
  · rcases hψ' with ⟨hproj', hmodes'⟩
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
      by_cases hk : k ∈ fourierBoxModes d N
      · simp only [c, hk, ↓reduceIte]
        exact mul_left_cancel₀ hR (((hmodes' k hk).1).trans (mul_inv_cancel_left₀ hR _).symm)
      · rw [← hproj', torusCosCoeff_fourierBoxProj_of_not_mem _ hk]
        simp only [c, hk, ↓reduceIte]
    · rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
      by_cases hk : k ∈ fourierBoxModes d N
      · simp only [s, hk, ↓reduceIte]
        exact mul_left_cancel₀ hR (((hmodes' k hk).2).trans (mul_inv_cancel_left₀ hR _).symm)
      · rw [← hproj', torusSinCoeff_fourierBoxProj_of_not_mem _ hk]
        simp only [s, hk, ↓reduceIte]

end PicardSolvability

/-! ### 4. Section 4.2: Energy-Variation Adaptive Time-Stepping Strategy -/

section AdaptiveTimeStepping

/-- **Energy-variation adaptive time-step selector** (`\eqref{adp}`, line 722)
$\Delta t_{n+1} = \max\bigl(\Delta t_{\min}, \Delta t_{\max} / \sqrt{1 + \gamma |E'(t_n)|^2}\bigr)$
selecting smaller time steps during rapid free-energy decay and larger time steps near steady
states. -/
def adaptiveTimeStep (τ_min τ_max γ dE : ℝ) : ℝ :=
  max τ_min (τ_max / Real.sqrt (1 + γ * dE ^ 2))

/-- Definitional unfolding of `adaptiveTimeStep`. -/
theorem adaptiveTimeStep_def (τ_min τ_max γ dE : ℝ) :
    adaptiveTimeStep τ_min τ_max γ dE = max τ_min (τ_max / Real.sqrt (1 + γ * dE ^ 2)) := by rfl

@[simp, grind =]
theorem adaptiveTimeStep_neg_rate (τ_min τ_max γ dE : ℝ) :
    adaptiveTimeStep τ_min τ_max γ (-dE) = adaptiveTimeStep τ_min τ_max γ dE := by
  simp [adaptiveTimeStep_def]

@[simp]
theorem adaptiveTimeStep_abs_rate (τ_min τ_max γ dE : ℝ) :
    adaptiveTimeStep τ_min τ_max γ |dE| = adaptiveTimeStep τ_min τ_max γ dE := by
  simp [adaptiveTimeStep_def]

/-- At zero energy rate $dE = 0$, `adaptiveTimeStep` achieves $\tau_{\max}$ whenever
$\tau_{\min} \le \tau_{\max}$. -/
theorem adaptiveTimeStep_zero_rate {τ_min τ_max : ℝ} (h : τ_min ≤ τ_max) (γ : ℝ) :
    adaptiveTimeStep τ_min τ_max γ 0 = τ_max := by
  rw [adaptiveTimeStep_def]; simp [max_eq_right h]

/-- Universal lower bound $\tau_{\min} \le \mathrm{adaptiveTimeStep}$. -/
theorem le_adaptiveTimeStep (τ_min τ_max γ dE : ℝ) :
    τ_min ≤ adaptiveTimeStep τ_min τ_max γ dE :=
  le_max_left _ _

/-- Strict positivity $0 < \mathrm{adaptiveTimeStep}$ whenever $0 < \tau_{\min}$. -/
theorem adaptiveTimeStep_pos {τ_min : ℝ} (hmin : 0 < τ_min) (τ_max γ dE : ℝ) :
    0 < adaptiveTimeStep τ_min τ_max γ dE :=
  hmin.trans_le (le_adaptiveTimeStep τ_min τ_max γ dE)

/-- Upper bound $\mathrm{adaptiveTimeStep} \le \tau_{\max}$ whenever $\tau_{\min} \le \tau_{\max}$,
$0 \le \tau_{\max}$, and $0 \le \gamma$. -/
theorem adaptiveTimeStep_le {τ_min τ_max γ : ℝ} (hminmax : τ_min ≤ τ_max) (hmax : 0 ≤ τ_max)
    (hγ : 0 ≤ γ) (dE : ℝ) :
    adaptiveTimeStep τ_min τ_max γ dE ≤ τ_max := by
  rw [adaptiveTimeStep_def]
  refine max_le hminmax (div_le_self hmax ?_)
  have h1 : (1 : ℝ) ≤ 1 + γ * dE ^ 2 := le_add_of_nonneg_right (mul_nonneg hγ (sq_nonneg dE))
  simpa using Real.sqrt_le_sqrt h1

/-- Antitonicity in the energy-variation magnitude $|dE|$: larger $|dE|$ yields smaller or equal
adaptive step size whenever $0 \le \tau_{\max}$ and $0 \le \gamma$. -/
theorem adaptiveTimeStep_antitone_abs {τ_min τ_max γ dE₁ dE₂ : ℝ} (hmax : 0 ≤ τ_max)
    (hγ : 0 ≤ γ) (hle : |dE₁| ≤ |dE₂|) :
    adaptiveTimeStep τ_min τ_max γ dE₂ ≤ adaptiveTimeStep τ_min τ_max γ dE₁ := by
  rw [adaptiveTimeStep_def, adaptiveTimeStep_def]
  refine max_le_max_left τ_min (div_le_div_of_nonneg_left hmax (Real.sqrt_pos.2 (by positivity)) ?_)
  refine Real.sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hγ) 1)
  rw [← sq_abs dE₁, ← sq_abs dE₂]
  exact pow_le_pow_left₀ (abs_nonneg _) hle 2

/-- Lower-threshold clamping: when $(\tau_{\max} / \tau_{\min})^2 - 1 \le \gamma\,dE^2$
($0 < \tau_{\min}$, $0 \le \tau_{\max}$), `adaptiveTimeStep` equals $\tau_{\min}$. -/
theorem adaptiveTimeStep_eq_min_of_large_rate {τ_min τ_max γ dE : ℝ} (hmin : 0 < τ_min)
    (hmax : 0 ≤ τ_max) (hrate : (τ_max / τ_min) ^ 2 - 1 ≤ γ * dE ^ 2) :
    adaptiveTimeStep τ_min τ_max γ dE = τ_min := by
  rw [adaptiveTimeStep_def, max_eq_left_iff]
  rcases eq_or_lt_of_le hmax with rfl | hmax_pos
  · simp [hmin.le]
  · have hq_pos : 0 < τ_max / τ_min := div_pos hmax_pos hmin
    have hsq : (τ_max / τ_min) ^ 2 ≤ 1 + γ * dE ^ 2 := by linarith
    have hsqrt : τ_max / τ_min ≤ Real.sqrt (1 + γ * dE ^ 2) := by
      rw [← Real.sqrt_sq hq_pos.le]; exact Real.sqrt_le_sqrt hsq
    have hpos_rt : 0 < Real.sqrt (1 + γ * dE ^ 2) :=
      Real.sqrt_pos.2 ((sq_pos_of_pos hq_pos).trans_le hsq)
    rw [div_le_iff₀ hpos_rt]
    linarith [(div_le_iff₀ hmin).1 hsqrt]

end AdaptiveTimeStepping

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- **General backward-mode non-vacuity and separation constructor for `IsPeriodicTDSRETDStep`**:
given any even symbol `lam`, nonlinear operator `Nop`, energy `E`, nonnegative dissipation `D`,
time step `0 < τ₁`, and nonzero zero-mean post-step mode `φ₁ ∈ X_N`, constructs `0 < θ`, `0 < RPos`,
`0 < RNeg`, `ψPrev`, `ψPos ≠ 0` (`RPos • ψPos = φ₁`, `periodicMean ψPos.val = 0`), and `ψNeg ≠ 0`
such that `(RPos, ψPos)` satisfies `IsPeriodicTDSRETDStep` at `r = 0` from `(1, ψPrev)` whereas
`(RNeg, ψNeg)` does not. -/
theorem exists_isPeriodicTDSRETDStep_backward_of_mode {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {m N : ℕ} {lam : (Fin d → ℤ) → ℝ} (hlam : ∀ k, lam (-k) = lam k)
    (Nop : PeriodicSobolev d L m → Lp ℝ 2 (periodicBoxMeasure d L))
    (E D : PeriodicSobolev d L m → ℝ) (hD : ∀ u, 0 ≤ D u)
    (tₙ : ℝ) {τ₁ : ℝ} (hτ₁ : 0 < τ₁)
    {φ₁ : PeriodicSobolev d L m} (hφ₁_ne : φ₁ ≠ 0)
    (hφ₁_proj : fourierBoxProj d L m N φ₁ = φ₁)
    (hφ₁_zm : torusCosCoeff φ₁.val 0 = 0) :
    ∃ (θ RPos RNeg : ℝ) (ψPrev ψPos ψNeg : PeriodicSobolev d L m),
      0 < θ ∧ 0 < RPos ∧ 0 < RNeg ∧ ψPos ≠ 0 ∧ ψNeg ≠ 0 ∧
      RPos • ψPos = φ₁ ∧ periodicMean ψPos.val = 0 ∧
      IsPeriodicTDSRETDStep d L m N lam Nop E D θ tₙ τ₁ (etdAMNodes0 tₙ τ₁)
        1 RPos ψPrev ψPos ![] ![] ∧
      ¬ IsPeriodicTDSRETDStep d L m N lam Nop E D θ tₙ τ₁ (etdAMNodes0 tₙ τ₁)
          1 RNeg ψPrev ψNeg ![] ![] := by
  let nl := Nop φ₁
  let cPrev : (Fin d → ℤ) → ℝ := fun k ↦
    if k ∈ fourierBoxModes d N then
      Real.exp (-(τ₁ * lam k)) *
        (torusCosCoeff φ₁.val k + etdMoment 0 τ₁ (lam k) * torusCosCoeff nl k)
    else 0
  let sPrev : (Fin d → ℤ) → ℝ := fun k ↦
    if k ∈ fourierBoxModes d N then
      Real.exp (-(τ₁ * lam k)) *
        (torusSinCoeff φ₁.val k + etdMoment 0 τ₁ (lam k) * torusSinCoeff nl k)
    else 0
  have hc_even (k : Fin d → ℤ) : cPrev (-k) = cPrev k := by
    by_cases hk : k ∈ fourierBoxModes d N
    · simp only [cPrev, hk, neg_mem_fourierBoxModes.2 hk, ↓reduceIte, hlam k, torusCosCoeff_neg]
    · simp only [cPrev, hk, mt neg_mem_fourierBoxModes.1 hk, ↓reduceIte]
  have hs_odd (k : Fin d → ℤ) : sPrev (-k) = -sPrev k := by
    by_cases hk : k ∈ fourierBoxModes d N
    · simp only [sPrev, hk, neg_mem_fourierBoxModes.2 hk, ↓reduceIte, hlam k, torusSinCoeff_neg]
      ring
    · simp only [sPrev, hk, mt neg_mem_fourierBoxModes.1 hk, ↓reduceIte, neg_zero]
  have hsum : Summable fun k : Fin d → ℤ ↦
      (1 + periodicFreqSq L k) ^ m * (cPrev k ^ 2 + sPrev k ^ 2) :=
    summable_of_ne_finset_zero (s := fourierBoxModes d N) fun k hk ↦ by
      simp only [cPrev, sPrev, hk, ↓reduceIte]; ring
  let ψPrev : PeriodicSobolev d L m :=
    PeriodicSobolev.ofRealFourierCoeffs cPrev sPrev hc_even hs_odd hsum
  let ΔE := E φ₁ - E ((1 : ℝ) • ψPrev) + τ₁ * D φ₁
  let θ := |ΔE| + 1
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hnum_pos : 0 < θ - ΔE := by dsimp only [θ]; linarith [le_abs_self ΔE]
  let RPos := Real.sqrt ((θ - ΔE) / θ)
  have hRPos_pos : 0 < RPos := Real.sqrt_pos.2 (div_pos hnum_pos hθ_pos)
  have hRPos_sq : RPos ^ 2 = (θ - ΔE) / θ := Real.sq_sqrt (div_nonneg hnum_pos.le hθ_pos.le)
  let ψPos : PeriodicSobolev d L m := RPos⁻¹ • φ₁
  have hprod : RPos • ψPos = φ₁ := by
    dsimp only [ψPos]; rw [smul_smul, mul_inv_cancel₀ hRPos_pos.ne', one_smul]
  have hψPos_ne : ψPos ≠ 0 := smul_ne_zero (inv_ne_zero hRPos_pos.ne') hφ₁_ne
  let RNeg : ℝ := 2 * RPos
  let ψNeg : PeriodicSobolev d L m := (2 : ℝ)⁻¹ • ψPos
  have hprod_neg : RNeg • ψNeg = φ₁ := by
    dsimp only [RNeg, ψNeg]
    rw [smul_smul, show (2 : ℝ) * RPos * (2 : ℝ)⁻¹ = RPos by ring, hprod]
  have hstep : IsPeriodicTDSRETDStep d L m N lam Nop E D θ tₙ τ₁ (etdAMNodes0 tₙ τ₁)
      1 RPos ψPrev ψPos ![] ![] := by
    rw [isPeriodicTDSRETDStep_iff]
    refine ⟨by dsimp only [ψPos]; rw [map_smul, hφ₁_proj], fun k hk ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [etdModeQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod, one_mul,
        ← torusCosCoeff_smul_periodic hL.out, ← PeriodicSobolev.val_smul, hprod,
        show torusCosCoeff ψPrev.val k = cPrev k from
          PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k]
      simp only [cPrev, hk, ↓reduceIte, nl]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]; ring
    · rw [etdModeQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod, one_mul,
        ← torusSinCoeff_smul_periodic hL.out, ← PeriodicSobolev.val_smul, hprod,
        show torusSinCoeff ψPrev.val k = sPrev k from
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k]
      simp only [sPrev, hk, ↓reduceIte, nl]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]; ring
    · rw [etdScalarQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod,
        max_eq_left (mul_nonneg hτ₁.le (hD φ₁))]
      have hθR : θ * (RPos ^ 2 - 1 ^ 2) = -ΔE := by
        rw [hRPos_sq, one_pow, mul_sub, mul_div_cancel₀ _ hθ_pos.ne']; ring
      dsimp only [ΔE] at hθR ⊢; linarith
  refine ⟨θ, RPos, RNeg, ψPrev, ψPos, ψNeg, hθ_pos, hRPos_pos, mul_pos zero_lt_two hRPos_pos,
    hψPos_ne, smul_ne_zero (inv_ne_zero two_ne_zero) hψPos_ne, hprod, ?_, hstep, fun hbad ↦ ?_⟩
  · rw [periodicMean_def, PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out, hφ₁_zm,
      mul_zero]
  · have hb1 := (isPeriodicTDSRETDStep_iff ..).1 hstep |>.2.2
    have hb2 := (isPeriodicTDSRETDStep_iff ..).1 hbad |>.2.2
    rw [etdScalarQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod] at hb1
    rw [etdScalarQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod_neg] at hb2
    have hsq_eq : RNeg ^ 2 = 4 * RPos ^ 2 := by dsimp only [RNeg]; ring
    nlinarith [mul_pos hθ_pos (sq_pos_of_pos hRPos_pos)]

private theorem fourierBoxProj_allenCahnInitMode :
    fourierBoxProj 2 (2 * Real.pi) 2 1 allenCahnInitMode = allenCahnInitMode := by
  have hw_mem : allenCahnWavevec ∈ fourierBoxModes 2 1 := by
    rw [mem_fourierBoxModes]; intro i; fin_cases i <;> simp [allenCahnWavevec_def]
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_fourierBoxProj, torusCosCoeff_allenCahnInitMode]
    by_cases hk : k = allenCahnWavevec ∨ k = -allenCahnWavevec
    · have hmem : k ∈ fourierBoxModes 2 1 := by
        rcases hk with rfl | rfl
        · exact hw_mem
        · exact neg_mem_fourierBoxModes.2 hw_mem
      simp [hk, hmem]
    · simp [hk]
  · rw [torusSinCoeff_fourierBoxProj, torusSinCoeff_allenCahnInitMode]; simp

/-- Nontrivial positive and negative witnesses on `PeriodicSobolev 2 (2 * Real.pi) 2` for
`IsPeriodicTDSRETDStep` with nonzero spatial profiles (`ψPos ≠ 0`, `ψNeg ≠ 0`) and `0 < θ`. -/
theorem exists_isPeriodicTDSRETDStep_and_not_witness :
    ∃ (θ RPos RNeg : ℝ) (ψPos ψNeg : PeriodicSobolev 2 (2 * Real.pi) 2),
      0 < θ ∧ ψPos ≠ 0 ∧
      IsPeriodicTDSRETDStep 2 (2 * Real.pi) 2 1 (allenCahnSymbol (2 * Real.pi) 1 1) 0
        allenCahnQuadraticEnergy allenCahnSpectralDissipation θ 0 1 (etdAMNodes0 0 1) 1 RPos
        allenCahnInitMode ψPos ![] ![] ∧
      ψNeg ≠ 0 ∧
      ¬ IsPeriodicTDSRETDStep 2 (2 * Real.pi) 2 1 (allenCahnSymbol (2 * Real.pi) 1 1) 0
        allenCahnQuadraticEnergy allenCahnSpectralDissipation θ 0 1 (etdAMNodes0 0 1) 1 RNeg
        allenCahnInitMode ψNeg ![] ![] := by
  let φ₁ : PeriodicSobolev 2 (2 * Real.pi) 2 := Real.exp (-2) • allenCahnInitMode
  let E₀ : ℝ := allenCahnQuadraticEnergy allenCahnInitMode
  let E₁ : ℝ := allenCahnQuadraticEnergy φ₁
  let D₁ : ℝ := allenCahnSpectralDissipation φ₁
  let θ : ℝ := E₁ + D₁ + 1
  have hE₀_nn : 0 ≤ E₀ := by
    dsimp only [E₀]
    rw [allenCahnQuadraticEnergy_def, ginzburgLandauEnergy_unit_quad_eq_half_norm_sq]
    positivity
  have hE₁_nn : 0 ≤ E₁ := by
    dsimp only [E₁]
    rw [allenCahnQuadraticEnergy_def, ginzburgLandauEnergy_unit_quad_eq_half_norm_sq]
    positivity
  have hD₁_nn : 0 ≤ D₁ := by
    dsimp only [D₁]; rw [allenCahnSpectralDissipation_def]; positivity
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  let RPos : ℝ := Real.sqrt ((E₀ + 1) / θ)
  have hRPos_pos : 0 < RPos := Real.sqrt_pos.2 (div_pos (by positivity) hθ_pos)
  have hRPos_sq : RPos ^ 2 = (E₀ + 1) / θ := Real.sq_sqrt (div_nonneg (by positivity) hθ_pos.le)
  let ψPos : PeriodicSobolev 2 (2 * Real.pi) 2 := RPos⁻¹ • φ₁
  have hψPos_ne : ψPos ≠ 0 :=
    smul_ne_zero (inv_ne_zero hRPos_pos.ne')
      (smul_ne_zero (Real.exp_ne_zero _) allenCahnInitMode_ne_zero)
  have hprod : RPos • ψPos = φ₁ := by
    dsimp only [ψPos]; rw [smul_smul, mul_inv_cancel₀ hRPos_pos.ne', one_smul]
  let zOp : PeriodicSobolev 2 (2 * Real.pi) 2 → Lp ℝ 2 (periodicBoxMeasure 2 (2 * Real.pi)) := 0
  have hstep : IsPeriodicTDSRETDStep 2 (2 * Real.pi) 2 1 (allenCahnSymbol (2 * Real.pi) 1 1) zOp
      allenCahnQuadraticEnergy allenCahnSpectralDissipation θ 0 1 (etdAMNodes0 0 1) 1 RPos
      allenCahnInitMode ψPos ![] ![] := by
    rw [isPeriodicTDSRETDStep_iff]
    refine ⟨?_, fun k _ ↦ ⟨?_, ?_⟩, ?_⟩
    · dsimp only [ψPos, φ₁]; rw [map_smul, map_smul, fourierBoxProj_allenCahnInitMode]
    · have hcos_zero : etdModeQuad 0 (0 + 1) (allenCahnSymbol (2 * Real.pi) 1 1 k) (etdAMNodes0 0 1)
          (fun j ↦ torusCosCoeff (zOp (((Fin.cons RPos ![] : Fin 1 → ℝ) j) •
            ((Fin.cons ψPos ![] : Fin 1 → _) j))) k) = 0 := by
        dsimp only [zOp]
        rw [etdModeQuad_etdAMNodes0, Pi.zero_apply,
          torusCosCoeff_zero_periodic Real.two_pi_pos, mul_zero]
      rw [hcos_zero, sub_zero, ← torusCosCoeff_smul_periodic Real.two_pi_pos,
        ← PeriodicSobolev.val_smul, hprod]
      dsimp only [φ₁]
      rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
        torusCosCoeff_allenCahnInitMode]
      by_cases hk : k = allenCahnWavevec ∨ k = -allenCahnWavevec
      · have hsym : allenCahnSymbol (2 * Real.pi) 1 1 k = -2 := by
          rw [allenCahnSymbol_def]
          rcases hk with rfl | rfl <;> simp [periodicFreqSq_allenCahnWavevec] <;> norm_num
        simp [hk, hsym]
      · simp [hk]
    · have hsin_zero : etdModeQuad 0 (0 + 1) (allenCahnSymbol (2 * Real.pi) 1 1 k) (etdAMNodes0 0 1)
          (fun j ↦ torusSinCoeff (zOp (((Fin.cons RPos ![] : Fin 1 → ℝ) j) •
            ((Fin.cons ψPos ![] : Fin 1 → _) j))) k) = 0 := by
        dsimp only [zOp]
        rw [etdModeQuad_etdAMNodes0, Pi.zero_apply,
          torusSinCoeff_zero_periodic Real.two_pi_pos, mul_zero]
      rw [hsin_zero, sub_zero]
      dsimp only [ψPos, φ₁]
      rw [PeriodicSobolev.val_smul, PeriodicSobolev.val_smul,
        torusSinCoeff_smul_periodic Real.two_pi_pos, torusSinCoeff_smul_periodic Real.two_pi_pos,
        torusSinCoeff_allenCahnInitMode]
      simp
    · rw [etdScalarQuad_etdAMNodes0, Fin.cons_zero, Fin.cons_zero, hprod, one_smul, one_mul,
        max_eq_left hD₁_nn]
      have hθR : θ * (RPos ^ 2 - 1 ^ 2) = E₀ - E₁ - D₁ := by
        rw [hRPos_sq, one_pow, mul_sub, mul_div_cancel₀ _ hθ_pos.ne']
        dsimp only [θ]; ring
      dsimp only [E₀, E₁, D₁] at hθR ⊢
      linarith
  refine ⟨θ, RPos, RPos + 1, ψPos, ψPos, hθ_pos, hψPos_ne, hstep, hψPos_ne, fun hbad ↦ ?_⟩
  have hw_mem : allenCahnWavevec ∈ fourierBoxModes 2 1 := by
    rw [mem_fourierBoxModes]; intro i; fin_cases i <;> simp [allenCahnWavevec_def]
  have h1 := (hstep.2.1 allenCahnWavevec hw_mem).1
  have h2 := (hbad.2.1 allenCahnWavevec hw_mem).1
  have hcos_eq :
      etdModeQuad 0 (0 + 1) (allenCahnSymbol (2 * Real.pi) 1 1 allenCahnWavevec) (etdAMNodes0 0 1)
          (fun j ↦ torusCosCoeff (zOp (((Fin.cons (RPos + 1) ![] : Fin 1 → ℝ) j) •
            ((Fin.cons ψPos ![] : Fin 1 → _) j))) allenCahnWavevec) =
        etdModeQuad 0 (0 + 1) (allenCahnSymbol (2 * Real.pi) 1 1 allenCahnWavevec) (etdAMNodes0 0 1)
          (fun j ↦ torusCosCoeff (zOp (((Fin.cons RPos ![] : Fin 1 → ℝ) j) •
            ((Fin.cons ψPos ![] : Fin 1 → _) j))) allenCahnWavevec) := rfl
  rw [hcos_eq] at h2
  have hc0 : torusCosCoeff ψPos.val allenCahnWavevec = 0 := by linarith
  dsimp only [ψPos, φ₁] at hc0
  rw [PeriodicSobolev.val_smul, PeriodicSobolev.val_smul,
    torusCosCoeff_smul_periodic Real.two_pi_pos, torusCosCoeff_smul_periodic Real.two_pi_pos,
    torusCosCoeff_allenCahnInitMode] at hc0
  simp [hRPos_pos.ne'] at hc0

/-- Nontrivial positive and negative witnesses on `PeriodicSobolev 2 (2 * Real.pi) 2` for
Algorithm 1 `IsPicardStep` with nonzero spatial profiles (`ψPos ≠ 0`, `ψNeg ≠ 0`) and `0 < θ`. -/
theorem exists_isPicardStep_and_not_witness :
    ∃ (θ RPos RNeg : ℝ) (ψPos ψNeg : PeriodicSobolev 2 (2 * Real.pi) 2),
      0 < θ ∧ ψPos ≠ 0 ∧
      IsPicardStep 2 (2 * Real.pi) 2 1 (allenCahnSymbol (2 * Real.pi) 1 1) 0
        allenCahnQuadraticEnergy allenCahnSpectralDissipation θ 0 1 (etdAMNodes0 0 1) 1
        allenCahnInitMode ![] ![] RPos ψPos RPos ψPos ∧
      ψNeg ≠ 0 ∧
      ¬ IsPicardStep 2 (2 * Real.pi) 2 1 (allenCahnSymbol (2 * Real.pi) 1 1) 0
        allenCahnQuadraticEnergy allenCahnSpectralDissipation θ 0 1 (etdAMNodes0 0 1) 1
        allenCahnInitMode ![] ![] RNeg ψNeg RNeg ψNeg := by
  obtain ⟨θ, RPos, RNeg, ψPos, ψNeg, hθ, hψPos, hstep, hψNeg, hnstep⟩ :=
    exists_isPeriodicTDSRETDStep_and_not_witness
  refine ⟨θ, RPos, RNeg, ψPos, ψNeg, hθ, hψPos, ?_, hψNeg, ?_⟩ <;>
    rwa [isPicardStep_self_iff_isPeriodicTDSRETDStep]

end Witnesses

end Papers.arxiv_2310_00824
