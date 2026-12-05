module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Thurnher, George Haller, Shobhit
   Jain, "Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical
   Systems under Parametric Resonance", arXiv:2307.10240v1, https://arxiv.org/abs/2307.10240.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_10240.CoupledMathieu
public import Papers.arxiv_2307_10240.FirstOrderCohomological
public import Papers.arxiv_2307_10240.FirstOrderSetup
public import Papers.arxiv_2307_10240.ForcedResponseCurve
public import Papers.arxiv_2307_10240.MultiIndex
public import Papers.arxiv_2307_10240.SecondOrderAutonomous
public import Papers.arxiv_2307_10240.SecondOrderNonautonomous

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Self-Excited Parametric Oscillator, Rayleigh-Damped Beam, and Joint Non-Vacuity

Formalizes Sections V.B.2, VI.B.1–VI.B.2, and Appendix A.1 of Thomas
Thurnher, George Haller, and Shobhit Jain, *Nonautonomous Spectral Submanifolds for Model Reduction
of Nonlinear Mechanical Systems under Parametric Resonance* (`arXiv:2307.10240v1`), together with an
end-to-end joint non-vacuity witness across the first-order, second-order, and forced-response-curve
theories, under standard Lean axioms.

## Main declarations

* `selfExcitedM`, `selfExcitedK`, `selfExcitedQ`, `selfExcitedC`, `selfExcitedForce`,
  `selfExcitedExt`, `selfExcited_scalar_iff_matrix`, `selfExcitedFourierCoeff`,
  `selfExcited_forceExpansion_eq_fourierSum`.
* `rayleighDamping`, `quadraticPencil_rayleighDamping_mulVec`,
  `quadraticPencil_rayleighDamping_eq_zero_iff`.
* `selfExcitedAutSupp`, `selfExcitedNonautSupp`, `selfExcited_normalForm_selection_rules`,
  `selfExcited_conjugate_second_coord_iff`, `hasDerivAt_slowTime_rescaling`.
* `joint_nonautonomous_ssm_frc_witness`.

## Source correspondence

* `\label{sec:FRC_ex_SelfExcite}`, `\label{eq:NormalForm_example}`: `selfExcitedM`, `selfExcitedK`,
  `selfExcitedQ`, `selfExcitedC`, `selfExcitedForce`, `selfExcitedExt`,
  `selfExcited_scalar_iff_matrix`, `selfExcitedFourierCoeff`,
  `selfExcited_forceExpansion_eq_fourierSum`, `selfExcitedAutSupp`, `selfExcitedNonautSupp`,
  `selfExcited_normalForm_selection_rules`, `selfExcited_conjugate_second_coord_iff`,
  `hasDerivAt_slowTime_rescaling`.
* `\label{sec:ExamplesSD_BB}`, `\label{eq:DS_Mathieu}`:
  `rayleighDamping`, `quadraticPencil_rayleighDamping_mulVec`,
  `quadraticPencil_rayleighDamping_eq_zero_iff`.
* `\label{lem:HomAut}`, `\label{lem:FRC}`:
  `joint_nonautonomous_ssm_frc_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_10240

open scoped BigOperators
open Matrix MvPowerSeries

/-! ### 1. Self-Excited 2-DOF Parametric Oscillator and Rayleigh-Damped Beam Structure -/

/-- Unit mass matrix `![![1, 0], ![0, 1]]` of the dimensionless self-excited 2-DOF oscillator. -/
def selfExcitedM {R : Type*} [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![0, 1]]

theorem selfExcitedM_def {R : Type*} [Zero R] [One R] :
    selfExcitedM (R := R) = Matrix.of ![![1, 0], ![0, 1]] := rfl

/-- Stiffness matrix `![![k_tilde + 1, -k_tilde], ![-k_tilde * M_ratio, k_tilde * M_ratio]]`. -/
def selfExcitedK {R : Type*} [Ring R] (k_tilde M_ratio : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![k_tilde + 1, -k_tilde], ![-k_tilde * M_ratio, k_tilde * M_ratio]]

theorem selfExcitedK_def {R : Type*} [Ring R] (k_tilde M_ratio : R) : selfExcitedK k_tilde M_ratio =
    Matrix.of ![![k_tilde + 1, -k_tilde], ![-k_tilde * M_ratio, k_tilde * M_ratio]] := rfl

/-- Parametric stiffness modulation matrix `k_tilde * ![![-1, 1], ![M_ratio, -M_ratio]]`. -/
def selfExcitedQ {R : Type*} [Ring R] (k_tilde M_ratio : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![-k_tilde, k_tilde], ![k_tilde * M_ratio, -k_tilde * M_ratio]]

theorem selfExcitedQ_def {R : Type*} [Ring R] (k_tilde M_ratio : R) : selfExcitedQ k_tilde M_ratio =
    Matrix.of ![![-k_tilde, k_tilde], ![k_tilde * M_ratio, -k_tilde * M_ratio]] := rfl

/-- Linear self-excitation damping matrix `![![0, 0], ![0, -c_tilde]]`. -/
def selfExcitedC {R : Type*} [Ring R] (c_tilde : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 0], ![0, -c_tilde]]

theorem selfExcitedC_def {R : Type*} [Ring R] (c_tilde : R) :
    selfExcitedC c_tilde = Matrix.of ![![0, 0], ![0, -c_tilde]] := rfl

/-- Cubic stiffness and van-der-Pol damping `![kappa_tilde * y₀³, gamma_tilde * dy₁³]`. -/
def selfExcitedForce {R : Type*} [Ring R] (kappa_tilde gamma_tilde : R) (y dy : Fin 2 → R) :
    Fin 2 → R := ![kappa_tilde * y 0 ^ 3, gamma_tilde * dy 1 ^ 3]

theorem selfExcitedForce_def {R : Type*} [Ring R] (kappa_tilde gamma_tilde : R)
    (y dy : Fin 2 → R) : selfExcitedForce kappa_tilde gamma_tilde y dy =
      ![kappa_tilde * y 0 ^ 3, gamma_tilde * dy 1 ^ 3] := rfl

/-- Direct harmonic external excitation `![q * cos(phi 0), 0]` on the first degree of freedom. -/
noncomputable def selfExcitedExt (q : ℝ) (phi : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![q * Real.cos (phi 0), 0]

theorem selfExcitedExt_def (q : ℝ) (phi : Fin 1 → ℝ) :
    selfExcitedExt q phi = ![q * Real.cos (phi 0), 0] := rfl

/-- Equivalence between the coupled scalar equations of motion of the self-excited 2-DOF oscillator
and the standardized second-order matrix equation with `eps = 1` and `mu = mu_tilde`. -/
theorem selfExcited_scalar_iff_matrix (k_tilde mu_tilde kappa_tilde c_tilde gamma_tilde
    M_ratio q Om t : ℝ) (y₁ y₂ dy₁ dy₂ : ℝ → ℝ) (ddy₁ ddy₂ : ℝ) :
    (HasDerivAt y₁ (dy₁ t) t ∧ HasDerivAt y₂ (dy₂ t) t ∧
      HasDerivAt dy₁ ddy₁ t ∧ HasDerivAt dy₂ ddy₂ t ∧
      ddy₁ + k_tilde * (1 - mu_tilde * Real.cos (2 * Om * t)) * (y₁ t - y₂ t) + y₁ t +
        kappa_tilde * y₁ t ^ 3 = q * Real.cos (Om * t) ∧
      ddy₂ - (c_tilde - gamma_tilde * dy₂ t ^ 2) * dy₂ t -
        k_tilde * M_ratio * (1 - mu_tilde * Real.cos (2 * Om * t)) * (y₁ t - y₂ t) = 0) ↔
      HasDerivAt (fun τ ↦ ![y₁ τ, y₂ τ]) ![dy₁ t, dy₂ t] t ∧
        HasDerivAt (fun τ ↦ ![dy₁ τ, dy₂ τ]) ![ddy₁, ddy₂] t ∧
        selfExcitedM *ᵥ ![ddy₁, ddy₂] + selfExcitedC c_tilde *ᵥ ![dy₁ t, dy₂ t] +
          (selfExcitedK k_tilde M_ratio +
            ((1 : ℝ) * mu_tilde * Real.cos (2 * Om * t)) •
              selfExcitedQ k_tilde M_ratio) *ᵥ ![y₁ t, y₂ t] +
          selfExcitedForce kappa_tilde gamma_tilde ![y₁ t, y₂ t] ![dy₁ t, dy₂ t] =
            (1 : ℝ) • selfExcitedExt q ![Om * t] := by
  have hy_iff : (HasDerivAt y₁ (dy₁ t) t ∧ HasDerivAt y₂ (dy₂ t) t) ↔
      HasDerivAt (fun τ ↦ ![y₁ τ, y₂ τ]) ![dy₁ t, dy₂ t] t := by
    rw [hasDerivAt_pi, Fin.forall_fin_two]; simp
  have hdy_iff : (HasDerivAt dy₁ ddy₁ t ∧ HasDerivAt dy₂ ddy₂ t) ↔
      HasDerivAt (fun τ ↦ ![dy₁ τ, dy₂ τ]) ![ddy₁, ddy₂] t := by
    rw [hasDerivAt_pi, Fin.forall_fin_two]; simp
  have hode_iff :
      (ddy₁ + k_tilde * (1 - mu_tilde * Real.cos (2 * Om * t)) * (y₁ t - y₂ t) + y₁ t +
          kappa_tilde * y₁ t ^ 3 = q * Real.cos (Om * t) ∧
        ddy₂ - (c_tilde - gamma_tilde * dy₂ t ^ 2) * dy₂ t -
          k_tilde * M_ratio * (1 - mu_tilde * Real.cos (2 * Om * t)) * (y₁ t - y₂ t) = 0) ↔
        selfExcitedM *ᵥ ![ddy₁, ddy₂] + selfExcitedC c_tilde *ᵥ ![dy₁ t, dy₂ t] +
          (selfExcitedK k_tilde M_ratio +
            ((1 : ℝ) * mu_tilde * Real.cos (2 * Om * t)) •
              selfExcitedQ k_tilde M_ratio) *ᵥ ![y₁ t, y₂ t] +
          selfExcitedForce kappa_tilde gamma_tilde ![y₁ t, y₂ t] ![dy₁ t, dy₂ t] =
            (1 : ℝ) • selfExcitedExt q ![Om * t] := by
    simp only [selfExcitedM_def, selfExcitedC_def, selfExcitedK_def, selfExcitedQ_def,
      selfExcitedForce_def, selfExcitedExt_def, funext_iff, Fin.forall_fin_two, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, of_apply, cons_val_zero, cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩⟩
  tauto

/-- Taylor-Fourier harmonic coefficient vectors `g_{a, κ}` of the self-excited 2-DOF oscillator. -/
noncomputable def selfExcitedFourierCoeff (q lam_p M_ratio : ℂ)
    (a : Fin 2 →₀ ℕ) (k : ℤ) : Fin 2 → ℂ :=
  if a = 0 ∧ (k = 1 ∨ k = -1) then ![q / 2, 0]
  else if a = Finsupp.single 0 1 ∧ (k = 2 ∨ k = -2) then ![lam_p / 2, -M_ratio * lam_p / 2]
  else if a = Finsupp.single 1 1 ∧ (k = 2 ∨ k = -2) then ![-lam_p / 2, M_ratio * lam_p / 2]
  else 0

theorem selfExcitedFourierCoeff_def (q lam_p M_ratio : ℂ) (a : Fin 2 →₀ ℕ) (k : ℤ) :
    selfExcitedFourierCoeff q lam_p M_ratio a k =
      if a = 0 ∧ (k = 1 ∨ k = -1) then ![q / 2, 0]
      else if a = Finsupp.single 0 1 ∧ (k = 2 ∨ k = -2) then ![lam_p / 2, -M_ratio * lam_p / 2]
      else if a = Finsupp.single 1 1 ∧ (k = 2 ∨ k = -2) then ![-lam_p / 2, M_ratio * lam_p / 2]
      else 0 := rfl

private lemma exp_I_add_exp_neg_I (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)) =
      2 * (Real.cos θ : ℂ) := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
  ring

/-- Exact 4-harmonic (`κ ∈ {1, -1, 2, -2}`) Taylor-Fourier expansion of the combined external and
parametric excitation of the self-excited 2-DOF oscillator with `lam_p = k_tilde * mu_tilde`. -/
theorem selfExcited_forceExpansion_eq_fourierSum (q k_tilde mu_tilde M_ratio Om t : ℝ)
    (y : Fin 2 → ℝ) :
    let lam_p : ℝ := k_tilde * mu_tilde
    let g_rhs : Fin 2 → ℝ := selfExcitedExt q ![Om * t] -
      (mu_tilde * Real.cos (2 * Om * t)) • (selfExcitedQ k_tilde M_ratio *ᵥ y)
    g_rhs = ![q * Real.cos (Om * t) + lam_p * Real.cos (2 * Om * t) * (y 0 - y 1),
        lam_p * Real.cos (2 * Om * t) * (-M_ratio * (y 0 - y 1))] ∧
      (fun i ↦ (g_rhs i : ℂ)) =
        ∑ a ∈ ({0, Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)),
          ∑ k ∈ ({1, -1, 2, -2} : Finset ℤ),
            (Complex.exp (Complex.I * (k : ℂ) * ((Om * t : ℝ) : ℂ)) *
              evalMonomial (fun j ↦ (y j : ℂ)) a) •
              selfExcitedFourierCoeff (q : ℂ) (lam_p : ℂ) (M_ratio : ℂ) a k := by
  intro lam_p g_rhs
  have hg : g_rhs = ![q * Real.cos (Om * t) + lam_p * Real.cos (2 * Om * t) * (y 0 - y 1),
      lam_p * Real.cos (2 * Om * t) * (-M_ratio * (y 0 - y 1))] := by
    ext i; fin_cases i <;>
      simp [g_rhs, lam_p, selfExcitedExt_def, selfExcitedQ_def, dotProduct, Fin.sum_univ_two] <;>
      ring
  refine ⟨hg, ?_⟩
  have ha01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
    have := congr_arg (· 0) h; simp at this
  have ha02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := congr_arg (· 1) h; simp at this
  have ha12 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := congr_arg (· 0) h; simp at this
  have hc1 := exp_I_add_exp_neg_I (Om * t); push_cast at hc1
  have hc2 := exp_I_add_exp_neg_I (2 * Om * t); push_cast at hc2
  rw [hg, Finset.sum_insert (by simp [ha01, ha02]), Finset.sum_pair ha12]
  have hk_sum (f : ℤ → Fin 2 → ℂ) : ∑ k ∈ ({1, -1, 2, -2} : Finset ℤ), f k =
      f 1 + f (-1) + f 2 + f (-2) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    abel
  simp only [hk_sum, selfExcitedFourierCoeff_def, ha01, ha02, ha12, ha01.symm, ha02.symm,
    ha12.symm, evalMonomial_zero, evalMonomial_single_one]; norm_num [↓reduceIte]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_cos, Complex.ofReal_ofNat]
  · ring_nf at hc1 hc2 ⊢
    linear_combination ((q : ℂ) / 2) * hc1.symm +
      (((lam_p : ℂ) * ((y 0 : ℂ) - (y 1 : ℂ))) / 2) * hc2.symm
  · ring_nf at hc2 ⊢
    linear_combination ((-(M_ratio : ℂ) * (lam_p : ℂ) * ((y 0 : ℂ) - (y 1 : ℂ))) / 2) * hc2.symm

/-- Proportional Rayleigh damping matrix `sigma • (alpha • M + beta • K_mat)`. -/
def rayleighDamping {n : ℕ} {R : Type*} [CommRing R] (sigma alpha beta : R)
    (M K_mat : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  sigma • (alpha • M + beta • K_mat)

theorem rayleighDamping_def {n : ℕ} {R : Type*} [CommRing R] (sigma alpha beta : R)
    (M K_mat : Matrix (Fin n) (Fin n) R) :
    rayleighDamping sigma alpha beta M K_mat = sigma • (alpha • M + beta • K_mat) := rfl

/-- Simultaneous modal diagonalization of `quadraticPencil` under proportional Rayleigh damping. -/
theorem quadraticPencil_rayleighDamping_mulVec {n : ℕ} {R : Type*} [CommRing R]
    (sigma alpha beta omega lam : R) (M K_mat : Matrix (Fin n) (Fin n) R) {phi : Fin n → R}
    (hK : K_mat *ᵥ phi = omega ^ 2 • (M *ᵥ phi)) :
    quadraticPencil M (rayleighDamping sigma alpha beta M K_mat) K_mat lam *ᵥ phi =
      (lam ^ 2 + sigma * (alpha + beta * omega ^ 2) * lam + omega ^ 2) • (M *ᵥ phi) := by
  rw [quadraticPencil_def, rayleighDamping_def, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
    smul_mulVec, add_mulVec, smul_mulVec, smul_mulVec, hK]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Mass-normalized undamped eigenmodes solve the Rayleigh-damped quadratic eigenproblem iff
`lam ^ 2 + sigma * (alpha + beta * omega ^ 2) * lam + omega ^ 2 = 0`. -/
theorem quadraticPencil_rayleighDamping_eq_zero_iff {n : ℕ} (sigma alpha beta omega lam : ℂ)
    (M K_mat : Matrix (Fin n) (Fin n) ℂ) {phi : Fin n → ℂ}
    (hM_norm : dotProduct (star phi) (M *ᵥ phi) = 1)
    (hK : K_mat *ᵥ phi = omega ^ 2 • (M *ᵥ phi)) :
    quadraticPencil M (rayleighDamping sigma alpha beta M K_mat) K_mat lam *ᵥ phi = 0 ↔
      lam ^ 2 + sigma * (alpha + beta * omega ^ 2) * lam + omega ^ 2 = 0 := by
  have hMphi_ne : M *ᵥ phi ≠ 0 := fun h0 ↦ by simp [h0] at hM_norm
  rw [quadraticPencil_rayleighDamping_mulVec sigma alpha beta omega lam M K_mat hK,
    smul_eq_zero_iff_left hMphi_ne]

/-- Autonomous monomial support `{(1, 0), (2, 1)}` of the cubic normal-form reduced dynamics. -/
noncomputable def selfExcitedAutSupp : Finset (Fin 2 →₀ ℕ) :=
  {Finsupp.single 0 1, Finsupp.single 0 2 + Finsupp.single 1 1}

theorem selfExcitedAutSupp_def :
    selfExcitedAutSupp = {Finsupp.single 0 1, Finsupp.single 0 2 + Finsupp.single 1 1} := rfl

/-- Non-autonomous support `{((0, 1), 2), ((2, 0), -1), ((1, 1), 1), ((3, 0), -2)}`. -/
noncomputable def selfExcitedNonautSupp : Finset ((Fin 2 →₀ ℕ) × ℤ) :=
  {(Finsupp.single 1 1, 2), (Finsupp.single 0 2, -1),
    (Finsupp.single 0 1 + Finsupp.single 1 1, 1), (Finsupp.single 0 3, -2)}

theorem selfExcitedNonautSupp_def : selfExcitedNonautSupp =
    {(Finsupp.single 1 1, 2), (Finsupp.single 0 2, -1),
      (Finsupp.single 0 1 + Finsupp.single 1 1, 1), (Finsupp.single 0 3, -2)} := rfl

/-- All six autonomous and non-autonomous cubic normal-form terms of the self-excited 2-DOF
oscillator have degree in `[1, 3]` and satisfy polar resonance selection rules (`k₀ = 1`). -/
theorem selfExcited_normalForm_selection_rules :
    (∀ m ∈ selfExcitedAutSupp, (m 0 : ℤ) - (m 1 : ℤ) - 1 = 0 ∧ 1 ≤ m.degree ∧ m.degree ≤ 3) ∧
      (∀ mk ∈ selfExcitedNonautSupp,
        mk.2 = (1 - (mk.1 0 : ℤ) + (mk.1 1 : ℤ)) * 1 ∧ 1 ≤ mk.1.degree ∧ mk.1.degree ≤ 3) := by
  refine ⟨fun m hm ↦ ?_, fun mk hmk ↦ ?_⟩
  · simp only [selfExcitedAutSupp_def, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> simp [map_add]
  · simp only [selfExcitedNonautSupp_def, Finset.mem_insert, Finset.mem_singleton] at hmk
    rcases hmk with rfl | rfl | rfl | rfl <;> simp [map_add]

/-- Along `p τ 1 = star (p τ 0)`, the first reduced-dynamics coordinate ODE holds iff the
conjugated second-coordinate ODE holds. -/
theorem selfExcited_conjugate_second_coord_iff (sA : Finset (Fin 2 →₀ ℕ))
    (sN : Finset ((Fin 2 →₀ ℕ) × ℤ)) (R1 : (Fin 2 →₀ ℕ) → ℂ) (S0 : ℂ)
    (S1 : ((Fin 2 →₀ ℕ) × ℤ) → ℂ) (k₀ : ℤ) (eps t : ℝ) (phi : Fin 1 → ℝ)
    {p : ℝ → Fin 2 → ℂ} (hp : ∀ τ, p τ 1 = star (p τ 0)) :
    HasDerivAt (fun τ ↦ p τ 0)
        (frcComplexReducedField sA sN R1 S0 S1 k₀ eps (p t) phi 0) t ↔
      HasDerivAt (fun τ ↦ p τ 1)
        (frcComplexReducedField sA sN R1 S0 S1 k₀ eps (p t) phi 1) t := by
  have hconj {f : ℝ → ℂ} {df : ℂ} (hf : HasDerivAt f df t) :
      HasDerivAt (fun τ ↦ star (f τ)) (star df) t :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := f t)).comp_hasDerivAt t hf
  rw [show (fun τ ↦ p τ 1) = fun τ ↦ star (p τ 0) from funext hp, frcComplexReducedField_def,
    cons_val_zero, cons_val_one, cons_val_zero]
  exact ⟨hconj, fun h ↦ by simpa [star_star] using hconj h⟩

/-- Equivalence between slow-time differentiation in `s = c_scale * t` (`c_scale ≠ 0`) and
physical-time differentiation scaled by `c_scale`. -/
theorem hasDerivAt_slowTime_rescaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c_scale : ℝ} (hc : c_scale ≠ 0) (P : ℝ → E) (rhs : E) (t : ℝ) :
    HasDerivAt P rhs (c_scale * t) ↔
      HasDerivAt (fun τ ↦ P (c_scale * τ)) (c_scale • rhs) t := by
  refine ⟨fun hP ↦ ?_, fun hp ↦ ?_⟩
  · exact (hP.scomp t (by simpa using (hasDerivAt_id t).const_mul c_scale)).congr_deriv (by simp)
  · have hg : HasDerivAt (fun τ ↦ P (c_scale * τ)) (c_scale • rhs) (c_scale⁻¹ * (c_scale * t)) :=
      by rwa [inv_mul_cancel_left₀ hc]
    have hlin : HasDerivAt (fun s : ℝ ↦ c_scale⁻¹ * s) c_scale⁻¹ (c_scale * t) := by
      simpa using (hasDerivAt_id (c_scale * t)).const_mul c_scale⁻¹
    simpa only [Function.comp_def, mul_inv_cancel_left₀ hc] using
      (hg.scomp (c_scale * t) hlin).congr_deriv (inv_smul_smul₀ hc rhs)

/-! ### 2. End-to-End Joint Non-Vacuity Across SSM Cohomology and Forced Response Curves -/

private lemma secondOrderAut_iff_firstOrderAut {n M_ssm : ℕ} (M C K_mat : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ) (w dw : Fin n → MvPowerSeries (Fin M_ssm) ℂ)
    (R : Fin M_ssm → MvPowerSeries (Fin M_ssm) ℂ) (m : Fin M_ssm →₀ ℕ) :
    secondOrderAutBlockInvarianceAt M C K_mat f w dw R m ↔
      firstOrderAutInvarianceAt (firstOrderMatrixA M K_mat) (firstOrderMatrixB M C)
        (secondOrderForceLift f) (Sum.elim w dw) R m := by
  rw [secondOrderAutBlockInvarianceAt_def, firstOrderAutInvarianceAt_iff]

private lemma secondOrderNonaut_iff_firstOrderNonaut {n M_ssm K : ℕ}
    (M C K_mat : Matrix (Fin n) (Fin n) ℂ) (f g_k : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ)
    (w dw x_k dx_k : Fin n → MvPowerSeries (Fin M_ssm) ℂ)
    (R S_k : Fin M_ssm → MvPowerSeries (Fin M_ssm) ℂ)
    (Omega : Fin K → ℝ) (m : Fin M_ssm →₀ ℕ) (kappa : Fin K → ℤ) :
    secondOrderNonautBlockInvarianceAt M C K_mat f g_k w dw R x_k dx_k S_k Omega m kappa ↔
      firstOrderNonautInvarianceAt (firstOrderMatrixA M K_mat) (firstOrderMatrixB M C)
        (secondOrderForceLift f) (secondOrderExcitationLift g_k) (Sum.elim w dw) (Sum.elim x_k dx_k)
        R S_k Omega m kappa := by
  simp_rw [secondOrderNonautBlockInvarianceAt_def, firstOrderNonautInvarianceAt_iff,
    mul_comm _ (Sum.elim x_k dx_k _)]

/-- End-to-end joint non-vacuity witness on a non-diagonal coupled 2-DOF (`N = 4` phase-space)
mechanical system under simultaneous `1 : 1` external forcing (`κ₁ = ![1]`) and `2 : 1` principal
parametric forcing (`κ₂ = ![2]`). -/
theorem joint_nonautonomous_ssm_frc_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ := coupledMathieuM 1 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := coupledMathieuC (2 / 3 : ℂ)
    let K_mat : Matrix (Fin 2) (Fin 2) ℂ := coupledMathieuK (2 / 3 : ℂ)
    let A := firstOrderMatrixA M K_mat; let B := firstOrderMatrixB M C
    let lam : Fin 2 → ℂ := ![-1 + Complex.I, -1 - Complex.I]; let v₀ : Fin 2 → ℂ := ![1, -1]
    let phi : Fin 2 → Fin 2 → ℂ := fun _ ↦ v₀
    let theta : Fin 2 → Fin 2 → ℂ := ![(Complex.I / 4) • v₀, (-Complex.I / 4) • v₀]
    let f_ps := coupledMathieuForceSeries (1 / 27 : ℂ)
    let m₂₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1; let r₂₁ : ℂ := (-1 - .I) / 4
    let w := coupledMathieuMasterDisp; let R := coupledMathieuCubicRed lam r₂₁
    let dw : Fin 2 → MvPowerSeries (Fin 2) ℂ := fun i ↦ formalDirDeriv w R i; let W := Sum.elim w dw
    let Omega : Fin 1 → ℝ := ![1]; let S0 : ℂ := 5 / 4
    let g_ext : Fin 2 → MvPowerSeries (Fin 2 ⊕ Fin 2) ℂ :=
      fun i ↦ MvPowerSeries.C ((5 / 4 + (5 / 2 : ℂ) * Complex.I) * v₀ i)
    let S_ext : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![MvPowerSeries.C S0, 0]
    let dx_ext : Fin 2 → MvPowerSeries (Fin 2) ℂ := fun i ↦ formalDirDeriv w S_ext i
    let g_param := coupledMathieuParamSeries (-(1 / 4 : ℂ)); let s_val : ℂ := Complex.I / 4
    let S_param : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![MvPowerSeries.C s_val * MvPowerSeries.X 1, 0]
    let dx_param : Fin 2 → MvPowerSeries (Fin 2) ℂ := fun i ↦ formalDirDeriv w S_param i
    let sA : Finset (Fin 2 →₀ ℕ) := {Finsupp.single 0 1, m₂₁}
    let sN : Finset ((Fin 2 →₀ ℕ) × ℤ) := {(Finsupp.single 1 1, 2)}
    let R1 : (Fin 2 →₀ ℕ) → ℂ := fun m ↦ coeff m (R 0)
    let S1 : ((Fin 2 →₀ ℕ) × ℤ) → ℂ := fun mk ↦ if mk = (Finsupp.single 1 1, 2) then s_val else 0
    let p_orb : ℝ → Fin 2 → ℂ := fun t ↦ polarPair 1 (0 + (1 : ℤ) * (0 + 1 * t))
    let z_orb : ℝ → Fin 2 ⊕ Fin 2 → ℂ := fun t ↦
      Sum.elim ((p_orb t 0 + p_orb t 1 + Complex.exp (Complex.I * t)) • v₀)
        ((lam 0 * p_orb t 0 + lam 1 * p_orb t 1 + (S0 * Complex.exp (Complex.I * t) +
          s_val * Complex.exp (2 * Complex.I * t) * p_orb t 1)) • v₀)
    IsUnit M.det ∧ IsUnit B.det ∧ M.map star = M ∧ C.map star = C ∧ K_mat.map star = K_mat ∧
      (lam 0).re < 0 ∧ 0 < (lam 0).im ∧
      (∀ j, quadraticPencil M C K_mat (lam j) *ᵥ phi j = 0) ∧
      (∀ j, vecMul (star (theta j)) (quadraticPencil M C K_mat (lam j)) = 0) ∧
      (∀ i j, dotProduct (star (leftModalLift (theta i) (lam i)))
        (B *ᵥ rightModalLift (phi j) (lam j)) = if i = j then 1 else 0) ∧
      firstOrderAutInvarianceAt A B (secondOrderForceLift f_ps) W R 0 ∧
      (∀ j, secondOrderAutBlockInvarianceAt M C K_mat f_ps w dw R (Finsupp.single j 1) ∧
        firstOrderAutInvarianceAt A B (secondOrderForceLift f_ps) W R (Finsupp.single j 1)) ∧
      (∀ m : Fin 2 →₀ ℕ, m.degree = 2 →
        secondOrderAutBlockInvarianceAt M C K_mat f_ps w dw R m ∧
          firstOrderAutInvarianceAt A B (secondOrderForceLift f_ps) W R m) ∧
      r₂₁ ≠ 0 ∧ secondOrderAutBlockInvarianceAt M C K_mat f_ps w dw R m₂₁ ∧
      firstOrderAutInvarianceAt A B (secondOrderForceLift f_ps) W R m₂₁ ∧
      secondOrderNonautBlockInvarianceAt M C K_mat f_ps g_ext w dw R 0 dx_ext S_ext Omega 0 ![1] ∧
      firstOrderNonautInvarianceAt A B (secondOrderForceLift f_ps) (secondOrderExcitationLift g_ext)
        W (Sum.elim 0 dx_ext) R S_ext Omega 0 ![1] ∧
      shiftedSpectralSum lam Omega (Finsupp.single 1 1) ![2] = lam 0 ∧
      secondOrderNonautBlockInvarianceAt M C K_mat f_ps g_param w dw R 0 dx_param S_param Omega
        0 ![2] ∧
      secondOrderNonautBlockInvarianceAt M C K_mat f_ps g_param w dw R 0 dx_param S_param Omega
        (Finsupp.single 1 1) ![2] ∧
      firstOrderNonautInvarianceAt A B (secondOrderForceLift f_ps)
        (secondOrderExcitationLift g_param) W (Sum.elim 0 dx_param) R S_param Omega
        (Finsupp.single 1 1) ![2] ∧
      frcPolarResidual sA sN R1 S0 S1 1 1 1 0 1 = 0 ∧
      frcPolarJacobian sA sN R1 S0 S1 1 1 1 0 1 = Matrix.of ![![-7 / 4, 1 / 2], ![-1 / 2, -5 / 4]] ∧
      (frcPolarJacobian sA sN R1 S0 S1 1 1 1 0 1).IsHurwitzStable ∧
      (frcPolarJacobian sA sN R1 S0 S1 1 1 1 0 1).IsSpectrallyHyperbolic ∧
      ODE.IsLocallyAsymptoticallyStable (frcPolarVectorField sA sN R1 S0 S1 1 1 1) ![1, 0] ∧
      Function.Periodic p_orb (2 * Real.pi / 1) ∧ Function.Periodic z_orb (2 * Real.pi / 1) ∧
      (∀ t : ℝ, HasDerivAt p_orb
        (frcComplexReducedField sA sN R1 S0 S1 1 1 (p_orb t) ((fun _ ↦ 0) + t • Omega)) t) := by
  intro M C K_mat A B lam v₀ phi theta f_ps m₂₁ r₂₁ w R dw W Omega S0 g_ext S_ext dx_ext g_param
    s_val S_param dx_param sA sN R1 S1 p_orb z_orb
  have hstar_lam₀ : star (-1 + Complex.I) = -1 - Complex.I := by simp; ring
  have hres_param : shiftedSpectralSum lam Omega (Finsupp.single 1 1) ![2] = lam 0 := by
    rw [shiftedSpectralSum_single_one_left]; simp [lam, Omega]; ring
  have hr₂₁_eq : (27 * (1 / 27 : ℂ)) / (-(3 * (2 / 3 : ℂ)) + 2 * Complex.I * 1) = r₂₁ := by
    have hne : (-2 + 2 * Complex.I : ℂ) ≠ 0 := fun h ↦ by
      have := congr_arg Complex.im h; simp at this
    rw [show -(3 * (2 / 3 : ℂ)) + 2 * Complex.I * 1 = -2 + 2 * Complex.I by ring, div_eq_iff hne]
    dsimp [r₂₁]; ring_nf; norm_num [Complex.I_sq]
  have hlam₀_eq : -(3 * ((2 / 3 : ℝ) : ℂ)) / 2 + Complex.I * ((1 : ℝ) : ℂ) = -1 + Complex.I := by
    push_cast; ring
  have hall := coupledMathieu_antisym_master_all (c := 2 / 3) (k := 2 / 3) (ω := 1) one_ne_zero
    (by push_cast; ring_nf; norm_num [Complex.I_sq]) Omega ![2] (1 / 27) (-(1 / 4 : ℂ))
    (by rw [hlam₀_eq, hstar_lam₀]; exact hres_param)
  dsimp only at hall
  rw [show ((2 / 3 : ℝ) : ℂ) = 2 / 3 by norm_num, show ((1 : ℝ) : ℂ) = 1 by norm_num,
    show -(3 * (2 / 3 : ℂ)) / 2 + Complex.I * 1 = -1 + Complex.I by ring, hstar_lam₀,
    show Complex.I / (4 * (1 : ℂ)) = Complex.I / 4 by ring,
    show star (Complex.I / 4) = -Complex.I / 4 by simp, hr₂₁_eq,
    show -(-(1 / 4 : ℂ) * Complex.I) / 1 = s_val by dsimp [s_val]; ring] at hall
  rcases hall with ⟨hM, hrealM, hrealC, hrealK, hqR, hqL, hnorm, hW0, hR0, hw1, hdw1, hR1, hlead,
    hquad, hcub, hparam0, hparam1⟩
  have hB : IsUnit B.det := isUnit_det_firstOrderMatrixB C hM
  have hAut0 : firstOrderAutInvarianceAt A B (secondOrderForceLift f_ps) W R 0 :=
    firstOrderAutInvarianceAt_zero A B (by rintro (i | i) <;> [exact (hW0 i).1; exact (hW0 i).2])
      hR0 fun idx ab hab ↦ by
        rcases idx with i | i
        · rw [secondOrderForceLift_inl, map_neg, neg_eq_zero]
          exact coeff_coupledMathieuForceSeries_of_degree_ne_three _ i (by omega)
        · simp
  have hext : secondOrderNonautBlockInvarianceAt M C K_mat f_ps g_ext w dw R 0 dx_ext S_ext Omega
      0 ![1] := by
    rw [secondOrderNonautBlockInvarianceAt_zero_iff C K_mat f_ps g_ext w dw R 0 dx_ext S_ext phi lam
      Omega ![1] hM hW0 hR0
      (fun i ab hab ↦ coeff_coupledMathieuForceSeries_of_degree_ne_three (1 / 27) i (by omega))
      hw1 hdw1 hR1]
    have hS_ext0 : (fun j ↦ constantCoeff (S_ext j)) = ![S0, 0] := by
      ext j; fin_cases j <;> simp [S_ext]
    have hdx_ext0 : (fun i ↦ constantCoeff (dx_ext i)) = S0 • v₀ := by
      ext i; rw [← coeff_zero_eq_constantCoeff, show dx_ext i = formalDirDeriv w S_ext i from rfl,
        coeff_formalDirDeriv_nonaut_left w S_ext phi i (fun j ↦ congr_fun (hw1 j) i) 0]
      simp [S_ext, phi, mul_comm]
    refine ⟨?_, by rw [hdx_ext0]; ext i; simp [S_ext, phi]⟩
    rw [show (fun i ↦ constantCoeff ((0 : Fin 2 → MvPowerSeries (Fin 2) ℂ) i)) = 0 from rfl,
      mulVec_zero, hS_ext0, secondOrderNonautMatrixD_mulVec, Fin.sum_univ_two, cons_val_zero,
      cons_val_one, cons_val_zero, zero_smul, add_zero, shiftedSpectralSum_zero_left]
    ext i; dsimp only [M, C, phi, v₀, lam, Omega, S0, g_ext]; fin_cases i <;>
      simp [coupledMathieuM_def, coupledMathieuC_def] <;> ring_nf
  have hm_ne : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ m₂₁ := fun h ↦ by
    have := congr_arg (· 0) h; simp [m₂₁] at this
  have hR1_0 : R1 (Finsupp.single 0 1) = -1 + Complex.I := by dsimp only [R1]; rw [hR1 0 0]; simp
  have hR1_3 : R1 m₂₁ = (-1 - Complex.I) / 4 := by
    have hm0 : m₂₁ = Finsupp.single 0 2 + Finsupp.single 1 1 := rfl
    dsimp only [R1, R]; rw [coeff_coupledMathieuCubicRed_zero]; simp [hm_ne.symm, ← hm0, r₂₁]
  have hdeg : (Finsupp.single (0 : Fin 2) 1).degree = 1 ∧ m₂₁.degree = 3 :=
    ⟨by simp, by simp [m₂₁, map_add]⟩
  have ha_val : frcAutReal sA R1 1 = -5 / 4 := by
    rw [frcAutReal_def, Finset.sum_pair hm_ne, hR1_0, hR1_3, hdeg.1, hdeg.2]; norm_num
  have hb_val : frcAutImag sA R1 1 1 1 = -1 / 4 := by
    rw [frcAutImag_def, Finset.sum_pair hm_ne, hR1_0, hR1_3, hdeg.1, hdeg.2]; norm_num
  have had_val : deriv (frcAutReal sA R1) 1 = -7 / 4 := by
    rw [deriv_frcAutReal _ _ one_ne_zero, frcAutRealDeriv_def, Finset.sum_pair hm_ne, hR1_0,
      hR1_3, hdeg.1, hdeg.2]; norm_num
  have hbd_val : deriv (fun x ↦ frcAutImag sA R1 1 x 1 / x) 1 = -1 / 2 := by
    rw [deriv_frcAutImag_div _ _ _ _ one_ne_zero, frcAutAngDeriv_def, Finset.sum_pair hm_ne, hR1_0,
      hR1_3, hdeg.1, hdeg.2]; norm_num
  have hres0 : frcPolarResidual sA sN R1 S0 S1 1 1 1 0 1 = 0 := by
    ext i; fin_cases i <;>
      [norm_num [frcPolarResidual_zero, ha_val, sN, S0, S1, s_val];
       norm_num [frcPolarResidual_one, hb_val, sN, S0, S1, s_val]]
  have hJac_eq : frcPolarJacobian sA sN R1 S0 S1 1 1 1 0 1 =
      Matrix.of ![![-7 / 4, 1 / 2], ![-1 / 2, -5 / 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [frcPolarJacobian_def, had_val, hbd_val, sN, S0, S1, s_val]
  have hHurwitz : (frcPolarJacobian sA sN R1 S0 S1 1 1 1 0 1).IsHurwitzStable := by
    rw [hJac_eq, isHurwitzStable_fin_two_iff, trace_fin_two, det_fin_two]; norm_num
  have hstab := frc_asymptotic_stability_of_isHurwitzStable zero_lt_one hres0 hHurwitz
  have hp_per : Function.Periodic p_orb (2 * Real.pi / 1) :=
    periodic_polarPair_steadyState 1 0 0 1 one_ne_zero
  let W_lift : (Fin 2 → ℂ) → (Fin 1 → ℝ) → Fin 2 ⊕ Fin 2 → ℂ := fun q ph ↦
    Sum.elim ((q 0 + q 1 + Complex.exp (Complex.I * ↑(ph 0))) • v₀)
      ((lam 0 * q 0 + lam 1 * q 1 + (S0 * Complex.exp (Complex.I * ↑(ph 0)) +
        s_val * Complex.exp (2 * Complex.I * ↑(ph 0)) * q 1)) • v₀)
  have hz_per : Function.Periodic z_orb (2 * Real.pi / 1) := by
    have hW_per (q : Fin 2 → ℂ) (ph : Fin 1 → ℝ) :
        W_lift q (ph + (2 * Real.pi / 1) • Omega) = W_lift q ph := by
      have hexp_per (n : ℤ) : Complex.exp ((n : ℂ) * Complex.I * ↑(ph 0 + (2 * Real.pi / 1) *
          Omega 0)) = Complex.exp ((n : ℂ) * Complex.I * ↑(ph 0)) := by
        rw [show (n : ℂ) * Complex.I * ↑(ph 0 + (2 * Real.pi / 1) * Omega 0) =
            (n : ℂ) * Complex.I * ↑(ph 0) + ↑n * (2 * ↑Real.pi * Complex.I) by
              simp [Omega]; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have he1 := hexp_per 1; rw [Int.cast_one, one_mul] at he1
      have he2 := hexp_per 2; rw [Int.cast_ofNat] at he2
      dsimp only [W_lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [he1, he2]
    simpa [z_orb, W_lift, Omega] using
      periodic_lift_of_periodic_reduced (phi₀ := 0) hp_per hW_per
  have hp_ode : ∀ t : ℝ, HasDerivAt p_orb
      (frcComplexReducedField sA sN R1 S0 S1 1 1 (p_orb t) ((fun _ ↦ 0) + t • Omega)) t :=
    hasDerivAt_polarPair_steadyState one_ne_zero
      (fun m hm ↦ by
        rcases Finset.mem_insert.mp hm with rfl | hm' <;>
          [simp; (rw [Finset.mem_singleton.mp hm']; simp [m₂₁])])
      (fun mk hmk ↦ by rw [Finset.mem_singleton.mp hmk]; simp) hres0
  exact ⟨hM, hB, hrealM, hrealC, hrealK, by simp [lam], by simp [lam], hqR, hqL, hnorm, hAut0,
    fun j ↦ ⟨hlead j, (secondOrderAut_iff_firstOrderAut M C K_mat f_ps w dw R _).mp (hlead j)⟩,
    fun m hm ↦ ⟨(hquad m hm).2.2,
      (secondOrderAut_iff_firstOrderAut M C K_mat f_ps w dw R m).mp (hquad m hm).2.2⟩,
    by intro h; have := congr_arg Complex.re h; norm_num [r₂₁] at this, hcub,
    (secondOrderAut_iff_firstOrderAut M C K_mat f_ps w dw R m₂₁).mp hcub, hext,
    (secondOrderNonaut_iff_firstOrderNonaut M C K_mat f_ps g_ext w dw 0 dx_ext R S_ext Omega 0
      ![1]).mp hext, hres_param, hparam0, hparam1,
    (secondOrderNonaut_iff_firstOrderNonaut M C K_mat f_ps g_param w dw 0 dx_param R S_param Omega
      (Finsupp.single 1 1) ![2]).mp hparam1, hres0, hJac_eq, hHurwitz, hstab.1, hstab.2,
    hp_per, hz_per, hp_ode⟩

end Papers.arxiv_2307_10240
