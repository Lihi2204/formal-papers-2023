module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Yuan, Amar Shah, Channing Bentz,
   Maria Cameron, "Optimal control for sampling the transition path process and estimating
   rates", arXiv:2305.17112v1, https://arxiv.org/abs/2305.17112v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
public import Papers.arxiv_2305_17112.OptimalControl
public import Papers.arxiv_2305_17112.ReactiveCurrent
public import Papers.arxiv_2305_17112.TransitionRate

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2305_17112.WienerBridgeHelpers
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stopped-Time Novikov Counterexample on Product Wiener Space (`arXiv:2305.17112v1`)

This module establishes the unconditional stopped-time Novikov counterexample on canonical product
Wiener space `MultiWienerSpace (Fin 1)` for Yuan, Shah, Bentz, and Cameron, *Optimal control for
sampling the transition path process and estimating rates* (`arXiv:2305.17112v1`), proved entirely
under standard Lean axioms:

* **Stopped-time Novikov counterexample (`erratum_step5_novikov_blowup`,
  `erratum_step5_novikov_not_integrable`)**:
  On `MultiWienerSpace (Fin 1)` with standard Brownian motion `X_t = x₀ + W_t`, transition slab
  `D = {x | 0 < x₀ < 1}`, reactant `A = {x | x₀ ≤ 0}`, product `B = {x | 1 ≤ x₀}`, exact harmonic
  committor `q(x) = x₀`, and unit diffusion `σ = 1`, for every regularization parameter
  `N > 2π / √3` (in particular `N = 4`), the stopped-time Novikov integral of the regularized
  optimal control `regOptimalControl q N` from the geometric midpoint `x₀` satisfies
  `∫⁻ ω, ENNReal.ofReal (exp ((1/2) ∫_{I_τ} ‖σᵀ v_N*(X_s)‖² ds)) ∂P = ⊤`.

## Main declarations

* `wiener1DProcess`, `unitIntervalDomain`, `leftHalfLineSet`, `rightHalfLineSet`,
  `coord0Committor`, `unitDiff1D`, `geomMidpoint1D`, `geomMidpoint1D_mem_Ioo_and_regCommittor`,
  `erratum_step5_novikov_blowup`, `erratum_step5_novikov_not_integrable`.

## Source correspondence

* `main_arXiv.tex` (`arXiv:2305.17112v1`):
  * `\label{thm:T1}` (`main_arXiv.tex:687-707`), `\label{admiss}` (`main_arXiv.tex:699`),
    `\label{bvN}`–`\label{adm}` (`main_arXiv.tex:2048-2063`): `erratum_step5_novikov_blowup`,
    `erratum_step5_novikov_not_integrable`.

## Formalization Notes

* In `arXiv:2305.17112v1`, Appendix C Step 5 (`main_arXiv.tex:2048-2063`, Eq. `adm`, matching
  `\mathcal{V}` in Eq. `admiss` at `main_arXiv.tex:699`), the authors deduce from the uniform
  pointwise bound `‖σᵀ v_N*‖ ≤ C_N` and almost-sure finiteness `τ_AB < ∞` that the stopped-time
  Novikov expectation `𝔼_{P,x}[exp((1/2) ∫₀^{τ_AB} ‖σᵀ v_N*(X_s)‖² ds)]` is finite. Because the
  associated Feynman–Kac ODE in `y = q_N⁺(x)` reduces to the Euler–Cauchy equation `y² v'' + v = 0`
  with indicial roots `1/2 ± i √3 / 2`, its oscillation half-period in `-log y` is `2π / √3`, so
  the stopped-time Novikov expectation equals `+∞` for every `N > 2π / √3`
  (`erratum_step5_novikov_blowup`). Regularized optimality holds instead via HJB / finite-horizon
  localization (`OptimalControlRegularized.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17112

open Filter InnerProductSpace MeasureTheory PaperLib.Analysis.PDE ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Stopped-Time Novikov Counterexample on `MultiWienerSpace (Fin 1)` (Erratum #2) -/

section NovikovCounterexample

/-- Standard 1D Brownian motion `X_t(ω) = (x₀ + W_{max t 0}(ω)) e₀` on `MultiWienerSpace (Fin 1)`,
clamped to `x₀ e₀` for `t < 0`. -/
def wiener1DProcess (x₀ : ℝ) (t : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (x₀ + multiWienerCoord 0 (Real.toNNReal t) ω)

theorem wiener1DProcess_def (x₀ : ℝ) :
    wiener1DProcess x₀ = fun t ω ↦
      EuclideanSpace.single 0 (x₀ + multiWienerCoord 0 (Real.toNNReal t) ω) := by
  ext t ω i; rw [wiener1DProcess]

@[simp, grind =]
theorem wiener1DProcess_apply (x₀ : ℝ) (t : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    wiener1DProcess x₀ t ω =
      EuclideanSpace.single 0 (x₀ + multiWienerCoord 0 (Real.toNNReal t) ω) := by
  rw [wiener1DProcess]

/-- Open unit-interval slab `D = {x : ℝ¹ | 0 < x₀ < 1}`. -/
def unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | 0 < x 0 ∧ x 0 < 1}

theorem unitIntervalDomain_def :
    unitIntervalDomain = {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} := by
  rw [unitIntervalDomain]

@[simp, grind =]
theorem mem_unitIntervalDomain_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ unitIntervalDomain ↔ 0 < x 0 ∧ x 0 < 1 := by
  rw [unitIntervalDomain_def]; simp

private lemma isOpen_unitIntervalDomain : IsOpen unitIntervalDomain := by
  rw [unitIntervalDomain_def]
  exact (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)

/-- Reactant half-line `A = {x : ℝ¹ | x₀ ≤ 0}`. -/
def leftHalfLineSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ≤ 0}

theorem leftHalfLineSet_def :
    leftHalfLineSet = {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ 0} := by
  rw [leftHalfLineSet]

@[simp, grind =]
theorem mem_leftHalfLineSet_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ leftHalfLineSet ↔ x 0 ≤ 0 := by
  rw [leftHalfLineSet_def]; simp

/-- Product half-line `B = {x : ℝ¹ | 1 ≤ x₀}`. -/
def rightHalfLineSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | 1 ≤ x 0}

theorem rightHalfLineSet_def :
    rightHalfLineSet = {x : EuclideanSpace ℝ (Fin 1) | 1 ≤ x 0} := by
  rw [rightHalfLineSet]

@[simp, grind =]
theorem mem_rightHalfLineSet_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ rightHalfLineSet ↔ 1 ≤ x 0 := by
  rw [rightHalfLineSet_def]; simp

/-- Exact harmonic forward committor `q(x) = x₀` for 1D Brownian motion on `(0, 1)`. -/
def coord0Committor (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0

theorem coord0Committor_def : coord0Committor = fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 := by
  ext x; rw [coord0Committor]

@[simp, grind =]
theorem coord0Committor_apply (x : EuclideanSpace ℝ (Fin 1)) :
    coord0Committor x = x 0 := by
  rw [coord0Committor]

/-- Constant unit `1 × 1` diffusion matrix `σ(x) = 1`. -/
def unitDiff1D (_ : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ :=
  1

theorem unitDiff1D_def : unitDiff1D = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext x i j; rw [unitDiff1D]

@[simp, grind =]
theorem unitDiff1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    unitDiff1D x = 1 := by
  rw [unitDiff1D]

/-- Geometric midpoint `x₀(N) = (e^{-N/2} - e^{-N}) / (1 - e^{-N}) ∈ (0, 1)` at which the
regularized committor `regCommittor coord0Committor N` equals `e^{-N/2}`. -/
def geomMidpoint1D (N : ℝ) : ℝ :=
  (Real.exp (-N / 2) - Real.exp (-N)) / (1 - Real.exp (-N))

theorem geomMidpoint1D_def (N : ℝ) :
    geomMidpoint1D N = (Real.exp (-N / 2) - Real.exp (-N)) / (1 - Real.exp (-N)) := by
  rw [geomMidpoint1D]

@[simp, grind =]
theorem geomMidpoint1D_apply (N : ℝ) :
    geomMidpoint1D N = (Real.exp (-N / 2) - Real.exp (-N)) / (1 - Real.exp (-N)) := by
  rw [geomMidpoint1D]

/-- For `N > 0`, `geomMidpoint1D N ∈ (0, 1)` and `regCommittor coord0Committor N` evaluates to
`exp (-N / 2)` at `EuclideanSpace.single 0 (geomMidpoint1D N)`. -/
theorem geomMidpoint1D_mem_Ioo_and_regCommittor {N : ℝ} (hN : 0 < N) :
    0 < geomMidpoint1D N ∧ geomMidpoint1D N < 1 ∧
      regCommittor coord0Committor N (EuclideanSpace.single 0 (geomMidpoint1D N)) =
        Real.exp (-N / 2) := by
  have heN_lt_half : Real.exp (-N) < Real.exp (-N / 2) := Real.exp_lt_exp.mpr (by linarith)
  have hehalf_lt_one : Real.exp (-N / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-N) := by linarith
  rw [geomMidpoint1D_apply]
  refine ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith), ?_⟩
  rw [regCommittor_apply, coord0Committor_apply]
  have hs0 : (EuclideanSpace.single (0 : Fin 1)
      ((Real.exp (-N / 2) - Real.exp (-N)) / (1 - Real.exp (-N)))) 0 =
      (Real.exp (-N / 2) - Real.exp (-N)) / (1 - Real.exp (-N)) := by simp
  rw [hs0]
  field_simp [hden.ne']
  ring

private lemma norm_sq_regOptimalControl_coord0 {N : ℝ} (hN : 0 ≤ N)
    (x : EuclideanSpace ℝ (Fin 1)) (hx0 : 0 ≤ x 0) :
    ‖((1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ.toEuclideanLin
        (regOptimalControl coord0Committor N x)‖ ^ 2 =
      ((1 - Real.exp (-N)) / (x 0 * (1 - Real.exp (-N)) + Real.exp (-N))) ^ 2 := by
  have hgrad : gradient coord0Committor x = EuclideanSpace.single 0 (1 : ℝ) := by
    rw [coord0Committor_def]
    exact gradient_single1D (hasDerivAt_id (x 0))
  have hq_diff : DifferentiableAt ℝ coord0Committor x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt
  have hone_lin : ∀ v : EuclideanSpace ℝ (Fin 1),
      ((1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ.toEuclideanLin v = v := fun v ↦ by
    ext i; fin_cases i; simp [Matrix.toEuclideanLin]
  have hnorm_e0 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  rw [hone_lin, regOptimalControl_eq hq_diff hx0 hN, hgrad, norm_smul,
    hnorm_e0, mul_one, Real.norm_eq_abs, sq_abs, coord0Committor_apply]

private lemma eulerCauchy_eigenfunction_derivs {α β N : ℝ} (hα : 0 < α)
    {x : ℝ} (hy_pos : 0 < α * x + Real.exp (-N)) :
    let y := fun u : ℝ ↦ α * u + Real.exp (-N)
    let θ := fun u : ℝ ↦ β * (Real.log (y u) + N / 2)
    let φ := fun u : ℝ ↦ Real.sqrt (y u) * Real.cos (θ u)
    let φ' := fun u : ℝ ↦
      α * (Real.sqrt (y u))⁻¹ * ((1 / 2 : ℝ) * Real.cos (θ u) - β * Real.sin (θ u))
    HasDerivAt φ (φ' x) x ∧
      deriv (deriv φ) x =
        -((1 / 4 + β ^ 2) * (α / y x) ^ 2) * φ x := by
  intro y θ φ φ'
  have hy_ev : ∀ᶠ u in 𝓝 x, 0 < y u :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually
      (lt_mem_nhds hy_pos)
  have hderiv1 : ∀ {u : ℝ}, 0 < y u → HasDerivAt φ (φ' u) u := by
    intro u hu
    have hy_d : HasDerivAt y α u :=
      (((hasDerivAt_id u).const_mul α).add_const (Real.exp (-N))).congr_deriv (by ring)
    have hsqrt_d : HasDerivAt (fun z ↦ Real.sqrt (y z)) (α / (2 * Real.sqrt (y u))) u :=
      hy_d.sqrt hu.ne'
    have hθ_d : HasDerivAt θ (β * (α / y u)) u :=
      ((hy_d.log hu.ne').add_const (N / 2)).const_mul β
    have hcos_d : HasDerivAt (fun z ↦ Real.cos (θ z)) (-Real.sin (θ u) * (β * (α / y u))) u :=
      hθ_d.cos
    convert hsqrt_d.mul hcos_d using 1
    dsimp only [φ']
    have hs_ne : Real.sqrt (y u) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    field_simp [hs_ne, hu.ne']
    rw [Real.sq_sqrt hu.le]
    ring
  refine ⟨hderiv1 hy_pos, ?_⟩
  have hderiv_ev : deriv φ =ᶠ[𝓝 x] φ' := hy_ev.mono fun u hu ↦ (hderiv1 hu).deriv
  have hy_d : HasDerivAt y α x :=
    (((hasDerivAt_id x).const_mul α).add_const (Real.exp (-N))).congr_deriv (by ring)
  have hs_pos : 0 < Real.sqrt (y x) := Real.sqrt_pos.mpr hy_pos
  have hinv_sqrt : HasDerivAt (fun z ↦ (Real.sqrt (y z))⁻¹)
      (-(α / (2 * Real.sqrt (y x))) / Real.sqrt (y x) ^ 2) x :=
    (hy_d.sqrt hy_pos.ne').inv hs_pos.ne'
  have hθ_d : HasDerivAt θ (β * (α / y x)) x :=
    ((hy_d.log hy_pos.ne').add_const (N / 2)).const_mul β
  have htrig_d : HasDerivAt (fun z ↦ (1 / 2 : ℝ) * Real.cos (θ z) - β * Real.sin (θ z))
      ((1 / 2 : ℝ) * (-Real.sin (θ x) * (β * (α / y x))) -
        β * (Real.cos (θ x) * (β * (α / y x)))) x :=
    (hθ_d.cos.const_mul (1 / 2 : ℝ)).sub (hθ_d.sin.const_mul β)
  have hφ'_d : HasDerivAt φ'
      (α * ((-(α / (2 * Real.sqrt (y x))) / Real.sqrt (y x) ^ 2) *
          ((1 / 2 : ℝ) * Real.cos (θ x) - β * Real.sin (θ x)) +
        (Real.sqrt (y x))⁻¹ * ((1 / 2 : ℝ) * (-Real.sin (θ x) * (β * (α / y x))) -
          β * (Real.cos (θ x) * (β * (α / y x)))))) x := by
    dsimp only [φ']
    have hmul := (hinv_sqrt.mul htrig_d).const_mul α
    simpa only [Pi.mul_apply, mul_assoc] using hmul
  rw [(hφ'_d.congr_of_eventuallyEq hderiv_ev).deriv]
  dsimp only [φ]
  have hs2 : Real.sqrt (y x) ^ 2 = y x := Real.sq_sqrt hy_pos.le
  have hy_ne : y x ≠ 0 := hy_pos.ne'
  generalize hy_atom : y x = Y at hs_pos hy_ne hs2 ⊢
  field_simp [hs_pos.ne', hy_ne]
  have hs4 : Real.sqrt Y ^ 4 = Y ^ 2 := by
    calc Real.sqrt Y ^ 4 = (Real.sqrt Y ^ 2) ^ 2 := by ring
      _ = Y ^ 2 := by rw [hs2]
  rw [hs2, hs4]
  ring

private lemma eulerCauchy_eigenfunction_contDiffOn {α β N : ℝ} :
    ContDiffOn ℝ 2
      (fun u : ℝ ↦
        if 0 < α * u + Real.exp (-N) then
          Real.sqrt (α * u + Real.exp (-N)) *
            Real.cos (β * (Real.log (α * u + Real.exp (-N)) + N / 2))
        else 0)
      {u : ℝ | 0 < α * u + Real.exp (-N)} := by
  let yfn : ℝ → ℝ := fun u ↦ α * u + Real.exp (-N)
  have hy_cd : ContDiffOn ℝ 2 yfn {u : ℝ | 0 < yfn u} :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  have hne : ∀ u ∈ {u : ℝ | 0 < yfn u}, yfn u ≠ 0 := fun _ hu ↦ (mem_ofPred_eq.mp hu).ne'
  have hraw : ContDiffOn ℝ 2
      (fun u ↦ Real.sqrt (yfn u) * Real.cos (β * (Real.log (yfn u) + N / 2)))
      {u : ℝ | 0 < yfn u} :=
    (hy_cd.sqrt hne).mul
      (Real.contDiff_cos.comp_contDiffOn
        (contDiffOn_const.mul ((hy_cd.log hne).add contDiffOn_const)))
  exact hraw.congr fun u hu ↦ by simp [yfn, mem_ofPred_eq.mp hu]

private lemma eulerCauchy_eigenfunction_bounds {N β : ℝ} (hN : 0 < N)
    (hβ_pos : 0 < β) (hβ_gt : Real.pi / N < β) :
    let α := 1 - Real.exp (-N)
    let L₁ := Real.exp (-N / 2 - Real.pi / (2 * β))
    let L₂ := Real.exp (-N / 2 + Real.pi / (2 * β))
    let x₁ := (L₁ - Real.exp (-N)) / α
    let x₂ := (L₂ - Real.exp (-N)) / α
    let x₀ := geomMidpoint1D N
    let φ := fun u : ℝ ↦
      if 0 < α * u + Real.exp (-N) then
        Real.sqrt (α * u + Real.exp (-N)) *
          Real.cos (β * (Real.log (α * u + Real.exp (-N)) + N / 2))
      else 0
    0 < x₁ ∧ x₁ < x₀ ∧ x₀ < x₂ ∧ x₂ < 1 ∧ 0 < φ x₀ ∧ φ x₁ = 0 ∧ φ x₂ = 0 ∧
      (∀ u ∈ Icc x₁ x₂, 0 ≤ φ u ∧ φ u ≤ 1) ∧
      (∀ u ∈ Icc x₁ x₂, 0 < α * u + Real.exp (-N) ∧ α * u + Real.exp (-N) ≤ L₂) := by
  intro α L₁ L₂ x₁ x₂ x₀ φ
  have hα_pos : 0 < α := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hhp_pos : 0 < Real.pi / (2 * β) := div_pos Real.pi_pos (mul_pos two_pos hβ_pos)
  have hhp_lt : Real.pi / (2 * β) < N / 2 := by
    have h1 : Real.pi < β * N := (div_lt_iff₀ hN).mp hβ_gt
    rw [div_lt_div_iff₀ (mul_pos two_pos hβ_pos) two_pos]; linarith
  have hL₁_gt : Real.exp (-N) < L₁ := Real.exp_lt_exp.mpr (by linarith)
  have hL₁_pos : 0 < L₁ := Real.exp_pos _
  have hL₂_lt1 : L₂ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx₁_pos : 0 < x₁ := div_pos (sub_pos.mpr hL₁_gt) hα_pos
  have hx₂_lt1 : x₂ < 1 := (div_lt_one hα_pos).mpr (by dsimp [α]; linarith)
  have hx₁_lt : x₁ < x₀ := by
    dsimp [x₀]; rw [geomMidpoint1D_apply]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) _) hα_pos
  have hx₂_gt : x₀ < x₂ := by
    dsimp [x₀]; rw [geomMidpoint1D_apply]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) _) hα_pos
  have hy_eq : ∀ L : ℝ, α * ((L - Real.exp (-N)) / α) + Real.exp (-N) = L := fun L ↦ by
    field_simp [hα_pos.ne']; ring
  have hyx₀ : α * x₀ + Real.exp (-N) = Real.exp (-N / 2) := by
    dsimp [x₀]; rw [geomMidpoint1D_apply]; exact hy_eq (Real.exp (-N / 2))
  have hφx₀ : 0 < φ x₀ := by
    dsimp [φ]; rw [hyx₀, ite_eq_left (Real.exp_pos _), Real.log_exp]
    have harg0 : β * (-N / 2 + N / 2) = 0 := by ring
    rw [harg0, Real.cos_zero, mul_one]; exact Real.sqrt_pos.mpr (Real.exp_pos _)
  have hφx₁ : φ x₁ = 0 := by
    dsimp [φ, x₁]; rw [hy_eq L₁, ite_eq_left hL₁_pos]
    have hlog1 : β * (Real.log L₁ + N / 2) = -(Real.pi / 2) := by
      dsimp [L₁]; rw [Real.log_exp]; field_simp [hβ_pos.ne']; ring
    rw [hlog1, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  have hφx₂ : φ x₂ = 0 := by
    dsimp [φ, x₂]; rw [hy_eq L₂, ite_eq_left (Real.exp_pos _)]
    have hlog2 : β * (Real.log L₂ + N / 2) = Real.pi / 2 := by
      dsimp [L₂]; rw [Real.log_exp]; field_simp [hβ_pos.ne']; ring
    rw [hlog2, Real.cos_pi_div_two, mul_zero]
  have hy_Icc : ∀ u ∈ Icc x₁ x₂, 0 < α * u + Real.exp (-N) ∧ α * u + Real.exp (-N) ≤ L₂ := by
    intro u hu
    have h1 : α * x₁ + Real.exp (-N) ≤ α * u + Real.exp (-N) := by nlinarith [hu.1]
    have h2 : α * u + Real.exp (-N) ≤ α * x₂ + Real.exp (-N) := by nlinarith [hu.2]
    rw [hy_eq L₁] at h1; rw [hy_eq L₂] at h2
    exact ⟨lt_of_lt_of_le hL₁_pos h1, h2⟩
  refine ⟨hx₁_pos, hx₁_lt, hx₂_gt, hx₂_lt1, hφx₀, hφx₁, hφx₂, fun u hu ↦ ?_, hy_Icc⟩
  obtain ⟨hy_pos, hy_le⟩ := hy_Icc u hu
  have hy_ge : L₁ ≤ α * u + Real.exp (-N) := by
    have h1 : α * x₁ + Real.exp (-N) ≤ α * u + Real.exp (-N) := by nlinarith [hu.1]
    rwa [hy_eq L₁] at h1
  have hθ_low : -(Real.pi / 2) ≤ β * (Real.log (α * u + Real.exp (-N)) + N / 2) := by
    have hlog : -N / 2 - Real.pi / (2 * β) ≤ Real.log (α * u + Real.exp (-N)) := by
      rw [← Real.log_exp (-N / 2 - Real.pi / (2 * β))]
      exact Real.log_le_log hL₁_pos hy_ge
    have hmul := mul_le_mul_of_nonneg_left (show -(Real.pi / (2 * β)) ≤
      Real.log (α * u + Real.exp (-N)) + N / 2 by linarith) hβ_pos.le
    have hcancel : β * -(Real.pi / (2 * β)) = -(Real.pi / 2) := by
      field_simp [hβ_pos.ne']
    linarith
  have hθ_high : β * (Real.log (α * u + Real.exp (-N)) + N / 2) ≤ Real.pi / 2 := by
    have hlog : Real.log (α * u + Real.exp (-N)) ≤ -N / 2 + Real.pi / (2 * β) := by
      rw [← Real.log_exp (-N / 2 + Real.pi / (2 * β))]
      exact Real.log_le_log hy_pos hy_le
    have hmul := mul_le_mul_of_nonneg_left (show Real.log (α * u + Real.exp (-N)) + N / 2 ≤
      Real.pi / (2 * β) by linarith) hβ_pos.le
    have hcancel : β * (Real.pi / (2 * β)) = Real.pi / 2 := by
      field_simp [hβ_pos.ne']
    linarith
  dsimp [φ]; rw [ite_eq_left hy_pos]
  have hcos_nn : 0 ≤ Real.cos (β * (Real.log (α * u + Real.exp (-N)) + N / 2)) :=
    Real.cos_nonneg_of_mem_Icc ⟨hθ_low, hθ_high⟩
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hcos_nn, ?_⟩
  have hsqrt_le : Real.sqrt (α * u + Real.exp (-N)) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_trans hy_le hL₂_lt1.le)
  exact le_trans (mul_le_mul hsqrt_le (Real.cos_le_one _) hcos_nn zero_le_one) (one_mul (1 : ℝ)).le

private lemma novikov_subinterval_lower_bound {N β : ℝ} (hN : 0 < N)
    (hβ_pos : 0 < β) (hβ_gt : Real.pi / N < β) (hβ_lt : β < Real.sqrt 3 / 2) (t : ℝ≥0) :
    let α := 1 - Real.exp (-N)
    let L₂ := Real.exp (-N / 2 + Real.pi / (2 * β))
    let c := 1 / 4 + β ^ 2
    let ε₀ := (1 - c) / 2 * (α / L₂) ^ 2
    let x₀ := geomMidpoint1D N
    let φ := fun u : ℝ ↦
      if 0 < α * u + Real.exp (-N) then
        Real.sqrt (α * u + Real.exp (-N)) *
          Real.cos (β * (Real.log (α * u + Real.exp (-N)) + N / 2))
      else 0
    let X := wiener1DProcess x₀
    let τ := firstExitTime unitIntervalDomain X
    ENNReal.ofReal (φ x₀ * Real.exp (ε₀ * (t : ℝ))) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) *
        ∫ s in exitInterval τ ω,
          ‖(unitDiff1D (X s ω))ᵀ.toEuclideanLin
            (regOptimalControl coord0Committor N (X s ω))‖ ^ 2))
        ∂(multiWienerMeasure (Fin 1)) := by
  intro α L₂ c ε₀ x₀ φ X τ
  let P := multiWienerMeasure (Fin 1)
  let ℱ := multiWienerFiltration (Fin 1)
  let L₁ := Real.exp (-N / 2 - Real.pi / (2 * β))
  let x₁ := (L₁ - Real.exp (-N)) / α
  let x₂ := (L₂ - Real.exp (-N)) / α
  obtain ⟨hx₁_pos, hx₁_lt, hx₂_gt, hx₂_lt1, hφx₀, hφx₁, hφx₂, hφ_Icc, hy_Icc⟩ :=
    eulerCauchy_eigenfunction_bounds hN hβ_pos hβ_gt
  have hc_lt1 : c < 1 := by
    have hsq : β ^ 2 < (Real.sqrt 3 / 2) ^ 2 := pow_lt_pow_left₀ hβ_lt hβ_pos.le two_ne_zero
    have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    dsimp [c]; linarith
  have hα_pos : 0 < α := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  let Z : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := fun r ω ↦ x₀ + multiWienerCoord 0 r ω
  have hZ0 : ∀ ω, Z 0 ω = x₀ := fun ω ↦ by simp [Z, multiWienerCoord_zero (κ := Fin 1) 0 ω]
  have hZ_cont : ∀ ω, Continuous fun r ↦ Z r ω :=
    fun ω ↦ continuous_const.add (continuous_multiWienerCoord 0 ω)
  have hZ_adp : Adapted ℱ Z := fun r ↦ measurable_const.add (adapted_multiWienerCoord 0 r)
  have hZ_ito : IsMultiLocalItoProcess Z (fun _ ↦ x₀) (fun _ _ ↦ 0) (fun _ _ _ ↦ 1) := by
    have h1 := (IsMultiLocalItoProcess.const (κ := Fin 1) (ξ := fun _ ↦ x₀)
      stronglyMeasurable_const).add (IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 1) 0)
    exact h1.congr_ae h1.isStronglyPredictable_X stronglyMeasurable_const
      (fun _ ↦ stronglyMeasurable_const) (Filter.Eventually.of_forall fun _ _ ↦ rfl)
      (.of_forall fun _ ↦ by simp)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
      (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by fin_cases k; simp)
  let τ_sub : MultiWienerSpace (Fin 1) → WithTop ℝ≥0 := hittingAfter Z (Ioo x₁ x₂)ᶜ 0
  have hτ_sub_st : IsStoppingTime ℱ τ_sub :=
    hZ_adp.isStoppingTime_hittingAfter_compl_of_isOpen hZ_cont isOpen_Ioo 0
  have hZ_Icc : ∀ r : ℝ≥0, ∀ ω, (r : WithTop ℝ≥0) ≤ τ_sub ω → Z r ω ∈ Icc x₁ x₂ :=
    fun r ω hr ↦ mem_Icc_of_le_hittingAfter_Ioo (hZ_cont ω)
      (by rw [hZ0]; exact ⟨hx₁_lt, hx₂_gt⟩) hr
  have hsingle0_cont : Continuous (fun u : ℝ ↦ EuclideanSpace.single (0 : Fin 1) u) := by
    have heq : (fun u : ℝ ↦ EuclideanSpace.single (0 : Fin 1) u) =
        (EuclideanSpace.equiv (Fin 1) ℝ).symm ∘ fun u : ℝ ↦ Pi.single (0 : Fin 1) u := by
      ext u i; fin_cases i; simp
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by
        fin_cases i
        have hfun : (fun u : ℝ ↦ Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 u 0) = id :=
          funext fun u ↦ by simp
        change Continuous (fun u : ℝ ↦ Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 u 0)
        rw [hfun]
        exact continuous_id)
  have hτ_sub_fin : ∀ᵐ ω ∂P, τ_sub ω ≠ ⊤ := by
    have h := (ae_stoppingTime_ne_top_and_integrable_toReal (isMultiLocalItoProcess_sq hZ_ito)
      hτ_sub_st (fun _ ↦ rfl) zero_lt_one zero_le_one
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun s ω ↦ by
        by_cases hle : (s : WithTop ℝ≥0) ≤ τ_sub ω
        · rw [stoppedProcess_eq_of_le hle, abs_of_nonneg (sq_nonneg _)]
          have hs := hZ_Icc s ω hle
          have h01 : Z s ω ∈ Icc 0 1 := ⟨le_trans hx₁_pos.le hs.1, le_trans hs.2 hx₂_lt1.le⟩
          nlinarith [h01.1, h01.2]
        · rw [stoppedProcess_eq_of_ge (le_of_not_ge hle), abs_of_nonneg (sq_nonneg _)]
          have hs := hZ_Icc (τ_sub ω).untopA ω (by
            cases htw : τ_sub ω with
            | top => exact absurd (htw ▸ le_top) hle
            | coe u => exact le_rfl)
          have h01 : Z (τ_sub ω).untopA ω ∈ Icc 0 1 :=
            ⟨le_trans hx₁_pos.le hs.1, le_trans hs.2 hx₂_lt1.le⟩
          nlinarith [h01.1, h01.2])).1
    exact h.mono fun ω hω htop ↦ by simp [htop] at hω
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
    have hX_cont : ∀ ω, Continuous fun r : ℝ≥0 ↦ X (r : ℝ) ω := fun ω ↦ by
      have heq : (fun r : ℝ≥0 ↦ X (r : ℝ) ω) =
          fun r : ℝ≥0 ↦ EuclideanSpace.single 0 (Z r ω) := by
        ext r i; simp [X, Z]
      rw [heq]; exact hsingle0_cont.comp (hZ_cont ω)
    have hX_adp : Adapted ℱ (fun (r : ℝ≥0) ω ↦ X (r : ℝ) ω) := by
      intro r
      have heq : (fun ω ↦ X (r : ℝ) ω) = fun ω ↦ EuclideanSpace.single 0 (Z r ω) := by
        ext ω i; simp [X, Z]
      dsimp only; rw [heq]; exact hsingle0_cont.measurable.comp (hZ_adp r)
    obtain ⟨hτW_st, _⟩ :=
      measurable_firstExitTime_of_adapted isOpen_unitIntervalDomain hX_adp hX_cont
    let τW := hittingAfter (fun (r : ℝ≥0) ω ↦ X (r : ℝ) ω) unitIntervalDomainᶜ 0
    have hX_Icc : ∀ r : ℝ≥0, ∀ ω, (r : WithTop ℝ≥0) ≤ τW ω → Z r ω ∈ Icc 0 1 := fun r ω hr ↦ by
      have hhit : hittingAfter (fun (u : ℝ≥0) ω' ↦ X (u : ℝ) ω') unitIntervalDomainᶜ 0 =
          hittingAfter Z (Ioo 0 1)ᶜ 0 := by
        funext ω'
        have hmem_iff : ∀ u : ℝ≥0, X (u : ℝ) ω' ∈ unitIntervalDomainᶜ ↔ Z u ω' ∈ (Ioo 0 1)ᶜ :=
          fun u ↦ by simp [X, Z]
        have h1 : (∃ j : ℝ≥0, 0 ≤ j ∧ X (j : ℝ) ω' ∈ unitIntervalDomainᶜ) ↔
            ∃ j : ℝ≥0, 0 ≤ j ∧ Z j ω' ∈ (Ioo 0 1)ᶜ :=
          exists_congr fun j ↦ and_congr_right fun _ ↦ hmem_iff j
        have h2 : {j : ℝ≥0 | 0 ≤ j ∧ X (j : ℝ) ω' ∈ unitIntervalDomainᶜ} =
            {j : ℝ≥0 | 0 ≤ j ∧ Z j ω' ∈ (Ioo 0 1)ᶜ} := by ext j; simp [hmem_iff]
        rw [hittingAfter_def, hittingAfter_def]
        dsimp only
        rw [h2]
        by_cases hex : ∃ j : ℝ≥0, 0 ≤ j ∧ Z j ω' ∈ (Ioo 0 1)ᶜ
        · rw [ite_eq_left (h1.mpr hex), ite_eq_left hex]
        · rw [ite_eq_right (mt h1.mp hex), ite_eq_right hex]
      dsimp only [τW] at hr; rw [hhit] at hr
      exact mem_Icc_of_le_hittingAfter_Ioo (hZ_cont ω)
        (by rw [hZ0]; exact ⟨hx₁_pos.trans hx₁_lt, hx₂_gt.trans hx₂_lt1⟩) hr
    exact (ae_stoppingTime_ne_top_and_integrable_toReal (isMultiLocalItoProcess_sq hZ_ito)
      hτW_st (firstExitTime_eq_hittingAfter_toENNReal X) zero_lt_one zero_le_one
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun s ω ↦ by
        by_cases hle : (s : WithTop ℝ≥0) ≤ τW ω
        · rw [stoppedProcess_eq_of_le hle, abs_of_nonneg (sq_nonneg _)]
          have hs := hX_Icc s ω hle
          nlinarith [hs.1, hs.2]
        · rw [stoppedProcess_eq_of_ge (le_of_not_ge hle), abs_of_nonneg (sq_nonneg _)]
          have hs := hX_Icc (τW ω).untopA ω (by
            cases htw : τW ω with
            | top => exact absurd (htw ▸ le_top) hle
            | coe u => exact le_rfl)
          nlinarith [hs.1, hs.2])).1
  let yfn : ℝ → ℝ := fun u ↦ α * u + Real.exp (-N)
  have hU_open : IsOpen {u : ℝ | 0 < yfn u} :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_id).add continuous_const)
  have hφ_eq_on : ∀ u ∈ {u : ℝ | 0 < yfn u},
      φ u = Real.sqrt (yfn u) * Real.cos (β * (Real.log (yfn u) + N / 2)) :=
    fun _ hu ↦ ite_eq_left (mem_ofPred_eq.mp hu)
  have hφ_meas : Measurable φ := by
    have hy_cont : Continuous yfn := (continuous_const.mul continuous_id).add continuous_const
    have htrig_meas : Measurable fun u : ℝ ↦
        Real.sqrt (yfn u) * Real.cos (β * (Real.log (yfn u) + N / 2)) :=
      hy_cont.sqrt.measurable.mul (Real.continuous_cos.measurable.comp
        (measurable_const.mul ((Real.measurable_log.comp hy_cont.measurable).add
          measurable_const)))
    exact Measurable.ite (measurableSet_lt measurable_const hy_cont.measurable)
      htrig_meas measurable_const
  have hφ_ito := hZ_ito.stoppedProcess_comp_contDiffOn hτ_sub_st hU_open
    eulerCauchy_eigenfunction_contDiffOn hφ_meas
    (Filter.Eventually.of_forall fun ω (s : ℝ≥0) hs ↦
      mem_ofPred_eq.mpr (hy_Icc _ (hZ_Icc s ω hs)).1)
  have hL₁_pos : 0 < L₁ := Real.exp_pos _
  let g_cap : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (α / max (yfn u) L₁) ^ 2
  have hg_cap_meas : Measurable g_cap := by
    have hy_cont : Continuous yfn := (continuous_const.mul continuous_id).add continuous_const
    exact (continuous_const.mul ((continuous_const.div (hy_cont.max continuous_const)
      fun u ↦ (lt_of_lt_of_le hL₁_pos (le_max_right _ _)).ne').pow 2)).measurable
  have hg_cap_bdd : ∀ u, |g_cap u| ≤ (1 / 2 : ℝ) * (α / L₁) ^ 2 := fun u ↦ by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hα_pos.le hL₁_pos (le_max_right _ _)) 2) (by norm_num)
  have hg_cap_eq_on : ∀ u ∈ Icc x₁ x₂,
      g_cap u = (1 / 2 : ℝ) *
        ((1 - Real.exp (-N)) / (u * (1 - Real.exp (-N)) + Real.exp (-N))) ^ 2 := by
    intro u hu
    have hy_ge_L₁ : L₁ ≤ yfn u := by
      have hy1 : yfn x₁ = L₁ := by dsimp [yfn, x₁]; field_simp [hα_pos.ne']; ring
      have hmono : yfn x₁ ≤ yfn u := by dsimp [yfn]; nlinarith [hu.1, hα_pos]
      linarith
    dsimp [g_cap]; rw [max_eq_left hy_ge_L₁]
    have hy_comm : yfn u = u * (1 - Real.exp (-N)) + Real.exp (-N) := by dsimp [yfn, α]; ring
    rw [hy_comm]
  let a_exp : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := fun r ω ↦
    if (r : WithTop ℝ≥0) ≤ τ_sub ω then g_cap (Z r ω) - ε₀ else 0
  have ha_exp_pred : IsStronglyPredictable ℱ a_exp := by
    have hg_pred : IsStronglyPredictable ℱ (fun r ω ↦ g_cap (Z r ω) - ε₀) := by
      change StronglyMeasurable[ℱ.predictable] _
      exact (hg_cap_meas.comp hZ_ito.isStronglyPredictable_X.measurable).stronglyMeasurable.sub
        stronglyMeasurable_const
    exact hg_pred.ite_le hτ_sub_st
  let C_rate : ℝ := (1 / 2 : ℝ) * (α / L₁) ^ 2 + ε₀
  have hC_rate_nn : 0 ≤ C_rate := by dsimp [C_rate]; positivity
  have ha_exp_bdd : ∀ r ω, |a_exp r ω| ≤ C_rate := fun r ω ↦ by
    change |if (r : WithTop ℝ≥0) ≤ τ_sub ω then g_cap (Z r ω) - ε₀ else 0| ≤ C_rate
    by_cases hle : (r : WithTop ℝ≥0) ≤ τ_sub ω
    · rw [ite_eq_left hle]
      exact le_trans (abs_sub _ _)
        (add_le_add (hg_cap_bdd _) (le_of_eq (abs_of_pos hε₀_pos)))
    · rw [ite_eq_right hle, abs_zero]; exact hC_rate_nn
  let A_stop : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := fun r ω ↦
    ∫ s in Ioc 0 r, a_exp s ω ∂nnvolume
  have hA_stop_ito : IsMultiLocalItoProcess A_stop (fun _ ↦ 0) a_exp (fun _ _ _ ↦ 0) :=
    IsMultiLocalItoProcess.of_isBoundedMultiItoProcess
      (isBoundedMultiItoProcess_integral_Ioc ha_exp_pred
        (fun _ ↦ ⟨C_rate, fun s _ ω ↦ ha_exp_bdd s ω⟩))
  let E : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := fun r ω ↦ Real.exp (A_stop r ω)
  have hE_ito : IsMultiLocalItoProcess E (fun _ ↦ 1) (fun r ω ↦ E r ω * a_exp r ω)
      (fun _ _ _ ↦ 0) := by
    have hcomp := hA_stop_ito.comp_contDiff Real.contDiff_exp
    have hd1 : deriv Real.exp = Real.exp := Real.deriv_exp
    refine hcomp.congr_ae hcomp.isStronglyPredictable_X
      (hcomp.isStronglyPredictable_X.mul ha_exp_pred) (fun _ ↦ stronglyMeasurable_const)
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp [E, hd1])
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
  let Y_φ : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ :=
    MeasureTheory.stoppedProcess (fun r ω ↦ φ (Z r ω)) τ_sub
  let M : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := fun r ω ↦ E r ω * Y_φ r ω
  let aM : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := fun r ω ↦
    Y_φ r ω * (E r ω * a_exp r ω) +
      E r ω * (if (r : WithTop ℝ≥0) ≤ τ_sub ω then
        deriv φ (Z r ω) * 0 + (1 / 2 : ℝ) * deriv (deriv φ) (Z r ω) * ∑ _ : Fin 1, (1 : ℝ) ^ 2
      else 0)
  have hM_ito_raw := isMultiLocalItoProcess_mul_of_zero_diff hE_ito hφ_ito
  have hM_ito : IsMultiLocalItoProcess M (fun _ ↦ φ x₀) aM
      (fun _ r ω ↦ E r ω * if (r : WithTop ℝ≥0) ≤ τ_sub ω then deriv φ (Z r ω) * 1 else 0) := by
    refine hM_ito_raw.congr_ae hM_ito_raw.isStronglyPredictable_X
      hM_ito_raw.isStronglyPredictable_drift
      (fun k ↦ (hM_ito_raw.locallyBrownianIntegrable_diff k).isStronglyPredictable)
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp [φ])
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
      (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
  let B_T : ℝ := Real.exp (C_rate * (t : ℝ))
  have hE_bdd_T : ∀ r ∈ Icc 0 t, ∀ ω, 0 ≤ E r ω ∧ E r ω ≤ B_T := by
    intro r hr ω
    refine ⟨Real.exp_nonneg _, Real.exp_le_exp.mpr ?_⟩
    have hbd := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Ioc 0 r)
      (C := C_rate) (by simp [nnvolume_Ioc]) (f := fun s ↦ a_exp s ω)
      (fun s _ ↦ by rw [Real.norm_eq_abs]; exact ha_exp_bdd s ω)
    rw [Real.norm_eq_abs, Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal] at hbd
    exact le_trans (le_abs_self _) (le_trans hbd (mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr hr.2) hC_rate_nn))
  have hY_φ_bdd : ∀ r ω, 0 ≤ Y_φ r ω ∧ Y_φ r ω ≤ 1 := fun r ω ↦ by
    dsimp [Y_φ]
    by_cases hle : (r : WithTop ℝ≥0) ≤ τ_sub ω
    · rw [stoppedProcess_eq_of_le hle]; exact hφ_Icc _ (hZ_Icc r ω hle)
    · rw [stoppedProcess_eq_of_ge (le_of_not_ge hle)]
      exact hφ_Icc _ (hZ_Icc (τ_sub ω).untopA ω (by
        cases htw : τ_sub ω with
        | top => exact absurd (htw ▸ le_top) hle
        | coe u => exact le_rfl))
  have hM_bdd_T : ∀ r ∈ Icc 0 t, ∀ ω, |M r ω| ≤ B_T := fun r hr ω ↦ by
    obtain ⟨hE0, hEB⟩ := hE_bdd_T r hr ω
    obtain ⟨hY0, hY1⟩ := hY_φ_bdd r ω
    rw [abs_of_nonneg (mul_nonneg hE0 hY0)]
    exact le_trans (mul_le_mul hEB hY1 hY0 (Real.exp_nonneg _)) (le_of_eq (mul_one _))
  have h2nd_formula : ∀ {u : ℝ}, u ∈ Icc x₁ x₂ →
      deriv (deriv φ) u = -(c * (α / yfn u) ^ 2) * φ u := by
    intro u hu
    have hu_dom : 0 < yfn u := (hy_Icc u hu).1
    have hderiv_ev : deriv φ =ᶠ[𝓝 u]
        fun w ↦ deriv (fun z ↦ Real.sqrt (yfn z) *
          Real.cos (β * (Real.log (yfn z) + N / 2))) w := by
      filter_upwards [hU_open.mem_nhds hu_dom] with w hw
      exact Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hw)
        fun z hz ↦ hφ_eq_on z hz)
    rw [Filter.EventuallyEq.deriv_eq hderiv_ev]
    have hd := (eulerCauchy_eigenfunction_derivs (β := β) hα_pos hu_dom).2
    have hφ_at : Real.sqrt (yfn u) *
        Real.cos (β * (Real.log (yfn u) + N / 2)) = φ u :=
      (hφ_eq_on u hu_dom).symm
    dsimp only at hd; rw [hφ_at] at hd; exact hd
  have haM_nonneg : ∀ r ∈ Ioc 0 t, ∀ ω, 0 ≤ aM r ω := by
    intro r hr ω
    obtain ⟨hE0, _⟩ := hE_bdd_T r ⟨hr.1.le, hr.2⟩ ω
    change 0 ≤ Y_φ r ω * (E r ω * (if (r : WithTop ℝ≥0) ≤ τ_sub ω then g_cap (Z r ω) - ε₀ else 0)) +
      E r ω * (if (r : WithTop ℝ≥0) ≤ τ_sub ω then
        deriv φ (Z r ω) * 0 + (1 / 2 : ℝ) * deriv (deriv φ) (Z r ω) * ∑ _ : Fin 1, (1 : ℝ) ^ 2
      else 0)
    by_cases hle : (r : WithTop ℝ≥0) ≤ τ_sub ω
    · rw [ite_eq_left hle, ite_eq_left hle]
      have hZ_mem : Z r ω ∈ Icc x₁ x₂ := hZ_Icc r ω hle
      have hY_eq : Y_φ r ω = φ (Z r ω) := stoppedProcess_eq_of_le hle
      rw [hY_eq, h2nd_formula hZ_mem]
      obtain ⟨hφ0, _⟩ := hφ_Icc _ hZ_mem
      have hy_ge_L₁ : L₁ ≤ yfn (Z r ω) := by
        have hy1 : yfn x₁ = L₁ := by dsimp [yfn, x₁]; field_simp [hα_pos.ne']; ring
        have hmono : yfn x₁ ≤ yfn (Z r ω) := by dsimp [yfn]; nlinarith [hZ_mem.1, hα_pos]
        linarith
      have hg_eq : g_cap (Z r ω) = (1 / 2 : ℝ) * (α / yfn (Z r ω)) ^ 2 := by
        dsimp [g_cap]; rw [max_eq_left hy_ge_L₁]
      have hsq_ge : (α / L₂) ^ 2 ≤ (α / yfn (Z r ω)) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left hα_pos.le (hy_Icc _ hZ_mem).1 (hy_Icc _ hZ_mem).2) 2
      have h1mc : 0 ≤ (1 - c) / 2 := by linarith
      calc 0 ≤ E r ω * φ (Z r ω) *
            ((1 - c) / 2 * ((α / yfn (Z r ω)) ^ 2 - (α / L₂) ^ 2)) :=
          mul_nonneg (mul_nonneg hE0 hφ0) (mul_nonneg h1mc (sub_nonneg.mpr hsq_ge))
        _ = φ (Z r ω) * (E r ω * (g_cap (Z r ω) - ε₀)) +
              E r ω * (deriv φ (Z r ω) * 0 +
                (1 / 2 : ℝ) * (-(c * (α / yfn (Z r ω)) ^ 2) * φ (Z r ω)) *
                  ∑ _ : Fin 1, (1 : ℝ) ^ 2) := by
          rw [hg_eq, Fin.sum_univ_one]; dsimp [ε₀]; ring
    · rw [ite_eq_right hle, ite_eq_right hle]; simp
  have haM_int : Integrable (fun ω ↦ ∫ s in Ioc 0 t, |aM s ω| ∂nnvolume) P := by
    have hnormM_pred : IsStronglyPredictable ℱ (fun s ω ↦ |aM s ω|) :=
      hM_ito.isStronglyPredictable_drift.norm
    have hm : AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 t, |aM s ω| ∂nnvolume) P :=
      (((isStronglyPredictable_integral_Ioc hnormM_pred).stronglyAdapted
        t).mono (ℱ.le t)).aestronglyMeasurable
    let C_M : ℝ := B_T * (C_rate + (1 / 2 : ℝ) * (c * (α / L₁) ^ 2))
    refine Integrable.of_bound hm (C_M * (t : ℝ)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hbd := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Ioc 0 t)
      (C := C_M) (by simp [nnvolume_Ioc]) (f := fun s ↦ |aM s ω|) fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        obtain ⟨hE0, hEB⟩ := hE_bdd_T s ⟨hs.1.le, hs.2⟩ ω
        obtain ⟨hY0, hY1⟩ := hY_φ_bdd s ω
        have hc_pos : 0 < c := by dsimp [c]; positivity
        have hB_T_nn : 0 ≤ B_T := Real.exp_nonneg _
        change |Y_φ s ω * (E s ω * a_exp s ω) +
          E s ω * (if (s : WithTop ℝ≥0) ≤ τ_sub ω then
            deriv φ (Z s ω) * 0 + (1 / 2 : ℝ) * deriv (deriv φ) (Z s ω) * ∑ _ : Fin 1, (1 : ℝ) ^ 2
          else 0)| ≤ C_M
        by_cases hle : (s : WithTop ℝ≥0) ≤ τ_sub ω
        · rw [ite_eq_left hle]
          have hZ_mem : Z s ω ∈ Icc x₁ x₂ := hZ_Icc s ω hle
          rw [h2nd_formula hZ_mem]
          have hy_pos : 0 < yfn (Z s ω) := (hy_Icc _ hZ_mem).1
          have hy_ge_L₁ : L₁ ≤ yfn (Z s ω) := by
            have hy1 : yfn x₁ = L₁ := by dsimp [yfn, x₁]; field_simp [hα_pos.ne']; ring
            have hmono : yfn x₁ ≤ yfn (Z s ω) := by dsimp [yfn]; nlinarith [hZ_mem.1, hα_pos]
            linarith
          have hsq_le : (α / yfn (Z s ω)) ^ 2 ≤ (α / L₁) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hα_pos.le hy_pos.le)
              (div_le_div_of_nonneg_left hα_pos.le hL₁_pos hy_ge_L₁) 2
          obtain ⟨hφ0, hφ1⟩ := hφ_Icc _ hZ_mem
          have hterm1 : |Y_φ s ω * (E s ω * a_exp s ω)| ≤ B_T * C_rate := by
            rw [abs_mul, abs_mul, abs_of_nonneg hY0, abs_of_nonneg hE0]
            have hEC : E s ω * |a_exp s ω| ≤ B_T * C_rate :=
              mul_le_mul hEB (ha_exp_bdd s ω) (abs_nonneg _) hB_T_nn
            exact le_trans (mul_le_mul_of_nonneg_left hEC hY0)
              (le_trans (mul_le_mul_of_nonneg_right hY1 (mul_nonneg hB_T_nn hC_rate_nn))
                (le_of_eq (one_mul _)))
          have hterm2 : |E s ω * (deriv φ (Z s ω) * 0 +
              (1 / 2 : ℝ) * (-(c * (α / yfn (Z s ω)) ^ 2) * φ (Z s ω)) *
                ∑ _ : Fin 1, (1 : ℝ) ^ 2)| ≤
              B_T * ((1 / 2 : ℝ) * (c * (α / L₁) ^ 2)) := by
            rw [abs_mul, abs_of_nonneg hE0]
            refine mul_le_mul hEB ?_ (abs_nonneg _) hB_T_nn
            have heq_inner : deriv φ (Z s ω) * 0 +
                (1 / 2 : ℝ) * (-(c * (α / yfn (Z s ω)) ^ 2) * φ (Z s ω)) *
                  ∑ _ : Fin 1, (1 : ℝ) ^ 2 =
                -((1 / 2 : ℝ) * (c * (α / yfn (Z s ω)) ^ 2) * φ (Z s ω)) := by
              rw [Fin.sum_univ_one]; ring
            rw [heq_inner, abs_neg, abs_of_nonneg (by positivity)]
            exact le_trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le hc_pos.le)
                (by norm_num)) hφ0)
              (le_trans (mul_le_mul_of_nonneg_left hφ1 (by positivity)) (le_of_eq (mul_one _)))
          calc |Y_φ s ω * (E s ω * a_exp s ω) + E s ω * (deriv φ (Z s ω) * 0 +
                  (1 / 2 : ℝ) * (-(c * (α / yfn (Z s ω)) ^ 2) * φ (Z s ω)) *
                    ∑ _ : Fin 1, (1 : ℝ) ^ 2)|
              ≤ |Y_φ s ω * (E s ω * a_exp s ω)| +
                  |E s ω * (deriv φ (Z s ω) * 0 +
                    (1 / 2 : ℝ) * (-(c * (α / yfn (Z s ω)) ^ 2) * φ (Z s ω)) *
                      ∑ _ : Fin 1, (1 : ℝ) ^ 2)| :=
                abs_add_le _ _
            _ ≤ B_T * C_rate + B_T * ((1 / 2 : ℝ) * (c * (α / L₁) ^ 2)) :=
                add_le_add hterm1 hterm2
            _ = C_M := by dsimp [C_M]; ring
        · rw [ite_eq_right hle, mul_zero, add_zero]
          have ha0 : a_exp s ω = 0 := ite_eq_right hle
          rw [ha0, mul_zero, mul_zero, abs_zero]
          dsimp [C_M]; positivity
    rwa [Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal] at hbd
  have heq_exp := hM_ito.expectation_eq_of_bdd t
    (Filter.Eventually.of_forall fun ω r hr ↦ hM_bdd_T r ⟨bot_le, hr⟩ ω) haM_int
  have hM0_ae : (fun _ : MultiWienerSpace (Fin 1) ↦ φ x₀) =ᵐ[P] fun ω ↦ M 0 ω :=
    hM_ito.zero_ae_eq.mono fun ω hω ↦ hω.symm
  have hM0_int : ∫ ω, M 0 ω ∂P = φ x₀ := by
    rw [← integral_congr_ae hM0_ae, integral_const, probReal_univ, one_smul]
  have hdrift_int_nn : 0 ≤ ∫ ω, (∫ s in Ioc 0 t, aM s ω ∂nnvolume) ∂P :=
    integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Ioc fun s hs ↦ haM_nonneg s hs ω
  have hφx₀_le_MT : φ x₀ ≤ ∫ ω, M t ω ∂P := by
    change ∫ ω, M t ω ∂P = (∫ _ω, φ x₀ ∂P) + ∫ ω, (∫ s in Ioc 0 t, aM s ω ∂nnvolume) ∂P
      at heq_exp
    rw [integral_const, probReal_univ, one_smul] at heq_exp
    linarith
  have hMT_le : ∀ᵐ ω ∂P,
      M t ω ≤ Real.exp ((1 / 2 : ℝ) *
        ∫ s in exitInterval τ ω,
          ‖(unitDiff1D (X s ω))ᵀ.toEuclideanLin
            (regOptimalControl coord0Committor N (X s ω))‖ ^ 2) * Real.exp (-ε₀ * (t : ℝ)) := by
    refine (hτ_sub_fin.and hτ_fin).mono fun ω ⟨hsub_fin, hτ_ω_fin⟩ ↦ ?_
    have hZ_eq_X : ∀ s : ℝ, (X s ω) 0 = Z (Real.toNNReal s) ω := fun s ↦ by
      simp [X, Z]
    have hrhs_nn : 0 ≤ Real.exp ((1 / 2 : ℝ) *
        ∫ s in exitInterval τ ω,
          ‖(unitDiff1D (X s ω))ᵀ.toEuclideanLin
            (regOptimalControl coord0Committor N (X s ω))‖ ^ 2) * Real.exp (-ε₀ * (t : ℝ)) :=
      mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    by_cases hT_le : (t : WithTop ℝ≥0) ≤ τ_sub ω
    · have hMT_le_ET : M t ω ≤ E t ω :=
        le_trans (mul_le_mul_of_nonneg_left (hY_φ_bdd t ω).2 (Real.exp_nonneg _))
          (le_of_eq (mul_one _))
      refine le_trans hMT_le_ET ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hX_cont_r : Continuous fun s : ℝ ↦ X s ω := by
        refine continuous_real_of_nnreal (fun s hs ↦ ?_) ?_
        · simp [X, Real.toNNReal_of_nonpos hs.le]
        · have heq : (fun r : ℝ≥0 ↦ X (r : ℝ) ω) =
              fun r : ℝ≥0 ↦ EuclideanSpace.single 0 (Z r ω) := by
            ext r i; simp [X, Z]
          rw [heq]; exact hsingle0_cont.comp (hZ_cont ω)
      have hrate_cont : Continuous fun s : ℝ ↦
          (1 / 2 : ℝ) * ((1 - Real.exp (-N)) /
            (max ((X s ω) 0) 0 * (1 - Real.exp (-N)) + Real.exp (-N))) ^ 2 := by
        have hc0 : Continuous fun s : ℝ ↦ (X s ω) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp hX_cont_r
        refine continuous_const.mul ((continuous_const.div
          (((hc0.max continuous_const).mul continuous_const).add continuous_const)
          fun s ↦ ?_).pow 2)
        have h1 : 0 ≤ max ((X s ω) 0) 0 * (1 - Real.exp (-N)) :=
          mul_nonneg (le_max_right _ _) hα_pos.le
        dsimp only [Pi.add_apply, Pi.mul_apply]
        linarith [Real.exp_pos (-N)]
      have hA_eq : A_stop t ω =
          (∫ s in (0 : ℝ)..(t : ℝ),
            (1 / 2 : ℝ) * ((1 - Real.exp (-N)) /
              (max ((X s ω) 0) 0 * (1 - Real.exp (-N)) + Real.exp (-N))) ^ 2) - ε₀ * (t : ℝ) := by
        dsimp [A_stop]
        have hcongr : ∫ s in Ioc 0 t, a_exp s ω ∂nnvolume =
            ∫ s in Ioc 0 t,
              ((1 / 2 : ℝ) * ((1 - Real.exp (-N)) /
                (max ((X (s : ℝ) ω) 0) 0 * (1 - Real.exp (-N)) + Real.exp (-N))) ^ 2 - ε₀)
                ∂nnvolume := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hs_le : (s : WithTop ℝ≥0) ≤ τ_sub ω :=
            le_trans (WithTop.coe_le_coe.mpr hs.2) hT_le
          have hs_Icc : Z s ω ∈ Icc x₁ x₂ := hZ_Icc s ω hs_le
          change (if (s : WithTop ℝ≥0) ≤ τ_sub ω then g_cap (Z s ω) - ε₀ else 0) = _
          rw [ite_eq_left hs_le, hg_cap_eq_on _ hs_Icc]
          have hX_s0 : (X (s : ℝ) ω) 0 = Z s ω := by simpa using hZ_eq_X (s : ℝ)
          have hX_nn : 0 ≤ (X (s : ℝ) ω) 0 := by
            rw [hX_s0]; exact le_trans hx₁_pos.le hs_Icc.1
          rw [max_eq_left hX_nn, hX_s0]
        rw [hcongr,
          setIntegral_Ioc_nnvolume_eq_intervalIntegral (zero_le : (0 : ℝ≥0) ≤ t)
            (fun s : ℝ ↦ (1 / 2 : ℝ) * ((1 - Real.exp (-N)) /
              (max ((X s ω) 0) 0 * (1 - Real.exp (-N)) + Real.exp (-N))) ^ 2 - ε₀),
          NNReal.coe_zero,
          intervalIntegral.integral_sub (hrate_cont.intervalIntegrable 0 (t : ℝ))
            intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          mul_comm]
      rw [hA_eq]
      suffices hmono_int :
          (∫ s in (0 : ℝ)..(t : ℝ),
            (1 / 2 : ℝ) * ((1 - Real.exp (-N)) /
              (max ((X s ω) 0) 0 * (1 - Real.exp (-N)) + Real.exp (-N))) ^ 2) ≤
          (1 / 2 : ℝ) * ∫ s in exitInterval τ ω,
            ‖(unitDiff1D (X s ω))ᵀ.toEuclideanLin
              (regOptimalControl coord0Committor N (X s ω))‖ ^ 2 by linarith
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hτ_ω_fin
      have hv_eq : τ ω = (v : ℝ≥0∞) := hv
      have hexit_eq : exitInterval τ ω = Ico (0 : ℝ) (v : ℝ) := by
        ext s
        rw [mem_exitInterval_iff, hv_eq, mem_Ico]
        rcases le_or_gt 0 s with hs0 | hs0
        · rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0]
        · simp [hs0.not_ge]
      have ht_le_v : (t : ℝ) ≤ (v : ℝ) := by
        have h_all : ∀ s : ℝ, 0 ≤ s → s ≤ (t : ℝ) → X s ω ∈ unitIntervalDomain := by
          intro s hs0 hst
          let rs := Real.toNNReal s
          have hrs_le : (rs : WithTop ℝ≥0) ≤ τ_sub ω :=
            le_trans (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hst)) hT_le
          have hs_Icc := hZ_Icc rs ω hrs_le
          rw [mem_unitIntervalDomain_iff, hZ_eq_X s]
          exact ⟨lt_of_lt_of_le hx₁_pos hs_Icc.1, lt_of_le_of_lt hs_Icc.2 hx₂_lt1⟩
        by_contra hlt
        push Not at hlt
        have hv_lt_t : (v : ℝ) ≤ (t : ℝ) := hlt.le
        have hv_notMem : X (v : ℝ) ω ∉ unitIntervalDomain := by
          have hex := mem_frontier_of_firstExitTime_ne_top isOpen_unitIntervalDomain hX_cont_r
            (by
              rw [mem_unitIntervalDomain_iff, hZ_eq_X 0, Real.toNNReal_zero, hZ0]
              exact ⟨hx₁_pos.trans hx₁_lt, hx₂_gt.trans hx₂_lt1⟩) hτ_ω_fin
          have htoReal : (τ ω).toReal = (v : ℝ) := by rw [hv_eq, ENNReal.coe_toReal]
          rw [htoReal] at hex
          have hnot := hex.2
          rwa [isOpen_unitIntervalDomain.interior_eq] at hnot
        exact hv_notMem (h_all (v : ℝ) v.coe_nonneg hv_lt_t)
      rw [hexit_eq, ← integral_const_mul, intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
        integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
      calc ∫ s in Ioc (0 : ℝ) (t : ℝ),
            (1 / 2 : ℝ) * ((1 - Real.exp (-N)) /
              (max ((X s ω) 0) 0 * (1 - Real.exp (-N)) + Real.exp (-N))) ^ 2
          ≤ ∫ s in Ioc (0 : ℝ) (v : ℝ),
              (1 / 2 : ℝ) * ((1 - Real.exp (-N)) /
                (max ((X s ω) 0) 0 * (1 - Real.exp (-N)) + Real.exp (-N))) ^ 2 :=
            setIntegral_mono_set (hrate_cont.integrableOn_Ioc)
              (Filter.Eventually.of_forall fun _ ↦ by positivity)
              (Filter.Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans ht_le_v⟩)
        _ = ∫ s in Ioc (0 : ℝ) (v : ℝ),
              (1 / 2 : ℝ) * ‖(unitDiff1D (X s ω))ᵀ.toEuclideanLin
                (regOptimalControl coord0Committor N (X s ω))‖ ^ 2 := by
            rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
            have hs_exit : s ∈ exitInterval τ ω := by rw [hexit_eq]; exact ⟨hs.1.le, hs.2⟩
            have hs_exit' := (mem_exitInterval_iff _ _ _).mp hs_exit
            have hmemD : X s ω ∈ unitIntervalDomain :=
              mem_of_lt_firstExitTime hs_exit'.1 hs_exit'.2
            have hnn : 0 ≤ (X s ω) 0 := (mem_unitIntervalDomain_iff _).mp hmemD |>.1.le
            rw [max_eq_left hnn, unitDiff1D_apply, norm_sq_regOptimalControl_coord0 hN.le _ hnn]
    · push Not at hT_le
      have hY_zero : Y_φ t ω = 0 := by
        dsimp [Y_φ]
        rw [stoppedProcess_eq_of_ge hT_le.le]
        obtain ⟨u, hu_eq, hu_mem⟩ :=
          (isOpen_Ioo (a := x₁) (b := x₂)).isClosed_compl.exists_hittingAfter_eq (hZ_cont ω)
            hsub_fin
        have hu_untop : (τ_sub ω).untopA = u := by
          change (hittingAfter Z (Ioo x₁ x₂)ᶜ 0 ω).untopA = u
          rw [hu_eq]; rfl
        rw [hu_untop]
        have hu_Icc : Z u ω ∈ Icc x₁ x₂ := hZ_Icc u ω (by rw [← hu_eq])
        have hu_not := hu_mem.2
        rw [mem_compl_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hu_not
        rcases hu_not with hle1 | hge2
        · have : Z u ω = x₁ := le_antisymm hle1 hu_Icc.1
          rwa [this]
        · have : Z u ω = x₂ := le_antisymm hu_Icc.2 hge2
          rwa [this]
      have hM_zero : M t ω = 0 := by dsimp [M]; rw [hY_zero, mul_zero]
      rwa [hM_zero]
  have hM_int : Integrable (fun ω ↦ M t ω) P :=
    Integrable.of_bound
      ((hM_ito.isStronglyPredictable_X.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable B_T
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using hM_bdd_T t ⟨(zero_le : (0 : ℝ≥0) ≤ t), le_rfl⟩ ω)
  have hlow_real : φ x₀ * Real.exp (ε₀ * (t : ℝ)) ≤
      ∫ ω, Real.exp (ε₀ * (t : ℝ)) * M t ω ∂P := by
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hφx₀_le_MT (Real.exp_nonneg _)
  calc ENNReal.ofReal (φ x₀ * Real.exp (ε₀ * (t : ℝ)))
      ≤ ENNReal.ofReal (∫ ω, Real.exp (ε₀ * (t : ℝ)) * M t ω ∂P) :=
        ENNReal.ofReal_le_ofReal hlow_real
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (ε₀ * (t : ℝ)) * M t ω) ∂P :=
        ofReal_integral_eq_lintegral_ofReal (hM_int.const_mul _)
          (Filter.Eventually.of_forall fun ω ↦
            mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hY_φ_bdd t ω).1))
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) *
          ∫ s in exitInterval τ ω,
            ‖(unitDiff1D (X s ω))ᵀ.toEuclideanLin
              (regOptimalControl coord0Committor N (X s ω))‖ ^ 2)) ∂P := by
        refine lintegral_mono_ae (hMT_le.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_)
        calc Real.exp (ε₀ * (t : ℝ)) * M t ω
            ≤ Real.exp (ε₀ * (t : ℝ)) *
                (Real.exp ((1 / 2 : ℝ) *
                  ∫ s in exitInterval τ ω,
                    ‖(unitDiff1D (X s ω))ᵀ.toEuclideanLin
                      (regOptimalControl coord0Committor N (X s ω))‖ ^ 2) *
                  Real.exp (-ε₀ * (t : ℝ))) :=
              mul_le_mul_of_nonneg_left hω (Real.exp_nonneg _)
          _ = Real.exp ((1 / 2 : ℝ) *
                ∫ s in exitInterval τ ω,
                  ‖(unitDiff1D (X s ω))ᵀ.toEuclideanLin
                    (regOptimalControl coord0Committor N (X s ω))‖ ^ 2) := by
              rw [mul_left_comm, ← Real.exp_add]
              ring_nf
              rw [Real.exp_zero, mul_one]

/-- **Erratum #2 (`main_arXiv.tex:699, 2048-2063`, App. C Step 5 / Eq. `adm`)**:
For every regularization parameter `N > 2π / √3`, starting 1D standard Brownian motion
`wiener1DProcess (geomMidpoint1D N)` inside `unitIntervalDomain = (0, 1)` at the geometric midpoint
where `q_N⁺(x₀) = e^{-N/2}`, the stopped-time Novikov expectation of the regularized optimal
control `regOptimalControl coord0Committor N` equals `⊤`. -/
theorem erratum_step5_novikov_blowup {N : ℝ} (hN : 2 * Real.pi / Real.sqrt 3 < N) :
    let x₀ := geomMidpoint1D N
    let X := wiener1DProcess x₀
    let τ := firstExitTime unitIntervalDomain X
    0 < x₀ ∧ x₀ < 1 ∧
      regCommittor coord0Committor N (EuclideanSpace.single 0 x₀) = Real.exp (-N / 2) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) *
        ∫ s in exitInterval τ ω,
          ‖(unitDiff1D (X s ω))ᵀ.toEuclideanLin
            (regOptimalControl coord0Committor N (X s ω))‖ ^ 2))
        ∂(multiWienerMeasure (Fin 1)) = ⊤ := by
  intro x₀ X τ
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hN_pos : 0 < N := lt_trans (div_pos (mul_pos two_pos Real.pi_pos) hsqrt3_pos) hN
  obtain ⟨hx₀_pos, hx₀_lt1, hreg_mid⟩ := geomMidpoint1D_mem_Ioo_and_regCommittor hN_pos
  refine ⟨hx₀_pos, hx₀_lt1, hreg_mid, ?_⟩
  have hpiN_lt : Real.pi / N < Real.sqrt 3 / 2 := by
    rw [div_lt_div_iff₀ hN_pos two_pos]
    have h1 := (div_lt_iff₀ hsqrt3_pos).mp hN
    linarith
  let β : ℝ := (Real.pi / N + Real.sqrt 3 / 2) / 2
  have hβ_gt : Real.pi / N < β := by dsimp [β]; linarith
  have hβ_lt : β < Real.sqrt 3 / 2 := by dsimp [β]; linarith
  have hβ_pos : 0 < β := lt_trans (div_pos Real.pi_pos hN_pos) hβ_gt
  let α : ℝ := 1 - Real.exp (-N)
  let L₂ : ℝ := Real.exp (-N / 2 + Real.pi / (2 * β))
  let c : ℝ := 1 / 4 + β ^ 2
  let ε₀ : ℝ := (1 - c) / 2 * (α / L₂) ^ 2
  let φ : ℝ → ℝ := fun u ↦
    if 0 < α * u + Real.exp (-N) then
      Real.sqrt (α * u + Real.exp (-N)) *
        Real.cos (β * (Real.log (α * u + Real.exp (-N)) + N / 2))
    else 0
  have hα_pos : 0 < α := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hc_lt1 : c < 1 := by
    have hsq : β ^ 2 < (Real.sqrt 3 / 2) ^ 2 := pow_lt_pow_left₀ hβ_lt hβ_pos.le two_ne_zero
    have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    dsimp [c]; linarith
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  obtain ⟨_, _, _, _, hφx₀, _, _, _, _⟩ :=
    eulerCauchy_eigenfunction_bounds hN_pos hβ_pos hβ_gt
  refine eq_top_iff.mpr (le_of_forall_lt fun C hC ↦ ?_)
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (φ x₀ * Real.exp (ε₀ * (n : ℝ))))
      atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp
      ((Real.tendsto_exp_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hε₀_pos)).const_mul_atTop hφx₀)
  obtain ⟨n, hn⟩ := (hlim.eventually (Ioi_mem_nhds hC)).exists
  have hlb := novikov_subinterval_lower_bound hN_pos hβ_pos hβ_gt hβ_lt (n : ℝ≥0)
  dsimp only [x₀, X, τ, φ, ε₀, c, L₂, α] at hlb ⊢
  exact lt_of_lt_of_le hn hlb

/-- Sharp specialization of `erratum_step5_novikov_blowup` at the concrete integer threshold
`N = 4 > 2π / √3`: the stopped-time Novikov integrand fails to be `P`-integrable and has `ℝ≥0∞`
expectation `⊤`. -/
theorem erratum_step5_novikov_not_integrable :
    let x₀ := geomMidpoint1D 4
    let X := wiener1DProcess x₀
    let τ := firstExitTime unitIntervalDomain X
    (2 * Real.pi / Real.sqrt 3 < (4 : ℝ)) ∧
      ¬ Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) *
        ∫ s in exitInterval τ ω,
          ‖(unitDiff1D (X s ω))ᵀ.toEuclideanLin
            (regOptimalControl coord0Committor 4 (X s ω))‖ ^ 2))
        (multiWienerMeasure (Fin 1)) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) *
        ∫ s in exitInterval τ ω,
          ‖(unitDiff1D (X s ω))ᵀ.toEuclideanLin
            (regOptimalControl coord0Committor 4 (X s ω))‖ ^ 2))
        ∂(multiWienerMeasure (Fin 1)) = ⊤ := by
  intro x₀ X τ
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsqrt3 : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : 2 * Real.pi / Real.sqrt 3 < (4 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨_, _, _, htop⟩ := erratum_step5_novikov_blowup h4
  refine ⟨h4, fun hInt ↦ ?_, htop⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
  rw [htop] at heq
  exact ENNReal.ofReal_ne_top heq

end NovikovCounterexample

end Papers.arxiv_2305_17112

end
end
