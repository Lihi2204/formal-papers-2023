module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Zhouhao Yang, Yezhen Wang,
   George E. Karniadakis, Kenji Kawaguchi, "Bias-Variance Trade-Off in Physics-Informed Neural
   Networks with Randomized Smoothing for High-Dimensional PDEs", arXiv:2311.15283,
   https://arxiv.org/abs/2311.15283, DOI: https://doi.org/10.1137/23m1621356. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15283.FokkerPlanckHJB

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Viscous Burgers, Allen-Cahn, and Sine-Gordon High-Dimensional PDE Benchmarks

Formalization of Subsections 5.3 (*Viscous Burgers' PDE*) and 5.4 (*Allen-Cahn and Sine-Gordon
PDEs with Anisotropic Solution*) of Zheyuan Hu, Zhouhao Yang, Yezhen Wang, George Em Karniadakis,
and Kenji Kawaguchi, *Bias-Variance Trade-Off in Physics-Informed Neural Networks with Randomized
Smoothing for High-Dimensional PDEs*, `arXiv:2311.15283`
(`main.tex`, lines 504–618), verified under standard Lean axioms.

## Main declarations

- **Section 5.3 (Viscous Burgers)**: `burgersResidual`, `burgersExact`, `burgersExact_pos`,
  `burgersExact_lt_one`, `burgersExact_zero`, `hardInitialAnsatz_burgers_zero`,
  `burgersResidual_burgersExact`, `burgersResidual_burgersExact_half`.
- **Section 5.4 (Unit-ball Allen-Cahn & Sine-Gordon)**: `anisotropicBallExact`, `hardBallAnsatz`,
  `allenCahnOp`, `sineGordonOp`, `pinnLoss_allenCahn_anisotropicBallExact_eq_zero`,
  `isMinOn_pinnLoss_allenCahn_anisotropicBallExact`,
  `pinnLoss_sineGordon_anisotropicBallExact_eq_zero`,
  `isMinOn_pinnLoss_sineGordon_anisotropicBallExact`,
  `exists_hardBallAnsatz_allenCahn_pinnLoss_pos`,
  `exists_hardBallAnsatz_sineGordon_pinnLoss_pos`.

## Source correspondence

- `main.tex`: Subsections 5.3 (lines 504–552) and 5.4
  (lines 553–618).
-/

public section

open InnerProductSpace MeasureTheory ProbabilityTheory Laplacian NeuralNetwork
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2311_15283

/-! ### Section 5.3: High-Dimensional Viscous Burgers' Equation -/

section ViscousBurgers

variable {d : ℕ}

/-- Pointwise PDE residual `∂_t u + u * (∑_i ∂_{x_i} u) - ν * Δ_x u` for the `d`-dimensional
viscous Burgers' equation with viscosity `ν`. -/
noncomputable def burgersResidual (ν : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (u x) t + u x t * vecSum (gradient (fun y ↦ u y t) x) - ν * (Δ fun y ↦ u y t) x

/-- Definitional unfolding of `burgersResidual`. -/
theorem burgersResidual_def (ν : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    burgersResidual ν u = fun x t ↦ deriv (u x) t +
      u x t * vecSum (gradient (fun y ↦ u y t) x) - ν * (Δ fun y ↦ u y t) x := by rfl

@[simp]
theorem burgersResidual_apply (ν : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    burgersResidual ν u x t = deriv (u x) t +
      u x t * vecSum (gradient (fun y ↦ u y t) x) - ν * (Δ fun y ↦ u y t) x := by rfl

/-- Exact logistic traveling-wave solution
`u(x, t) = (1 + exp(((∑_i x_i) - d * t / 2) / (2 * ν)))⁻¹` to viscous Burgers' equation. -/
noncomputable def burgersExact (d : ℕ) (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (1 + Real.exp ((vecSum x - (d : ℝ) * t / 2) / (2 * ν)))⁻¹

/-- Definitional unfolding of `burgersExact`. -/
theorem burgersExact_def (d : ℕ) (ν : ℝ) : burgersExact d ν = fun x t ↦
    (1 + Real.exp ((vecSum x - (d : ℝ) * t / 2) / (2 * ν)))⁻¹ := by rfl

@[simp]
theorem burgersExact_apply (d : ℕ) (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    burgersExact d ν x t = (1 + Real.exp ((vecSum x - (d : ℝ) * t / 2) / (2 * ν)))⁻¹ := by rfl

/-- Strict positivity `0 < burgersExact d ν x t` everywhere. -/
theorem burgersExact_pos (d : ℕ) (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 < burgersExact d ν x t := by rw [burgersExact_apply]; positivity

/-- Strict upper bound `burgersExact d ν x t < 1` everywhere. -/
theorem burgersExact_lt_one (d : ℕ) (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    burgersExact d ν x t < 1 := by
  rw [burgersExact_apply]
  have hexp : 0 < Real.exp ((vecSum x - (d : ℝ) * t / 2) / (2 * ν)) := Real.exp_pos _
  exact inv_lt_one_of_one_lt₀ (by linarith)

private noncomputable def logisticInv (z : ℝ) : ℝ := (1 + Real.exp z)⁻¹

private lemma contDiff_logisticInv {k : WithTop ℕ∞} : ContDiff ℝ k logisticInv :=
  (contDiff_const.add Real.contDiff_exp).inv fun z ↦ by positivity

private lemma hasDerivAt_logisticInv (z : ℝ) :
    HasDerivAt logisticInv (-logisticInv z * (1 - logisticInv z)) z := by
  have hne : (1 : ℝ) + Real.exp z ≠ 0 := by positivity
  refine (((hasDerivAt_const z (1 : ℝ)).add (Real.hasDerivAt_exp z)).inv hne).congr_deriv ?_
  simp only [logisticInv, Pi.add_apply]; field_simp; ring

private lemma deriv_logisticInv :
    deriv logisticInv = fun z ↦ -logisticInv z * (1 - logisticInv z) :=
  funext fun z ↦ (hasDerivAt_logisticInv z).deriv

private lemma deriv_deriv_logisticInv (z : ℝ) :
    deriv (deriv logisticInv) z =
      logisticInv z * (1 - logisticInv z) * (1 - 2 * logisticInv z) := by
  rw [deriv_logisticInv]
  have hd : HasDerivAt (fun s : ℝ ↦ -logisticInv s * (1 - logisticInv s))
      ((-(-logisticInv z * (1 - logisticInv z))) * (1 - logisticInv z) +
        (-logisticInv z) * (0 - (-logisticInv z * (1 - logisticInv z)))) z :=
    (hasDerivAt_logisticInv z).neg.mul
      ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_logisticInv z))
  rw [hd.deriv]; ring

/-- Joint space-time smoothness (`C^∞`) of `burgersExact d ν`. -/
theorem contDiff_uncurry_burgersExact (d : ℕ) (ν : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (burgersExact d ν)) := by
  have hfun : Function.uncurry (burgersExact d ν) =
      fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        logisticInv (((∑ i : Fin d, p.1 i) - (d : ℝ) * p.2 / 2) / (2 * ν)) := by
    ext ⟨x, t⟩; simp [burgersExact_apply, logisticInv]
  rw [hfun]
  have hsum : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ∑ i : Fin d, p.1 i) :=
    ContDiff.sum fun i _ ↦ (contDiff_euclid_coord i).comp contDiff_fst
  exact contDiff_logisticInv.comp
    ((hsum.sub ((contDiff_const.mul contDiff_snd).div_const 2)).div_const (2 * ν))

/-- Exact initial trace `burgersExact d ν x 0 = (1 + exp(vecSum x / (2 * ν)))⁻¹` at `t = 0`. -/
theorem burgersExact_zero (d : ℕ) (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    burgersExact d ν x 0 = (1 + Real.exp (vecSum x / (2 * ν)))⁻¹ := by
  simp [burgersExact_apply]

/-- Hard initial-condition boundary augmentation `u_θ(x, t) * t + burgersExact d ν x 0` satisfies
the viscous Burgers initial condition identically at `t = 0` for every surrogate `uθ`. -/
theorem hardInitialAnsatz_burgers_zero (uθ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ν : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hardInitialAnsatz uθ (fun y ↦ (1 + Real.exp (vecSum y / (2 * ν)))⁻¹) x 0 =
      burgersExact d ν x 0 := by
  rw [hardInitialAnsatz_zero, burgersExact_zero]

/-- **Exact Viscous Burgers PDE Theorem**: for every `d`, `ν ≠ 0`, `x`, and `t`,
`burgersResidual ν (burgersExact d ν) x t = 0`. -/
theorem burgersResidual_burgersExact {ν : ℝ} (hν : ν ≠ 0) (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    burgersResidual ν (burgersExact d ν) x t = 0 := by
  let v : EuclideanSpace ℝ (Fin d) := (2 * ν)⁻¹ • fokkerPlanckOnes d
  let c : ℝ := -((d : ℝ) * t / 2) / (2 * ν)
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ⟪v, y⟫ + c
  have hw_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      (vecSum y - (d : ℝ) * t / 2) / (2 * ν) = w y := fun y ↦ by
    have hones : ⟪fokkerPlanckOnes d, y⟫ = vecSum y := by simp [PiLp.inner_apply]
    simp only [w, v, c, inner_smul_left, RCLike.conj_to_real, hones]; ring
  have hburg_space : (fun y ↦ burgersExact d ν y t) = fun y ↦ logisticInv (w y) := by
    ext1 y; simp [burgersExact_apply, logisticInv, ← hw_eq y]
  have hw_cd : ContDiff ℝ 2 w :=
    ((contDiff_const (c := v)).inner ℝ contDiff_id).add contDiff_const
  have hgrad_w : gradient w = fun _ ↦ v :=
    funext fun y ↦ (hasGradientAt_inner_add_const v c y).gradient
  have hlap_w : (Δ w) x = 0 := by
    rw [laplacian_eq_sum_fderiv_gradient (EuclideanSpace.basisFun (Fin d) ℝ), hgrad_w]; simp
  have hnorm_v : ‖v‖ ^ 2 = (d : ℝ) / (4 * ν ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_fokkerPlanckOnes]
    field_simp; ring
  have hgrad_u : gradient (fun y ↦ burgersExact d ν y t) x = deriv logisticInv (w x) • v := by
    rw [hburg_space]
    exact (hasGradientAt_comp_real (hasDerivAt_logisticInv (w x)).differentiableAt.hasDerivAt
      (hasGradientAt_inner_add_const v c x)).gradient
  have hsum_grad : vecSum (gradient (fun y ↦ burgersExact d ν y t) x) =
      deriv logisticInv (w x) * ((d : ℝ) / (2 * ν)) := by
    rw [vecSum_apply]
    have hcoord : ∀ i : Fin d, gradient (fun y ↦ burgersExact d ν y t) x i =
        deriv logisticInv (w x) * (2 * ν)⁻¹ := fun i ↦ by rw [hgrad_u]; simp [v]
    simp_rw [hcoord]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hlap_u : (Δ fun y ↦ burgersExact d ν y t) x =
      deriv (deriv logisticInv) (w x) * ((d : ℝ) / (4 * ν ^ 2)) := by
    rw [hburg_space, laplacian_comp_real contDiff_logisticInv hw_cd x, hgrad_w, hlap_w, hnorm_v,
      mul_zero, add_zero]
  have htime_u : deriv (burgersExact d ν x) t =
      deriv logisticInv (w x) * (-(d : ℝ) / (4 * ν)) := by
    let φ : ℝ → ℝ := fun s ↦ (vecSum x - (d : ℝ) * s / 2) / (2 * ν)
    have hphase_t : HasDerivAt φ (-(d : ℝ) / (4 * ν)) t :=
      (((hasDerivAt_const t (vecSum x)).sub
        (((hasDerivAt_id t).const_mul (d : ℝ)).div_const 2)).div_const (2 * ν)).congr_deriv
        (by field_simp; ring)
    have hfun_t : burgersExact d ν x = fun s ↦ logisticInv (φ s) := by
      ext1 s; simp [burgersExact_apply, logisticInv, φ]
    rw [hfun_t, ← hw_eq x]
    exact ((hasDerivAt_logisticInv (φ t)).differentiableAt.hasDerivAt.comp t hphase_t).deriv
  have hu_val : burgersExact d ν x t = logisticInv (w x) := by
    simp [burgersExact_apply, logisticInv, ← hw_eq x]
  rw [burgersResidual_apply, htime_u, hu_val, hsum_grad, hlap_u,
    deriv_deriv_logisticInv, deriv_logisticInv]
  field_simp; ring

/-- Benchmark specialization of `burgersResidual_burgersExact` at viscosity `ν = 1 / 2`. -/
theorem burgersResidual_burgersExact_half (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    burgersResidual (1 / 2 : ℝ) (burgersExact d (1 / 2 : ℝ)) x t = 0 :=
  burgersResidual_burgersExact (by norm_num) d x t

end ViscousBurgers

/-! ### Section 5.4: Anisotropic Allen-Cahn and Sine-Gordon PDEs on the Unit Ball -/

section UnitBallBenchmarks

variable {d : ℕ}

/-- Manufactured nonseparable anisotropic exact solution
`(1 - ‖x‖ ^ 2) * ∑_{i=0}^{d-2} c_i sin(x_i + cos(x_{i+1}) + x_{i+1} cos(x_i))` on the unit ball
with homogeneous unit-sphere Dirichlet trace. -/
noncomputable def anisotropicBallExact (c : Fin (d - 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ‖x‖ ^ 2) * ∑ i : Fin (d - 1),
    c i * Real.sin (x ⟨i.1, by omega⟩ + Real.cos (x ⟨i.1 + 1, by omega⟩) +
      x ⟨i.1 + 1, by omega⟩ * Real.cos (x ⟨i.1, by omega⟩))

/-- Definitional unfolding of `anisotropicBallExact`. -/
theorem anisotropicBallExact_def (c : Fin (d - 1) → ℝ) :
    anisotropicBallExact c = fun x ↦ (1 - ‖x‖ ^ 2) * ∑ i : Fin (d - 1),
      c i * Real.sin (x ⟨i.1, by omega⟩ + Real.cos (x ⟨i.1 + 1, by omega⟩) +
        x ⟨i.1 + 1, by omega⟩ * Real.cos (x ⟨i.1, by omega⟩)) := by rfl

@[simp]
theorem anisotropicBallExact_apply (c : Fin (d - 1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    anisotropicBallExact c x = (1 - ‖x‖ ^ 2) * ∑ i : Fin (d - 1),
      c i * Real.sin (x ⟨i.1, by omega⟩ + Real.cos (x ⟨i.1 + 1, by omega⟩) +
        x ⟨i.1 + 1, by omega⟩ * Real.cos (x ⟨i.1, by omega⟩)) := by rfl

private lemma contDiff_anisotropicBallSum (c : Fin (d - 1) → ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin (d - 1),
      c i * Real.sin (x ⟨i.1, by omega⟩ + Real.cos (x ⟨i.1 + 1, by omega⟩) +
        x ⟨i.1 + 1, by omega⟩ * Real.cos (x ⟨i.1, by omega⟩))) := by
  refine ContDiff.sum fun i _ ↦ ?_
  have hi0 := contDiff_euclid_coord (k := ⊤) (⟨i.1, by omega⟩ : Fin d)
  have hi1 := contDiff_euclid_coord (k := ⊤) (⟨i.1 + 1, by omega⟩ : Fin d)
  exact contDiff_const.mul (Real.contDiff_sin.comp
    ((hi0.add (Real.contDiff_cos.comp hi1)).add (hi1.mul (Real.contDiff_cos.comp hi0))))

/-- Smoothness (`C^∞`) of `anisotropicBallExact c` across all of `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_anisotropicBallExact (c : Fin (d - 1) → ℝ) :
    ContDiff ℝ ⊤ (anisotropicBallExact c) := by
  rw [anisotropicBallExact_def]
  exact (contDiff_const.sub (contDiff_id.norm_sq ℝ)).mul (contDiff_anisotropicBallSum c)

/-- Homogeneous Dirichlet trace of `anisotropicBallExact c` whenever `‖x‖ = 1`. -/
theorem anisotropicBallExact_eq_zero_of_norm_eq_one (c : Fin (d - 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) : anisotropicBallExact c x = 0 := by simp [hx]

/-- Homogeneous Dirichlet trace of `anisotropicBallExact c` on `Metric.sphere 0 1`. -/
theorem anisotropicBallExact_eq_zero_of_mem_unitSphere (c : Fin (d - 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    anisotropicBallExact c x = 0 :=
  anisotropicBallExact_eq_zero_of_norm_eq_one c (mem_sphere_zero_iff_norm.mp hx)

/-- Hard unit-ball Dirichlet parameterization `(1 - ‖x‖ ^ 2) * u_θ(x)`. -/
noncomputable def hardBallAnsatz (uθ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ‖x‖ ^ 2) * uθ x

/-- Definitional unfolding of `hardBallAnsatz`. -/
theorem hardBallAnsatz_def (uθ : EuclideanSpace ℝ (Fin d) → ℝ) :
    hardBallAnsatz uθ = fun x ↦ (1 - ‖x‖ ^ 2) * uθ x := by rfl

@[simp]
theorem hardBallAnsatz_apply (uθ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hardBallAnsatz uθ x = (1 - ‖x‖ ^ 2) * uθ x := by rfl

/-- `hardBallAnsatz uθ` vanishes identically on `Metric.sphere 0 1` for every `uθ`. -/
theorem hardBallAnsatz_eq_zero_of_mem_unitSphere (uθ : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    hardBallAnsatz uθ x = 0 := by rw [mem_sphere_zero_iff_norm] at hx; simp [hx]

/-- `hardBallAnsatz` realizes `anisotropicBallExact c` via a `C^∞` interior backbone. -/
theorem exists_contDiff_hardBallAnsatz_anisotropicBallExact (c : Fin (d - 1) → ℝ) :
    ∃ uθ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ⊤ uθ ∧ hardBallAnsatz uθ = anisotropicBallExact c :=
  ⟨_, contDiff_anisotropicBallSum c, by ext1 x; simp⟩

/-- Stationary Allen-Cahn differential operator `Δ u(x) + u(x) - u(x) ^ 3`. -/
noncomputable def allenCahnOp (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Δ u) x + u x - (u x) ^ 3

/-- Definitional unfolding of `allenCahnOp`. -/
theorem allenCahnOp_def (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    allenCahnOp u = fun x ↦ (Δ u) x + u x - (u x) ^ 3 := by rfl

@[simp]
theorem allenCahnOp_apply (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    allenCahnOp u x = (Δ u) x + u x - (u x) ^ 3 := by rfl

/-- Stationary Sine-Gordon differential operator `Δ u(x) + sin(u(x))`. -/
noncomputable def sineGordonOp (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Δ u) x + Real.sin (u x)

/-- Definitional unfolding of `sineGordonOp`. -/
theorem sineGordonOp_def (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    sineGordonOp u = fun x ↦ (Δ u) x + Real.sin (u x) := by rfl

@[simp]
theorem sineGordonOp_apply (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sineGordonOp u x = (Δ u) x + Real.sin (u x) := by rfl

section CollocationOptimality

variable {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]

private lemma pinnLoss_anisotropicBallExact_eq_zero
    (D : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (w_p w_b : ℝ) (c : Fin (d - 1) → ℝ) (pts_p : ι_p → EuclideanSpace ℝ (Fin d))
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d))
    (hb : ∀ j, pts_b j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    pinnLoss w_p w_b D (D (anisotropicBallExact c)) id (fun _ ↦ (0 : ℝ))
      pts_p pts_b (anisotropicBallExact c) = 0 := by
  rw [pinnLoss_def, physicsLoss_eq_zero_of_exact _ _ pts_p (fun _ ↦ rfl),
    boundaryLoss_eq_zero_of_exact _ _ pts_b
      (fun j ↦ anisotropicBallExact_eq_zero_of_mem_unitSphere c (hb j))]; ring

/-- Exact zero `pinnLoss` of `anisotropicBallExact c` for the manufactured Allen-Cahn problem. -/
theorem pinnLoss_allenCahn_anisotropicBallExact_eq_zero (w_p w_b : ℝ) (c : Fin (d - 1) → ℝ)
    (pts_p : ι_p → EuclideanSpace ℝ (Fin d)) (pts_b : ι_b → EuclideanSpace ℝ (Fin d))
    (hb : ∀ j, pts_b j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    pinnLoss w_p w_b allenCahnOp (allenCahnOp (anisotropicBallExact c))
      id (fun _ ↦ (0 : ℝ)) pts_p pts_b (anisotropicBallExact c) = 0 :=
  pinnLoss_anisotropicBallExact_eq_zero allenCahnOp w_p w_b c pts_p pts_b hb

/-- Global optimality (`IsMinOn ... Set.univ`) of `anisotropicBallExact c` for Allen-Cahn. -/
theorem isMinOn_pinnLoss_allenCahn_anisotropicBallExact {w_p w_b : ℝ} (hwp : 0 ≤ w_p)
    (hwb : 0 ≤ w_b) (c : Fin (d - 1) → ℝ) (pts_p : ι_p → EuclideanSpace ℝ (Fin d))
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d))
    (hb : ∀ j, pts_b j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsMinOn (pinnLoss w_p w_b allenCahnOp (allenCahnOp (anisotropicBallExact c))
      id (fun _ ↦ (0 : ℝ)) pts_p pts_b) Set.univ (anisotropicBallExact c) :=
  isMinOn_pinnLoss_of_exact hwp hwb _ _ _ _ pts_p pts_b
    (fun _ ↦ rfl) (fun j ↦ anisotropicBallExact_eq_zero_of_mem_unitSphere c (hb j))

/-- Exact zero `pinnLoss` of `anisotropicBallExact c` for the manufactured Sine-Gordon problem. -/
theorem pinnLoss_sineGordon_anisotropicBallExact_eq_zero (w_p w_b : ℝ) (c : Fin (d - 1) → ℝ)
    (pts_p : ι_p → EuclideanSpace ℝ (Fin d)) (pts_b : ι_b → EuclideanSpace ℝ (Fin d))
    (hb : ∀ j, pts_b j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    pinnLoss w_p w_b sineGordonOp (sineGordonOp (anisotropicBallExact c))
      id (fun _ ↦ (0 : ℝ)) pts_p pts_b (anisotropicBallExact c) = 0 :=
  pinnLoss_anisotropicBallExact_eq_zero sineGordonOp w_p w_b c pts_p pts_b hb

/-- Global optimality (`IsMinOn ... Set.univ`) of `anisotropicBallExact c` for Sine-Gordon. -/
theorem isMinOn_pinnLoss_sineGordon_anisotropicBallExact {w_p w_b : ℝ} (hwp : 0 ≤ w_p)
    (hwb : 0 ≤ w_b) (c : Fin (d - 1) → ℝ) (pts_p : ι_p → EuclideanSpace ℝ (Fin d))
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d))
    (hb : ∀ j, pts_b j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    IsMinOn (pinnLoss w_p w_b sineGordonOp (sineGordonOp (anisotropicBallExact c))
      id (fun _ ↦ (0 : ℝ)) pts_p pts_b) Set.univ (anisotropicBallExact c) :=
  isMinOn_pinnLoss_of_exact hwp hwb _ _ _ _ pts_p pts_b
    (fun _ ↦ rfl) (fun j ↦ anisotropicBallExact_eq_zero_of_mem_unitSphere c (hb j))

end CollocationOptimality

private lemma laplacian_hardBallAnsatz_one (x : EuclideanSpace ℝ (Fin d)) :
    (Δ (hardBallAnsatz fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) x = -2 * (d : ℝ) := by
  let c1 : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y - 0‖ ^ 2
  have hq : ContDiffAt ℝ 2 q x := ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
  have hfun : hardBallAnsatz (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = c1 - q := by
    ext1 y; simp [hardBallAnsatz_apply, c1, q]
  rw [hfun, contDiffAt_const.laplacian_sub hq, laplacian_norm_sq_sub]; simp

private lemma exists_hardBallAnsatz_op_pinnLoss_pos
    (D : (EuclideanSpace ℝ (Fin (d + 2)) → ℝ) → EuclideanSpace ℝ (Fin (d + 2)) → ℝ)
    (rhs : EuclideanSpace ℝ (Fin (d + 2)) → ℝ) {w_p w_b : ℝ} (hwp : 0 < w_p) (hwb : 0 < w_b)
    (hsep : D (hardBallAnsatz fun _ ↦ (0 : ℝ)) 0 ≠ D (hardBallAnsatz fun _ ↦ (1 : ℝ)) 0) :
    ∃ (pts_p pts_b : Fin 2 → EuclideanSpace ℝ (Fin (d + 2)))
      (uθ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ),
      pts_p 0 ≠ pts_p 1 ∧ pts_b 0 ≠ pts_b 1 ∧
      (∀ i, pts_p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) ∧
      (∀ j, pts_b j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) ∧
      ContDiff ℝ ⊤ uθ ∧
      dirichletBoundaryLoss (fun _ ↦ (0 : ℝ)) pts_b (hardBallAnsatz uθ) = 0 ∧
      0 < pinnLoss w_p w_b D rhs id (fun _ ↦ (0 : ℝ)) pts_p pts_b (hardBallAnsatz uθ) := by
  let e0 : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let pts_p : Fin 2 → EuclideanSpace ℝ (Fin (d + 2)) := ![0, (1 / 2 : ℝ) • e0]
  let pts_b : Fin 2 → EuclideanSpace ℝ (Fin (d + 2)) := ![e0, -e0]
  have hp_ne : pts_p 0 ≠ pts_p 1 := fun h ↦ by
    have hnorm := congr_arg norm h; simp [pts_p, norm_smul, he0_norm] at hnorm
  have hb_ne : pts_b 0 ≠ pts_b 1 := fun h ↦ by
    have h0 : pts_b 0 0 = pts_b 1 0 := congr_arg (fun v ↦ v 0) h
    simp [pts_b, e0] at h0; linarith
  have hp_ball : ∀ i : Fin 2,
      pts_p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 := by
    intro i; fin_cases i <;> simp [pts_p, Metric.mem_ball, dist_zero_right, norm_smul, he0_norm]
    norm_num
  have hb_sphere : ∀ j : Fin 2,
      pts_b j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 := by
    intro j; fin_cases j <;> simp [pts_b, he0_norm]
  have hex : ∃ a : ℝ, D (hardBallAnsatz fun _ ↦ a) 0 ≠ rhs 0 :=
    if h0 : D (hardBallAnsatz fun _ ↦ (0 : ℝ)) 0 = rhs 0 then
      ⟨1, fun h1 ↦ hsep (h0.trans h1.symm)⟩
    else ⟨0, h0⟩
  rcases hex with ⟨a, ha⟩
  refine ⟨pts_p, pts_b, fun _ ↦ a, hp_ne, hb_ne, hp_ball, hb_sphere, contDiff_const, ?_, ?_⟩
  · rw [dirichletBoundaryLoss_def]
    exact boundaryLoss_eq_zero_of_exact id _ pts_b fun j ↦
      hardBallAnsatz_eq_zero_of_mem_unitSphere _ (hb_sphere j)
  · refine lt_of_le_of_ne (pinnLoss_nonneg hwp.le hwb.le D rhs id _ pts_p pts_b _) fun hz ↦ ?_
    exact ha (((pinnLoss_eq_zero_iff hwp hwb D rhs id _ pts_p pts_b _).mp hz.symm).1 0)

/-- Nontrivial non-solution witness for the Allen-Cahn `pinnLoss` on `Fin 2` collocation grids in
`EuclideanSpace ℝ (Fin (d + 2))` with zero boundary loss and strictly positive `pinnLoss`. -/
theorem exists_hardBallAnsatz_allenCahn_pinnLoss_pos (d : ℕ) (c : Fin ((d + 2) - 1) → ℝ)
    {w_p w_b : ℝ} (hwp : 0 < w_p) (hwb : 0 < w_b) :
    ∃ (pts_p pts_b : Fin 2 → EuclideanSpace ℝ (Fin (d + 2)))
      (uθ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ),
      pts_p 0 ≠ pts_p 1 ∧ pts_b 0 ≠ pts_b 1 ∧
      (∀ i, pts_p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) ∧
      (∀ j, pts_b j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) ∧
      ContDiff ℝ ⊤ uθ ∧ dirichletBoundaryLoss (fun _ ↦ (0 : ℝ)) pts_b (hardBallAnsatz uθ) = 0 ∧
      0 < pinnLoss w_p w_b allenCahnOp (allenCahnOp (anisotropicBallExact c))
        id (fun _ ↦ (0 : ℝ)) pts_p pts_b (hardBallAnsatz uθ) := by
  refine exists_hardBallAnsatz_op_pinnLoss_pos allenCahnOp _ hwp hwb ?_
  have hz : hardBallAnsatz (fun _ : EuclideanSpace ℝ (Fin (d + 2)) ↦ (0 : ℝ)) =
      fun _ ↦ 0 := by ext1 y; simp
  rw [hz, allenCahnOp_apply, allenCahnOp_apply, laplacian_hardBallAnsatz_one]
  simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero, ne_eq,
    hardBallAnsatz_apply, norm_zero]
  push_cast; linarith

/-- Nontrivial non-solution witness for the Sine-Gordon `pinnLoss` on `Fin 2` collocation grids in
`EuclideanSpace ℝ (Fin (d + 2))` with zero boundary loss and strictly positive `pinnLoss`. -/
theorem exists_hardBallAnsatz_sineGordon_pinnLoss_pos (d : ℕ) (c : Fin ((d + 2) - 1) → ℝ)
    {w_p w_b : ℝ} (hwp : 0 < w_p) (hwb : 0 < w_b) :
    ∃ (pts_p pts_b : Fin 2 → EuclideanSpace ℝ (Fin (d + 2)))
      (uθ : EuclideanSpace ℝ (Fin (d + 2)) → ℝ),
      pts_p 0 ≠ pts_p 1 ∧ pts_b 0 ≠ pts_b 1 ∧
      (∀ i, pts_p i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) ∧
      (∀ j, pts_b j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) ∧
      ContDiff ℝ ⊤ uθ ∧ dirichletBoundaryLoss (fun _ ↦ (0 : ℝ)) pts_b (hardBallAnsatz uθ) = 0 ∧
      0 < pinnLoss w_p w_b sineGordonOp (sineGordonOp (anisotropicBallExact c))
        id (fun _ ↦ (0 : ℝ)) pts_p pts_b (hardBallAnsatz uθ) := by
  refine exists_hardBallAnsatz_op_pinnLoss_pos sineGordonOp _ hwp hwb ?_
  have hz : hardBallAnsatz (fun _ : EuclideanSpace ℝ (Fin (d + 2)) ↦ (0 : ℝ)) =
      fun _ ↦ 0 := by ext1 y; simp
  rw [hz, sineGordonOp_apply, sineGordonOp_apply, laplacian_hardBallAnsatz_one]
  simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, Real.sin_zero, add_zero,
    hardBallAnsatz_apply, norm_zero, sq, mul_zero, sub_zero, mul_one, ne_eq]
  push_cast; linarith [Real.sin_le_one 1]

end UnitBallBenchmarks

end Papers.arxiv_2311_15283
