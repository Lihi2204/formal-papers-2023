module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Garbaczewski, M. Żaba, "(Nonequilibrium)
   dynamics of diffusion processes with non-conservative drifts", arXiv:2302.10154 (v5),
   https://arxiv.org/abs/2302.10154, DOI: https://doi.org/10.1007/s10955-024-03276-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10154.FokkerPlanck
public import Papers.arxiv_2302_10154.VelocityMagneticBrownian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spatial Nonconservative Magnetic Brownian Motion and Harmonic Oscillator Kernel

Formalizes the spatial nonconservative diffusion processes of `arXiv:2302.10154v5` (Section 5):
frictionless rotational spatial diffusion, frictional rotational-confining diffusion, auxiliary
potentials and the zero-potential ellipsoid, the zero-magnetism connection to the 3D quantum
harmonic oscillator Mehler kernel and ground state, unit probability normalizations, and
counterexamples to typographical discrepancies in Section 5, under standard Lean axioms.

## Main declarations

- `spatialRotDrift`, `spatialRotMat`, `spatialRotU`, `spatialRotDrift_eq_mulVec`,
  `exp_smul_spatialRotMat`, `spatialTransitionPdfFrictionless`: rotational spatial drift
  $\vec{A}(\vec{x}) = (B/2)(-x_2, x_1, 0) = +\Lambda\vec{x}$, transition density, unit spatial
  integral, and forward and backward Fokker-Planck PDE solutions.
- `spatialAuxPotentialFrictionless`, `errata_sec51_auxPotential_factor`: auxiliary potential
  $\mathcal{V} = \frac{1}{2}\|\vec{A}\|^2$ and counterexample to $\mathcal{V} = \vec{A}^2$.
- `spatialTransitionPdfFrictional`, `spatialDriftFrictional`, `spatialAuxPotentialFrictional`,
  `ellipsoid_zero_locus_iff`, `ellipsoid_interior_neg`, `ellipsoid_exterior_pos`: frictional
  spatial transition density solving both forward and backward Fokker-Planck equations, together
  with the auxiliary potential ellipsoid and its interior/exterior sign characterization.
- `errata_eq47_eq50_time_homogeneity`: verification that the $[\pi(t - s)]^{-3/2}$ prefactor in
  Eq. (63) disagrees with the $B = 0$ specialization of Eq. (58) (together with time-homogeneity
  checks for unshifted-$t$ expressions from earlier drafts).
- `mehlerKernel`, `mehlerKernel_eq_sinh_cosh`, `mehlerKernel_solves_pde`,
  `harmonicGroundState`, `harmonicGroundState_eigenvalue`, `spatialOu_eq_mehler_groundState`,
  `errata_sec53_ground_state_normalization`: Mehler kernel identities, Euclidean harmonic
  oscillator PDE, ground state similarity relation, and counterexample to the unnormalized
  $\pi^{-3/2} e^{-\|\vec{x}\|^2}$ ground state following Eq. (64).

## Source correspondence

- `main.tex` (`arXiv:2302.10154v5`), Section 5 (Eqs. (51)–(66)); see
  `README.md#formalization-notes` for typographical discrepancies in Section 5.
-/

public section

namespace Papers.arxiv_2302_10154

open MeasureTheory
open scoped Matrix.Norms.Operator

/-! ### Private Matrix and Coordinate Helpers -/

private theorem toEuclideanLin_apply_coord (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3)
    (i : Fin 3) :
    Matrix.toEuclideanLin M v i = M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 := by
  change Matrix.mulVec M (WithLp.equiv 2 (Fin 3 → ℝ) v) i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem differentiableAt_coord (j : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun z : Vec3 ↦ z j) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).differentiableAt

private theorem partialDeriv_coord (i j : Fin 3) (x : Vec3) :
    partialDeriv i (fun z : Vec3 ↦ z j) x = if i = j then 1 else 0 := by
  have hd : HasFDerivAt (fun z : Vec3 ↦ z j)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt
  rw [partialDeriv_def, hd.fderiv]
  fin_cases i <;> fin_cases j <;> simp

/-! ### Section 5.1: Spatial Nonconservative Frictionless Process -/

/-- Rotational spatial drift $\vec{A}(\vec{x}) = (B/2)(-x_2, x_1, 0)$ with curl $(0, 0, B)$. -/
noncomputable def spatialRotDrift (B : ℝ) (x : Vec3) : Vec3 :=
  vec3 ((B / 2) * (-x 1)) ((B / 2) * x 0) 0

/-- Generator matrix $\Lambda$ of the rotational spatial drift
$\vec{A}(\vec{x}) = +\Lambda \vec{x}$. -/
noncomputable def spatialRotMat (B : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -B / 2, 0;
    B / 2, 0, 0;
    0, 0, 0]

/-- Spatial rotation matrix $U(t) = \exp(+t\Lambda)$ for
$\vec{A}(\vec{x}) = (B/2)(-x_2, x_1, 0) = +\Lambda\vec{x}$. -/
noncomputable def spatialRotU (B t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos (B * t / 2), -Real.sin (B * t / 2), 0;
    Real.sin (B * t / 2), Real.cos (B * t / 2), 0;
    0, 0, 1]

theorem spatialRotU_eq_rotMat (B t : ℝ) :
    spatialRotU B t = rotMat (-B * t / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spatialRotU, rotMat_apply, neg_div, Real.cos_neg, Real.sin_neg]

theorem curl_spatialRotDrift (B : ℝ) (x : Vec3) :
    curl (spatialRotDrift B) x = vec3 0 0 B := by
  have h0 : (fun y ↦ spatialRotDrift B y 0) = fun y ↦ (-B / 2) * y 1 := by
    ext y; simp [spatialRotDrift]; ring
  have h1 : (fun y ↦ spatialRotDrift B y 1) = fun y ↦ (B / 2) * y 0 := by
    ext y; simp [spatialRotDrift]
  have h2 : (fun y ↦ spatialRotDrift B y 2) = fun _ ↦ (0 : ℝ) := by
    ext y; simp [spatialRotDrift]
  apply vec3_ext
  · simp [curl_apply_zero, h1, h2, partialDeriv_const_mul _ (differentiableAt_coord 0 x),
      partialDeriv_coord]
  · simp [curl_apply_one, h0, h2, partialDeriv_const_mul _ (differentiableAt_coord 1 x),
      partialDeriv_coord]
  · simp only [curl_apply_two, vec3_apply_two, h0, h1,
      partialDeriv_const_mul _ (differentiableAt_coord 0 x),
      partialDeriv_const_mul _ (differentiableAt_coord 1 x),
      partialDeriv_coord, ↓reduceIte]
    ring

theorem div_spatialRotDrift (B : ℝ) (x : Vec3) :
    div (spatialRotDrift B) x = 0 := by
  have heq : spatialRotDrift B = velDriftFrictionless (-B / 2) := by
    ext y i; fin_cases i <;> simp [spatialRotDrift, velDriftFrictionless_apply] <;> ring
  rw [heq, div_velDriftFrictionless]

/-- Transition probability density of the frictionless spatial nonconservative diffusion. -/
noncomputable def spatialTransitionPdfFrictionless (B : ℝ) (y : Vec3) (s : ℝ)
    (x : Vec3) (t : ℝ) : ℝ :=
  (2 * Real.pi * (t - s)) ^ (-(3 : ℝ) / 2) *
    Real.exp (-‖x - Matrix.toEuclideanLin (spatialRotU B (t - s)) y‖ ^ 2 / (2 * (t - s)))

theorem spatialTransitionPdfFrictionless_fwd {B s t : ℝ} (hst : s < t) (y x : Vec3) :
    HasDerivAt (fun t' ↦ spatialTransitionPdfFrictionless B y s x t')
      ((1 / 2) * laplacian (fun z ↦ spatialTransitionPdfFrictionless B y s z t) x -
        inner ℝ (spatialRotDrift B x)
          (grad (fun z ↦ spatialTransitionPdfFrictionless B y s z t) x)) t := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hbridge : ∀ (z : Vec3) (t' : ℝ), spatialTransitionPdfFrictionless B y s z t' =
      velTransitionPdfFrictionless (1 / 2) (-B / 2) y z (t' - s) := by
    intro z t'
    simp only [spatialTransitionPdfFrictionless, velTransitionPdfFrictionless_apply,
      spatialRotU_eq_rotMat]
    have hc : 4 * Real.pi * (1 / 2) * (t' - s) = 2 * Real.pi * (t' - s) := by ring
    have hc' : 4 * (1 / 2) * (t' - s) = 2 * (t' - s) := by ring
    have hang : -B / 2 * (t' - s) = -B * (t' - s) / 2 := by ring
    rw [hc, hc', hang]
  have hbridge_z : (fun z ↦ spatialTransitionPdfFrictionless B y s z t) =
      fun z ↦ velTransitionPdfFrictionless (1 / 2) (-B / 2) y z (t - s) := by
    ext z; exact hbridge z t
  have hdrift : velDriftFrictionless (-B / 2) = spatialRotDrift B := by
    ext z i; fin_cases i <;> simp [velDriftFrictionless_apply, spatialRotDrift] <;> ring
  have hfp := (velTransitionPdfFrictionless_fp (by norm_num : (0 : ℝ) < 1 / 2) hτ (-B / 2) y x).comp
    t ((hasDerivAt_id t).sub_const s)
  simp only [Function.comp_def, id_eq, mul_one] at hfp
  have heq_t : (fun t' ↦ spatialTransitionPdfFrictionless B y s x t') =
      fun t' ↦ velTransitionPdfFrictionless (1 / 2) (-B / 2) y x (t' - s) := by
    ext t'; exact hbridge x t'
  rw [heq_t, hbridge_z]
  convert hfp using 1
  have hp_gauss : (fun z ↦ velTransitionPdfFrictionless (1 / 2) (-B / 2) y z (t - s)) =
      fun z ↦ Real.pi ^ (-(3 : ℝ) / 2) * gaussKernel (4 * (1 / 2) * (t - s))
        (Matrix.toEuclideanLin (rotMat (-B / 2 * (t - s))) y) z := by
    ext z
    simp only [velTransitionPdfFrictionless_apply, gaussKernel_apply]
    have hsplit : 4 * Real.pi * (1 / 2) * (t - s) = Real.pi * (4 * (1 / 2) * (t - s)) := by ring
    rw [hsplit, rpow_pi_mul_neg_three_halves]
    ring
  have hdiff_p : DifferentiableAt ℝ
      (fun z ↦ velTransitionPdfFrictionless (1 / 2) (-B / 2) y z (t - s)) x := by
    rw [hp_gauss]; exact (differentiableAt_gaussKernel _ _ x).const_mul _
  have hdA0 : DifferentiableAt ℝ (fun z ↦ spatialRotDrift B z 0) x := by
    have : (fun z ↦ spatialRotDrift B z 0) = fun z ↦ (-B / 2) * z 1 := by
      ext z; simp [spatialRotDrift]; ring
    rw [this]; exact (differentiableAt_coord 1 x).const_mul (-B / 2)
  have hdA1 : DifferentiableAt ℝ (fun z ↦ spatialRotDrift B z 1) x := by
    have : (fun z ↦ spatialRotDrift B z 1) = fun z ↦ (B / 2) * z 0 := by
      ext z; simp [spatialRotDrift]
    rw [this]; exact (differentiableAt_coord 0 x).const_mul (B / 2)
  have hdA2 : DifferentiableAt ℝ (fun z ↦ spatialRotDrift B z 2) x := by
    have : (fun z ↦ spatialRotDrift B z 2) = fun _ ↦ (0 : ℝ) := by
      ext z; simp [spatialRotDrift]
    rw [this]; exact differentiableAt_const 0
  have hdiv_step := div_smul_eq hdiff_p hdA0 hdA1 hdA2
  rw [hdrift, hdiv_step, div_spatialRotDrift]
  ring

theorem spatialTransitionPdfFrictionless_bwd {B s t : ℝ} (hst : s < t) (y x : Vec3) :
    HasDerivAt (fun s' ↦ spatialTransitionPdfFrictionless B y s' x t)
      (-((1 / 2) * laplacian (fun z ↦ spatialTransitionPdfFrictionless B z s x t) y +
        inner ℝ (spatialRotDrift B y)
          (grad (fun z ↦ spatialTransitionPdfFrictionless B z s x t) y))) s := by
  have hsym : ∀ (z w : Vec3) (s' : ℝ),
      spatialTransitionPdfFrictionless B z s' w t =
        spatialTransitionPdfFrictionless (-B) w 0 z (t - s') := by
    intro z w s'
    simp only [spatialTransitionPdfFrictionless, sub_zero, spatialRotU_eq_rotMat]
    congr 2
    have horth := rotMat_mulVec_normSq (-B * (t - s') / 2)
      (z - Matrix.toEuclideanLin (rotMat (-(-B) * (t - s') / 2)) w)
    have hvec : w - Matrix.toEuclideanLin (rotMat (-B * (t - s') / 2)) z =
        -(Matrix.toEuclideanLin (rotMat (-B * (t - s') / 2))
          (z - Matrix.toEuclideanLin (rotMat (-(-B) * (t - s') / 2)) w)) := by
      have harg : -(-B) * (t - s') / 2 = -(-B * (t - s') / 2) := by ring
      rw [harg]
      set θ : ℝ := -B * (t - s') / 2
      have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 :=
        eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)
      apply vec3_ext
      · simp [toEuclideanLin_rotMat, Real.cos_neg, Real.sin_neg]
        ring_nf
        rw [hsin2]
        ring
      · simp [toEuclideanLin_rotMat, Real.cos_neg, Real.sin_neg]
        ring_nf
        rw [hsin2]
        ring
      · simp [toEuclideanLin_rotMat]
    rw [hvec, norm_neg, horth]
  have hfun : (fun s' ↦ spatialTransitionPdfFrictionless B y s' x t) =
      fun s' ↦ spatialTransitionPdfFrictionless (-B) x 0 y (t - s') := by
    ext s'; exact hsym y x s'
  have hfun_z : (fun z ↦ spatialTransitionPdfFrictionless B z s x t) =
      fun z ↦ spatialTransitionPdfFrictionless (-B) x 0 z (t - s) := by
    ext z; exact hsym z x s
  have hfwd := (spatialTransitionPdfFrictionless_fwd (sub_pos.mpr hst) x y (B := -B)).comp
    s ((hasDerivAt_id s).const_sub t)
  simp only [Function.comp_def, mul_neg, mul_one] at hfwd
  have hdrift_neg : spatialRotDrift (-B) y = -spatialRotDrift B y := by
    apply vec3_ext <;> simp [spatialRotDrift] <;> ring
  rw [← hfun, ← hfun_z, hdrift_neg, inner_neg_left] at hfwd
  convert hfwd using 1
  ring

/-- True auxiliary potential $\mathcal{V}(\vec{x}) = \frac{1}{2}\|\vec{A}(\vec{x})\|^2$ for
the divergenceless rotational drift $\vec{A}(\vec{x}) = (B/2)(-x_2, x_1, 0)$. -/
noncomputable def spatialAuxPotentialFrictionless (B : ℝ) (x : Vec3) : ℝ :=
  (1 / 2) * ‖spatialRotDrift B x‖ ^ 2

theorem spatialAuxPotentialFrictionless_eq (B : ℝ) (x : Vec3) :
    spatialAuxPotentialFrictionless B x = (B ^ 2 / 8) * (x 0 ^ 2 + x 1 ^ 2) := by
  simp only [spatialAuxPotentialFrictionless, spatialRotDrift, normSq_vec3]
  ring

/-- Counterexample for Section 5.1 (prose following Eq. (56) of `arXiv:2302.10154v5`):
$\mathcal{V} = \vec{A}^2 = (B^2/4)(x^2 + y^2)$ omits a factor of $1/2$ and fails the Euclidean
square identity $\frac{1}{2}(\vec{\nabla} - \vec{A})^2 \rho - \mathcal{V}\rho =
\frac{1}{2}\Delta\rho - \vec{A}\cdot\vec{\nabla}\rho$ at $B = 2, \vec{x} = (1, 0, 0),
\rho \equiv 1$. -/
theorem errata_sec51_auxPotential_factor :
    let vCompiled := fun (B : ℝ) (x : Vec3) ↦ ‖spatialRotDrift B x‖ ^ 2
    let x₀ := vec3 1 0 0
    (1 / 2) * div (fun z ↦ grad (fun _ : Vec3 ↦ (1 : ℝ)) z - (1 : ℝ) • spatialRotDrift 2 z) x₀ -
      (1 / 2) * inner ℝ (spatialRotDrift 2 x₀)
        (grad (fun _ : Vec3 ↦ (1 : ℝ)) x₀ - (1 : ℝ) • spatialRotDrift 2 x₀) -
      vCompiled 2 x₀ * (1 : ℝ) ≠
      (1 / 2) * laplacian (fun _ : Vec3 ↦ (1 : ℝ)) x₀ -
        inner ℝ (spatialRotDrift 2 x₀) (grad (fun _ : Vec3 ↦ (1 : ℝ)) x₀) := by
  dsimp only
  have hgrad1 : ∀ z : Vec3, grad (fun _ : Vec3 ↦ (1 : ℝ)) z = 0 := by
    intro z; apply vec3_ext <;> simp [grad_apply_zero, grad_apply_one, grad_apply_two]
  have hlap1 : laplacian (fun _ : Vec3 ↦ (1 : ℝ)) (vec3 1 0 0) = 0 := by
    have hpd (i : Fin 3) : partialDeriv i (fun _ : Vec3 ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) := by
      ext y; exact partialDeriv_const i 1 y
    simp [laplacian_def, hpd]
  have hdiv_neg : div (fun z ↦ grad (fun _ : Vec3 ↦ (1 : ℝ)) z - (1 : ℝ) • spatialRotDrift 2 z)
      (vec3 1 0 0) = 0 := by
    have heq : (fun z ↦ grad (fun _ : Vec3 ↦ (1 : ℝ)) z - (1 : ℝ) • spatialRotDrift 2 z) =
        fun z ↦ spatialRotDrift (-2) z := by
      ext z i
      rw [hgrad1]
      fin_cases i <;> simp [spatialRotDrift]
    rw [heq, div_spatialRotDrift]
  rw [hdiv_neg, hgrad1, hlap1]
  simp only [spatialRotDrift, normSq_vec3, vec3_apply_zero, vec3_apply_one]
  norm_num

/-! ### Section 5.2: Spatial Frictional Process and Auxiliary Ellipsoid -/

/-- Two-time transition probability density for the spatial frictional process
$\vec{F}(\vec{x}) = \vec{A}(\vec{x}) - \vec{x}$ ($\beta = 1, \nu = 1/2$; Section 5.2, Eq. (58)
of `arXiv:2302.10154v5`). -/
noncomputable def spatialTransitionPdfFrictional (B : ℝ) (y : Vec3) (s : ℝ)
    (x : Vec3) (t : ℝ) : ℝ :=
  (Real.pi * (1 - Real.exp (-2 * (t - s)))) ^ (-(3 : ℝ) / 2) *
    Real.exp (-‖x - Real.exp (-(t - s)) • Matrix.toEuclideanLin (spatialRotU B (t - s)) y‖ ^ 2 /
      (1 - Real.exp (-2 * (t - s))))

/-- Combined rotational-confining spatial drift $\vec{F}(\vec{x}) = \vec{A}(\vec{x}) - \vec{x}$. -/
noncomputable def spatialDriftFrictional (B : ℝ) (x : Vec3) : Vec3 :=
  spatialRotDrift B x - x

theorem div_spatialDriftFrictional (B : ℝ) (x : Vec3) :
    div (spatialDriftFrictional B) x = -3 := by
  have heq : spatialDriftFrictional B = velDriftFrictional 1 (-B / 2) := by
    ext y i
    fin_cases i <;>
      simp [spatialDriftFrictional, spatialRotDrift, velDriftFrictional_apply] <;> ring
  rw [heq, div_velDriftFrictional]
  ring

theorem spatialTransitionPdfFrictional_fwd {B s t : ℝ} (hst : s < t) (y x : Vec3) :
    HasDerivAt (fun t' ↦ spatialTransitionPdfFrictional B y s x t')
      ((1 / 2) * laplacian (fun z ↦ spatialTransitionPdfFrictional B y s z t) x -
        div (fun z ↦ spatialTransitionPdfFrictional B y s z t •
          spatialDriftFrictional B z) x) t := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hbridge : ∀ (z : Vec3) (t' : ℝ), spatialTransitionPdfFrictional B y s z t' =
      velTransitionPdfFrictional (1 / 2) 1 (-B / 2) y z (t' - s) := by
    intro z t'
    simp only [spatialTransitionPdfFrictional, velTransitionPdfFrictional_apply,
      spatialRotU_eq_rotMat]
    have hc : 2 * Real.pi * (1 / 2 / 1) * (1 - Real.exp (-2 * 1 * (t' - s))) =
        Real.pi * (1 - Real.exp (-2 * (t' - s))) := by ring
    have hc' : 2 * (1 / 2 / 1) * (1 - Real.exp (-2 * 1 * (t' - s))) =
        1 - Real.exp (-2 * (t' - s)) := by ring
    have hang1 : -1 * (t' - s) = -(t' - s) := by ring
    have hang2 : -B / 2 * (t' - s) = -B * (t' - s) / 2 := by ring
    rw [hc, hc', hang1, hang2]
  have hbridge_pt : ∀ (z : Vec3), spatialTransitionPdfFrictional B y s z t =
      velTransitionPdfFrictional (1 / 2) 1 (-B / 2) y z (t - s) := fun z ↦ hbridge z t
  have hdrift : velDriftFrictional 1 (-B / 2) = spatialDriftFrictional B := by
    ext z i
    fin_cases i <;>
      simp [velDriftFrictional_apply, spatialDriftFrictional, spatialRotDrift] <;> ring
  have hfp := (velTransitionPdfFrictional_fp (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
    hτ (-B / 2) y x).comp t ((hasDerivAt_id t).sub_const s)
  simp only [Function.comp_def, id_eq, mul_one] at hfp
  have heq_t : (fun t' ↦ spatialTransitionPdfFrictional B y s x t') =
      fun t' ↦ velTransitionPdfFrictional (1 / 2) 1 (-B / 2) y x (t' - s) := by
    ext t'; exact hbridge x t'
  simp only [heq_t, hbridge_pt, ← hdrift]
  exact hfp

theorem spatialTransitionPdfFrictional_bwd {B s t : ℝ} (hst : s < t) (y x : Vec3) :
    HasDerivAt (fun s' ↦ spatialTransitionPdfFrictional B y s' x t)
      (-((1 / 2) * laplacian (fun z ↦ spatialTransitionPdfFrictional B z s x t) y +
        inner ℝ (spatialDriftFrictional B y)
          (grad (fun z ↦ spatialTransitionPdfFrictional B z s x t) y))) s := by
  let τ : ℝ := t - s
  have hτ : 0 < τ := sub_pos.mpr hst
  have h1sub_pos : 0 < 1 - Real.exp (-2 * τ) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have h1sub_ne : 1 - Real.exp (-2 * τ) ≠ 0 := h1sub_pos.ne'
  let a : ℝ → ℝ := fun s' ↦ 1 - Real.exp (-2 * (t - s'))
  let μ : ℝ → Vec3 := fun s' ↦
    Real.exp (-(t - s')) • Matrix.toEuclideanLin (spatialRotU B (t - s')) y
  let c : ℝ := Real.pi ^ (-(3 : ℝ) / 2)
  have ha_pos : 0 < a s := h1sub_pos
  have hsub_deriv : HasDerivAt (fun s' : ℝ ↦ t - s') (-1) s := by
    simpa using (hasDerivAt_id s).const_sub t
  have ha : HasDerivAt a (-2 * Real.exp (-2 * τ)) s := by
    have hd1 : HasDerivAt (fun s' ↦ -2 * (t - s')) 2 s := by
      convert hsub_deriv.const_mul (-2) using 1; ring
    have hexp : HasDerivAt (fun s' ↦ Real.exp (-2 * (t - s'))) (Real.exp (-2 * τ) * 2) s := by
      simpa [Function.comp_def, τ] using (Real.hasDerivAt_exp (-2 * τ)).comp s hd1
    convert hexp.const_sub 1 using 1; ring
  have hμ : HasDerivAt μ (-(Real.exp (-τ) • Matrix.toEuclideanLin (spatialRotU B τ)
      (spatialDriftFrictional B y))) s := by
    have hsc : HasDerivAt (fun s' ↦ Real.exp (-(t - s'))) (Real.exp (-τ)) s := by
      have hd1 : HasDerivAt (fun s' ↦ -(t - s')) 1 s := by
        convert hsub_deriv.neg using 1; ring
      simpa [Function.comp_def, τ] using (Real.hasDerivAt_exp (-τ)).comp s hd1
    have hrot_lin : HasDerivAt (fun s' ↦ B * (t - s') / 2) (-B / 2) s := by
      have hm := hsub_deriv.const_mul (B / 2)
      have heq_f : (fun s' : ℝ ↦ (B / 2) * (t - s')) = fun s' ↦ B * (t - s') / 2 := by
        ext s'; ring
      rw [heq_f] at hm
      convert hm using 1; ring
    let C : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
    let S : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
    let D : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
    have hcos : HasDerivAt (fun s' ↦ Real.cos (B * (t - s') / 2))
        (-Real.sin (B * τ / 2) * (-B / 2)) s := by
      simpa [Function.comp_def, τ] using (Real.hasDerivAt_cos (B * τ / 2)).comp s hrot_lin
    have hsin : HasDerivAt (fun s' ↦ Real.sin (B * (t - s') / 2))
        (Real.cos (B * τ / 2) * (-B / 2)) s := by
      simpa [Function.comp_def, τ] using (Real.hasDerivAt_sin (B * τ / 2)).comp s hrot_lin
    have hrot_mat_deriv : HasDerivAt (fun s' ↦ spatialRotU B (t - s'))
        ((-Real.sin (B * τ / 2) * (-B / 2)) • C + (Real.cos (B * τ / 2) * (-B / 2)) • S) s := by
      have hfun_u : (fun s' ↦ spatialRotU B (t - s')) =
          fun s' ↦ Real.cos (B * (t - s') / 2) • C + Real.sin (B * (t - s') / 2) • S + D := by
        have harg' : ∀ s' : ℝ, -B * (t - s') / 2 = -(B * (t - s') / 2) := fun s' ↦ by ring
        ext s' i j
        rw [spatialRotU_eq_rotMat, harg']
        fin_cases i <;> fin_cases j <;>
          simp [rotMat_apply, C, S, D, Real.cos_neg, Real.sin_neg]
      rw [hfun_u]
      exact ((hcos.smul_const C).add (hsin.smul_const S)).add_const D
    let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Vec3 :=
      LinearMap.toContinuousLinearMap
        (LinearMap.flip Matrix.toEuclideanLin.toLinearMap y)
    have hrot_v : HasDerivAt (fun s' ↦ Matrix.toEuclideanLin (spatialRotU B (t - s')) y)
        (L ((-Real.sin (B * τ / 2) * (-B / 2)) • C +
          (Real.cos (B * τ / 2) * (-B / 2)) • S)) s :=
      L.hasFDerivAt.comp_hasDerivAt s hrot_mat_deriv
    convert hsc.smul hrot_v using 1
    apply vec3_ext
    · simp [L, spatialRotU_eq_rotMat, toEuclideanLin_apply_coord, spatialDriftFrictional,
        spatialRotDrift, rotMat_apply, C, S, τ, neg_div, Real.cos_neg, Real.sin_neg]
      ring
    · simp [L, spatialRotU_eq_rotMat, toEuclideanLin_apply_coord, spatialDriftFrictional,
        spatialRotDrift, rotMat_apply, C, S, τ, neg_div, Real.cos_neg, Real.sin_neg]
      ring
    · simp [L, spatialRotU_eq_rotMat, toEuclideanLin_apply_coord, spatialDriftFrictional,
        spatialRotDrift, rotMat_apply, C, S, τ]
  have hdt := (hasDerivAt_gaussKernel ha_pos ha hμ x).const_mul c
  let a_y : ℝ := Real.exp (2 * τ) * (1 - Real.exp (-2 * τ))
  let x_y : Vec3 := Real.exp τ • Matrix.toEuclideanLin (spatialRotU B (-τ)) x
  have ha_y_pos : 0 < a_y := by dsimp [a_y]; positivity
  have ha_y_ne : a_y ≠ 0 := ha_y_pos.ne'
  have hy_rep : (fun z ↦ spatialTransitionPdfFrictional B z s x t) =
      fun z ↦ (Real.exp (3 * τ) * c) * gaussKernel a_y x_y z := by
    ext z
    simp only [spatialTransitionPdfFrictional, gaussKernel_apply, τ, a_y, x_y, c]
    have hpow : (Real.pi * (1 - Real.exp (-2 * (t - s)))) ^ (-(3 : ℝ) / 2) =
        (Real.exp (3 * (t - s)) * Real.pi ^ (-(3 : ℝ) / 2)) *
          (Real.exp (2 * (t - s)) * (1 - Real.exp (-2 * (t - s)))) ^ (-(3 : ℝ) / 2) := by
      have he0 : Real.exp (3 * (t - s)) * Real.exp (2 * (t - s) * (-(3 : ℝ) / 2)) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      rw [Real.mul_rpow Real.pi_pos.le h1sub_pos.le,
        Real.mul_rpow (by positivity) h1sub_pos.le, ← Real.exp_mul]
      calc Real.pi ^ (-(3 : ℝ) / 2) * (1 - Real.exp (-2 * (t - s))) ^ (-(3 : ℝ) / 2)
          = Real.pi ^ (-(3 : ℝ) / 2) * (1 - Real.exp (-2 * (t - s))) ^ (-(3 : ℝ) / 2) *
              (Real.exp (3 * (t - s)) * Real.exp (2 * (t - s) * (-(3 : ℝ) / 2))) := by
            rw [he0]; ring
        _ = _ := by ring
    have hnorm : ‖x - Real.exp (-(t - s)) • Matrix.toEuclideanLin (spatialRotU B (t - s)) z‖ ^ 2 /
        (1 - Real.exp (-2 * (t - s))) =
        ‖z - Real.exp (t - s) • Matrix.toEuclideanLin (spatialRotU B (-(t - s))) x‖ ^ 2 /
          (Real.exp (2 * (t - s)) * (1 - Real.exp (-2 * (t - s)))) := by
      have hvec : ‖x - Real.exp (-(t - s)) • Matrix.toEuclideanLin (spatialRotU B (t - s)) z‖ ^ 2 =
          Real.exp (-2 * (t - s)) *
            ‖z - Real.exp (t - s) • Matrix.toEuclideanLin (spatialRotU B (-(t - s))) x‖ ^ 2 := by
        rw [spatialRotU_eq_rotMat, spatialRotU_eq_rotMat]
        have horth := rotMat_mulVec_normSq (-B * (t - s) / 2)
          (z - Real.exp (t - s) • Matrix.toEuclideanLin (rotMat (-B * -(t - s) / 2)) x)
        have hrel_vec :
            x - Real.exp (-(t - s)) • Matrix.toEuclideanLin (rotMat (-B * (t - s) / 2)) z =
              -(Real.exp (-(t - s)) • Matrix.toEuclideanLin (rotMat (-B * (t - s) / 2))
                (z - Real.exp (t - s) • Matrix.toEuclideanLin (rotMat (-B * -(t - s) / 2)) x)) := by
          have harg : -B * -(t - s) / 2 = -(-B * (t - s) / 2) := by ring
          rw [harg]
          set θ : ℝ := -B * (t - s) / 2
          have hE : Real.exp (-t + s) = (Real.exp (t - s))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          have hE_ne : Real.exp (t - s) ≠ 0 := (Real.exp_pos _).ne'
          have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 :=
            eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)
          apply vec3_ext
          · simp only [toEuclideanLin_rotMat, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
              smul_eq_mul, vec3_apply_zero, vec3_apply_one, Real.cos_neg, Real.sin_neg]
            ring_nf
            rw [hsin2, hE]
            field_simp [hE_ne]
            ring
          · simp only [toEuclideanLin_rotMat, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
              smul_eq_mul, vec3_apply_zero, vec3_apply_one, Real.cos_neg, Real.sin_neg]
            ring_nf
            rw [hsin2, hE]
            field_simp [hE_ne]
            ring
          · simp only [toEuclideanLin_rotMat, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
              smul_eq_mul, vec3_apply_two]
            ring_nf
            rw [hE]
            field_simp [hE_ne]
        rw [hrel_vec, norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
          horth, sq, ← Real.exp_add]
        congr 2
        ring
      rw [hvec]
      have he_pos : Real.exp (2 * (t - s)) ≠ 0 := (Real.exp_pos _).ne'
      have he2_inv : Real.exp (-2 * (t - s)) * Real.exp (2 * (t - s)) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      rw [div_eq_div_iff h1sub_ne (mul_ne_zero he_pos h1sub_ne)]
      calc Real.exp (-2 * (t - s)) *
            ‖z - Real.exp (t - s) • Matrix.toEuclideanLin (spatialRotU B (-(t - s))) x‖ ^ 2 *
            (Real.exp (2 * (t - s)) * (1 - Real.exp (-2 * (t - s))))
          = (Real.exp (-2 * (t - s)) * Real.exp (2 * (t - s))) *
              (‖z - Real.exp (t - s) • Matrix.toEuclideanLin (spatialRotU B (-(t - s))) x‖ ^ 2 *
                (1 - Real.exp (-2 * (t - s)))) := by ring
        _ = _ := by rw [he2_inv]; ring
    have hneg_norm :
        -‖x - Real.exp (-(t - s)) • Matrix.toEuclideanLin (spatialRotU B (t - s)) z‖ ^ 2 /
          (1 - Real.exp (-2 * (t - s))) =
        -‖z - Real.exp (t - s) • Matrix.toEuclideanLin (spatialRotU B (-(t - s))) x‖ ^ 2 /
          (Real.exp (2 * (t - s)) * (1 - Real.exp (-2 * (t - s)))) := by
      rw [neg_div, neg_div, hnorm]
    rw [hpow, hneg_norm]
    ring
  have hlap_y : laplacian (fun z ↦ spatialTransitionPdfFrictional B z s x t) y =
      ((Real.exp (3 * τ) * c) * gaussKernel a_y x_y y) *
        (4 * ‖y - x_y‖ ^ 2 / a_y ^ 2 - 6 / a_y) := by
    rw [hy_rep, laplacian_const_mul_gaussKernel _ _ ha_y_ne, laplacian_gaussKernel ha_y_ne]
    ring
  have hgrad_y : grad (fun z ↦ spatialTransitionPdfFrictional B z s x t) y =
      ((-2 / a_y) * ((Real.exp (3 * τ) * c) * gaussKernel a_y x_y y)) • (y - x_y) := by
    rw [hy_rep]
    apply vec3_ext <;>
      simp only [grad_apply_zero, grad_apply_one, grad_apply_two,
        partialDeriv_const_mul _ (differentiableAt_gaussKernel a_y x_y y),
        partialDeriv_gaussKernel ha_y_ne, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring
  have hp_eq : (Real.exp (3 * τ) * c) * gaussKernel a_y x_y y =
      c * gaussKernel (a s) (μ s) x := by
    have h0 := (congrFun hy_rep y).symm
    simp only [spatialTransitionPdfFrictional, gaussKernel_apply, c, a, μ, τ] at h0 ⊢
    rw [rpow_pi_mul_neg_three_halves] at h0
    linarith [h0]
  have hnorm_rel : ‖y - x_y‖ ^ 2 = Real.exp (2 * τ) * ‖x - μ s‖ ^ 2 := by
    have harg : -B * -(t - s) / 2 = -(-B * (t - s) / 2) := by ring
    rw [normSq_eq_coord, normSq_eq_coord]
    simp only [x_y, μ, τ, spatialRotU_eq_rotMat, toEuclideanLin_rotMat, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      harg, Real.cos_neg, Real.sin_neg]
    set θ : ℝ := -B * (t - s) / 2
    have hE : Real.exp (-t + s) = (Real.exp (t - s))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hE_ne : Real.exp (t - s) ≠ 0 := (Real.exp_pos _).ne'
    have he2_split : Real.exp (t * 2 - s * 2) = Real.exp (t - s) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 :=
      eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)
    ring_nf
    rw [hsin2, he2_split, hE]
    field_simp [hE_ne]
    ring
  have hinner_rel : inner ℝ (spatialDriftFrictional B y) (y - x_y) =
      Real.exp (2 * τ) *
        inner ℝ (x - μ s) (-(Real.exp (-τ) • Matrix.toEuclideanLin (spatialRotU B τ)
          (spatialDriftFrictional B y))) := by
    have harg : -B * -(t - s) / 2 = -(-B * (t - s) / 2) := by ring
    rw [inner_eq_coord, inner_eq_coord]
    simp only [x_y, μ, τ, spatialRotU_eq_rotMat, toEuclideanLin_rotMat,
      spatialDriftFrictional, spatialRotDrift, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      harg, Real.cos_neg, Real.sin_neg]
    have hsin2 : Real.sin (-B * (t - s) / 2) ^ 2 = 1 - Real.cos (-B * (t - s) / 2) ^ 2 :=
      eq_sub_of_add_eq (Real.sin_sq_add_cos_sq _)
    have he2_split : Real.exp (2 * (t - s)) = Real.exp (t - s) * Real.exp (t - s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hE : Real.exp (-t + s) = (Real.exp (t - s))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hE_ne : Real.exp (t - s) ≠ 0 := (Real.exp_pos _).ne'
    ring_nf
    ring_nf at hsin2 he2_split
    rw [hsin2, he2_split, hE]
    field_simp [hE_ne]
    ring
  have h_eq_s : (fun s' ↦ spatialTransitionPdfFrictional B y s' x t) =
      fun s' ↦ c * gaussKernel (a s') (μ s') x := by
    ext s'
    simp only [spatialTransitionPdfFrictional, gaussKernel_apply, c, a, μ]
    rw [rpow_pi_mul_neg_three_halves]
    ring
  rw [h_eq_s]
  convert hdt using 1
  rw [hlap_y, hgrad_y, hp_eq, inner_smul_right, hnorm_rel, hinner_rel]
  dsimp [a, a_y, τ]
  have he_pos : Real.exp (2 * (t - s)) ≠ 0 := (Real.exp_pos _).ne'
  set u : ℝ := 1 - Real.exp (-2 * (t - s))
  have hu_ne : u ≠ 0 := h1sub_ne
  have hu_sq : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
  have hneg2 : -(2 * (t - s)) = -2 * (t - s) := by ring
  field_simp [hu_ne, hu_sq, he_pos]
  dsimp [u]
  rw [hneg2]
  have hE2 : Real.exp (-(t * 2) + s * 2) = (Real.exp (t * 2 - s * 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hE2_ne : Real.exp (t * 2 - s * 2) ≠ 0 := (Real.exp_pos _).ne'
  ring_nf
  rw [hE2]
  field_simp [hE2_ne]
  ring

/-- Auxiliary potential $\mathcal{V}(\vec{x}) = \frac{1}{2}(\|\vec{F}(\vec{x})\|^2 - 3)$ for
the spatial frictional drift $\vec{F}(\vec{x}) = \vec{A}(\vec{x}) - \vec{x}$. -/
noncomputable def spatialAuxPotentialFrictional (B : ℝ) (x : Vec3) : ℝ :=
  (1 / 2) * (‖spatialDriftFrictional B x‖ ^ 2 - 3)

theorem spatialAuxPotentialFrictional_eq (B : ℝ) (x : Vec3) :
    spatialAuxPotentialFrictional B x =
      ((B ^ 2 + 4) / 8) * (x 0 ^ 2 + x 1 ^ 2) + (1 / 2) * (x 2 ^ 2 - 3) := by
  simp only [spatialAuxPotentialFrictional, spatialDriftFrictional, spatialRotDrift,
    normSq_eq_coord, PiLp.sub_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring

theorem ellipsoid_zero_locus_iff (B : ℝ) (x : Vec3) :
    spatialAuxPotentialFrictional B x = 0 ↔
      ((B ^ 2 + 4) / 4) * (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2 = 3 := by
  rw [spatialAuxPotentialFrictional_eq]
  constructor <;> intro h <;> linarith

theorem ellipsoid_interior_neg (B : ℝ) (x : Vec3)
    (hx : ((B ^ 2 + 4) / 4) * (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2 < 3) :
    spatialAuxPotentialFrictional B x < 0 := by
  rw [spatialAuxPotentialFrictional_eq]
  linarith

theorem ellipsoid_exterior_pos (B : ℝ) (x : Vec3)
    (hx : 3 < ((B ^ 2 + 4) / 4) * (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2) :
    0 < spatialAuxPotentialFrictional B x := by
  rw [spatialAuxPotentialFrictional_eq]
  linarith

/-- Verification for Section 5.3, Eq. (63) of `arXiv:2302.10154v5`: the third conjunct shows that
the $[\pi(t - s)]^{-3/2}$ prefactor in Eq. (63) disagrees with the $B = 0$ specialization of
Eq. (58) at $s = 0, t = 1$; the first two conjuncts record time-homogeneity violations for the
unshifted-$t$ expressions from earlier (`v1`) drafts that were corrected to $(t - s)$ in `v5`. -/
theorem errata_eq47_eq50_time_homogeneity :
    let compiled47 := fun (B : ℝ) (y : Vec3) (s : ℝ) (x : Vec3) (t : ℝ) ↦
      (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(3 : ℝ) / 2) *
        Real.exp (-‖x - Real.exp (-(t - s)) • Matrix.toEuclideanLin (spatialRotU B (t - s)) y‖ ^ 2 /
          (1 - Real.exp (-2 * t)))
    let compiled51 := fun (y : Vec3) (s : ℝ) (x : Vec3) (t : ℝ) ↦
      (Real.pi * (t - s)) ^ (-(3 : ℝ) / 2) *
        Real.exp (-‖x - Real.exp (-t) • y‖ ^ 2 / (1 - Real.exp (-2 * t)))
    compiled47 0 0 1 0 2 ≠ compiled47 0 0 0 0 (2 - 1) ∧
      compiled51 (vec3 1 0 0) 1 0 2 ≠ compiled51 (vec3 1 0 0) 0 0 (2 - 1) ∧
      compiled51 0 0 0 1 ≠ spatialTransitionPdfFrictional 0 0 0 0 1 := by
  dsimp only
  have he2_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have he2_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he4_pos : 0 < Real.exp (-4) := Real.exp_pos (-4)
  have he4_lt : Real.exp (-4) < Real.exp (-2) := Real.exp_lt_exp.mpr (by norm_num)
  have h1sub4 : 0 < 1 - Real.exp (-2 * 2) := by
    rw [sub_pos, Real.exp_lt_one_iff]; norm_num
  have h1sub2 : 0 < 1 - Real.exp (-2 * (2 - 1)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [smul_zero, map_zero, sub_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      neg_zero, zero_div, Real.exp_zero, mul_one]
    intro heq
    have hpow := Real.rpow_left_inj
      (by positivity : (0 : ℝ) ≤ Real.pi * (1 - Real.exp (-2 * 2)))
      (by positivity : (0 : ℝ) ≤ Real.pi * (1 - Real.exp (-2 * (2 - 1))))
      (by norm_num : (-(3 : ℝ) / 2) ≠ 0)
    rw [hpow] at heq
    have hcancel : 1 - Real.exp (-2 * 2) = 1 - Real.exp (-2 * (2 - 1)) :=
      mul_left_cancel₀ Real.pi_ne_zero heq
    norm_num at hcancel
  · have hpref : (Real.pi * (2 - 1)) ^ (-(3 : ℝ) / 2) =
        (Real.pi * (2 - 1 - 0)) ^ (-(3 : ℝ) / 2) := by norm_num
    have hpref_pos : 0 < (Real.pi * (2 - 1)) ^ (-(3 : ℝ) / 2) := by positivity
    rw [← hpref]
    intro heq
    have hexp := mul_left_cancel₀ hpref_pos.ne' heq
    have harg := Real.exp_injective hexp
    have hnorm1 : ‖(0 : Vec3) - Real.exp (-2) • vec3 1 0 0‖ ^ 2 = Real.exp (-2) ^ 2 := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos he2_pos,
        mul_pow, normSq_vec3]
      norm_num
    have hnorm2 : ‖(0 : Vec3) - Real.exp (-(2 - 1)) • vec3 1 0 0‖ ^ 2 =
        Real.exp (-(2 - 1)) ^ 2 := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), mul_pow, normSq_vec3]
      norm_num
    rw [hnorm1, hnorm2] at harg
    have h4 : Real.exp (-2) ^ 2 = Real.exp (-4) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(2 - 1)) ^ 2 = Real.exp (-2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hd1 : 1 - Real.exp (-2 * 2) = 1 - Real.exp (-4) := by norm_num
    have hd2 : 1 - Real.exp (-2 * (2 - 1)) = 1 - Real.exp (-2) := by norm_num
    rw [h4, h2, hd1, hd2] at harg
    have h1m4 : 1 - Real.exp (-4) ≠ 0 := by linarith
    have h1m2 : 1 - Real.exp (-2) ≠ 0 := by linarith
    field_simp [h1m4, h1m2] at harg
    nlinarith
  · simp only [spatialTransitionPdfFrictional, sub_zero, smul_zero, map_zero, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
    intro heq
    have h1m2_pos : 0 < 1 - Real.exp (-2) := by linarith
    have hpow := Real.rpow_left_inj
      (by positivity : (0 : ℝ) ≤ Real.pi)
      (by positivity : (0 : ℝ) ≤ Real.pi * (1 - Real.exp (-2)))
      (by norm_num : (-(3 : ℝ) / 2) ≠ 0)
    rw [hpow] at heq
    have hcancel : (1 : ℝ) = 1 - Real.exp (-2) := by
      have : Real.pi * 1 = Real.pi * (1 - Real.exp (-2)) := by linarith
      exact mul_left_cancel₀ Real.pi_ne_zero this
    linarith

/-! ### Section 5.3: Harmonic Oscillator Mehler Kernel and Ground State -/

/-- Mehler integral kernel $k(\vec{y}, \vec{x}, t)$ of the 3D harmonic oscillator semigroup
$\exp(-t H)$ with $H = \frac{1}{2}(-\Delta + \|\vec{x}\|^2)$. -/
noncomputable def mehlerKernel (y x : Vec3) (t : ℝ) : ℝ :=
  Real.exp (-3 * t / 2) * (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(3 : ℝ) / 2) *
    Real.exp ((1 / 2) * (‖x‖ ^ 2 - ‖y‖ ^ 2) -
      ‖x - Real.exp (-t) • y‖ ^ 2 / (1 - Real.exp (-2 * t)))

theorem mehlerKernel_eq_sinh_cosh {t : ℝ} (ht : 0 < t) (y x : Vec3) :
    mehlerKernel y x t =
      (2 * Real.pi * Real.sinh t) ^ (-(3 : ℝ) / 2) *
        Real.exp (-((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh t - 2 * inner ℝ x y) /
          (2 * Real.sinh t)) := by
  have h1sub : 0 < 1 - Real.exp (-2 * t) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hsinh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hsinh_ne : Real.sinh t ≠ 0 := hsinh_pos.ne'
  have h1sub_ne : 1 - Real.exp (-2 * t) ≠ 0 := h1sub.ne'
  simp only [mehlerKernel]
  have hpref : Real.exp (-3 * t / 2) * (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(3 : ℝ) / 2) =
      (2 * Real.pi * Real.sinh t) ^ (-(3 : ℝ) / 2) := by
    have hident : 2 * Real.pi * Real.sinh t =
        Real.exp t * (Real.pi * (1 - Real.exp (-2 * t))) := by
      rw [Real.sinh_eq]
      have he : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination Real.pi * he
    rw [hident, Real.mul_rpow (Real.exp_pos t).le (by positivity), ← Real.exp_mul]
    congr 2
    ring
  have hexp_eq : (1 / 2) * (‖x‖ ^ 2 - ‖y‖ ^ 2) -
      ‖x - Real.exp (-t) • y‖ ^ 2 / (1 - Real.exp (-2 * t)) =
      -((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh t - 2 * inner ℝ x y) / (2 * Real.sinh t) := by
    have hnorm : ‖x - Real.exp (-t) • y‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * Real.exp (-t) * inner ℝ x y + Real.exp (-2 * t) * ‖y‖ ^ 2 := by
      rw [normSq_eq_coord, normSq_eq_coord, normSq_eq_coord, inner_eq_coord]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have he2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      linear_combination (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * he2
    rw [hnorm, Real.sinh_eq, Real.cosh_eq]
    have he_inv : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have he_m2 : Real.exp (-2 * t) * Real.exp t = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    set u : ℝ := 1 - Real.exp (-2 * t)
    set v : ℝ := Real.exp t - Real.exp (-t)
    have hu_ne : u ≠ 0 := h1sub_ne
    have hv_ne : v ≠ 0 := by
      have : v = 2 * Real.sinh t := by dsimp [v]; rw [Real.sinh_eq]; ring
      rw [this]; exact mul_ne_zero two_ne_zero hsinh_ne
    have h2sinh : 2 * (v / 2) ≠ 0 := by
      have : 2 * (v / 2) = v := by ring
      rw [this]; exact hv_ne
    have hneg2 : -(2 * t) = -2 * t := by ring
    field_simp [hu_ne, hv_ne, h2sinh]
    dsimp [u, v]
    rw [hneg2]
    have he_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    apply sub_eq_zero.mp
    calc _ = (-2) * ‖x‖ ^ 2 * (Real.exp (-2 * t) * Real.exp t - Real.exp (-t)) +
             (-2) * ‖y‖ ^ 2 * (Real.exp (-2 * t) * Real.exp t - Real.exp (-t)) +
             inner ℝ x y * (4 * (Real.exp (-2 * t) - Real.exp (-t) ^ 2) +
               4 * (Real.exp (-t) * Real.exp t - 1)) := by ring
      _ = 0 := by rw [he_inv, he_m2, he_sq]; ring
  rw [hpref, hexp_eq]

/-- Euclidean harmonic oscillator semigroup PDE
$\partial_t k(\vec{y}, \vec{x}, t) = -H_{\vec{x}} k(\vec{y}, \vec{x}, t) =
\frac{1}{2}\Delta_{\vec{x}} k(\vec{y}, \vec{x}, t) -
\frac{1}{2}\|\vec{x}\|^2 k(\vec{y}, \vec{x}, t)$
for the Mehler kernel ($t > 0$, Section 5.3, Eq. (65), of `arXiv:2302.10154v5`). -/
theorem mehlerKernel_solves_pde {t : ℝ} (ht : 0 < t) (y x : Vec3) :
    HasDerivAt (fun s ↦ mehlerKernel y x s)
      ((1 / 2 : ℝ) * laplacian (fun z ↦ mehlerKernel y z t) x -
        (1 / 2 : ℝ) * ‖x‖ ^ 2 * mehlerKernel y x t) t := by
  have hsinh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hsinh_ne : Real.sinh t ≠ 0 := hsinh_pos.ne'
  have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hcosh_ne : Real.cosh t ≠ 0 := hcosh_pos.ne'
  let a : ℝ := 2 * Real.sinh t / Real.cosh t
  let μ : Vec3 := (1 / Real.cosh t) • y
  let C : ℝ := Real.pi ^ (-(3 : ℝ) / 2) * (Real.cosh t) ^ (-(3 : ℝ) / 2) *
    Real.exp (-(Real.sinh t / Real.cosh t) * ‖y‖ ^ 2 / 2)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hz_rep : (fun z ↦ mehlerKernel y z t) = fun z ↦ C * gaussKernel a μ z := by
    ext z
    rw [mehlerKernel_eq_sinh_cosh ht y z]
    simp only [gaussKernel_apply, C, a, μ]
    have hpow : (2 * Real.pi * Real.sinh t) ^ (-(3 : ℝ) / 2) =
        Real.pi ^ (-(3 : ℝ) / 2) * (Real.cosh t) ^ (-(3 : ℝ) / 2) *
          (2 * Real.sinh t / Real.cosh t) ^ (-(3 : ℝ) / 2) := by
      have hprod : 2 * Real.pi * Real.sinh t =
          Real.pi * (Real.cosh t * (2 * Real.sinh t / Real.cosh t)) := by
        field_simp [hcosh_ne]
      rw [hprod, Real.mul_rpow Real.pi_pos.le (by positivity),
        Real.mul_rpow hcosh_pos.le (by positivity), mul_assoc]
    have hnorm : ‖z - (1 / Real.cosh t) • y‖ ^ 2 =
        ‖z‖ ^ 2 - 2 * (1 / Real.cosh t) * inner ℝ z y + (1 / Real.cosh t) ^ 2 * ‖y‖ ^ 2 := by
      rw [normSq_eq_coord, normSq_eq_coord, normSq_eq_coord, inner_eq_coord]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hcs := Real.cosh_sq_sub_sinh_sq t
    have hcosh2 : Real.cosh t ^ 2 = 1 + Real.sinh t ^ 2 := by linarith [hcs]
    have hexp_arg : -((‖z‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh t - 2 * inner ℝ z y) /
          (2 * Real.sinh t) =
        -(Real.sinh t / Real.cosh t) * ‖y‖ ^ 2 / 2 +
          -‖z - (1 / Real.cosh t) • y‖ ^ 2 / (2 * Real.sinh t / Real.cosh t) := by
      rw [hnorm]
      field_simp [hsinh_ne, hcosh_ne]
      ring_nf
      rw [hcosh2]
      ring
    rw [hpow, hexp_arg, Real.exp_add]
    ring
  have hlap_x : laplacian (fun z ↦ mehlerKernel y z t) x =
      mehlerKernel y x t * (4 * ‖x - μ‖ ^ 2 / a ^ 2 - 6 / a) := by
    have h0 := (congrFun hz_rep x).symm
    rw [hz_rep, laplacian_const_mul_gaussKernel _ _ ha_ne, laplacian_gaussKernel ha_ne, ← h0]
    ring
  have hs_ev : (fun s ↦ mehlerKernel y x s) =ᶠ[nhds t]
      fun s ↦ (2 * Real.pi * Real.sinh s) ^ (-(3 : ℝ) / 2) *
        Real.exp (-((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh s - 2 * inner ℝ x y) /
          (2 * Real.sinh s)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact mehlerKernel_eq_sinh_cosh hs y x
  let f1 : ℝ → ℝ := fun s ↦ (2 * Real.pi * Real.sinh s) ^ (-(3 : ℝ) / 2)
  let g : ℝ → ℝ := fun s ↦ -((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh s - 2 * inner ℝ x y) /
    (2 * Real.sinh s)
  have hf1 : HasDerivAt f1
      ((-(3 : ℝ) / 2) * (2 * Real.pi * Real.sinh t) ^ (-(3 : ℝ) / 2 - 1) *
        (2 * Real.pi * Real.cosh t)) t := by
    have hinner : HasDerivAt (fun s ↦ 2 * Real.pi * Real.sinh s) (2 * Real.pi * Real.cosh t) t :=
      (Real.hasDerivAt_sinh t).const_mul (2 * Real.pi)
    exact (Real.hasDerivAt_rpow_const (Or.inl (by positivity : 2 * Real.pi * Real.sinh t ≠ 0))).comp
      t hinner
  have hg : HasDerivAt g
      ((-(‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.sinh t * (2 * Real.sinh t) -
          -((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh t - 2 * inner ℝ x y) * (2 * Real.cosh t)) /
        (2 * Real.sinh t) ^ 2) t := by
    have hnum : HasDerivAt
        (fun s ↦ -((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh s - 2 * inner ℝ x y))
        (-(‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.sinh t) t := by
      have h1 := ((Real.hasDerivAt_cosh t).const_mul (‖x‖ ^ 2 + ‖y‖ ^ 2)).sub_const
        (2 * inner ℝ x y)
      convert h1.neg using 1
      ring
    have hden : HasDerivAt (fun s ↦ 2 * Real.sinh s) (2 * Real.cosh t) t :=
      (Real.hasDerivAt_sinh t).const_mul 2
    exact hnum.div hden (mul_ne_zero two_ne_zero hsinh_ne)
  have hprod := hf1.mul (hg.exp)
  have hdt : HasDerivAt (fun s ↦ mehlerKernel y x s)
      ((-(3 : ℝ) / 2) * (2 * Real.pi * Real.sinh t) ^ (-(3 : ℝ) / 2 - 1) *
          (2 * Real.pi * Real.cosh t) * Real.exp (g t) +
        f1 t * (Real.exp (g t) *
          ((-(‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.sinh t * (2 * Real.sinh t) -
              -((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh t - 2 * inner ℝ x y) * (2 * Real.cosh t)) /
            (2 * Real.sinh t) ^ 2))) t :=
    hprod.congr_of_eventuallyEq hs_ev
  convert hdt using 1
  rw [hlap_x, mehlerKernel_eq_sinh_cosh ht y x]
  have hnorm_x : ‖x - μ‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * (1 / Real.cosh t) * inner ℝ x y + (1 / Real.cosh t) ^ 2 * ‖y‖ ^ 2 := by
    dsimp [μ]
    rw [normSq_eq_coord, normSq_eq_coord, normSq_eq_coord, inner_eq_coord]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hrpow_split : (2 * Real.pi * Real.sinh t) ^ (-(3 : ℝ) / 2 - 1) =
      (2 * Real.pi * Real.sinh t) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * Real.sinh t)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_neg_one]
  rw [hrpow_split, hnorm_x]
  dsimp [f1, g, a]
  have h2pi_sinh : 2 * Real.pi * Real.sinh t ≠ 0 := by positivity
  have h2sinh : 2 * Real.sinh t ≠ 0 := mul_ne_zero two_ne_zero hsinh_ne
  have h2sinh_sq : (2 * Real.sinh t) ^ 2 ≠ 0 := pow_ne_zero 2 h2sinh
  have ha_val : 2 * Real.sinh t / Real.cosh t ≠ 0 := ha_ne
  have ha_sq : (2 * Real.sinh t / Real.cosh t) ^ 2 ≠ 0 := pow_ne_zero 2 ha_val
  have hcs := Real.cosh_sq_sub_sinh_sq t
  have hcosh2 : Real.cosh t ^ 2 = 1 + Real.sinh t ^ 2 := by linarith [hcs]
  field_simp [h2pi_sinh, h2sinh, h2sinh_sq, ha_val, ha_sq, hcosh_ne, hsinh_ne]
  ring_nf
  rw [hcosh2]
  ring

/-- Normalized $L^2(\mathbb{R}^3)$ ground state
$\Phi_1(\vec{x}) = \pi^{-3/4} e^{-\|\vec{x}\|^2 / 2}$ of the 3D harmonic oscillator Hamiltonian
$H = \frac{1}{2}(-\Delta + \|\vec{x}\|^2)$. -/
noncomputable def harmonicGroundState (x : Vec3) : ℝ :=
  Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-‖x‖ ^ 2 / 2)

theorem harmonicGroundState_eigenvalue (x : Vec3) :
    (1 / 2) * (-laplacian harmonicGroundState x + ‖x‖ ^ 2 * harmonicGroundState x) =
      (3 / 2) * harmonicGroundState x := by
  have hg : harmonicGroundState =
      fun z ↦ (Real.pi ^ (-(3 : ℝ) / 4) / (2 : ℝ) ^ (-(3 : ℝ) / 2)) * gaussKernel 2 0 z := by
    ext z
    simp only [harmonicGroundState, gaussKernel_apply, sub_zero]
    have h2 : (2 : ℝ) ^ (-(3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    field_simp [h2]
  have hlap : laplacian harmonicGroundState x =
      (‖x‖ ^ 2 - 3) * harmonicGroundState x := by
    rw [hg, laplacian_const_mul_gaussKernel _ _ two_ne_zero, laplacian_gaussKernel two_ne_zero]
    simp only [gaussKernel_apply, sub_zero]
    have h2 : (2 : ℝ) ^ (-(3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    field_simp [h2]
    ring
  rw [hlap]
  ring

theorem spatialOu_eq_mehler_groundState (s t : ℝ) (y x : Vec3) :
    spatialTransitionPdfFrictional 0 y s x t =
      Real.exp (3 * (t - s) / 2) * mehlerKernel y x (t - s) *
        (harmonicGroundState x / harmonicGroundState y) := by
  simp only [spatialTransitionPdfFrictional, mehlerKernel, harmonicGroundState,
    spatialRotU_eq_rotMat]
  have hrot : rotMat (-0 * (t - s) / 2) = 1 := by
    have : -0 * (t - s) / 2 = 0 := by ring
    rw [this, rotMat_zero]
  have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) y = y := by
    simp
  rw [hrot, h1]
  have hpi : Real.pi ^ (-(3 : ℝ) / 4) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hexp_y : Real.exp (-‖y‖ ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  have he_cancel : Real.exp (3 * (t - s) / 2) * Real.exp (-3 * (t - s) / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hratio : Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-‖x‖ ^ 2 / 2) /
      (Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-‖y‖ ^ 2 / 2)) =
      Real.exp (-(1 / 2) * (‖x‖ ^ 2 - ‖y‖ ^ 2)) := by
    field_simp [hpi, hexp_y]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hratio]
  calc
    (Real.pi * (1 - Real.exp (-2 * (t - s)))) ^ (-(3 : ℝ) / 2) *
        Real.exp (-‖x - Real.exp (-(t - s)) • y‖ ^ 2 / (1 - Real.exp (-2 * (t - s)))) =
      (Real.exp (3 * (t - s) / 2) * Real.exp (-3 * (t - s) / 2)) *
        ((Real.pi * (1 - Real.exp (-2 * (t - s)))) ^ (-(3 : ℝ) / 2) *
          (Real.exp ((1 / 2) * (‖x‖ ^ 2 - ‖y‖ ^ 2) -
              ‖x - Real.exp (-(t - s)) • y‖ ^ 2 / (1 - Real.exp (-2 * (t - s)))) *
            Real.exp (-(1 / 2) * (‖x‖ ^ 2 - ‖y‖ ^ 2)))) := by
      rw [he_cancel, one_mul, ← Real.exp_add]
      congr 2
      ring
    _ = Real.exp (3 * (t - s) / 2) *
          (Real.exp (-3 * (t - s) / 2) *
            (Real.pi * (1 - Real.exp (-2 * (t - s)))) ^ (-(3 : ℝ) / 2) *
            Real.exp ((1 / 2) * (‖x‖ ^ 2 - ‖y‖ ^ 2) -
              ‖x - Real.exp (-(t - s)) • y‖ ^ 2 / (1 - Real.exp (-2 * (t - s))))) *
          Real.exp (-(1 / 2) * (‖x‖ ^ 2 - ‖y‖ ^ 2)) := by ring

/-- Counterexample for Section 5.3 (prose following Eq. (64) of `arXiv:2302.10154v5`):
$\Phi_{1,\mathrm{compiled}}(\vec{x}) = \pi^{-3/2} e^{-\|\vec{x}\|^2}$
fails both the ground-state eigenvalue equation $\frac{1}{2}(-\Delta + \|\vec{x}\|^2)\Phi_1 =
\frac{3}{2}\Phi_1$ (at $\vec{x} = \vec{0}$) and the ground-state similarity identity at
$\vec{y} = \vec{0}, \vec{x} = (1, 0, 0)$. -/
theorem errata_sec53_ground_state_normalization :
    let phiCompiled := fun x : Vec3 ↦ Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2)
    let x₀ := vec3 1 0 0
    (1 / 2) * (-laplacian phiCompiled 0 + ‖(0 : Vec3)‖ ^ 2 * phiCompiled 0) ≠
        (3 / 2) * phiCompiled 0 ∧
      spatialTransitionPdfFrictional 0 0 0 x₀ 1 ≠
        Real.exp (3 * (1 - 0) / 2) * mehlerKernel 0 x₀ (1 - 0) *
          (phiCompiled x₀ / phiCompiled 0) := by
  dsimp only
  have hphi : (fun x : Vec3 ↦ Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2)) =
      fun x ↦ Real.pi ^ (-(3 : ℝ) / 2) * gaussKernel 1 0 x := by
    ext x; simp [gaussKernel_apply]
  have hlap : laplacian (fun x : Vec3 ↦ Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2)) 0 =
      Real.pi ^ (-(3 : ℝ) / 2) * (-6) := by
    rw [hphi, laplacian_const_mul_gaussKernel _ _ one_ne_zero, laplacian_gaussKernel one_ne_zero]
    simp [gaussKernel_apply]
  refine ⟨?_, ?_⟩
  · rw [hlap]
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), neg_zero, Real.exp_zero, mul_one,
      zero_mul, add_zero]
    intro heq
    have hpos : 0 < Real.pi ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos (-(3 : ℝ) / 2)
    linarith
  · rw [spatialOu_eq_mehler_groundState]
    have hmeh_pos : 0 < Real.exp (3 * (1 - 0) / 2) * mehlerKernel 0 (vec3 1 0 0) (1 - 0) := by
      simp only [mehlerKernel, normSq_vec3, norm_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0),
        add_zero, sub_zero, smul_zero]
      have h1sub : 0 < 1 - Real.exp (-2 * 1) := by
        rw [sub_pos, Real.exp_lt_one_iff]; norm_num
      exact mul_pos (Real.exp_pos _)
        (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (mul_pos Real.pi_pos h1sub) _))
          (Real.exp_pos _))
    intro heq
    have hrat := mul_left_cancel₀ hmeh_pos.ne' heq
    simp only [harmonicGroundState, normSq_vec3, norm_zero, one_pow,
      zero_pow (by norm_num : 2 ≠ 0), add_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at hrat
    have hpi4 : Real.pi ^ (-(3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hpi2 : Real.pi ^ (-(3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    field_simp [hpi4, hpi2] at hrat
    have : Real.exp (-1) = Real.exp (-1 / 2) := by linarith
    have hinj := Real.exp_injective this
    linarith

/-! ### Additional Section 5 Identities: Matrix Exponential, Operators, and Unit Integrals -/

/-- Matrix action $\vec{A}(\vec{x}) = +\Lambda\vec{x}$ for the spatial rotational drift
(Section 5.1, Eq. (53), of `arXiv:2302.10154v5`). -/
theorem spatialRotDrift_eq_mulVec (B : ℝ) (x : Vec3) :
    spatialRotDrift B x = Matrix.toEuclideanLin (spatialRotMat B) x := by
  apply vec3_ext
  · simp [spatialRotDrift, toEuclideanLin_apply_coord, spatialRotMat]; ring
  · simp [spatialRotDrift, toEuclideanLin_apply_coord, spatialRotMat]
  · simp [spatialRotDrift, toEuclideanLin_apply_coord, spatialRotMat]

/-- Matrix exponential identity $\exp(+t\Lambda) = U(t)$ for the spatial rotational generator
$\vec{A}(\vec{x}) = +\Lambda\vec{x}$ (Section 5.1, Eqs. (53)–(55), of `arXiv:2302.10154v5`). -/
theorem exp_smul_spatialRotMat (B t : ℝ) :
    NormedSpace.exp (t • spatialRotMat B) = spatialRotU B t := by
  let Λ : Matrix (Fin 3) (Fin 3) ℝ := spatialRotMat B
  let C : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
  let D : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  have hdecomp : ∀ u : ℝ,
      rotMat (-(B / 2) * u) = Real.cos ((B / 2) * u) • C + Real.sin ((B / 2) * u) • S + D := by
    intro u
    have hneg : -(B / 2) * u = -((B / 2) * u) := by ring
    ext i j
    rw [hneg]
    fin_cases i <;> fin_cases j <;>
      simp [rotMat_apply, C, S, D, Real.cos_neg, Real.sin_neg]
  have hderiv_rot : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ rotMat (-(B / 2) * u)) (Λ * rotMat (-(B / 2) * s)) s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ ↦ (B / 2) * u) (B / 2) s := by
      simpa using (hasDerivAt_id s).const_mul (B / 2)
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos ((B / 2) * u))
        (-Real.sin ((B / 2) * s) * (B / 2)) s :=
      (Real.hasDerivAt_cos ((B / 2) * s)).comp s hlin
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin ((B / 2) * u))
        (Real.cos ((B / 2) * s) * (B / 2)) s :=
      (Real.hasDerivAt_sin ((B / 2) * s)).comp s hlin
    have hsum := ((hcos.smul_const C).add (hsin.smul_const S)).add_const D
    dsimp only [Pi.add_apply] at hsum
    have hfun : (fun u : ℝ ↦ Real.cos ((B / 2) * u) • C + Real.sin ((B / 2) * u) • S + D) =
        fun u ↦ rotMat (-(B / 2) * u) := funext fun u ↦ (hdecomp u).symm
    rw [hfun] at hsum
    refine hsum.congr_deriv ?_
    have hneg : -(B / 2) * s = -((B / 2) * s) := by ring
    ext i j
    rw [hneg]
    fin_cases i <;> fin_cases j <;>
      simp [Λ, spatialRotMat, rotMat_apply, C, S, Matrix.mul_apply, Fin.sum_univ_three,
        Real.cos_neg, Real.sin_neg] <;>
      ring
  have hderiv_prod : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-Λ)) * rotMat (-(B / 2) * u)) 0 s := by
    intro s
    have hmul := (hasDerivAt_exp_smul_const (-Λ) s).mul (hderiv_rot s)
    refine hmul.congr_deriv ?_
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv_prod s).differentiableAt) (fun s ↦ (hderiv_prod s).deriv) t 0
  have h0 : NormedSpace.exp ((0 : ℝ) • (-Λ)) * rotMat (-(B / 2) * 0) = 1 := by
    have hrot0 : rotMat (-(B / 2) * 0) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat_apply]
    rw [zero_smul, NormedSpace.exp_zero, hrot0, mul_one]
  rw [h0] at hconst
  have hsmul : t • (-Λ) = (-t) • Λ := by
    simp only [neg_smul, smul_neg]
  have hnegt : -(B / 2) * t = -((B / 2) * t) := by ring
  rw [hsmul] at hconst
  have hexp_inv : NormedSpace.exp (t • Λ) * NormedSpace.exp ((-t) • Λ) = 1 := by
    have hcomm : Commute (t • Λ) ((-t) • Λ) := by
      simp [Commute, SemiconjBy]
    have hadd := NormedSpace.exp_add_of_commute hcomm
    calc NormedSpace.exp (t • Λ) * NormedSpace.exp ((-t) • Λ)
        = NormedSpace.exp (t • Λ + (-t) • Λ) := hadd.symm
      _ = NormedSpace.exp ((0 : ℝ) • Λ) := by rw [← add_smul, add_neg_cancel]
      _ = 1 := by rw [zero_smul, NormedSpace.exp_zero]
  rw [spatialRotU_eq_rotMat]
  have harg : -B * t / 2 = -((B / 2) * t) := by ring
  rw [harg]
  calc NormedSpace.exp (t • spatialRotMat B)
      = NormedSpace.exp (t • Λ) * (NormedSpace.exp ((-t) • Λ) * rotMat (-(B / 2) * t)) := by
          rw [hconst, mul_one]
    _ = (NormedSpace.exp (t • Λ) * NormedSpace.exp ((-t) • Λ)) * rotMat (-(B / 2) * t) := by
          rw [Matrix.mul_assoc]
    _ = 1 * rotMat (-((B / 2) * t)) := by rw [hexp_inv, hnegt]
    _ = rotMat (-((B / 2) * t)) := one_mul _

/-- Minimal-coupling decomposition of $L^*$ for the frictionless spatial rotational drift
(Section 5.1, Eq. (56), of `arXiv:2302.10154v5`). -/
theorem fokkerPlanckOp_spatialRotDrift_eq {B : ℝ} {ρ : Vec3 → ℝ} {x : Vec3}
    (hρ : ContDiffAt ℝ 2 ρ x) :
    fokkerPlanckOp (1 / 2) (spatialRotDrift B) ρ x =
      (1 / 2 : ℝ) * euclMagSqMinus (spatialRotDrift B) ρ x -
        spatialAuxPotentialFrictionless B x * ρ x := by
  have hA0 : DifferentiableAt ℝ (fun y ↦ spatialRotDrift B y 0) x := by
    have : (fun y ↦ spatialRotDrift B y 0) = fun y ↦ (-B / 2) * y 1 := by
      ext y; simp [spatialRotDrift]; ring
    rw [this]; exact (differentiableAt_coord 1 x).const_mul (-B / 2)
  have hA1 : DifferentiableAt ℝ (fun y ↦ spatialRotDrift B y 1) x := by
    have : (fun y ↦ spatialRotDrift B y 1) = fun y ↦ (B / 2) * y 0 := by
      ext y; simp [spatialRotDrift]
    rw [this]; exact (differentiableAt_coord 0 x).const_mul (B / 2)
  have hA2 : DifferentiableAt ℝ (fun y ↦ spatialRotDrift B y 2) x := by
    have : (fun y ↦ spatialRotDrift B y 2) = fun _ ↦ (0 : ℝ) := by
      ext y; simp [spatialRotDrift]
    rw [this]; exact differentiableAt_const 0
  rw [fokkerPlanckOp_half_eq hρ hA0 hA1 hA2, auxPotential_def, div_spatialRotDrift]
  simp only [spatialAuxPotentialFrictionless]
  ring

/-- Minimal-coupling decomposition of $L$ for the frictionless spatial rotational drift
(Section 5.1, Eq. (56), of `arXiv:2302.10154v5`). -/
theorem diffusionGen_spatialRotDrift_eq {B : ℝ} {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) :
    diffusionGen (1 / 2) (spatialRotDrift B) f x =
      (1 / 2 : ℝ) * euclMagSqPlus (spatialRotDrift B) f x -
        spatialAuxPotentialFrictionless B x * f x := by
  have hA0 : DifferentiableAt ℝ (fun y ↦ spatialRotDrift B y 0) x := by
    have : (fun y ↦ spatialRotDrift B y 0) = fun y ↦ (-B / 2) * y 1 := by
      ext y; simp [spatialRotDrift]; ring
    rw [this]; exact (differentiableAt_coord 1 x).const_mul (-B / 2)
  have hA1 : DifferentiableAt ℝ (fun y ↦ spatialRotDrift B y 1) x := by
    have : (fun y ↦ spatialRotDrift B y 1) = fun y ↦ (B / 2) * y 0 := by
      ext y; simp [spatialRotDrift]
    rw [this]; exact (differentiableAt_coord 0 x).const_mul (B / 2)
  have hA2 : DifferentiableAt ℝ (fun y ↦ spatialRotDrift B y 2) x := by
    have : (fun y ↦ spatialRotDrift B y 2) = fun _ ↦ (0 : ℝ) := by
      ext y; simp [spatialRotDrift]
    rw [this]; exact differentiableAt_const 0
  rw [diffusionGen_half_eq hf hA0 hA1 hA2, auxPotential_def, div_spatialRotDrift]
  simp only [spatialAuxPotentialFrictionless]
  ring

/-- Minimal-coupling decomposition of $L^*$ for the frictional spatial drift
$\vec{F} = \vec{A} - \vec{x}$ (Section 5.2, Eq. (60), of `arXiv:2302.10154v5`). -/
theorem fokkerPlanckOp_spatialDriftFrictional_eq {B : ℝ} {ρ : Vec3 → ℝ} {x : Vec3}
    (hρ : ContDiffAt ℝ 2 ρ x) :
    fokkerPlanckOp (1 / 2) (spatialDriftFrictional B) ρ x =
      (1 / 2 : ℝ) * euclMagSqMinus (spatialDriftFrictional B) ρ x -
        spatialAuxPotentialFrictional B x * ρ x := by
  have hF0 : DifferentiableAt ℝ (fun y ↦ spatialDriftFrictional B y 0) x := by
    have : (fun y ↦ spatialDriftFrictional B y 0) = fun y ↦ (-B / 2) * y 1 - y 0 := by
      ext y; simp [spatialDriftFrictional, spatialRotDrift]; ring
    rw [this]; exact ((differentiableAt_coord 1 x).const_mul (-B / 2)).sub
      (differentiableAt_coord 0 x)
  have hF1 : DifferentiableAt ℝ (fun y ↦ spatialDriftFrictional B y 1) x := by
    have : (fun y ↦ spatialDriftFrictional B y 1) = fun y ↦ (B / 2) * y 0 - y 1 := by
      ext y; simp [spatialDriftFrictional, spatialRotDrift]
    rw [this]; exact ((differentiableAt_coord 0 x).const_mul (B / 2)).sub
      (differentiableAt_coord 1 x)
  have hF2 : DifferentiableAt ℝ (fun y ↦ spatialDriftFrictional B y 2) x := by
    have : (fun y ↦ spatialDriftFrictional B y 2) = fun y ↦ -y 2 := by
      ext y; simp [spatialDriftFrictional, spatialRotDrift]
    rw [this]; exact (differentiableAt_coord 2 x).neg
  rw [fokkerPlanckOp_half_eq hρ hF0 hF1 hF2, auxPotential_def, div_spatialDriftFrictional]
  simp only [spatialAuxPotentialFrictional]
  ring

/-- Zero-magnetism specialization of the spatial auxiliary potential (Section 5.3, Eq. (66), of
`arXiv:2302.10154v5`): $\mathcal{V}(\vec{x}) = \frac{1}{2}\|\vec{x}\|^2 - \frac{3}{2}$ when
$B = 0$. -/
theorem spatialAuxPotential_zero_mag (x : Vec3) :
    spatialAuxPotentialFrictional 0 x = (1 / 2) * ‖x‖ ^ 2 - 3 / 2 := by
  simp only [spatialAuxPotentialFrictional, spatialDriftFrictional, spatialRotDrift]
  have h0 : vec3 ((0 / 2 : ℝ) * -x 1) ((0 / 2 : ℝ) * x 0) 0 = 0 := by
    apply vec3_ext <;> simp
  rw [h0, zero_sub, norm_neg]
  ring

/-- Unit probability normalization $\int_{\mathbb{R}^3} p(\vec{y}, s, \vec{x}, t)\,d^3x = 1$
for the frictionless spatial magnetic transition density ($s < t$). -/
theorem integral_spatialTransitionPdfFrictionless {B s t : ℝ} (hst : s < t) (y : Vec3) :
    ∫ x : Vec3, spatialTransitionPdfFrictionless B y s x t = 1 := by
  have heq : (fun x : Vec3 ↦ spatialTransitionPdfFrictionless B y s x t) =
      fun x ↦ velTransitionPdfFrictionless (1 / 2) (-B / 2) y x (t - s) := by
    ext x
    simp only [spatialTransitionPdfFrictionless, velTransitionPdfFrictionless_apply,
      spatialRotU_eq_rotMat]
    have hc : 4 * Real.pi * (1 / 2) * (t - s) = 2 * Real.pi * (t - s) := by ring
    have hc' : 4 * (1 / 2) * (t - s) = 2 * (t - s) := by ring
    have hang : -B / 2 * (t - s) = -B * (t - s) / 2 := by ring
    rw [hc, hc', hang]
  rw [heq]
  exact integral_velTransitionPdfFrictionless (by norm_num) (sub_pos.mpr hst) (-B / 2) y

/-- Unit probability normalization $\int_{\mathbb{R}^3} p(\vec{y}, s, \vec{x}, t)\,d^3x = 1$
for the frictional spatial magnetic transition density ($s < t$). -/
theorem integral_spatialTransitionPdfFrictional {B s t : ℝ} (hst : s < t) (y : Vec3) :
    ∫ x : Vec3, spatialTransitionPdfFrictional B y s x t = 1 := by
  have heq : (fun x : Vec3 ↦ spatialTransitionPdfFrictional B y s x t) =
      fun x ↦ velTransitionPdfFrictional (1 / 2) 1 (-B / 2) y x (t - s) := by
    ext x
    simp only [spatialTransitionPdfFrictional, velTransitionPdfFrictional_apply,
      spatialRotU_eq_rotMat]
    have hc : 2 * Real.pi * (1 / 2 / 1) * (1 - Real.exp (-2 * 1 * (t - s))) =
        Real.pi * (1 - Real.exp (-2 * (t - s))) := by
      simp only [mul_one]; ring
    have hc' : 2 * (1 / 2 / 1) * (1 - Real.exp (-2 * 1 * (t - s))) =
        1 - Real.exp (-2 * (t - s)) := by
      simp only [mul_one]; ring
    have hang1 : -1 * (t - s) = -(t - s) := by ring
    have hang2 : -B / 2 * (t - s) = -B * (t - s) / 2 := by ring
    rw [hc, hc', hang1, hang2]
  rw [heq]
  exact integral_velTransitionPdfFrictional (by norm_num) zero_lt_one (sub_pos.mpr hst) (-B / 2) y

end Papers.arxiv_2302_10154
