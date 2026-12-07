module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Schlüter, Henning Müller, Sikang Yan, Erik Faust, Ralf Müller, "A Lattice Boltzmann
Method for Elastic Solids Under Plane Strain Deformation", arXiv:2301.00228 (v1),
https://arxiv.org/abs/2301.00228v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_00228.ContinuumElasticity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuum Elastodynamic Wave Witnesses, Helmholtz Potentials, and Shear-Speed Counterexample

Explicit longitudinal and transverse plane-wave solutions of the planar Navier–Cauchy equation,
Helmholtz potential synthesis (`u = ∇Φ + ∇^⊥ Ψ`) of wave-speed Navier–Cauchy solutions from
scalar wave potentials (Section 2 of Schlüter, Müller, Yan, Faust, and Müller,
`arXiv:2301.00228v1`), and a counterexample showing that replacing the shear wave speed
$c_s = \sqrt{\mu/\rho}$ by $\sqrt{\lambda/\rho}$ violates the wave-speed Navier–Cauchy equation
even in the planar energy-coercive regime.
-/

public section

namespace Papers.arxiv_2301_00228

open Elasticity Filter InnerProductSpace
open scoped ContDiff Topology

/-! ### 1. Explicit Plane-Wave Witnesses and Shear-Speed Counterexample -/

section WitnessesAndErrata

/-- Explicit non-degenerate longitudinal plane wave
$\mathbf{u}(\mathbf{x}, t) = (\sin(x_0 - c_d t), 0)$. -/
noncomputable def longitudinalWaveWitness (c_d : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (Real.sin (x 0 - c_d * t)) 0

/-- Definitional unfolding of `longitudinalWaveWitness`. -/
theorem longitudinalWaveWitness_def (c_d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    longitudinalWaveWitness c_d x t = planarRealVecMk (Real.sin (x 0 - c_d * t)) 0 := by
  rw [longitudinalWaveWitness]

/-- Explicit non-degenerate transverse (shear) plane wave
$\mathbf{u}(\mathbf{x}, t) = (0, \sin(x_0 - c_s t))$. -/
noncomputable def transverseWaveWitness (c_s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk 0 (Real.sin (x 0 - c_s * t))

/-- Definitional unfolding of `transverseWaveWitness`. -/
theorem transverseWaveWitness_def (c_s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    transverseWaveWitness c_s x t = planarRealVecMk 0 (Real.sin (x 0 - c_s * t)) := by
  rw [transverseWaveWitness]

private lemma realPartial_const (j : Fin 2) (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    realPartial j (fun _ ↦ c) x = 0 := by
  rw [realPartial_def, fderiv_const_apply]; rfl

private lemma hasFDerivAt_coordZero_sub (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - a)
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0) x := by
  simpa using (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.fun_sub
    (hasFDerivAt_const a x)

private lemma realPartial_sin_sub (j : Fin 2) (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    realPartial j (fun y ↦ Real.sin (y 0 - a)) x = if j = 0 then Real.cos (x 0 - a) else 0 := by
  have hsin := (Real.hasDerivAt_sin (x 0 - a)).comp_hasFDerivAt x (hasFDerivAt_coordZero_sub a x)
  change realPartial j (Real.sin ∘ fun y ↦ y 0 - a) x = _
  rw [hasFDerivAt_realPartial hsin j]
  fin_cases j <;> simp

private lemma realPartial_cos_sub (j : Fin 2) (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    realPartial j (fun y ↦ Real.cos (y 0 - a)) x = if j = 0 then -Real.sin (x 0 - a) else 0 := by
  have hcos := (Real.hasDerivAt_cos (x 0 - a)).comp_hasFDerivAt x (hasFDerivAt_coordZero_sub a x)
  change realPartial j (Real.cos ∘ fun y ↦ y 0 - a) x = _
  rw [hasFDerivAt_realPartial hcos j]
  fin_cases j <;> simp

private lemma realScalarLaplacian_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    realScalarLaplacian (fun _ ↦ c) x = 0 := by
  rw [realScalarLaplacian_def, funext (realPartial_const 0 c), funext (realPartial_const 1 c),
    realPartial_const, realPartial_const, add_zero]

private lemma realScalarLaplacian_sin_sub (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    realScalarLaplacian (fun y ↦ Real.sin (y 0 - a)) x = -Real.sin (x 0 - a) := by
  rw [realScalarLaplacian_def]
  have h0 : realPartial 0 (fun y ↦ Real.sin (y 0 - a)) = fun y ↦ Real.cos (y 0 - a) := by
    ext y; simp [realPartial_sin_sub]
  have h1 : realPartial 1 (fun y ↦ Real.sin (y 0 - a)) = fun _ ↦ 0 := by
    ext y; simp [realPartial_sin_sub]
  rw [h0, h1, realPartial_cos_sub, realPartial_const]
  simp

private lemma timeSecondDeriv_sin_sub (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    timeSecondDeriv (fun y s ↦ Real.sin (y 0 - c * s)) x t = -(c ^ 2 * Real.sin (x 0 - c * t)) := by
  have h1 : ∀ s : ℝ, timeDeriv (fun y r ↦ Real.sin (y 0 - c * r)) x s =
      -c * Real.cos (x 0 - c * s) := fun s ↦ by
    rw [timeDeriv_def]
    have hlin : HasDerivAt (fun r : ℝ ↦ x 0 - c * r) (-c) s := by
      simpa using (hasDerivAt_const s (x 0)).fun_sub ((hasDerivAt_id s).const_mul c)
    have hsin : HasDerivAt (Real.sin ∘ fun r : ℝ ↦ x 0 - c * r)
        (Real.cos (x 0 - c * s) * (-c)) s := (Real.hasDerivAt_sin (x 0 - c * s)).comp s hlin
    change deriv (Real.sin ∘ fun r : ℝ ↦ x 0 - c * r) s = -c * Real.cos (x 0 - c * s)
    simpa [mul_comm] using hsin.deriv
  rw [timeSecondDeriv_def]
  have hfun : timeDeriv (fun y r ↦ Real.sin (y 0 - c * r)) x =
      fun s ↦ -c * Real.cos (x 0 - c * s) := funext h1
  rw [hfun]
  have hlin : HasDerivAt (fun r : ℝ ↦ x 0 - c * r) (-c) t := by
    simpa using (hasDerivAt_const t (x 0)).fun_sub ((hasDerivAt_id t).const_mul c)
  have hcos : HasDerivAt (Real.cos ∘ fun r : ℝ ↦ x 0 - c * r)
      (-Real.sin (x 0 - c * t) * (-c)) t := (Real.hasDerivAt_cos (x 0 - c * t)).comp t hlin
  have h2 := hcos.const_mul (-c)
  change deriv (fun r ↦ -c * (Real.cos ∘ fun y : ℝ ↦ x 0 - c * y) r) t = _
  rw [h2.deriv]
  ring

private lemma timeSecondDeriv_zero_scalar (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    timeSecondDeriv (fun _ _ ↦ (0 : ℝ)) x t = 0 := by
  have h1 : timeDeriv (fun _ _ ↦ (0 : ℝ)) x = fun _ ↦ 0 := funext fun s ↦ by
    rw [timeDeriv_def, deriv_const]
  rw [timeSecondDeriv_def, h1, deriv_const]

private lemma contDiff_transverseWaveWitness_spatial (c_s s : ℝ) :
    ContDiff ℝ 2 (fun y ↦ transverseWaveWitness c_s y s) := by
  have heq : (fun y ↦ transverseWaveWitness c_s y s) =
      fun y ↦ Real.sin (y 0 - c_s * s) • planarRealVecMk 0 1 := by
    ext y i; fin_cases i <;> simp [transverseWaveWitness_def]
  rw [heq]
  have hproj : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - c_s * s) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).contDiff.sub contDiff_const
  exact (Real.contDiff_sin.comp hproj).smul contDiff_const

/-- For $\rho > 0$ and $\mu \ge 0$, the transverse plane wave
`transverseWaveWitness (sWaveSpeed mu rho)` satisfies `SatisfiesNavierCauchyAt lam mu rho`
at every point `(x, t)`. -/
theorem transverseWaveWitness_satisfiesNavierCauchyAt {lam mu rho : ℝ}
    (hrho : 0 < rho) (hmu : 0 ≤ mu) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    SatisfiesNavierCauchyAt lam mu rho (transverseWaveWitness (sWaveSpeed mu rho)) x t := by
  set c_s := sWaveSpeed mu rho
  have hdiv : realDiv (fun y ↦ transverseWaveWitness c_s y t) = fun _ ↦ 0 := by
    ext y
    rw [realDiv_def]
    simp [transverseWaveWitness_def, realPartial_const, realPartial_sin_sub]
  have hlap0 : realScalarLaplacian (fun y ↦ transverseWaveWitness c_s y t 0) x = 0 := by
    simpa [transverseWaveWitness_def] using realScalarLaplacian_const 0 x
  have hlap1 : realScalarLaplacian (fun y ↦ transverseWaveWitness c_s y t 1) x =
      -Real.sin (x 0 - c_s * t) := by
    simpa [transverseWaveWitness_def] using realScalarLaplacian_sin_sub (c_s * t) x
  have htd : timeSecondDeriv (transverseWaveWitness c_s) x t =
      planarRealVecMk 0 (-(c_s ^ 2 * Real.sin (x 0 - c_s * t))) := by
    have hcont : ContDiff ℝ 2 (fun s ↦ transverseWaveWitness c_s x s) := by
      have heq : (fun s ↦ transverseWaveWitness c_s x s) =
          fun s ↦ Real.sin (x 0 - c_s * s) • planarRealVecMk 0 1 := by
        ext s i; fin_cases i <;> simp [transverseWaveWitness_def]
      rw [heq]
      exact (Real.contDiff_sin.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).smul
        contDiff_const
    apply euclideanRealFinTwo_ext
    · rw [timeSecondDeriv_coord_eq hcont.contDiffAt 0]
      simpa [transverseWaveWitness_def] using timeSecondDeriv_zero_scalar x t
    · rw [timeSecondDeriv_coord_eq hcont.contDiffAt 1]
      simpa [transverseWaveWitness_def] using timeSecondDeriv_sin_sub c_s x t
  rw [satisfiesNavierCauchyAt_iff, htd]
  apply euclideanRealFinTwo_ext
  · simp [realLameNavierOp_apply, hdiv, hlap0, realPartial_const]
  · simp only [realLameNavierOp_apply, hdiv, hlap1, realPartial_const, mul_zero, zero_add,
      PiLp.smul_apply, smul_eq_mul, planarRealVecMk_one_apply]
    have hcs2 : rho * c_s ^ 2 = mu := by
      rw [show c_s = sWaveSpeed mu rho from rfl, sWaveSpeed_sq hrho.le hmu]
      exact mul_div_cancel₀ _ hrho.ne'
    calc
      mu * -Real.sin (x 0 - c_s * t) = -(mu * Real.sin (x 0 - c_s * t)) := by ring
      _ = -(rho * c_s ^ 2 * Real.sin (x 0 - c_s * t)) := by rw [hcs2]
      _ = rho * -(c_s ^ 2 * Real.sin (x 0 - c_s * t)) := by ring

/-- For $\rho > 0$ and $\lambda + 2\mu \ge 0$, the longitudinal plane wave
`longitudinalWaveWitness (pWaveSpeed lam mu rho)` satisfies `SatisfiesNavierCauchyAt lam mu rho`
at every point `(x, t)`. -/
theorem longitudinalWaveWitness_satisfiesNavierCauchyAt {lam mu rho : ℝ}
    (hrho : 0 < rho) (hp : 0 ≤ lam + 2 * mu) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    SatisfiesNavierCauchyAt lam mu rho (longitudinalWaveWitness (pWaveSpeed lam mu rho)) x t := by
  set c_d := pWaveSpeed lam mu rho
  have hdiv : realDiv (fun y ↦ longitudinalWaveWitness c_d y t) =
      fun y ↦ Real.cos (y 0 - c_d * t) := by
    ext y
    rw [realDiv_def]
    simp [longitudinalWaveWitness_def, realPartial_sin_sub, realPartial_const]
  have hlap0 : realScalarLaplacian (fun y ↦ longitudinalWaveWitness c_d y t 0) x =
      -Real.sin (x 0 - c_d * t) := by
    simpa [longitudinalWaveWitness_def] using realScalarLaplacian_sin_sub (c_d * t) x
  have hlap1 : realScalarLaplacian (fun y ↦ longitudinalWaveWitness c_d y t 1) x = 0 := by
    simpa [longitudinalWaveWitness_def] using realScalarLaplacian_const 0 x
  have htd : timeSecondDeriv (longitudinalWaveWitness c_d) x t =
      planarRealVecMk (-(c_d ^ 2 * Real.sin (x 0 - c_d * t))) 0 := by
    have hcont : ContDiff ℝ 2 (fun s ↦ longitudinalWaveWitness c_d x s) := by
      have heq : (fun s ↦ longitudinalWaveWitness c_d x s) =
          fun s ↦ Real.sin (x 0 - c_d * s) • planarRealVecMk 1 0 := by
        ext s i; fin_cases i <;> simp [longitudinalWaveWitness_def]
      rw [heq]
      exact (Real.contDiff_sin.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).smul
        contDiff_const
    apply euclideanRealFinTwo_ext
    · rw [timeSecondDeriv_coord_eq hcont.contDiffAt 0]
      simpa [longitudinalWaveWitness_def] using timeSecondDeriv_sin_sub c_d x t
    · rw [timeSecondDeriv_coord_eq hcont.contDiffAt 1]
      simpa [longitudinalWaveWitness_def] using timeSecondDeriv_zero_scalar x t
  rw [satisfiesNavierCauchyAt_iff, htd]
  apply euclideanRealFinTwo_ext
  · simp only [realLameNavierOp_apply, hdiv, hlap0, realPartial_cos_sub, ↓reduceIte,
      PiLp.smul_apply, smul_eq_mul, planarRealVecMk_zero_apply]
    have hcd2 : rho * c_d ^ 2 = lam + 2 * mu := by
      rw [show c_d = pWaveSpeed lam mu rho from rfl, pWaveSpeed_sq hrho.le hp]
      exact mul_div_cancel₀ _ hrho.ne'
    calc
      (lam + mu) * -Real.sin (x 0 - c_d * t) + mu * -Real.sin (x 0 - c_d * t)
          = -((lam + 2 * mu) * Real.sin (x 0 - c_d * t)) := by ring
      _ = -(rho * c_d ^ 2 * Real.sin (x 0 - c_d * t)) := by rw [hcd2]
      _ = rho * -(c_d ^ 2 * Real.sin (x 0 - c_d * t)) := by ring
  · simp [realLameNavierOp_apply, hdiv, hlap1, realPartial_cos_sub]

/-- Counterexample showing that replacing the shear wave speed $c_s = \sqrt{\mu / \rho}$ by
$\sqrt{\lambda / \rho}$ violates the wave-speed Navier–Cauchy equation even in the
positive-Lamé, energy-coercive regime: for $\lambda = 2$, $\mu = 1$, $\rho = 1$
(`IsPlanarEnergyCoercive 2 1` with $c_s < c_d$), the $C^2$ transverse plane wave
`transverseWaveWitness (sWaveSpeed 1 1)` satisfies both Cauchy's equation of motion and the
Navier–Cauchy equation everywhere in space–time, while failing
`SatisfiesWaveNavierAt (pWaveSpeed 2 1 1) (Real.sqrt (2 / 1))` at `x = (π/2, 0)`, `t = 0`. -/
theorem errata_shearSpeed_formula_counterexample :
    let lam : ℝ := 2
    let mu : ℝ := 1
    let rho : ℝ := 1
    let u := transverseWaveWitness (sWaveSpeed mu rho)
    let x := planarRealVecMk (Real.pi / 2) 0
    let t : ℝ := 0
    0 < lam ∧ 0 < rho ∧ IsPlanarEnergyCoercive lam mu ∧
      sWaveSpeed mu rho < pWaveSpeed lam mu rho ∧
      ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) ∧
      (∀ y s, SatisfiesCauchyMotionAt lam mu rho u y s) ∧
      (∀ y s, SatisfiesNavierCauchyAt lam mu rho u y s) ∧
      ¬ SatisfiesWaveNavierAt (pWaveSpeed lam mu rho) (Real.sqrt (lam / rho)) u x t := by
  intro lam mu rho u x t
  have hu_cd : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) =
        fun p ↦ Real.sin (p.1 0 - sWaveSpeed 1 1 * p.2) • planarRealVecMk 0 1 := by
      ext p i; fin_cases i <;> simp [u, mu, rho, transverseWaveWitness_def]
    rw [heq]
    have hcoord0 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp contDiff_fst
    have harg : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        p.1 0 - sWaveSpeed 1 1 * p.2) :=
      hcoord0.sub (contDiff_const.mul contDiff_snd)
    exact (Real.contDiff_sin.comp harg).smul contDiff_const
  have hnc : ∀ y s, SatisfiesNavierCauchyAt lam mu rho u y s :=
    fun y s ↦ transverseWaveWitness_satisfiesNavierCauchyAt (by norm_num) (by norm_num) y s
  refine ⟨by norm_num [lam], by norm_num [rho], ⟨by norm_num [lam], by norm_num [mu]⟩,
    sWaveSpeed_lt_pWaveSpeed (by norm_num) ⟨by norm_num, by norm_num⟩, hu_cd,
    fun y s ↦ (satisfiesCauchyMotionAt_iff_satisfiesNavierCauchyAt 2 1 1
      (contDiff_transverseWaveWitness_spatial (sWaveSpeed 1 1) s).contDiffAt).mpr (hnc y s),
    hnc, ?_⟩
  intro hbad
  have hgood := (satisfiesNavierCauchyAt_iff_satisfiesWaveNavierAt
      (lam := 2) (mu := 1) (rho := 1) (by norm_num) (by norm_num) (by norm_num)
      (x := x) (t := t)
      (contDiff_transverseWaveWitness_spatial (sWaveSpeed 1 1) 0).contDiffAt).mp (hnc x t)
  have hdiff := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
    (((satisfiesWaveNavierAt_iff ..).mp hbad).trans ((satisfiesWaveNavierAt_iff ..).mp hgood).symm)
  have hrot : realRotGrad (realCurl (fun y ↦ transverseWaveWitness (sWaveSpeed 1 1) y 0))
      (planarRealVecMk (Real.pi / 2) 0) 1 = 1 := by
    have hcurl : realCurl (fun y ↦ transverseWaveWitness (sWaveSpeed 1 1) y 0) =
        fun y ↦ Real.cos (y 0 - 0) := by
      ext y
      rw [realCurl_def]
      have hs0 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
          transverseWaveWitness (sWaveSpeed 1 1) z 0 1) = fun z ↦ Real.sin (z 0 - 0) := by
        ext z; simp [transverseWaveWitness_def]
      have hs1 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
          transverseWaveWitness (sWaveSpeed 1 1) z 0 0) = fun _ ↦ 0 := rfl
      rw [hs0, hs1, realPartial_sin_sub, realPartial_const]
      simp
    rw [realRotGrad_one_apply, hcurl, realPartial_cos_sub]
    simp [Real.sin_pi_div_two]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u, x, t, hrot, mul_one] at hdiff
  have hsq1 : Real.sqrt (2 / 1) ^ 2 = 2 := by norm_num
  have hsq2 : (sWaveSpeed 1 1) ^ 2 = 1 := by
    rw [sWaveSpeed_sq (by norm_num) (by norm_num)]; norm_num
  rw [hsq1, hsq2] at hdiff
  linarith

end WitnessesAndErrata

/-! ### 2. Helmholtz Potential Synthesis of Wave-Speed Navier–Cauchy Solutions -/

section HelmholtzPotentials

/-- Divergence and scalar curl of a Helmholtz potential synthesis
$\mathbf{u} = \nabla \Phi + \nabla^\perp \Psi$ at a spatial $C^2$ point `x`:
$\nabla \cdot \mathbf{u} = \Delta \Phi$ and $(\nabla \times \mathbf{u})_z = -\Delta \Psi$. -/
theorem helmholtzPotentialField_div_curl {Phi Psi : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hPhi : ContDiffAt ℝ 2 (fun y ↦ Phi y t) x) (hPsi : ContDiffAt ℝ 2 (fun y ↦ Psi y t) x) :
    realDiv (fun y ↦ helmholtzPotentialField Phi Psi y t) x =
        realScalarLaplacian (fun y ↦ Phi y t) x ∧
      realCurl (fun y ↦ helmholtzPotentialField Phi Psi y t) x =
        -realScalarLaplacian (fun y ↦ Psi y t) x := by
  have hdPhi (j : Fin 2) := contDiffAt_differentiableAt_realPartial hPhi j
  have hdPsi (j : Fin 2) := contDiffAt_differentiableAt_realPartial hPsi j
  have hcoord0 : (fun y ↦ helmholtzPotentialField Phi Psi y t 0) =
      fun y ↦ realPartial 0 (fun z ↦ Phi z t) y + realPartial 1 (fun z ↦ Psi z t) y := by
    ext y; simp [helmholtzPotentialField_def]
  have hcoord1 : (fun y ↦ helmholtzPotentialField Phi Psi y t 1) =
      fun y ↦ realPartial 1 (fun z ↦ Phi z t) y - realPartial 0 (fun z ↦ Psi z t) y := by
    ext y; simp [helmholtzPotentialField_def, sub_eq_add_neg]
  constructor
  · rw [realDiv_def, hcoord0, hcoord1, realPartial_add 0 (hdPhi 0) (hdPsi 1),
      realPartial_sub 1 (hdPhi 1) (hdPsi 0), contDiffAt_realPartial_comm hPsi,
      realScalarLaplacian_def]
    ring
  · rw [realCurl_def, hcoord0, hcoord1, realPartial_sub 0 (hdPhi 1) (hdPsi 0),
      realPartial_add 1 (hdPhi 0) (hdPsi 1), contDiffAt_realPartial_comm hPhi,
      realScalarLaplacian_def]
    ring

private lemma fderiv_prod_fst_scalar {F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hF : DifferentiableAt ℝ F (x, t))
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ F (y, t)) x v = fderiv ℝ F (x, t) (v, 0) := by
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ F (y, t))
      ((fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) x :=
    hF.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  rw [hcomp.fderiv]; rfl

private lemma deriv_prod_snd_scalar {F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hF : DifferentiableAt ℝ F (x, t)) :
    deriv (fun s ↦ F (x, s)) t = fderiv ℝ F (x, t) (0, 1) := by
  have hin : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact (hF.hasFDerivAt.comp_hasDerivAt t hin).deriv

private lemma contDiffAt_eventually_diff_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} (hn : 1 ≤ n) {f : E → ℝ} {a : E} (hf : ContDiffAt ℝ n f a) :
    ∀ᶠ z in 𝓝 a, DifferentiableAt ℝ f z :=
  ((hf.of_le hn).eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt one_ne_zero

private lemma contDiffAt_fderiv_eval_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → ℝ} {a : E} (hf : ContDiffAt ℝ (m + 1 : ℕ) f a) (v : E) :
    ContDiffAt ℝ m (fun z ↦ fderiv ℝ f z v) a :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp a
    (hf.fderiv_right (m := m) (by norm_cast))

private lemma realPartial_timeDeriv_comm_scalar {F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hF : ContDiffAt ℝ 2 F (x, t)) (j : Fin 2) :
    realPartial j (fun y ↦ timeDeriv (fun z s ↦ F (z, s)) y t) x =
      timeDeriv (fun z s ↦ realPartial j (fun y ↦ F (y, s)) z) x t := by
  have hF_ev := contDiffAt_eventually_diff_scalar (by norm_num) hF
  have hdf : DifferentiableAt ℝ (fderiv ℝ F) (x, t) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hLHS_ev : (fun y ↦ timeDeriv (fun z s ↦ F (z, s)) y t) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ F (y, t) (0, 1) :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hF_ev).mono
      fun _ hy ↦ deriv_prod_snd_scalar hy
  have hRHS_ev : (fun s ↦ realPartial j (fun y ↦ F (y, s)) x) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ F (x, s) (planarBasis j, 0) :=
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hF_ev).mono
      fun s hs ↦ by
        change realPartial j (fun y ↦ F (y, s)) x = fderiv ℝ F (x, s) (planarBasis j, 0)
        rw [realPartial_def]; exact fderiv_prod_fst_scalar hs (planarBasis j)
  have hLHS_fd : HasFDerivAt (fun y ↦ fderiv ℝ F (y, t) (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))).comp
        ((fderiv ℝ (fderiv ℝ F) (x, t)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))) x :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))).hasFDerivAt.comp
      x (hdf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)))
  have hRHS_d : HasDerivAt (fun s ↦ fderiv ℝ F (x, s) (planarBasis j, 0))
      (fderiv ℝ (fderiv ℝ F) (x, t) (0, 1) (planarBasis j, 0)) t := by
    have hin : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (ContinuousLinearMap.apply ℝ ℝ (planarBasis j, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      (hdf.hasFDerivAt.comp_hasDerivAt t hin)
  rw [realPartial_def, hLHS_ev.fderiv_eq, hLHS_fd.fderiv, timeDeriv_def,
    hRHS_ev.deriv_eq, hRHS_d.deriv]
  simpa using (hF.isSymmSndFDerivAt (by simp)).eq
    (planarBasis j, (0 : ℝ)) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))

private lemma realPartial_timeSecondDeriv_comm_scalar {F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hF : ContDiffAt ℝ 3 F (x, t)) (j : Fin 2) :
    realPartial j (fun y ↦ timeSecondDeriv (fun z s ↦ F (z, s)) y t) x =
      timeSecondDeriv (fun z s ↦ realPartial j (fun y ↦ F (y, s)) z) x t := by
  have hFt : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      timeDeriv (fun z s ↦ F (z, s)) p.1 p.2) (x, t) :=
    (contDiffAt_fderiv_eval_scalar (m := 2) hF (0, 1)).congr_of_eventuallyEq
      ((contDiffAt_eventually_diff_scalar (by norm_num) hF).mono
        fun _ hp ↦ deriv_prod_snd_scalar hp)
  have hF_ev : ∀ᶠ p : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 (x, t), ContDiffAt ℝ 2 F p :=
    (hF.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)
  have heq : (fun s ↦ realPartial j (fun y ↦ timeDeriv (fun z r ↦ F (z, r)) y s) x) =ᶠ[𝓝 t]
      fun s ↦ timeDeriv (fun z r ↦ realPartial j (fun y ↦ F (y, r)) z) x s :=
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hF_ev).mono
      fun s hs ↦ realPartial_timeDeriv_comm_scalar hs j
  exact (realPartial_timeDeriv_comm_scalar hFt j).trans
    (by rw [timeSecondDeriv_def, timeDeriv_def, heq.deriv_eq])

private lemma contDiffAt_time_realPartial {F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hF : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ F p.1 p.2) (x, t)) (j : Fin 2) :
    ContDiffAt ℝ 2 (fun s ↦ realPartial j (fun y ↦ F y s) x) t := by
  have hsp : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      realPartial j (fun y ↦ F y p.2) p.1) (x, t) :=
    (contDiffAt_fderiv_eval_scalar (m := 2) hF (planarBasis j, 0)).congr_of_eventuallyEq
      ((contDiffAt_eventually_diff_scalar (by norm_num) hF).mono fun p hp ↦ by
        change realPartial j (fun y ↦ F y p.2) p.1 = fderiv ℝ _ p (planarBasis j, 0)
        rw [realPartial_def]; exact fderiv_prod_fst_scalar hp (planarBasis j))
  exact hsp.comp t (contDiffAt_const.prodMk contDiffAt_id)

private lemma timeSecondDeriv_linComb_scalar {f g : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (s : ℝ)
    (hf : ContDiffAt ℝ 2 (fun r ↦ f x r) t) (hg : ContDiffAt ℝ 2 (fun r ↦ g x r) t) :
    timeSecondDeriv (fun z r ↦ f z r + s * g z r) x t =
      timeSecondDeriv f x t + s * timeSecondDeriv g x t := by
  have hdf := contDiffAt_eventually_diff_scalar (by norm_num) hf
  have hdg := contDiffAt_eventually_diff_scalar (by norm_num) hg
  have htdf : DifferentiableAt ℝ (timeDeriv f x) t := by
    have hev : timeDeriv f x =ᶠ[𝓝 t] fun r ↦ fderiv ℝ (f x) r 1 :=
      hdf.mono fun _ hr ↦ by rw [timeDeriv_def]; exact hr.hasFDerivAt.hasDerivAt.deriv
    exact (Filter.EventuallyEq.symm hev).differentiableAt_iff.mpr
      ((contDiffAt_fderiv_eval_scalar (m := 1) hf (1 : ℝ)).differentiableAt one_ne_zero)
  have htdg : DifferentiableAt ℝ (timeDeriv g x) t := by
    have hev : timeDeriv g x =ᶠ[𝓝 t] fun r ↦ fderiv ℝ (g x) r 1 :=
      hdg.mono fun _ hr ↦ by rw [timeDeriv_def]; exact hr.hasFDerivAt.hasDerivAt.deriv
    exact (Filter.EventuallyEq.symm hev).differentiableAt_iff.mpr
      ((contDiffAt_fderiv_eval_scalar (m := 1) hg (1 : ℝ)).differentiableAt one_ne_zero)
  have h1 : timeDeriv (fun z r ↦ f z r + s * g z r) x =ᶠ[𝓝 t]
      fun r ↦ timeDeriv f x r + s * timeDeriv g x r :=
    (hdf.and hdg).mono fun _ ⟨h1, h2⟩ ↦ by
      simp only [timeDeriv_def]; rw [deriv_fun_add h1 (h2.const_mul s), deriv_const_mul _ h2]
  rw [timeSecondDeriv_def (fun z r ↦ f z r + s * g z r), h1.deriv_eq,
    deriv_fun_add htdf (htdg.const_mul s), deriv_const_mul _ htdg]; rfl

/-- Helmholtz potential synthesis for the wave-speed Navier–Cauchy equation: if scalar potentials
$\Phi, \Psi$ are $C^3$ at `(x, t)` and satisfy $c_d^2 \Delta \Phi = \partial_t^2 \Phi$ and
$c_s^2 \Delta \Psi = \partial_t^2 \Psi$ on a spatial neighborhood of `x` at time `t`, then
$\mathbf{u} = \nabla \Phi + \nabla^\perp \Psi$ satisfies `SatisfiesWaveNavierAt c_d c_s u x t`. -/
theorem helmholtzPotentialField_satisfiesWaveNavierAt {c_d c_s : ℝ}
    {Phi Psi : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hPhi : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Phi p.1 p.2) (x, t))
    (hPsi : ContDiffAt ℝ 3 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Psi p.1 p.2) (x, t))
    (hwPhi : ∀ᶠ y in 𝓝 x, SatisfiesScalarWaveAt c_d Phi y t)
    (hwPsi : ∀ᶠ y in 𝓝 x, SatisfiesScalarWaveAt c_s Psi y t) :
    SatisfiesWaveNavierAt c_d c_s (helmholtzPotentialField Phi Psi) x t := by
  have hPhi_sp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun z ↦ Phi z t) y := by
    have h2 : ∀ᶠ p : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 (x, t),
        ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Phi q.1 q.2) p :=
      (hPhi.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)
    exact ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually h2).mono
      fun y hy ↦ hy.comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hPsi_sp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun z ↦ Psi z t) y := by
    have h2 : ∀ᶠ p : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 (x, t),
        ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Psi q.1 q.2) p :=
      (hPsi.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)
    exact ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually h2).mono
      fun y hy ↦ hy.comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hdiv_ev : (fun y ↦ c_d ^ 2 * realDiv (fun z ↦ helmholtzPotentialField Phi Psi z t) y) =ᶠ[𝓝 x]
      fun y ↦ timeSecondDeriv Phi y t :=
    ((hPhi_sp.and hPsi_sp).and hwPhi).mono fun _ ⟨⟨h1, h2⟩, hw⟩ ↦ by
      dsimp only
      rw [(helmholtzPotentialField_div_curl h1 h2).1, (satisfiesScalarWaveAt_iff ..).mp hw]
  have hcurl_ev : (fun y ↦ (-c_s ^ 2) * realCurl (fun z ↦ helmholtzPotentialField Phi Psi z t) y)
      =ᶠ[𝓝 x] fun y ↦ timeSecondDeriv Psi y t :=
    ((hPhi_sp.and hPsi_sp).and hwPsi).mono fun _ ⟨⟨h1, h2⟩, hw⟩ ↦ by
      dsimp only
      rw [(helmholtzPotentialField_div_curl h1 h2).2, neg_mul_neg,
        (satisfiesScalarWaveAt_iff ..).mp hw]
  have hdiv_part (j : Fin 2) :
      c_d ^ 2 * realPartial j (realDiv (fun z ↦ helmholtzPotentialField Phi Psi z t)) x =
        timeSecondDeriv (fun z s ↦ realPartial j (fun w ↦ Phi w s) z) x t := by
    rw [← realPartial_const_mul, realPartial_def, hdiv_ev.fderiv_eq, ← realPartial_def]
    exact realPartial_timeSecondDeriv_comm_scalar hPhi j
  have hcurl_part (j : Fin 2) :
      -(c_s ^ 2 * realPartial j (realCurl (fun z ↦ helmholtzPotentialField Phi Psi z t)) x) =
        timeSecondDeriv (fun z s ↦ realPartial j (fun w ↦ Psi w s) z) x t := by
    rw [← neg_mul, ← realPartial_const_mul, realPartial_def, hcurl_ev.fderiv_eq, ← realPartial_def]
    exact realPartial_timeSecondDeriv_comm_scalar hPsi j
  have hu_t : ContDiffAt ℝ 2 (fun s ↦ helmholtzPotentialField Phi Psi x s) t := by
    have heq : (fun s ↦ helmholtzPotentialField Phi Psi x s) =
        fun s ↦ (realPartial 0 (fun w ↦ Phi w s) x + realPartial 1 (fun w ↦ Psi w s) x) •
          planarRealVecMk 1 0 +
        (realPartial 1 (fun w ↦ Phi w s) x - realPartial 0 (fun w ↦ Psi w s) x) •
          planarRealVecMk 0 1 := by
      ext s i; fin_cases i <;> simp [helmholtzPotentialField_def, sub_eq_add_neg]
    rw [heq]
    exact (((contDiffAt_time_realPartial hPhi 0).add
        (contDiffAt_time_realPartial hPsi 1)).smul contDiffAt_const).add
      (((contDiffAt_time_realPartial hPhi 1).sub
        (contDiffAt_time_realPartial hPsi 0)).smul contDiffAt_const)
  rw [satisfiesWaveNavierAt_iff]
  apply euclideanRealFinTwo_ext
  · rw [timeSecondDeriv_coord_eq hu_t 0]
    have hc0 : (fun z s ↦ helmholtzPotentialField Phi Psi z s 0) =
        fun z s ↦ realPartial 0 (fun w ↦ Phi w s) z + 1 * realPartial 1 (fun w ↦ Psi w s) z := by
      ext z s; simp [helmholtzPotentialField_def]
    rw [hc0, timeSecondDeriv_linComb_scalar 1 (contDiffAt_time_realPartial hPhi 0)
      (contDiffAt_time_realPartial hPsi 1)]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, realGrad_apply,
      realRotGrad_zero_apply, one_mul]
    rw [sub_eq_add_neg, hdiv_part 0, hcurl_part 1]
  · rw [timeSecondDeriv_coord_eq hu_t 1]
    have hc1 : (fun z s ↦ helmholtzPotentialField Phi Psi z s 1) =
        fun z s ↦ realPartial 1 (fun w ↦ Phi w s) z + (-1) * realPartial 0 (fun w ↦ Psi w s) z := by
      ext z s; simp [helmholtzPotentialField_def]
    rw [hc1, timeSecondDeriv_linComb_scalar (-1) (contDiffAt_time_realPartial hPhi 1)
      (contDiffAt_time_realPartial hPsi 0)]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, realGrad_apply,
      realRotGrad_one_apply, mul_neg, sub_neg_eq_add, neg_one_mul]
    rw [hdiv_part 1, ← hcurl_part 0, neg_neg]

end HelmholtzPotentials

end Papers.arxiv_2301_00228
