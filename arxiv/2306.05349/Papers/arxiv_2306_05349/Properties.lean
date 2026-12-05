module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung-Hoon Hwang, Myeong-Su Lee, Seok-Bae
   Yun, "Relativistic BGK model for gas mixtures", arXiv:2306.05349,
   https://arxiv.org/abs/2306.05349. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2306_05349.JuttnerWellDefined

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Physical Properties of the Multi-Species Relativistic BGK Model

This module formalizes the relativistic spacetime 4-divergence, the Marle-type BGK relaxation PDE,
and the four fundamental physical properties established in the physical-properties section of
Hwang, Lee, and Yun: conservation laws, global equilibria, the H-theorem, and the
indifferentiability principle, together with joint non-vacuity witnesses for two-species mixtures.

## Main declarations

* `spacetimeDiv`, `energyMomentumRow`, `totalEnergyMomentumRow`: 4-divergence `∂_μ V^μ` and
  energy-momentum tensor rows.
* `relaxationOp_integral_eq_zero`, `sum_fourMomentum_relaxationOp_integral_eq_zero`,
  `spacetimeDiv_particleFourFlow_eq_zero`, `spacetimeDiv_totalEnergyMomentumRow_eq_zero`:
  moment identities and spacetime PDE conservation of particle four-flows and energy-momentum.
* `eq_equilibriumJuttner_of_marleRelaxationOp_ae_zero`, `eckart_eq_of_equilibria`,
  `inv_eckartDensity_mul_integral_of_equilibria`, `speciesBeta`,
  `species_temperature_eq_of_equilibria`, `equilibria_of_marleRelaxationOp_ae_zero`: global
  equilibrium characterization with common four-velocity and temperature.
* `sum_integral_marleRelaxationOp_mul_log_juttner_eq_zero`,
  `sum_integral_marleRelaxationOp_mul_log_nonpos`,
  `sum_integral_marleRelaxationOp_mul_log_div_nonpos`, `spacetimeDiv_entropyFourFlow_nonneg`:
  dissipation inequality and spacetime H-theorem `∂_μ S^μ ≥ 0`.
* `totalDist`, `totalParticleFourFlow_eq_single`, `equilibriumU_eq_single`,
  `equilibriumBeta_eq_single`, `sum_equilibriumJuttner_eq_single`,
  `sum_marleRelaxationOp_eq_single`, `totalDist_solves_single_marle`: indifferentiability
  reduction for equal-mass, equal-relaxation-time mixtures.
* `properties_gaussian_witness`, `properties_equilibrium_pde_witness`: two-species joint
  non-vacuity witnesses.

## Source correspondence

Corresponds to the properties section (`Conservation laws`, `Equilibria`, `H-theorem`, and
`Indifferentiability principle`) of Hwang, Lee, and Yun, `arXiv:2306.05349`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2306_05349

private lemma mom_sum_apply {ι : Type*} (s : Finset ι) (v : ι → Mom) (j : Fin 3) :
    (∑ i ∈ s, v i) j = ∑ i ∈ s, v i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Spacetime 4-Divergence and Energy-Momentum Rows -/

/-- Spacetime 4-divergence `∂_μ V^μ = c⁻¹ ∂_t V^0 + ∑_j ∂_{x_j} V^j` at `(t₀, x₀)` in
coordinates `x^μ = (c * t, x)`. -/
def spacetimeDiv (c : ℝ) (V : ℝ → Mom → Vec4) (t₀ : ℝ) (x₀ : Mom) : ℝ :=
  c⁻¹ * deriv (fun t ↦ (V t x₀).1) t₀ +
    ∑ j : Fin 3, fderiv ℝ (fun x ↦ (V t₀ x).2 j) x₀ (EuclideanSpace.basisFun (Fin 3) ℝ j)

/-- Unfolding identity for `spacetimeDiv`. -/
theorem spacetimeDiv_def (c : ℝ) (V : ℝ → Mom → Vec4) (t₀ : ℝ) (x₀ : Mom) :
    spacetimeDiv c V t₀ x₀ = c⁻¹ * deriv (fun t ↦ (V t x₀).1) t₀ +
      ∑ j : Fin 3, fderiv ℝ (fun x ↦ (V t₀ x).2 j) x₀ (EuclideanSpace.basisFun (Fin 3) ℝ j) := rfl

/-- Evaluation of `spacetimeDiv` from explicit time and spatial Fréchet derivatives. -/
theorem spacetimeDiv_eq_of_hasDerivAt_hasFDerivAt {c : ℝ} {V : ℝ → Mom → Vec4} {t₀ : ℝ}
    {x₀ : Mom} {d0 : ℝ} {dx : Fin 3 → (Mom →L[ℝ] ℝ)}
    (ht : HasDerivAt (fun t ↦ (V t x₀).1) d0 t₀)
    (hx : ∀ j : Fin 3, HasFDerivAt (fun x ↦ (V t₀ x).2 j) (dx j) x₀) :
    spacetimeDiv c V t₀ x₀ =
      c⁻¹ * d0 + ∑ j : Fin 3, dx j (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  rw [spacetimeDiv_def, ht.deriv]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [(hx j).fderiv])

/-- Additivity of `spacetimeDiv` for differentiable vector fields at `(t₀, x₀)`. -/
theorem spacetimeDiv_add {c : ℝ} {V W : ℝ → Mom → Vec4} {t₀ : ℝ} {x₀ : Mom}
    (hVt : DifferentiableAt ℝ (fun t ↦ (V t x₀).1) t₀)
    (hWt : DifferentiableAt ℝ (fun t ↦ (W t x₀).1) t₀)
    (hVx : ∀ j : Fin 3, DifferentiableAt ℝ (fun x ↦ (V t₀ x).2 j) x₀)
    (hWx : ∀ j : Fin 3, DifferentiableAt ℝ (fun x ↦ (W t₀ x).2 j) x₀) :
    spacetimeDiv c (fun t x ↦ V t x + W t x) t₀ x₀ =
      spacetimeDiv c V t₀ x₀ + spacetimeDiv c W t₀ x₀ := by
  rw [spacetimeDiv_eq_of_hasDerivAt_hasFDerivAt (hVt.hasDerivAt.add hWt.hasDerivAt)
    (fun j ↦ (hVx j).hasFDerivAt.add (hWx j).hasFDerivAt), spacetimeDiv_def, spacetimeDiv_def]
  simp only [add_apply, Finset.sum_add_distrib]; ring

/-- Scalar homogeneity of `spacetimeDiv` for differentiable vector fields at `(t₀, x₀)`. -/
theorem spacetimeDiv_smul {c a : ℝ} {V : ℝ → Mom → Vec4} {t₀ : ℝ} {x₀ : Mom}
    (hVt : DifferentiableAt ℝ (fun t ↦ (V t x₀).1) t₀)
    (hVx : ∀ j : Fin 3, DifferentiableAt ℝ (fun x ↦ (V t₀ x).2 j) x₀) :
    spacetimeDiv c (fun t x ↦ a • V t x) t₀ x₀ = a * spacetimeDiv c V t₀ x₀ := by
  rw [spacetimeDiv_eq_of_hasDerivAt_hasFDerivAt (hVt.hasDerivAt.const_mul a)
    (fun j ↦ (hVx j).hasFDerivAt.const_smul a), spacetimeDiv_def]
  simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Finite-sum linearity of `spacetimeDiv` for differentiable vector fields at `(t₀, x₀)`. -/
theorem spacetimeDiv_sum {ι : Type*} (s : Finset ι) {c : ℝ} {V : ι → ℝ → Mom → Vec4}
    {t₀ : ℝ} {x₀ : Mom} (ht : ∀ i ∈ s, DifferentiableAt ℝ (fun t ↦ (V i t x₀).1) t₀)
    (hx : ∀ i ∈ s, ∀ j : Fin 3, DifferentiableAt ℝ (fun x ↦ (V i t₀ x).2 j) x₀) :
    spacetimeDiv c (fun t x ↦ ∑ i ∈ s, V i t x) t₀ x₀ = ∑ i ∈ s, spacetimeDiv c (V i) t₀ x₀ := by
  have hsum_t : HasDerivAt (fun t ↦ (∑ i ∈ s, V i t x₀).1)
      (∑ i ∈ s, deriv (fun t ↦ (V i t x₀).1) t₀) t₀ := by
    rw [show (fun t ↦ (∑ i ∈ s, V i t x₀).1) = fun t ↦ ∑ i ∈ s, (V i t x₀).1 from
      funext fun _ ↦ Prod.fst_sum]; exact HasDerivAt.fun_sum fun i hi ↦ (ht i hi).hasDerivAt
  have hsum_x : ∀ j : Fin 3, HasFDerivAt (fun x ↦ (∑ i ∈ s, V i t₀ x).2 j)
      (∑ i ∈ s, fderiv ℝ (fun x ↦ (V i t₀ x).2 j) x₀) x₀ := fun j ↦ by
    rw [show (fun x ↦ (∑ i ∈ s, V i t₀ x).2 j) = fun x ↦ ∑ i ∈ s, (V i t₀ x).2 j from
      funext fun x ↦ by rw [Prod.snd_sum, mom_sum_apply]]
    exact HasFDerivAt.fun_sum fun i hi ↦ (hx i hi j).hasFDerivAt
  rw [spacetimeDiv_eq_of_hasDerivAt_hasFDerivAt hsum_t hsum_x]
  simp_rw [spacetimeDiv_def, sum_apply, Finset.mul_sum, Finset.sum_add_distrib]
  exact congrArg _ Finset.sum_comm

/-- The `μ`-th row `(T_i^{μ0}, T_i^{μ1}, T_i^{μ2}, T_i^{μ3})` of the partial energy-momentum
tensor as a `Vec4`. -/
def energyMomentumRow (c m : ℝ) (f : Mom → ℝ) (μ : Fin 4) : Vec4 :=
  (energyMomentumTensor c m f μ 0,
    WithLp.toLp 2 fun j : Fin 3 ↦ energyMomentumTensor c m f μ j.succ)

/-- Unfolding identity for `energyMomentumRow`. -/
theorem energyMomentumRow_def (c m : ℝ) (f : Mom → ℝ) (μ : Fin 4) :
    energyMomentumRow c m f μ = (energyMomentumTensor c m f μ 0,
      WithLp.toLp 2 fun j : Fin 3 ↦ energyMomentumTensor c m f μ j.succ) := rfl

/-- Time component of `energyMomentumRow`. -/
@[simp] theorem energyMomentumRow_fst (c m : ℝ) (f : Mom → ℝ) (μ : Fin 4) :
    (energyMomentumRow c m f μ).1 = energyMomentumTensor c m f μ 0 := rfl

/-- Spatial `j`-th component of `energyMomentumRow`. -/
@[simp] theorem energyMomentumRow_snd_apply (c m : ℝ) (f : Mom → ℝ) (μ : Fin 4) (j : Fin 3) :
    (energyMomentumRow c m f μ).2 j = energyMomentumTensor c m f μ j.succ := rfl

/-- Coordinate representation of `energyMomentumRow`. -/
@[simp] theorem vec4Coord_energyMomentumRow (c m : ℝ) (f : Mom → ℝ) (μ ν : Fin 4) :
    vec4Coord (energyMomentumRow c m f μ) ν = energyMomentumTensor c m f μ ν :=
  Fin.cases (by simp) (fun j ↦ by simp) ν

/-- The `μ`-th row `∑ i, energyMomentumRow c (m i) (f i) μ` of the total energy-momentum tensor
as a `Vec4`. -/
def totalEnergyMomentumRow {N : ℕ} (c : ℝ) (m : Fin N → ℝ) (f : Fin N → Mom → ℝ) (μ : Fin 4) :
    Vec4 := ∑ i : Fin N, energyMomentumRow c (m i) (f i) μ

/-- Unfolding identity for `totalEnergyMomentumRow`. -/
theorem totalEnergyMomentumRow_def {N : ℕ} (c : ℝ) (m : Fin N → ℝ) (f : Fin N → Mom → ℝ)
    (μ : Fin 4) : totalEnergyMomentumRow c m f μ = ∑ i : Fin N, energyMomentumRow c (m i) (f i) μ :=
  rfl

/-- Time component of `totalEnergyMomentumRow`. -/
@[simp] theorem totalEnergyMomentumRow_fst {N : ℕ} (c : ℝ) (m : Fin N → ℝ) (f : Fin N → Mom → ℝ)
    (μ : Fin 4) : (totalEnergyMomentumRow c m f μ).1 = totalEnergyMomentumTensor c m f μ 0 := by
  rw [totalEnergyMomentumRow_def, Prod.fst_sum, totalEnergyMomentumTensor_def]; simp

/-- Spatial `j`-th component of `totalEnergyMomentumRow`. -/
@[simp] theorem totalEnergyMomentumRow_snd_apply {N : ℕ} (c : ℝ) (m : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) (μ : Fin 4) (j : Fin 3) :
    (totalEnergyMomentumRow c m f μ).2 j = totalEnergyMomentumTensor c m f μ j.succ := by
  rw [totalEnergyMomentumRow_def, Prod.snd_sum, mom_sum_apply, totalEnergyMomentumTensor_def]; simp

/-- Coordinate representation of `totalEnergyMomentumRow`. -/
@[simp] theorem vec4Coord_totalEnergyMomentumRow {N : ℕ} (c : ℝ) (m : Fin N → ℝ)
    (f : Fin N → Mom → ℝ) (μ ν : Fin 4) :
    vec4Coord (totalEnergyMomentumRow c m f μ) ν = totalEnergyMomentumTensor c m f μ ν :=
  Fin.cases (by simp) (fun j ↦ by simp) ν

/-! ### Subsection 5.1: Conservation Laws -/

/-- Species-wise particle conservation identity `∫ Q̃_i dp_i = 0` for the Marle relaxation
operator with equilibrium Jüttner attractor. -/
theorem relaxationOp_integral_eq_zero {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (i : Fin N) : ∫ p : Mom, marleRelaxationOp c (m i) (τ i)
      (equilibriumJuttner c m τ f i) (f i) p = 0 :=
  (conservationConstraints_equilibriumJuttner hc hm hτ hf_int hf_nn hf_ne).1 i

/-- Total four-momentum conservation identity `∑ i, ∫ p_i^μ Q̃_i dp_i = 0` for the Marle
relaxation operator with equilibrium Jüttner attractor. -/
theorem sum_fourMomentum_relaxationOp_integral_eq_zero {N : ℕ} [NeZero N] {c : ℝ}
    {m τ : Fin N → ℝ} {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (μ : Fin 4) : ∑ i : Fin N, ∫ p : Mom,
      vec4Coord (fourMomentum c (m i) p) μ * marleRelaxationOp c (m i) (τ i)
        (equilibriumJuttner c m τ f i) (f i) p = 0 :=
  (conservationConstraints_equilibriumJuttner hc hm hτ hf_int hf_nn hf_ne).2 μ

private lemma basisFun_sum_smul_eq (p : Mom) :
    ∑ j : Fin 3, (p j) • EuclideanSpace.basisFun (Fin 3) ℝ j = p := by
  simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr p

private lemma abs_coord_div_energy_le_one {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (p : Mom)
    (j : Fin 3) : |p j| / energy c m p ≤ 1 :=
  (div_le_one (energy_pos hc hm p)).mpr
    (((Real.norm_eq_abs (p j)).symm ▸ PiLp.norm_apply_le p j).trans (norm_le_energy c m p))

private lemma inv_energy_aestronglyMeasurable {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    AEStronglyMeasurable (fun p : Mom ↦ (energy c m p)⁻¹) volume :=
  (continuousOn_inv₀.comp_continuous (continuous_energy c m)
    fun p ↦ (energy_pos hc hm p).ne').aestronglyMeasurable

private lemma integrable_weighted_fderiv_eval {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {w : Mom → ℝ} {dg : Mom → (Mom →L[ℝ] ℝ)} {bound_x : Mom → ℝ}
    (hw_meas : AEStronglyMeasurable w volume) (hdx_meas : AEStronglyMeasurable dg volume)
    (hx_bound : ∀ᵐ p : Mom, |w p| * ‖dg p‖ ≤ bound_x p) (hbx_int : Integrable bound_x) :
    Integrable (fun p : Mom ↦ w p * dg p ((c / energy c m p) • p)) := by
  have hvel : Continuous (fun p : Mom ↦ (c / energy c m p) • p) :=
    (continuous_const.div (continuous_energy c m) fun p ↦
      (energy_pos hc hm p).ne').smul continuous_id
  refine (hbx_int.const_mul c).mono' (hw_meas.mul ((ContinuousLinearMap.id ℝ
    (Mom →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hdx_meas hvel.aestronglyMeasurable))
    (hx_bound.mono fun p hp ↦ ?_)
  have he0 := energy_pos hc hm p
  have hv_norm : ‖(c / energy c m p) • p‖ ≤ c := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hc, abs_of_pos he0,
      show c / energy c m p * ‖p‖ = c * (‖p‖ / energy c m p) by ring]
    exact mul_le_of_le_one_right hc.le ((div_le_one he0).mpr (norm_le_energy c m p))
  rw [Real.norm_eq_abs, abs_mul]
  exact ((mul_le_mul_of_nonneg_left (((dg p).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))) (abs_nonneg _)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hp hc.le)

private lemma coeff_aestronglyMeasurable {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {w : Mom → ℝ} (hw_meas : AEStronglyMeasurable w volume) (j : Fin 3) :
    AEStronglyMeasurable (fun p : Mom ↦ w p * p j / energy c m p) volume := by
  rw [show (fun p : Mom ↦ w p * p j / energy c m p) =
      fun p ↦ (w p * p j) * (energy c m p)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
  exact (hw_meas.mul (EuclideanSpace.proj j).continuous.aestronglyMeasurable).mul
    (inv_energy_aestronglyMeasurable hc hm)

private lemma hasFDerivAt_weighted_coord_integral {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {w : Mom → ℝ} {g : ℝ → Mom → Mom → ℝ} {dg_dx : Mom → Mom → (Mom →L[ℝ] ℝ)}
    {bound_x : Mom → ℝ} {t₀ : ℝ} {x₀ : Mom} {sx : Set Mom} (hw_meas : AEStronglyMeasurable w volume)
    (hsx : sx ∈ 𝓝 x₀) (hx_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (g t₀ x) volume)
    (hg_int : Integrable (fun p ↦ w p * g t₀ x₀ p))
    (hdx_meas : AEStronglyMeasurable (dg_dx x₀) volume)
    (hx_bound : ∀ᵐ p : Mom, ∀ x ∈ sx, |w p| * ‖dg_dx x p‖ ≤ bound_x p)
    (hbx_int : Integrable bound_x)
    (hx_diff : ∀ᵐ p : Mom, ∀ x ∈ sx, HasFDerivAt (fun x' ↦ g t₀ x' p) (dg_dx x p) x) (j : Fin 3) :
    HasFDerivAt (fun x ↦ c * ∫ p : Mom, w p * p j * g t₀ x p / energy c m p)
      (c • ∫ p : Mom, (w p * p j / energy c m p) • dg_dx x₀ p) x₀ := by
  let coeff : Mom → ℝ := fun p ↦ w p * p j / energy c m p
  have hcoeff_meas := coeff_aestronglyMeasurable hc hm hw_meas j
  have hF_int : Integrable (fun p : Mom ↦ coeff p * g t₀ x₀ p) := by
    rw [show (fun p : Mom ↦ coeff p * g t₀ x₀ p) = fun p : Mom ↦ (p j * (energy c m p)⁻¹) *
        (w p * g t₀ x₀ p) from funext fun p ↦ by dsimp [coeff]; ring]
    refine hg_int.norm.mono' (((EuclideanSpace.proj j).continuous.aestronglyMeasurable.mul
      (inv_energy_aestronglyMeasurable hc hm)).mul hg_int.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos (energy_pos hc hm p),
      ← div_eq_mul_inv, Real.norm_eq_abs]
    simpa [one_mul] using mul_le_mul_of_nonneg_right
      (abs_coord_div_energy_le_one hc hm p j) (abs_nonneg (w p * g t₀ x₀ p))
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le hsx
    (hx_meas.mono fun _ hx ↦ hcoeff_meas.mul hx) hF_int (hcoeff_meas.smul hdx_meas)
    (hx_bound.mono fun p hp x hx ↦ by
      rw [norm_smul, Real.norm_eq_abs]; dsimp [coeff]
      rw [abs_div, abs_mul, abs_of_pos (energy_pos hc hm p), mul_div_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
        (abs_coord_div_energy_le_one hc hm p j)) (norm_nonneg _)).trans (hp x hx))
    hbx_int (hx_diff.mono fun p hp x hx ↦ (hp x hx).const_mul (coeff p))
  rw [show (fun x ↦ c * ∫ p : Mom, w p * p j * g t₀ x p / energy c m p) = fun x ↦ c * ∫ p : Mom,
      coeff p * g t₀ x p from funext fun x ↦ congrArg _ (integral_congr_ae
    (Eventually.of_forall fun p ↦ by dsimp [coeff]; ring))]
  exact hd.const_smul c

private lemma integrable_weighted_near {w : Mom → ℝ} {g : ℝ → Mom → Mom → ℝ}
    {dg_dx : Mom → Mom → (Mom →L[ℝ] ℝ)} {bound_x : Mom → ℝ} {t₀ : ℝ} {x₀ : Mom} {sx : Set Mom}
    (hw_meas : AEStronglyMeasurable w volume) (hsx : sx ∈ 𝓝 x₀)
    (hx_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (g t₀ x) volume)
    (hg_int : Integrable (fun p ↦ w p * g t₀ x₀ p))
    (hx_bound : ∀ᵐ p : Mom, ∀ x ∈ sx, |w p| * ‖dg_dx x p‖ ≤ bound_x p)
    (hbx_int : Integrable bound_x)
    (hx_diff : ∀ᵐ p : Mom, ∀ x ∈ sx, HasFDerivAt (fun x' ↦ g t₀ x' p) (dg_dx x p) x) :
    ∀ᶠ x in 𝓝 x₀, Integrable (fun p ↦ w p * g t₀ x p) := by
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hsx
  filter_upwards [hx_meas, Metric.ball_mem_nhds x₀ hε_pos] with x hx_m hx_b
  refine integrable_of_norm_sub_le (hw_meas.mul hx_m) hg_int (hbx_int.const_mul ε) ?_
  filter_upwards [hx_bound, hx_diff] with p hbp hdp
  have hbp0 : 0 ≤ bound_x p := le_trans (by positivity) (hbp x₀ (mem_of_mem_nhds hsx))
  have hlip : LipschitzOnWith (Real.nnabs (bound_x p)) (fun x' ↦ w p * g t₀ x' p)
      (Metric.ball x₀ ε) :=
    (convex_ball x₀ ε).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x' hx' ↦ ((hdp x' (hε hx')).const_mul (w p)).hasFDerivWithinAt) fun x' hx' ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs, norm_smul, Real.norm_eq_abs]
        exact (hbp x' (hε hx')).trans (le_abs_self _)
  rw [norm_sub_rev]; rw [Metric.mem_ball, dist_eq_norm] at hx_b
  exact (hlip.norm_sub_le hx_b (Metric.mem_ball_self hε_pos)).trans (by
    rw [Real.coe_nnabs, abs_of_nonneg hbp0, mul_comm]
    exact mul_le_mul_of_nonneg_right hx_b.le hbp0)

private lemma spacetimeDiv_weighted_eq_integral {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {V : ℝ → Mom → Vec4} {w : Mom → ℝ} {g : ℝ → Mom → Mom → ℝ} {dg_dt : ℝ → Mom → ℝ}
    {dg_dx : Mom → Mom → (Mom →L[ℝ] ℝ)} {bound_t bound_x : Mom → ℝ} {t₀ : ℝ} {x₀ : Mom}
    {st : Set ℝ} {sx : Set Mom} (hw_meas : AEStronglyMeasurable w volume)
    (hV_fst : ∀ t, (V t x₀).1 = c * ∫ p : Mom, w p * g t x₀ p)
    (hV_snd : ∀ᶠ x in 𝓝 x₀, ∀ j : Fin 3,
      (V t₀ x).2 j = c * ∫ p : Mom, w p * p j * g t₀ x p / energy c m p)
    (hst : st ∈ 𝓝 t₀) (ht_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (g t x₀) volume)
    (hg_int : Integrable (fun p ↦ w p * g t₀ x₀ p))
    (hdt_meas : AEStronglyMeasurable (dg_dt t₀) volume)
    (ht_bound : ∀ᵐ p : Mom, ∀ t ∈ st, ‖w p * dg_dt t p‖ ≤ bound_t p) (hbt_int : Integrable bound_t)
    (ht_diff : ∀ᵐ p : Mom, ∀ t ∈ st, HasDerivAt (fun t' ↦ g t' x₀ p) (dg_dt t p) t)
    (hsx : sx ∈ 𝓝 x₀) (hx_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (g t₀ x) volume)
    (hdx_meas : AEStronglyMeasurable (dg_dx x₀) volume)
    (hx_bound : ∀ᵐ p : Mom, ∀ x ∈ sx, |w p| * ‖dg_dx x p‖ ≤ bound_x p)
    (hbx_int : Integrable bound_x)
    (hx_diff : ∀ᵐ p : Mom, ∀ x ∈ sx, HasFDerivAt (fun x' ↦ g t₀ x' p) (dg_dx x p) x) :
    DifferentiableAt ℝ (fun t ↦ (V t x₀).1) t₀ ∧
      (∀ j : Fin 3, DifferentiableAt ℝ (fun x ↦ (V t₀ x).2 j) x₀) ∧
      Integrable (fun p : Mom ↦ w p * dg_dt t₀ p) ∧
      Integrable (fun p : Mom ↦ w p * dg_dx x₀ p ((c / energy c m p) • p)) ∧
      spacetimeDiv c V t₀ x₀ =
        ∫ p : Mom, w p * (dg_dt t₀ p + dg_dx x₀ p ((c / energy c m p) • p)) := by
  obtain ⟨hdt_int, ht_der⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Mom)) (F := fun t p ↦ w p * g t x₀ p)
    (F' := fun t p ↦ w p * dg_dt t p) (bound := bound_t) hst
    (ht_meas.mono fun _ ht ↦ hw_meas.mul ht) hg_int (hw_meas.mul hdt_meas) ht_bound hbt_int
    (ht_diff.mono fun p hp t ht ↦ (hp t ht).const_mul (w p))
  have ht_der' : HasDerivAt (fun t ↦ (V t x₀).1) (c * ∫ p : Mom, w p * dg_dt t₀ p) t₀ := by
    simpa only [show (fun t ↦ (V t x₀).1) = fun t ↦ c * ∫ p : Mom, w p * g t x₀ p from
      funext hV_fst] using ht_der.const_mul c
  have hdx_int := integrable_weighted_fderiv_eval hc hm hw_meas hdx_meas
    (hx_bound.mono fun p hp ↦ hp x₀ (mem_of_mem_nhds hsx)) hbx_int
  have hx_der : ∀ j : Fin 3, HasFDerivAt (fun x ↦ (V t₀ x).2 j)
      (c • ∫ p : Mom, (w p * p j / energy c m p) • dg_dx x₀ p) x₀ := fun j ↦
    (hasFDerivAt_weighted_coord_integral hc hm hw_meas hsx hx_meas hg_int hdx_meas hx_bound
      hbx_int hx_diff j).congr_of_eventuallyEq (hV_snd.mono fun _ hx ↦ hx j)
  have hx_coeff_int : ∀ j : Fin 3,
      Integrable (fun p : Mom ↦ (w p * p j / energy c m p) • dg_dx x₀ p) := fun j ↦ by
    refine hbx_int.mono' ((coeff_aestronglyMeasurable hc hm hw_meas j).smul hdx_meas)
      (hx_bound.mono fun p hp ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (energy_pos hc hm p),
      mul_div_assoc]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_coord_div_energy_le_one hc hm p j) (abs_nonneg _)) (norm_nonneg _)).trans_eq
      (by ring)).trans (hp x₀ (mem_of_mem_nhds hsx))
  refine ⟨ht_der'.differentiableAt, fun j ↦ (hx_der j).differentiableAt, hdt_int, hdx_int, ?_⟩
  rw [spacetimeDiv_eq_of_hasDerivAt_hasFDerivAt ht_der' hx_der, inv_mul_cancel_left₀ hc.ne']
  have hspace : ∑ j : Fin 3, (c • ∫ p : Mom, (w p * p j / energy c m p) • dg_dx x₀ p)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      ∫ p : Mom, w p * dg_dx x₀ p ((c / energy c m p) • p) := by
    rw [Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_apply, ContinuousLinearMap.integral_apply (hx_coeff_int j), smul_eq_mul,
        ← integral_const_mul],
      ← integral_finsetSum _ fun j _ ↦ ((hx_coeff_int j).apply_continuousLinearMap _).const_mul c]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_); dsimp only
    rw [Finset.sum_congr rfl fun j _ ↦ show c * ((w p * p j / energy c m p) • dg_dx x₀ p)
          (EuclideanSpace.basisFun (Fin 3) ℝ j) = w p * dg_dx x₀ p
          (((c / energy c m p) * p j) • EuclideanSpace.basisFun (Fin 3) ℝ j) by
        simp only [smul_apply, smul_eq_mul, map_smul]; ring, ← Finset.mul_sum, ← map_sum]
    simp_rw [← smul_smul]; rw [← Finset.smul_sum, basisFun_sum_smul_eq p]
  rw [hspace, ← integral_add hdt_int hdx_int]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by ring)

private lemma spacetimeDiv_particleFourFlow_eq_integral {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {g : ℝ → Mom → Mom → ℝ} {dg_dt : ℝ → Mom → ℝ} {dg_dx : Mom → Mom → (Mom →L[ℝ] ℝ)}
    {bound_t bound_x : Mom → ℝ} {t₀ : ℝ} {x₀ : Mom} {st : Set ℝ} {sx : Set Mom}
    (hst : st ∈ 𝓝 t₀) (ht_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (g t x₀) volume)
    (hg_int : Integrable (g t₀ x₀)) (hdt_meas : AEStronglyMeasurable (dg_dt t₀) volume)
    (ht_bound : ∀ᵐ p : Mom, ∀ t ∈ st, ‖dg_dt t p‖ ≤ bound_t p) (hbt_int : Integrable bound_t)
    (ht_diff : ∀ᵐ p : Mom, ∀ t ∈ st, HasDerivAt (fun t' ↦ g t' x₀ p) (dg_dt t p) t)
    (hsx : sx ∈ 𝓝 x₀) (hx_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (g t₀ x) volume)
    (hdx_meas : AEStronglyMeasurable (dg_dx x₀) volume)
    (hx_bound : ∀ᵐ p : Mom, ∀ x ∈ sx, ‖dg_dx x p‖ ≤ bound_x p) (hbx_int : Integrable bound_x)
    (hx_diff : ∀ᵐ p : Mom, ∀ x ∈ sx, HasFDerivAt (fun x' ↦ g t₀ x' p) (dg_dx x p) x) :
    DifferentiableAt ℝ (fun t ↦ (particleFourFlow c m (g t x₀)).1) t₀ ∧
      (∀ j : Fin 3, DifferentiableAt ℝ (fun x ↦ (particleFourFlow c m (g t₀ x)).2 j) x₀) ∧
      Integrable (fun p : Mom ↦ dg_dt t₀ p) ∧
      Integrable (fun p : Mom ↦ dg_dx x₀ p ((c / energy c m p) • p)) ∧
      spacetimeDiv c (fun t x ↦ particleFourFlow c m (g t x)) t₀ x₀ =
        ∫ p : Mom, dg_dt t₀ p + dg_dx x₀ p ((c / energy c m p) • p) := by
  have hw_meas : AEStronglyMeasurable (fun _ : Mom ↦ (1 : ℝ)) volume :=
    continuous_const.aestronglyMeasurable
  have hg1 : Integrable (fun p : Mom ↦ (1 : ℝ) * g t₀ x₀ p) := by simpa only [one_mul] using hg_int
  have hV_snd : ∀ᶠ x in 𝓝 x₀, ∀ j : Fin 3, (particleFourFlow c m (g t₀ x)).2 j =
      c * ∫ p : Mom, (1 : ℝ) * p j * g t₀ x p / energy c m p := by
    filter_upwards [integrable_weighted_near hw_meas hsx hx_meas hg1 (hx_bound.mono fun p hp x hx ↦
      by simpa only [abs_one, one_mul] using hp x hx) hbx_int hx_diff] with x hx j
    rw [particleFourFlow_snd]
    change c * (EuclideanSpace.proj j) (∫ p : Mom, (g t₀ x p / energy c m p) • p) = _
    rw [← (EuclideanSpace.proj j).integral_comp_comm
      (integrable_smul_div_energy hc hm (by simpa only [one_mul] using hx))]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall fun p ↦ by
      change (g t₀ x p / energy c m p) * p j = _; ring))
  simpa only [one_mul] using spacetimeDiv_weighted_eq_integral hc hm
    (V := fun t x ↦ particleFourFlow c m (g t x)) hw_meas
    (fun t ↦ by simp only [particleFourFlow_fst, one_mul]) hV_snd hst ht_meas hg1 hdt_meas
    (ht_bound.mono fun p hp t ht ↦ by simpa only [one_mul] using hp t ht) hbt_int ht_diff hsx
    hx_meas hdx_meas (hx_bound.mono fun p hp x hx ↦ by simpa only [abs_one, one_mul] using hp x hx)
    hbx_int hx_diff

/-- PDE conservation of each partial particle four-flow `∂_μ N_i^μ = 0` for a solution of the
Marle-type BGK model at `(t₀, x₀)`. -/
theorem spacetimeDiv_particleFourFlow_eq_zero {N : ℕ} {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → ℝ → Mom → Mom → ℝ} {df_dt : ℝ → Mom → ℝ} {df_dx : Mom → Mom → (Mom →L[ℝ] ℝ)}
    {bound_t bound_x : Mom → ℝ} {t₀ : ℝ} {x₀ : Mom} {st : Set ℝ} {sx : Set Mom} (i : Fin N)
    (hc : 0 < c) (hm : ∀ j, 0 < m j) (hτ : ∀ j, 0 < τ j) (hf_int : ∀ j, Integrable (f j t₀ x₀))
    (hf_nn : ∀ j, 0 ≤ᵐ[volume] f j t₀ x₀) (hf_ne : ∀ j, ¬ (f j t₀ x₀ =ᵐ[volume] 0))
    (hst : st ∈ 𝓝 t₀) (ht_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (f i t x₀) volume)
    (hdt_meas : AEStronglyMeasurable (df_dt t₀) volume)
    (ht_bound : ∀ᵐ p : Mom, ∀ t ∈ st, ‖df_dt t p‖ ≤ bound_t p) (hbt_int : Integrable bound_t)
    (ht_diff : ∀ p : Mom, ∀ t ∈ st, HasDerivAt (fun t' ↦ f i t' x₀ p) (df_dt t p) t)
    (hsx : sx ∈ 𝓝 x₀) (hx_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (f i t₀ x) volume)
    (hdx_meas : AEStronglyMeasurable (df_dx x₀) volume)
    (hx_bound : ∀ᵐ p : Mom, ∀ x ∈ sx, ‖df_dx x p‖ ≤ bound_x p) (hbx_int : Integrable bound_x)
    (hx_diff : ∀ p : Mom, ∀ x ∈ sx, HasFDerivAt (fun x' ↦ f i t₀ x' p) (df_dx x p) x)
    (hPDE : ∀ p : Mom, df_dt t₀ p + df_dx x₀ p ((c / energy c (m i) p) • p) = marleRelaxationOp
      c (m i) (τ i) (equilibriumJuttner c m τ (fun j ↦ f j t₀ x₀) i) (f i t₀ x₀) p) :
    spacetimeDiv c (fun t x ↦ particleFourFlow c (m i) (f i t x)) t₀ x₀ = 0 := by
  let _ : NeZero N := ⟨(Fin.pos i).ne'⟩
  rw [(spacetimeDiv_particleFourFlow_eq_integral hc (hm i) hst ht_meas (hf_int i) hdt_meas ht_bound
    hbt_int (Eventually.of_forall ht_diff) hsx hx_meas hdx_meas hx_bound hbx_int
    (Eventually.of_forall hx_diff)).2.2.2.2, show (fun p : Mom ↦ df_dt t₀ p + df_dx x₀ p
      ((c / energy c (m i) p) • p)) = fun p : Mom ↦ marleRelaxationOp c (m i) (τ i)
      (equilibriumJuttner c m τ (fun j ↦ f j t₀ x₀) i) (f i t₀ x₀) p from funext hPDE]
  exact relaxationOp_integral_eq_zero hc hm hτ hf_int hf_nn hf_ne i

private lemma integrable_of_integrable_energy_mul {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {g : Mom → ℝ} (hg : Integrable (fun p : Mom ↦ energy c m p * g p)) : Integrable g := by
  refine (hg.norm.div_const (c * m)).mono' (by
    rw [show g = fun p : Mom ↦ (energy c m p)⁻¹ * (energy c m p * g p) from funext fun p ↦
      (inv_mul_cancel_left₀ (energy_pos hc hm p).ne' (g p)).symm]
    exact (inv_energy_aestronglyMeasurable hc hm).mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (energy_pos hc hm p)]
  exact (le_div_iff₀' (mul_pos hc hm)).mpr
    (mul_le_mul_of_nonneg_right (mul_le_energy hc.le hm.le p) (abs_nonneg _))

private lemma abs_vec4Coord_fourMomentum_le_energy (c m : ℝ) (μ : Fin 4) (p : Mom) :
    |vec4Coord (fourMomentum c m p) μ| ≤ energy c m p := by
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨j, rfl⟩
  · rw [vec4Coord_zero, fourMomentum_fst, abs_of_nonneg (energy_nonneg c m p)]
  · rw [vec4Coord_succ, fourMomentum_snd, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le p j).trans (norm_le_energy c m p)

/-- PDE conservation of the total energy-momentum tensor `∑_i ∂_ν T_i^{μν} = 0` for a solution
of the Marle-type BGK model at `(t₀, x₀)`. -/
theorem spacetimeDiv_totalEnergyMomentumRow_eq_zero {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → ℝ → Mom → Mom → ℝ} {df_dt : Fin N → ℝ → Mom → ℝ}
    {df_dx : Fin N → Mom → Mom → (Mom →L[ℝ] ℝ)} {bound_t bound_x : Fin N → Mom → ℝ}
    {t₀ : ℝ} {x₀ : Mom} {st : Set ℝ} {sx : Set Mom} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i)
    (hf_energy_int : ∀ i, Integrable (fun p : Mom ↦ energy c (m i) p * f i t₀ x₀ p))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i t₀ x₀) (hf_ne : ∀ i, ¬ (f i t₀ x₀ =ᵐ[volume] 0))
    (hst : st ∈ 𝓝 t₀) (ht_meas : ∀ i, ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (f i t x₀) volume)
    (hdt_meas : ∀ i, AEStronglyMeasurable (df_dt i t₀) volume)
    (ht_bound : ∀ i, ∀ᵐ p : Mom, ∀ t ∈ st, ‖energy c (m i) p * df_dt i t p‖ ≤ bound_t i p)
    (hbt_int : ∀ i, Integrable (bound_t i))
    (ht_diff : ∀ i, ∀ p : Mom, ∀ t ∈ st, HasDerivAt (fun t' ↦ f i t' x₀ p) (df_dt i t p) t)
    (hsx : sx ∈ 𝓝 x₀) (hx_meas : ∀ i, ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (f i t₀ x) volume)
    (hdx_meas : ∀ i, AEStronglyMeasurable (df_dx i x₀) volume)
    (hx_bound : ∀ i, ∀ᵐ p : Mom, ∀ x ∈ sx, energy c (m i) p * ‖df_dx i x p‖ ≤ bound_x i p)
    (hbx_int : ∀ i, Integrable (bound_x i))
    (hx_diff : ∀ i, ∀ p : Mom, ∀ x ∈ sx, HasFDerivAt (fun x' ↦ f i t₀ x' p) (df_dx i x p) x)
    (hPDE : ∀ i p, df_dt i t₀ p + df_dx i x₀ p ((c / energy c (m i) p) • p) =
      marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ (fun j ↦ f j t₀ x₀) i)
        (f i t₀ x₀) p) (μ : Fin 4) :
    spacetimeDiv c (fun t x ↦ totalEnergyMomentumRow c m (fun i ↦ f i t x) μ) t₀ x₀ = 0 := by
  have hf_int : ∀ i, Integrable (f i t₀ x₀) :=
    fun i ↦ integrable_of_integrable_energy_mul hc (hm i) (hf_energy_int i)
  have hrow : ∀ i : Fin N,
      DifferentiableAt ℝ (fun t ↦ (energyMomentumRow c (m i) (f i t x₀) μ).1) t₀ ∧
      (∀ j : Fin 3, DifferentiableAt ℝ (fun x ↦ (energyMomentumRow c (m i) (f i t₀ x) μ).2 j) x₀) ∧
      spacetimeDiv c (fun t x ↦ energyMomentumRow c (m i) (f i t x) μ) t₀ x₀ =
        ∫ p : Mom, vec4Coord (fourMomentum c (m i) p) μ * marleRelaxationOp c (m i) (τ i)
          (equilibriumJuttner c m τ (fun j ↦ f j t₀ x₀) i) (f i t₀ x₀) p := fun i ↦ by
    let w : Mom → ℝ := fun p ↦ vec4Coord (fourMomentum c (m i) p) μ
    have hw_cont : Continuous w := by
      rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨j, rfl⟩
      · simpa [w] using continuous_energy c (m i)
      · simpa [w] using (EuclideanSpace.proj j).continuous
    have hg_int : Integrable (fun p : Mom ↦ w p * f i t₀ x₀ p) := by
      refine (hf_energy_int i).norm.mono' (hw_cont.aestronglyMeasurable.mul
        (hf_int i).aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (energy_pos hc (hm i) p)]
      exact mul_le_mul_of_nonneg_right
        (abs_vec4Coord_fourMomentum_le_energy c (m i) μ p) (abs_nonneg _)
    have hV_fst : ∀ t, (energyMomentumRow c (m i) (f i t x₀) μ).1 =
        c * ∫ p : Mom, w p * f i t x₀ p := fun t ↦ by
      rw [energyMomentumRow_fst, energyMomentumTensor_def]; congr 1
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only [w]; rw [vec4Coord_zero, fourMomentum_fst]
      field_simp [(energy_pos hc (hm i) p).ne']
    obtain ⟨htd, hxd, _, _, hdiv⟩ := spacetimeDiv_weighted_eq_integral hc (hm i)
      (V := fun t x ↦ energyMomentumRow c (m i) (f i t x) μ) hw_cont.aestronglyMeasurable
      hV_fst (Eventually.of_forall fun x j ↦ by
        rw [energyMomentumRow_snd_apply, energyMomentumTensor_def]; rfl)
      hst (ht_meas i) hg_int (hdt_meas i) ((ht_bound i).mono fun p hp t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact ((mul_le_mul_of_nonneg_right (abs_vec4Coord_fourMomentum_le_energy c (m i) μ p)
          (abs_nonneg _)).trans_eq (by rw [Real.norm_eq_abs, abs_mul,
            abs_of_pos (energy_pos hc (hm i) p)])).trans (hp t ht))
      (hbt_int i) (Eventually.of_forall (ht_diff i)) hsx (hx_meas i) (hdx_meas i)
      ((hx_bound i).mono fun p hp x hx ↦ (mul_le_mul_of_nonneg_right
        (abs_vec4Coord_fourMomentum_le_energy c (m i) μ p) (norm_nonneg _)).trans (hp x hx))
      (hbx_int i) (Eventually.of_forall (hx_diff i))
    exact ⟨htd, hxd, hdiv.trans (integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp only [w]; rw [hPDE i p]))⟩
  have hsum := spacetimeDiv_sum Finset.univ (c := c)
    (V := fun i t x ↦ energyMomentumRow c (m i) (f i t x) μ)
    (fun i _ ↦ (hrow i).1) (fun i _ ↦ (hrow i).2.1)
  change spacetimeDiv c (fun t x ↦ totalEnergyMomentumRow c m (fun i ↦ f i t x) μ) t₀ x₀ = _ at hsum
  rw [hsum]; simp_rw [fun i ↦ (hrow i).2.2]
  exact sum_fourMomentum_relaxationOp_integral_eq_zero hc hm hτ hf_int hf_nn hf_ne μ

/-! ### Subsection 5.2: Equilibria -/

/-- Pointwise vanishing of the Marle relaxation operator implies equality with the equilibrium
Jüttner distribution. -/
theorem eq_equilibriumJuttner_of_marleRelaxationOp_eq_zero {N : ℕ} {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} {i : Fin N} (hc : 0 < c) (hm : 0 < m i) (hτ : 0 < τ i) (hQ : ∀ p : Mom,
      marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) p = 0) (p : Mom) :
    f i p = equilibriumJuttner c m τ f i p := by
  have hp := hQ p; rw [marleRelaxationOp_def, mul_eq_zero] at hp
  exact (sub_eq_zero.mp (hp.resolve_left
    (div_pos (mul_pos hc hm) (mul_pos hτ (energy_pos hc hm p))).ne')).symm

/-- Almost-everywhere vanishing of the Marle relaxation operator implies a.e. equality with the
equilibrium Jüttner distribution. -/
theorem eq_equilibriumJuttner_of_marleRelaxationOp_ae_zero {N : ℕ} {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} {i : Fin N} (hc : 0 < c) (hm : 0 < m i) (hτ : 0 < τ i)
    (hQ : marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) =ᵐ[volume] 0) :
    f i =ᵐ[volume] equilibriumJuttner c m τ f i := by
  filter_upwards [hQ] with p hp
  change marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) p = 0 at hp
  rw [marleRelaxationOp_def, mul_eq_zero] at hp; exact (sub_eq_zero.mp (hp.resolve_left
    (div_pos (mul_pos hc hm) (mul_pos hτ (energy_pos hc hm p))).ne')).symm

/-- Almost-everywhere vanishing of all relaxation operators implies the equilibrium moment
cancellation relations. -/
theorem equilibria_moments_of_marleRelaxationOp_ae_zero {N : ℕ} {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hQ : ∀ i : Fin N,
      marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) =ᵐ[volume] 0) :
    (∀ i : Fin N, ∫ p : Mom, (equilibriumJuttner c m τ f i p - f i p) / energy c (m i) p = 0) ∧
      (∀ (i : Fin N) (μ : Fin 4), ∫ p : Mom, vec4Coord (fourMomentum c (m i) p) μ *
        (equilibriumJuttner c m τ f i p - f i p) / energy c (m i) p = 0) := by
  have hae : ∀ i, f i =ᵐ[volume] equilibriumJuttner c m τ f i :=
    fun i ↦ eq_equilibriumJuttner_of_marleRelaxationOp_ae_zero hc (hm i) (hτ i) (hQ i)
  exact ⟨fun i ↦ by rw [integral_congr_ae ((hae i).mono fun p hp ↦ show _ = (0 : ℝ) by
    simp [hp]), integral_zero], fun i μ ↦ by rw [integral_congr_ae ((hae i).mono fun p hp ↦
    show _ = (0 : ℝ) by simp [hp]), integral_zero]⟩

private lemma equilibriumJuttner_fourFlow_eq {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (i : Fin N) :
    c • ∫ p : Mom, (equilibriumJuttner c m τ f i p / energy c (m i) p) •
        fourMomentum c (m i) p = (((∫ p : Mom, f i p / energy c (m i) p) /
        juttnerMtilde c (m i) (equilibriumBeta c m τ f)) *
        juttnerM c (m i) (equilibriumBeta c m τ f)) • equilibriumU c m τ f := by
  set β := equilibriumBeta c m τ f; set U := equilibriumU c m τ f
  rw [show (fun p : Mom ↦ (equilibriumJuttner c m τ f i p / energy c (m i) p) •
        fourMomentum c (m i) p) = fun p : Mom ↦ ((∫ q : Mom, f i q / energy c (m i) q) /
        juttnerMtilde c (m i) β) • ((Real.exp (-β * minkowskiInner U
        (fourMomentum c (m i) p)) / energy c (m i) p) • fourMomentum c (m i) p) from
      funext fun p ↦ by rw [equilibriumJuttner_def, juttnerCanonical_def, smul_smul]; congr 1; ring,
    integral_smul, integral_juttner_smul_fourMomentum hc (hm i)
      (equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne)
      (equilibriumU_fst_pos hc hm hτ hf_int hf_nn hf_ne)
      (minkowskiInner_equilibriumU_self hc hm hτ hf_int hf_nn hf_ne),
    ← juttnerM_def, smul_smul, smul_smul, smul_smul]
  dsimp only [β, U]; congr 1; field_simp [hc.ne']

/-- Under the species-wise equilibrium moment-cancellation condition, each species' Eckart
number density and Eckart four-velocity coincide with the Jüttner equilibrium density and common
four-velocity `equilibriumU c m τ f`. -/
theorem eckart_eq_of_equilibria {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (i : Fin N)
    (h_mom : ∀ μ : Fin 4, ∫ p : Mom, vec4Coord (fourMomentum c (m i) p) μ *
      (equilibriumJuttner c m τ f i p - f i p) / energy c (m i) p = 0) :
    eckartDensity c (m i) (f i) = ((∫ p : Mom, f i p / energy c (m i) p) /
        juttnerMtilde c (m i) (equilibriumBeta c m τ f)) *
        juttnerM c (m i) (equilibriumBeta c m τ f) ∧
      eckartFourVelocity c (m i) (f i) = equilibriumU c m τ f := by
  set β := equilibriumBeta c m τ f; set U := equilibriumU c m τ f
  set α : ℝ := ((∫ p : Mom, f i p / energy c (m i) p) / juttnerMtilde c (m i) β) *
    juttnerM c (m i) β
  have hβ := equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne
  have hU0 := equilibriumU_fst_pos hc hm hτ hf_int hf_nn hf_ne
  have hUU := minkowskiInner_equilibriumU_self hc hm hτ hf_int hf_nn hf_ne
  have hJ_int : Integrable (fun p : Mom ↦
      (equilibriumJuttner c m τ f i p / energy c (m i) p) • fourMomentum c (m i) p) := by
    rw [← juttnerAttractor_equilibrium_eq (g_s := fun _ ↦ 1) (h := 1) hc one_pos
      (fun _ ↦ one_pos) hm hτ hf_int hf_nn hf_ne i]
    exact integrable_juttnerAttractor_smul_fourMomentum_div_energy hc (hm i) hβ hU0 hUU
  have hvec_eq : c • ∫ p : Mom, (equilibriumJuttner c m τ f i p / energy c (m i) p) •
      fourMomentum c (m i) p = particleFourFlow c (m i) (f i) := by
    refine vec4Coord_ext fun μ ↦ ?_
    rw [vec4Coord_smul, vec4Coord_integral hJ_int μ, vec4Coord_particleFourFlow hc (hm i)
      (hf_int i) μ]
    congr 1
    have hsub := integral_sub ((vec4CoordCLM μ).integrable_comp hJ_int)
      ((vec4CoordCLM μ).integrable_comp ((integrable_fourMomentum_smul_iff hc (hm i)).mpr
        (hf_int i)))
    simp_rw [vec4CoordCLM_apply, vec4Coord_smul] at hsub
    rw [← sub_eq_zero]; simp_rw [vec4Coord_smul]
    rw [show (∫ p : Mom, vec4Coord (fourMomentum c (m i) p) μ * f i p / energy c (m i) p) =
        ∫ p : Mom, f i p / energy c (m i) p * vec4Coord (fourMomentum c (m i) p) μ from
      integral_congr_ae (Eventually.of_forall fun p ↦ by ring), ← hsub, ← h_mom μ]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  have hsmul_eq : eckartDensity c (m i) (f i) • eckartFourVelocity c (m i) (f i) = α • U := by
    rw [eckartDensity_smul_eckartFourVelocity hc (hm i) (hf_int i) (hf_nn i) (hf_ne i),
      ← hvec_eq, equilibriumJuttner_fourFlow_eq hc hm hτ hf_int hf_nn hf_ne i]
  have hα_pos : 0 < α := mul_pos (div_pos (integral_div_energy_pos hc (hm i) (hf_int i) (hf_nn i)
    (hf_ne i)) (juttnerMtilde_pos hc (hm i) hβ)) (juttnerM_pos hc hβ)
  have hnorm_sq : eckartDensity c (m i) (f i) ^ 2 * c ^ 2 = α ^ 2 * c ^ 2 := by
    have hmink := congrArg (fun v ↦ minkowskiInner v v) hsmul_eq
    simp only [minkowskiInner_smul_left, minkowskiInner_smul_right,
      minkowskiInner_eckartFourVelocity_self hc (hm i) (hf_int i) (hf_nn i) (hf_ne i)] at hmink
    dsimp only [U] at hmink; rw [hUU] at hmink; linarith
  have hn_eq : eckartDensity c (m i) (f i) = α :=
    (sq_eq_sq₀ (eckartDensity_pos hc (hm i) (hf_int i) (hf_nn i) (hf_ne i)).le hα_pos.le).mp
      (mul_right_cancel₀ (sq_pos_of_pos hc).ne' hnorm_sq)
  rw [hn_eq] at hsmul_eq
  exact ⟨hn_eq, smul_right_injective Vec4 hα_pos.ne' hsmul_eq⟩

/-- Bessel ratio relation `(n_i)⁻¹ ∫ f_i / p_i⁰ dp_i = (m_i c)⁻¹ K_1(m_i c² β̃) / K_2(m_i c² β̃)`
under the equilibrium moment-cancellation condition. -/
theorem inv_eckartDensity_mul_integral_of_equilibria {N : ℕ} [NeZero N] {c : ℝ}
    {m τ : Fin N → ℝ} {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (i : Fin N)
    (h_mom : ∀ μ : Fin 4, ∫ p : Mom, vec4Coord (fourMomentum c (m i) p) μ *
      (equilibriumJuttner c m τ f i p - f i p) / energy c (m i) p = 0) :
    (eckartDensity c (m i) (f i))⁻¹ * ∫ p : Mom, f i p / energy c (m i) p = (m i * c)⁻¹ *
      (Real.besselK 1 (m i * c ^ 2 * equilibriumBeta c m τ f) /
        Real.besselK 2 (m i * c ^ 2 * equilibriumBeta c m τ f)) := by
  set β := equilibriumBeta c m τ f
  have hβ := equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne
  have hrat := congrArg (·⁻¹) (juttnerRatio_eq_besselK hc (hm i) hβ)
  rw [juttnerRatio_def, inv_div, mul_inv_rev, inv_div] at hrat
  rw [(eckart_eq_of_equilibria hc hm hτ hf_int hf_nn hf_ne i h_mom).1]
  have h1 : (((∫ p : Mom, f i p / energy c (m i) p) / juttnerMtilde c (m i) β) *
        juttnerM c (m i) β)⁻¹ * ∫ p : Mom, f i p / energy c (m i) p =
      juttnerMtilde c (m i) β / juttnerM c (m i) β := by
    field_simp [(integral_div_energy_pos hc (hm i) (hf_int i) (hf_nn i) (hf_ne i)).ne',
      (juttnerM_pos hc hβ (m := m i)).ne', (juttnerMtilde_pos hc (hm i) hβ).ne']
  rw [h1, hrat]; ring

/-- Single-species equilibrium inverse temperature `β_i` of a single species `f` of mass `m`. -/
def speciesBeta (c m : ℝ) (f : Mom → ℝ) : ℝ := equilibriumBeta c ![m] ![1] ![f]

/-- Unfolding identity for `speciesBeta`. -/
theorem speciesBeta_def (c m : ℝ) (f : Mom → ℝ) :
    speciesBeta c m f = equilibriumBeta c ![m] ![1] ![f] := rfl

private lemma fin1_forall {α : Type*} (P : α → Prop) {x : α} (h : P x) (i : Fin 1) :
    P (![x] i) := by rw [Fin.fin_one_eq_zero i]; exact h

/-- Strict positivity of `speciesBeta c m f`. -/
theorem speciesBeta_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    0 < speciesBeta c m f :=
  equilibriumBeta_pos (m := ![m]) (τ := ![1]) (f := ![f]) hc (fin1_forall (0 < ·) hm)
    (fin1_forall (0 < ·) (one_pos (α := ℝ))) (fin1_forall (Integrable · volume) hf_int)
    (fin1_forall (0 ≤ᵐ[volume] ·) hf_nn) (fin1_forall (fun g ↦ ¬ (g =ᵐ[volume] 0)) hf_ne)

/-- Defining scalar identity `juttnerRatio c m (speciesBeta c m f) * ∫ f / p⁰ = n` for
`speciesBeta`. -/
theorem speciesBeta_spec {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    juttnerRatio c m (speciesBeta c m f) * ∫ p : Mom, f p / energy c m p =
      eckartDensity c m f := by
  have hspec := equilibriumBeta_spec (m := ![m]) (τ := ![1]) (f := ![f]) hc
    (fin1_forall (0 < ·) hm) (fin1_forall (0 < ·) (one_pos (α := ℝ)))
    (fin1_forall (Integrable · volume) hf_int) (fin1_forall (0 ≤ᵐ[volume] ·) hf_nn)
    (fin1_forall (fun g ↦ ¬ (g =ᵐ[volume] 0)) hf_ne)
  rw [equilibriumBetaLHS_def, equilibriumBetaRHS_def, equilibriumMomentumSum_def,
    Fin.sum_univ_one, Fin.sum_univ_one] at hspec; simp only [Matrix.cons_val_zero, div_one] at hspec
  have hn_pos := eckartDensity_pos hc hm hf_int hf_nn hf_ne
  rw [minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_eckartFourVelocity_self hc hm hf_int hf_nn hf_ne,
    show (m * eckartDensity c m f) * ((m * eckartDensity c m f) * c ^ 2) =
      (m * eckartDensity c m f * c) ^ 2 by ring,
    Real.sqrt_sq (mul_pos (mul_pos hm hn_pos) hc).le,
    show c⁻¹ * (m * eckartDensity c m f * c) = m * eckartDensity c m f by field_simp [hc.ne'],
    ← speciesBeta_def] at hspec
  exact mul_left_cancel₀ hm.ne' (by linarith [hspec])

/-- Uniqueness characterization of `speciesBeta c m f`. -/
theorem speciesBeta_eq {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {f : Mom → ℝ}
    (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_ne : ¬ (f =ᵐ[volume] 0))
    {β : ℝ} (hβ : 0 < β)
    (heq : juttnerRatio c m β * ∫ p : Mom, f p / energy c m p = eckartDensity c m f) :
    β = speciesBeta c m f :=
  (strictAntiOn_juttnerRatio hc hm).injOn hβ (speciesBeta_pos hc hm hf_int hf_nn hf_ne)
    (mul_right_cancel₀ (integral_div_energy_pos hc hm hf_int hf_nn hf_ne).ne'
      (heq.trans (speciesBeta_spec hc hm hf_int hf_nn hf_ne).symm))

/-- Under the equilibrium moment-cancellation condition, every species inverse temperature
`speciesBeta c (m i) (f i)` equals the common mixture inverse temperature
`equilibriumBeta c m τ f`. -/
theorem speciesBeta_eq_equilibriumBeta_of_equilibria {N : ℕ} [NeZero N] {c : ℝ}
    {m τ : Fin N → ℝ} {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (i : Fin N)
    (h_mom : ∀ μ : Fin 4, ∫ p : Mom, vec4Coord (fourMomentum c (m i) p) μ *
      (equilibriumJuttner c m τ f i p - f i p) / energy c (m i) p = 0) :
    speciesBeta c (m i) (f i) = equilibriumBeta c m τ f := by
  refine (speciesBeta_eq hc (hm i) (hf_int i) (hf_nn i) (hf_ne i)
    (equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne) ?_).symm
  rw [juttnerRatio_def, (eckart_eq_of_equilibria hc hm hτ hf_int hf_nn hf_ne i h_mom).1]; ring

/-- Equality of species temperature `T_i = (k * equilibriumBeta c m τ f)⁻¹` under the
equilibrium moment-cancellation condition. -/
theorem species_temperature_eq_of_equilibria {N : ℕ} [NeZero N] {c k : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} {T_i β_i : ℝ} (hc : 0 < c) (hk : 0 < k) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (i : Fin N)
    (h_mom : ∀ μ : Fin 4, ∫ p : Mom, vec4Coord (fourMomentum c (m i) p) μ *
      (equilibriumJuttner c m τ f i p - f i p) / energy c (m i) p = 0)
    (hT : 0 < T_i) (hβ_def : β_i = m i * c ^ 2 / (k * T_i))
    (h_bessel : (m i * c / eckartDensity c (m i) (f i)) *
      ∫ p : Mom, f i p / energy c (m i) p = Real.besselK 1 β_i / Real.besselK 2 β_i) :
    T_i = (k * equilibriumBeta c m τ f)⁻¹ := by
  set βtilde := equilibriumBeta c m τ f
  have hβ_eq := strictMonoOn_besselK_one_div_two.injOn (x₁ := β_i) (x₂ := m i * c ^ 2 * βtilde)
    (by rw [hβ_def]; exact div_pos (mul_pos (hm i) (sq_pos_of_pos hc)) (mul_pos hk hT))
    (mul_pos (mul_pos (hm i) (sq_pos_of_pos hc)) (equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne))
    (by rw [← h_bessel, show (m i * c / eckartDensity c (m i) (f i)) *
          ∫ p : Mom, f i p / energy c (m i) p = (m i * c) * ((eckartDensity c (m i) (f i))⁻¹ *
          ∫ p : Mom, f i p / energy c (m i) p) by ring,
        inv_eckartDensity_mul_integral_of_equilibria hc hm hτ hf_int hf_nn hf_ne i h_mom,
        ← mul_assoc, mul_inv_cancel₀ (mul_pos (hm i) hc).ne', one_mul])
  rw [hβ_def] at hβ_eq
  have hinv_T : (k * T_i)⁻¹ = βtilde := mul_left_cancel₀ (mul_pos (hm i) (sq_pos_of_pos hc)).ne'
    (by linear_combination hβ_eq : m i * c ^ 2 * (k * T_i)⁻¹ = m i * c ^ 2 * βtilde)
  have h1 : k * T_i = βtilde⁻¹ := by simpa using congrArg (·⁻¹) hinv_T
  rw [← inv_mul_cancel_left₀ hk.ne' T_i, h1, ← mul_inv_rev, mul_comm βtilde k]

/-- Global equilibrium characterization: if all relaxation operators vanish a.e., then every
species distribution equals its Jüttner attractor a.e. and shares the common four-velocity
`equilibriumU c m τ f` and common inverse temperature `equilibriumBeta c m τ f`. -/
theorem equilibria_of_marleRelaxationOp_ae_zero {N : ℕ} [NeZero N] {c : ℝ}
    {m τ : Fin N → ℝ} {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (hQ : ∀ i : Fin N,
      marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) =ᵐ[volume] 0) :
    (∀ i : Fin N, f i =ᵐ[volume] equilibriumJuttner c m τ f i) ∧
      (∀ i : Fin N, eckartFourVelocity c (m i) (f i) = equilibriumU c m τ f) ∧
      (∀ i : Fin N, speciesBeta c (m i) (f i) = equilibriumBeta c m τ f) := by
  have hmoms := (equilibria_moments_of_marleRelaxationOp_ae_zero hc hm hτ hQ).2
  refine ⟨fun i ↦ eq_equilibriumJuttner_of_marleRelaxationOp_ae_zero hc (hm i) (hτ i) (hQ i),
    fun i ↦ (eckart_eq_of_equilibria hc hm hτ hf_int hf_nn hf_ne i (hmoms i)).2,
    fun i ↦ speciesBeta_eq_equilibriumBeta_of_equilibria hc hm hτ hf_int hf_nn hf_ne i (hmoms i)⟩

/-! ### Subsection 5.3: H-Theorem -/

private lemma one_sub_mul_log_nonpos {x : ℝ} (hx : 0 < x) : (1 - x) * Real.log x ≤ 0 := by
  rcases le_or_gt 1 x with hx1 | hx1
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx1) (Real.log_nonneg hx1)
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1.le) (Real.log_nonpos hx.le hx1.le)

private lemma equilibriumJuttner_pos {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (i : Fin N) (p : Mom) :
    0 < equilibriumJuttner c m τ f i p := by
  rw [equilibriumJuttner_def, juttnerCanonical_def]
  exact mul_pos (div_pos (integral_div_energy_pos hc (hm i) (hf_int i) (hf_nn i) (hf_ne i))
    (juttnerMtilde_pos hc (hm i) (equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne)))
    (Real.exp_pos _)

private lemma marleRelaxationOp_juttner_log_props {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (i : Fin N) :
    Integrable (marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i)) ∧
      Integrable (fun p : Mom ↦ marleRelaxationOp c (m i) (τ i)
        (equilibriumJuttner c m τ f i) (f i) p * Real.log (equilibriumJuttner c m τ f i p)) ∧
      (∫ p : Mom, marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) p *
        Real.log (equilibriumJuttner c m τ f i p)) = -equilibriumBeta c m τ f *
        vec4Coord (equilibriumU c m τ f) 0 * (∫ p : Mom, vec4Coord (fourMomentum c (m i) p) 0 *
          marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) p) +
        ∑ j : Fin 3, equilibriumBeta c m τ f * vec4Coord (equilibriumU c m τ f) j.succ *
          (∫ p : Mom, vec4Coord (fourMomentum c (m i) p) j.succ *
            marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) p) := by
  set β := equilibriumBeta c m τ f; set U := equilibriumU c m τ f
  have hβ := equilibriumBeta_pos hc hm hτ hf_int hf_nn hf_ne
  have hU0 := equilibriumU_fst_pos hc hm hτ hf_int hf_nn hf_ne
  have hUU := minkowskiInner_equilibriumU_self hc hm hτ hf_int hf_nn hf_ne
  have hJ_attr := juttnerAttractor_equilibrium_eq (g_s := fun _ ↦ 1) (h := 1) hc one_pos
    (fun _ ↦ one_pos) hm hτ hf_int hf_nn hf_ne i
  have hQ_int : Integrable (marleRelaxationOp c (m i) (τ i)
      (equilibriumJuttner c m τ f i) (f i)) := by
    rw [← hJ_attr]
    exact integrable_marleRelaxationOp_juttnerAttractor hc (hm i) (hf_int i) hβ hU0 hUU
  have hQμ_int : ∀ μ : Fin 4, Integrable (fun p : Mom ↦ vec4Coord (fourMomentum c (m i) p) μ *
      marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) p) := fun μ ↦ by
    rw [← hJ_attr]
    exact integrable_vec4Coord_mul_marleRelaxationOp_juttnerAttractor hc (hm i) (hf_int i)
      hβ hU0 hUU μ
  have hcoeff_pos : 0 < (∫ q : Mom, f i q / energy c (m i) q) / juttnerMtilde c (m i) β :=
    div_pos (integral_div_energy_pos hc (hm i) (hf_int i) (hf_nn i) (hf_ne i))
      (juttnerMtilde_pos hc (hm i) hβ)
  let C_i := Real.log ((∫ q : Mom, f i q / energy c (m i) q) / juttnerMtilde c (m i) β)
  let Q := marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i)
  have hsplit : (fun p : Mom ↦ Q p * Real.log (equilibriumJuttner c m τ f i p)) =
      fun p : Mom ↦ (C_i * Q p + (-β * vec4Coord U 0) * (vec4Coord (fourMomentum c (m i) p) 0 *
        Q p)) + ∑ j : Fin 3, (β * vec4Coord U j.succ) *
          (vec4Coord (fourMomentum c (m i) p) j.succ * Q p) := funext fun p ↦ by
    rw [equilibriumJuttner_def, juttnerCanonical_def,
      Real.log_mul hcoeff_pos.ne' (Real.exp_pos _).ne', Real.log_exp, minkowskiInner_eq_vec4Coord]
    simp only [mul_add, Finset.mul_sum, sub_eq_add_neg, ← add_assoc, ← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·) (by dsimp only [C_i, β, U]; ring)
      (Finset.sum_congr rfl fun j _ ↦ by dsimp only [β, U]; ring)
  have h1_int : Integrable (fun p : Mom ↦ C_i * Q p +
      (-β * vec4Coord U 0) * (vec4Coord (fourMomentum c (m i) p) 0 * Q p)) :=
    (hQ_int.const_mul C_i).add ((hQμ_int 0).const_mul (-β * vec4Coord U 0))
  have hsum_j_int : Integrable (fun p : Mom ↦ ∑ j : Fin 3,
      (β * vec4Coord U j.succ) * (vec4Coord (fourMomentum c (m i) p) j.succ * Q p)) :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hQμ_int j.succ).const_mul (β * vec4Coord U j.succ)
  refine ⟨hQ_int, by rw [hsplit]; exact h1_int.add hsum_j_int, ?_⟩
  rw [hsplit, integral_add h1_int hsum_j_int, integral_add (hQ_int.const_mul C_i)
      ((hQμ_int 0).const_mul (-β * vec4Coord U 0)), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ (hQμ_int j.succ).const_mul _,
    relaxationOp_integral_eq_zero hc hm hτ hf_int hf_nn hf_ne i, mul_zero, zero_add]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- Vanishing of the log-equilibrium collision integral `∑_i ∫ Q̃_i ln J_i dp_i = 0` from the
conservation constraints alone. -/
theorem sum_integral_marleRelaxationOp_mul_log_juttner_eq_zero {N : ℕ} [NeZero N] {c : ℝ}
    {m τ : Fin N → ℝ} {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    ∑ i : Fin N, ∫ p : Mom, marleRelaxationOp c (m i) (τ i)
      (equilibriumJuttner c m τ f i) (f i) p * Real.log (equilibriumJuttner c m τ f i p) = 0 := by
  simp_rw [fun i ↦ (marleRelaxationOp_juttner_log_props hc hm hτ hf_int hf_nn hf_ne i).2.2,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_fourMomentum_relaxationOp_integral_eq_zero hc hm hτ hf_int hf_nn hf_ne 0,
    mul_zero, zero_add, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.mul_sum,
    sum_fourMomentum_relaxationOp_integral_eq_zero hc hm hτ hf_int hf_nn hf_ne j.succ, mul_zero]

/-- H-theorem entropy production inequality `∑_i ∫ Q̃_i ln f_i dp_i ≤ 0`. -/
theorem sum_integral_marleRelaxationOp_mul_log_nonpos {N : ℕ} [NeZero N] {c : ℝ}
    {m τ : Fin N → ℝ} {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i)
    (hτ : ∀ i, 0 < τ i) (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (hf_pos : ∀ i, ∀ᵐ p : Mom, 0 < f i p)
    (hf_log_int : ∀ i, Integrable (fun p : Mom ↦ marleRelaxationOp c (m i) (τ i)
      (equilibriumJuttner c m τ f i) (f i) p * Real.log (f i p))) :
    ∑ i : Fin N, ∫ p : Mom, marleRelaxationOp c (m i) (τ i)
      (equilibriumJuttner c m τ f i) (f i) p * Real.log (f i p) ≤ 0 := by
  have hJ_int := sum_integral_marleRelaxationOp_mul_log_juttner_eq_zero hc hm hτ hf_int hf_nn hf_ne
  suffices hdiff : ∑ i : Fin N, ((∫ p : Mom, marleRelaxationOp c (m i) (τ i)
        (equilibriumJuttner c m τ f i) (f i) p * Real.log (f i p)) -
      ∫ p : Mom, marleRelaxationOp c (m i) (τ i)
        (equilibriumJuttner c m τ f i) (f i) p * Real.log (equilibriumJuttner c m τ f i p)) ≤ 0 by
    rw [Finset.sum_sub_distrib, hJ_int, sub_zero] at hdiff; exact hdiff
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [← integral_sub (hf_log_int i)
    (marleRelaxationOp_juttner_log_props hc hm hτ hf_int hf_nn hf_ne i).2.1]
  refine integral_nonpos_of_ae ((hf_pos i).mono fun p hp ↦ ?_)
  have hJp := equilibriumJuttner_pos hc hm hτ hf_int hf_nn hf_ne i p
  dsimp only
  rw [show marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) p *
        Real.log (f i p) - marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i)
          (f i) p * Real.log (equilibriumJuttner c m τ f i p) =
      ((c * m i / (τ i * energy c (m i) p)) * equilibriumJuttner c m τ f i p) *
        ((1 - f i p / equilibriumJuttner c m τ f i p) *
          Real.log (f i p / equilibriumJuttner c m τ f i p)) by
    rw [marleRelaxationOp_def, ← mul_sub, ← Real.log_div hp.ne' hJp.ne']; field_simp [hJp.ne']]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (div_pos (mul_pos hc (hm i)) (mul_pos (hτ i) (energy_pos hc (hm i) p))).le hJp.le)
    (one_sub_mul_log_nonpos (div_pos hp hJp))

/-- Phase-space normalized H-theorem dissipation inequality
`∑_i ∫ Q̃_i ln(f_i h³ / g_{s_i}) dp_i ≤ 0`. -/
theorem sum_integral_marleRelaxationOp_mul_log_div_nonpos {N : ℕ} [NeZero N] {c h : ℝ}
    {g_s m τ : Fin N → ℝ} {f : Fin N → Mom → ℝ} (hc : 0 < c) (hh : 0 < h)
    (hg : ∀ i, 0 < g_s i) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (hf_pos : ∀ i, ∀ᵐ p : Mom, 0 < f i p)
    (hf_log_int : ∀ i, Integrable (fun p : Mom ↦ marleRelaxationOp c (m i) (τ i)
      (equilibriumJuttner c m τ f i) (f i) p * Real.log (f i p))) :
    ∑ i : Fin N, ∫ p : Mom, marleRelaxationOp c (m i) (τ i)
      (equilibriumJuttner c m τ f i) (f i) p * Real.log (f i p * h ^ 3 / g_s i) ≤ 0 := by
  have heq : ∀ i : Fin N, (∫ p : Mom, marleRelaxationOp c (m i) (τ i)
        (equilibriumJuttner c m τ f i) (f i) p * Real.log (f i p * h ^ 3 / g_s i)) =
      ∫ p : Mom, marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) p *
        Real.log (f i p) := fun i ↦ by
    have hQ_int := (marleRelaxationOp_juttner_log_props hc hm hτ hf_int hf_nn hf_ne i).1
    have hae : (fun p : Mom ↦ marleRelaxationOp c (m i) (τ i)
          (equilibriumJuttner c m τ f i) (f i) p * Real.log (f i p * h ^ 3 / g_s i)) =ᵐ[volume]
        fun p : Mom ↦ marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) p *
          Real.log (f i p) + Real.log (h ^ 3 / g_s i) *
          marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) p :=
      (hf_pos i).mono fun p hp ↦ by
        dsimp only
        rw [mul_div_assoc, Real.log_mul hp.ne' (div_pos (pow_pos hh 3) (hg i)).ne']; ring
    rw [integral_congr_ae hae, integral_add (hf_log_int i) (hQ_int.const_mul _),
      integral_const_mul, relaxationOp_integral_eq_zero hc hm hτ hf_int hf_nn hf_ne i,
      mul_zero, add_zero]
  simp_rw [heq]
  exact sum_integral_marleRelaxationOp_mul_log_nonpos hc hm hτ hf_int hf_nn hf_ne hf_pos hf_log_int

private lemma nonneg_ae_and_ne_zero_of_pos_ae {f : Mom → ℝ} (hpos : ∀ᵐ p : Mom, 0 < f p) :
    0 ≤ᵐ[volume] f ∧ ¬ (f =ᵐ[volume] 0) := by
  refine ⟨hpos.mono fun _ h ↦ h.le, fun hzero ↦ ?_⟩
  rcases (hpos.and hzero).exists with ⟨p, hp, hz⟩
  simp only [Pi.zero_apply] at hz; linarith

/-- Spacetime H-theorem: the entropy four-flow satisfies `∂_μ S^μ ≥ 0` along solutions of the
multi-species Marle BGK model under dominated differentiation of `f_i ln(f_i h³ / g_{s_i})`. -/
theorem spacetimeDiv_entropyFourFlow_nonneg {N : ℕ} [NeZero N] {c k h : ℝ} {g_s m τ : Fin N → ℝ}
    {f : Fin N → ℝ → Mom → Mom → ℝ} {df_dt : Fin N → ℝ → Mom → ℝ}
    {df_dx : Fin N → Mom → Mom → (Mom →L[ℝ] ℝ)} {bound_t bound_x : Fin N → Mom → ℝ} {t₀ : ℝ}
    {x₀ : Mom} {st : Set ℝ} {sx : Set Mom} (hc : 0 < c) (hk : 0 < k) (hh : 0 < h)
    (hg : ∀ i, 0 < g_s i) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_int : ∀ i, Integrable (f i t₀ x₀)) (hf_log_int : ∀ i, Integrable (fun p : Mom ↦
      f i t₀ x₀ p * Real.log (f i t₀ x₀ p * h ^ 3 / g_s i)))
    (hst : st ∈ 𝓝 t₀) (ht_pos : ∀ i, ∀ᵐ p : Mom, ∀ t ∈ st, 0 < f i t x₀ p)
    (ht_meas : ∀ i, ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (f i t x₀) volume)
    (hdt_meas : ∀ i, AEStronglyMeasurable (df_dt i t₀) volume)
    (ht_bound : ∀ i, ∀ᵐ p : Mom, ∀ t ∈ st,
      ‖(Real.log (f i t x₀ p * h ^ 3 / g_s i) + 1) * df_dt i t p‖ ≤ bound_t i p)
    (hbt_int : ∀ i, Integrable (bound_t i))
    (ht_diff : ∀ i, ∀ p : Mom, ∀ t ∈ st, HasDerivAt (fun t' ↦ f i t' x₀ p) (df_dt i t p) t)
    (hsx : sx ∈ 𝓝 x₀) (hx_pos : ∀ i, ∀ᵐ p : Mom, ∀ x ∈ sx, 0 < f i t₀ x p)
    (hx_meas : ∀ i, ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (f i t₀ x) volume)
    (hdx_meas : ∀ i, AEStronglyMeasurable (df_dx i x₀) volume)
    (hx_bound : ∀ i, ∀ᵐ p : Mom, ∀ x ∈ sx,
      |Real.log (f i t₀ x p * h ^ 3 / g_s i) + 1| * ‖df_dx i x p‖ ≤ bound_x i p)
    (hbx_int : ∀ i, Integrable (bound_x i))
    (hx_diff : ∀ i, ∀ p : Mom, ∀ x ∈ sx, HasFDerivAt (fun x' ↦ f i t₀ x' p) (df_dx i x p) x)
    (hPDE : ∀ i p, df_dt i t₀ p + df_dx i x₀ p ((c / energy c (m i) p) • p) =
      marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ (fun j ↦ f j t₀ x₀) i)
        (f i t₀ x₀) p) :
    0 ≤ spacetimeDiv c (fun t x ↦ entropyFourFlow k h c g_s m (fun i ↦ f i t x)) t₀ x₀ := by
  have hf_pos : ∀ i, ∀ᵐ p : Mom, 0 < f i t₀ x₀ p :=
    fun i ↦ (ht_pos i).mono fun p hp ↦ hp t₀ (mem_of_mem_nhds hst)
  have hf_nn : ∀ i, 0 ≤ᵐ[volume] f i t₀ x₀ := fun i ↦ (nonneg_ae_and_ne_zero_of_pos_ae (hf_pos i)).1
  have hf_ne : ∀ i, ¬ (f i t₀ x₀ =ᵐ[volume] 0) :=
    fun i ↦ (nonneg_ae_and_ne_zero_of_pos_ae (hf_pos i)).2
  let H : Fin N → ℝ → Mom → Mom → ℝ :=
    fun i t x p ↦ f i t x p * Real.log (f i t x p * h ^ 3 / g_s i)
  let dH_dt : Fin N → ℝ → Mom → ℝ :=
    fun i t p ↦ (Real.log (f i t x₀ p * h ^ 3 / g_s i) + 1) * df_dt i t p
  let dH_dx : Fin N → Mom → Mom → (Mom →L[ℝ] ℝ) :=
    fun i x p ↦ (Real.log (f i t₀ x p * h ^ 3 / g_s i) + 1) • df_dx i x p
  have hlog_chain : ∀ {y C : ℝ}, 0 < y → 0 < C →
      HasDerivAt (fun u ↦ u * Real.log (u * C)) (Real.log (y * C) + 1) y := fun {y C} hy hC ↦ by
    have hlog : HasDerivAt (fun u ↦ Real.log (u * C)) (1 * C / (y * C)) y :=
      ((hasDerivAt_id' y).mul_const C).log (mul_pos hy hC).ne'
    exact ((hasDerivAt_id' y).mul hlog).congr_deriv (by
      simp only [one_mul]; field_simp [hy.ne', hC.ne'])
  have hrow : ∀ i : Fin N, DifferentiableAt ℝ (fun t ↦ (particleFourFlow c (m i) (H i t x₀)).1) t₀ ∧
      (∀ j : Fin 3, DifferentiableAt ℝ (fun x ↦ (particleFourFlow c (m i) (H i t₀ x)).2 j) x₀) ∧
      Integrable (fun p : Mom ↦ marleRelaxationOp c (m i) (τ i)
        (equilibriumJuttner c m τ (fun j ↦ f j t₀ x₀) i) (f i t₀ x₀) p * Real.log (f i t₀ x₀ p)) ∧
      spacetimeDiv c (fun t x ↦ particleFourFlow c (m i) (H i t x)) t₀ x₀ =
        ∫ p : Mom, marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ
          (fun j ↦ f j t₀ x₀) i) (f i t₀ x₀) p * Real.log (f i t₀ x₀ p) := fun i ↦ by
    let C := h ^ 3 / g_s i; have hC : 0 < C := div_pos (pow_pos hh 3) (hg i)
    let Q : Mom → ℝ := marleRelaxationOp c (m i) (τ i)
      (equilibriumJuttner c m τ (fun j ↦ f j t₀ x₀) i) (f i t₀ x₀)
    let L : Mom → ℝ := fun p ↦ Real.log (f i t₀ x₀ p * h ^ 3 / g_s i) + 1
    have hmeas_H : ∀ (g : Mom → ℝ), AEStronglyMeasurable g volume →
        AEStronglyMeasurable (fun p : Mom ↦ g p * Real.log (g p * C)) volume := fun g hg_m ↦
      ((measurable_id.mul (Real.measurable_log.comp (measurable_id.mul_const C))).comp_aemeasurable
        hg_m.aemeasurable).aestronglyMeasurable
    have hlog1_m : AEStronglyMeasurable L volume := by
      rw [show L = fun p : Mom ↦ Real.log (f i t₀ x₀ p * C) + 1 from
        funext fun p ↦ by simp only [L, C, mul_div_assoc]]
      exact (((Real.measurable_log.comp (measurable_id.mul_const C)).add_const 1).comp_aemeasurable
        (hf_int i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    obtain ⟨htd, hxd, hdH_dt_int, hdH_dx_int, hdiv⟩ :=
      spacetimeDiv_particleFourFlow_eq_integral (g := H i) hc (hm i) hst
        ((ht_meas i).mono fun t ht ↦ by simpa only [H, mul_div_assoc] using hmeas_H (f i t x₀) ht)
        (hf_log_int i) (show AEStronglyMeasurable (dH_dt i t₀) volume from hlog1_m.mul (hdt_meas i))
        ((ht_bound i).mono fun p hp t ht ↦ by simpa only [dH_dt] using hp t ht) (hbt_int i)
        ((ht_pos i).mono fun p hp t ht ↦ by simpa only [Function.comp_def, H, dH_dt,
          mul_div_assoc] using (hlog_chain (hp t ht) hC).comp t (ht_diff i p t ht))
        hsx
        ((hx_meas i).mono fun x hx ↦ by simpa only [H, mul_div_assoc] using hmeas_H (f i t₀ x) hx)
        (show AEStronglyMeasurable (dH_dx i x₀) volume from hlog1_m.smul (hdx_meas i))
        ((hx_bound i).mono fun p hp x hx ↦ by
          simpa only [dH_dx, norm_smul, Real.norm_eq_abs] using hp x hx)
        (hbx_int i) ((hx_pos i).mono fun p hp x hx ↦ by simpa only [Function.comp_def, H, dH_dx,
          mul_div_assoc] using (hlog_chain (hp x hx) hC).comp_hasFDerivAt x (hx_diff i p x hx))
    have hprod_eq : (fun p : Mom ↦ dH_dt i t₀ p + dH_dx i x₀ p ((c / energy c (m i) p) • p)) =
        fun p : Mom ↦ L p * Q p := funext fun p ↦ by
      dsimp only [dH_dt, dH_dx, L, Q]; rw [smul_apply, smul_eq_mul, ← mul_add, hPDE i p]
    have hsum_int : Integrable (fun p : Mom ↦ L p * Q p) := by
      rw [← hprod_eq]; exact hdH_dt_int.add hdH_dx_int
    have hQ_int := (marleRelaxationOp_juttner_log_props hc hm hτ hf_int hf_nn hf_ne i).1
    have hae_log : (fun p : Mom ↦ Q p * Real.log (f i t₀ x₀ p)) =ᵐ[volume] fun p : Mom ↦
        L p * Q p - (Real.log C + 1) * Q p := (hf_pos i).mono fun p hp ↦ by
      dsimp only [L, Q]; rw [mul_div_assoc, Real.log_mul hp.ne' hC.ne']; ring
    refine ⟨htd, hxd, (hsum_int.sub (hQ_int.const_mul _)).congr hae_log.symm, ?_⟩
    rw [hdiv, hprod_eq, integral_congr_ae hae_log, integral_sub hsum_int (hQ_int.const_mul _),
      integral_const_mul, relaxationOp_integral_eq_zero hc hm hτ hf_int hf_nn hf_ne i,
      mul_zero, sub_zero]
  have hS_eq : (fun t x ↦ entropyFourFlow k h c g_s m (fun i ↦ f i t x)) =
      fun t x ↦ ∑ i : Fin N, (-k) • particleFourFlow c (m i) (H i t x) := by
    ext t x : 2; rw [entropyFourFlow_def]
    exact Finset.sum_congr rfl fun i _ ↦ partialEntropyFourFlow_def k h (g_s i) c (m i) (f i t x)
  have hterm : ∀ i : Fin N, spacetimeDiv c (fun t x ↦ (-k) • particleFourFlow c (m i) (H i t x))
      t₀ x₀ = (-k) * spacetimeDiv c (fun t x ↦ particleFourFlow c (m i) (H i t x)) t₀ x₀ :=
    fun i ↦ spacetimeDiv_smul (hrow i).1 (hrow i).2.1
  rw [hS_eq, spacetimeDiv_sum Finset.univ
    (V := fun i t x ↦ (-k) • particleFourFlow c (m i) (H i t x))
    (fun i _ ↦ (hrow i).1.const_mul (-k)) (fun i _ j ↦ ((hrow i).2.1 j).const_mul (-k))]
  simp_rw [hterm, fun i ↦ (hrow i).2.2.2, ← Finset.mul_sum]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hk.le)
    (sum_integral_marleRelaxationOp_mul_log_nonpos hc hm hτ hf_int hf_nn hf_ne hf_pos
      fun i ↦ (hrow i).2.2.1)

/-! ### Subsection 5.4: Indifferentiability Principle -/

/-- Total momentum distribution `f = ∑_i f_i` across all species in a gas mixture. -/
def totalDist {N : ℕ} (f : Fin N → Mom → ℝ) (p : Mom) : ℝ := ∑ i : Fin N, f i p

/-- Unfolding identity for `totalDist`. -/
theorem totalDist_def {N : ℕ} (f : Fin N → Mom → ℝ) (p : Mom) :
    totalDist f p = ∑ i : Fin N, f i p := rfl

/-- Integrability of `totalDist f` when every species distribution `f_i` is integrable. -/
theorem integrable_totalDist {N : ℕ} {f : Fin N → Mom → ℝ} (hf_int : ∀ i, Integrable (f i)) :
    Integrable (totalDist f) := integrable_finsetSum Finset.univ fun i _ ↦ hf_int i

/-- Nonnegativity a.e. of `totalDist f` when every species distribution `f_i` is nonnegative a.e. -/
theorem nonneg_ae_totalDist {N : ℕ} {f : Fin N → Mom → ℝ} (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) :
    0 ≤ᵐ[volume] totalDist f :=
  (ae_all_iff.mpr hf_nn).mono fun _ hp ↦ Finset.sum_nonneg fun i _ ↦ hp i

/-- Non-vanishing a.e. of `totalDist f` when `[NeZero N]` and every species distribution is
nonnegative and not a.e. zero. -/
theorem not_ae_zero_totalDist {N : ℕ} [NeZero N] {f : Fin N → Mom → ℝ}
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    ¬ (totalDist f =ᵐ[volume] 0) := by
  intro hzero; refine hf_ne 0 ?_; filter_upwards [ae_all_iff.mpr hf_nn, hzero] with p hp hzp
  simp only [Pi.zero_apply, totalDist_def] at hp hzp ⊢
  linarith [hp 0, Finset.single_le_sum (fun i _ ↦ hp i) (Finset.mem_univ (0 : Fin N))]

/-- Reduction of the total particle four-flow `∑_i N_i` to `particleFourFlow c m₀ (totalDist f)`
when all species share rest mass `m₀`. -/
theorem totalParticleFourFlow_eq_single {N : ℕ} {c m₀ : ℝ} {m : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm₀ : 0 < m₀) (hm_eq : ∀ i : Fin N, m i = m₀)
    (hf_int : ∀ i, Integrable (f i)) :
    totalParticleFourFlow c m f = particleFourFlow c m₀ (totalDist f) := by
  rw [totalParticleFourFlow_def]; refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum, particleFourFlow_fst]; simp_rw [particleFourFlow_fst, ← Finset.mul_sum,
      ← integral_finsetSum Finset.univ fun i _ ↦ hf_int i, totalDist_def]
  · rw [Prod.snd_sum, particleFourFlow_snd]
    simp_rw [particleFourFlow_snd, hm_eq, ← Finset.smul_sum,
      ← integral_finsetSum Finset.univ fun i _ ↦ integrable_smul_div_energy hc hm₀ (hf_int i)]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp only; rw [← Finset.sum_smul, ← Finset.sum_div, totalDist_def]))

/-- Reduction of `equilibriumMomentumSum` to `(m₀ / τ₀) • particleFourFlow c m₀ (totalDist f)`
and to the single-species (`Fin 1`) equilibrium momentum sum when `m_i = m₀` and `τ_i = τ₀`. -/
theorem equilibriumMomentumSum_eq_single {N : ℕ} [NeZero N] {c m₀ τ₀ : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm₀ : 0 < m₀) (hm_eq : ∀ i : Fin N, m i = m₀)
    (hτ_eq : ∀ i : Fin N, τ i = τ₀) (hf_int : ∀ i, Integrable (f i))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    equilibriumMomentumSum c m τ f = (m₀ / τ₀) • particleFourFlow c m₀ (totalDist f) ∧
      equilibriumMomentumSum c m τ f = equilibriumMomentumSum c ![m₀] ![τ₀] ![totalDist f] := by
  have h1 : equilibriumMomentumSum c m τ f = (m₀ / τ₀) • particleFourFlow c m₀ (totalDist f) := by
    rw [equilibriumMomentumSum_eq_sum_particleFourFlow hc (fun i ↦ hm_eq i ▸ hm₀)
      hf_int hf_nn hf_ne]; simp_rw [hm_eq, hτ_eq, ← Finset.smul_sum]
    rw [← totalParticleFourFlow_def c (fun _ ↦ m₀) f,
      totalParticleFourFlow_eq_single hc hm₀ (fun _ ↦ rfl) hf_int]
  refine ⟨h1, h1.trans ?_⟩
  rw [equilibriumMomentumSum_def, Fin.sum_univ_one]; simp only [Matrix.cons_val_zero]
  rw [mul_smul, eckartDensity_smul_eckartFourVelocity hc hm₀ (integrable_totalDist hf_int)
    (nonneg_ae_totalDist hf_nn) (not_ae_zero_totalDist hf_nn hf_ne)]

/-- Reduction of the common equilibrium four-velocity to the Eckart four-velocity of `totalDist f`
when all species share rest mass `m₀` and relaxation time `τ₀`. -/
theorem equilibriumU_eq_eckartFourVelocity_totalDist {N : ℕ} [NeZero N] {c m₀ τ₀ : ℝ}
    {m τ : Fin N → ℝ} {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm₀ : 0 < m₀) (hτ₀ : 0 < τ₀)
    (hm_eq : ∀ i : Fin N, m i = m₀) (hτ_eq : ∀ i : Fin N, τ i = τ₀)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    equilibriumU c m τ f = eckartFourVelocity c m₀ (totalDist f) := by
  have hS := (equilibriumMomentumSum_eq_single hc hm₀ hm_eq hτ_eq hf_int hf_nn hf_ne).1
  have ht_int := integrable_totalDist hf_int
  have ht_nn := nonneg_ae_totalDist hf_nn; have ht_ne := not_ae_zero_totalDist hf_nn hf_ne
  have hn := eckartDensity_pos hc hm₀ ht_int ht_nn ht_ne
  have hpos : 0 < m₀ / τ₀ * eckartDensity c m₀ (totalDist f) := mul_pos (div_pos hm₀ hτ₀) hn
  rw [← eckartDensity_smul_eckartFourVelocity hc hm₀ ht_int ht_nn ht_ne, smul_smul] at hS
  rw [equilibriumU_def, hS, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_eckartFourVelocity_self hc hm₀ ht_int ht_nn ht_ne,
    show (m₀ / τ₀ * eckartDensity c m₀ (totalDist f)) * ((m₀ / τ₀ *
      eckartDensity c m₀ (totalDist f)) * c ^ 2) =
      ((m₀ / τ₀ * eckartDensity c m₀ (totalDist f)) * c) ^ 2 by ring,
    Real.sqrt_sq (mul_pos hpos hc).le, smul_smul, show c / (m₀ / τ₀ *
      eckartDensity c m₀ (totalDist f) * c) * (m₀ / τ₀ * eckartDensity c m₀ (totalDist f)) = 1 by
      field_simp [hc.ne', hpos.ne', hn.ne'], one_smul]

/-- Reduction of `equilibriumU` to the single-species (`Fin 1`) equilibrium four-velocity when
`m_i = m₀` and `τ_i = τ₀`. -/
theorem equilibriumU_eq_single {N : ℕ} [NeZero N] {c m₀ τ₀ : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm₀ : 0 < m₀) (hm_eq : ∀ i : Fin N, m i = m₀)
    (hτ_eq : ∀ i : Fin N, τ i = τ₀) (hf_int : ∀ i, Integrable (f i))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    equilibriumU c m τ f = equilibriumU c ![m₀] ![τ₀] ![totalDist f] := by
  rw [equilibriumU_def, equilibriumU_def,
    (equilibriumMomentumSum_eq_single hc hm₀ hm_eq hτ_eq hf_int hf_nn hf_ne).2]

/-- Reduction of `equilibriumBeta` to the single-species (`Fin 1`) equilibrium inverse temperature
when `m_i = m₀` and `τ_i = τ₀`. -/
theorem equilibriumBeta_eq_single {N : ℕ} [NeZero N] {c m₀ τ₀ : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm₀ : 0 < m₀) (hτ₀ : 0 < τ₀)
    (hm_eq : ∀ i : Fin N, m i = m₀) (hτ_eq : ∀ i : Fin N, τ i = τ₀)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) :
    equilibriumBeta c m τ f = equilibriumBeta c ![m₀] ![τ₀] ![totalDist f] := by
  have hLHS : ∀ β : ℝ,
      equilibriumBetaLHS c m τ f β = equilibriumBetaLHS c ![m₀] ![τ₀] ![totalDist f] β :=
    fun β ↦ by
      rw [equilibriumBetaLHS_def, equilibriumBetaLHS_def, Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero]; simp_rw [hm_eq, hτ_eq, ← Finset.mul_sum,
        ← integral_finsetSum Finset.univ fun i _ ↦ integrable_div_energy hc hm₀ (hf_int i),
        ← Finset.sum_div, totalDist_def]
  have hspec := equilibriumBeta_spec hc (fun i ↦ hm_eq i ▸ hm₀) (fun i ↦ hτ_eq i ▸ hτ₀)
    hf_int hf_nn hf_ne
  rw [hLHS, equilibriumBetaRHS_def,
    (equilibriumMomentumSum_eq_single hc hm₀ hm_eq hτ_eq hf_int hf_nn hf_ne).2,
    ← equilibriumBetaRHS_def] at hspec
  exact equilibriumBeta_eq (m := ![m₀]) (τ := ![τ₀]) (f := ![totalDist f]) hc
    (fin1_forall (0 < ·) hm₀) (fin1_forall (0 < ·) hτ₀)
    (fin1_forall (Integrable · volume) (integrable_totalDist hf_int))
    (fin1_forall (0 ≤ᵐ[volume] ·) (nonneg_ae_totalDist hf_nn))
    (fin1_forall (fun g ↦ ¬ (g =ᵐ[volume] 0)) (not_ae_zero_totalDist hf_nn hf_ne))
    (equilibriumBeta_pos hc (fun i ↦ hm_eq i ▸ hm₀) (fun i ↦ hτ_eq i ▸ hτ₀) hf_int hf_nn hf_ne)
    hspec

/-- Reduction of the sum of Jüttner attractors `∑_i J_i` to the single-species (`Fin 1`) Jüttner
attractor for `totalDist f` when `m_i = m₀` and `τ_i = τ₀`. -/
theorem sum_equilibriumJuttner_eq_single {N : ℕ} [NeZero N] {c m₀ τ₀ : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm₀ : 0 < m₀) (hτ₀ : 0 < τ₀)
    (hm_eq : ∀ i : Fin N, m i = m₀) (hτ_eq : ∀ i : Fin N, τ i = τ₀)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (p : Mom) :
    ∑ i : Fin N, equilibriumJuttner c m τ f i p =
      equilibriumJuttner c ![m₀] ![τ₀] ![totalDist f] 0 p := by
  simp_rw [equilibriumJuttner_def, juttnerCanonical_def, hm_eq,
    equilibriumU_eq_single hc hm₀ hm_eq hτ_eq hf_int hf_nn hf_ne,
    equilibriumBeta_eq_single hc hm₀ hτ₀ hm_eq hτ_eq hf_int hf_nn hf_ne]
  simp only [Matrix.cons_val_zero]; rw [← Finset.sum_mul, ← Finset.sum_div,
    ← integral_finsetSum Finset.univ fun i _ ↦ integrable_div_energy hc hm₀ (hf_int i)]
  exact congrArg (· / _ * _) (integral_congr_ae (Eventually.of_forall fun q ↦ by
    dsimp only; rw [← Finset.sum_div, totalDist_def]))

/-- Reduction of the sum of relaxation operators `∑_i Q̃_i` to the single-species Marle
relaxation operator for `totalDist f` when `m_i = m₀` and `τ_i = τ₀`. -/
theorem sum_marleRelaxationOp_eq_single {N : ℕ} [NeZero N] {c m₀ τ₀ : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → Mom → ℝ} (hc : 0 < c) (hm₀ : 0 < m₀) (hτ₀ : 0 < τ₀)
    (hm_eq : ∀ i : Fin N, m i = m₀) (hτ_eq : ∀ i : Fin N, τ i = τ₀)
    (hf_int : ∀ i, Integrable (f i)) (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i)
    (hf_ne : ∀ i, ¬ (f i =ᵐ[volume] 0)) (p : Mom) :
    ∑ i : Fin N, marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) p =
      marleRelaxationOp c m₀ τ₀ (equilibriumJuttner c ![m₀] ![τ₀] ![totalDist f] 0)
        (totalDist f) p := by
  simp_rw [marleRelaxationOp_def, hm_eq, hτ_eq, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_equilibriumJuttner_eq_single hc hm₀ hτ₀ hm_eq hτ_eq hf_int hf_nn hf_ne p, ← totalDist_def]

/-- Indifferentiability principle for the Marle-type BGK PDE: if all species share mass `m₀` and
relaxation time `τ₀`, then the total distribution `totalDist (fun i ↦ f i t x)` satisfies the
single-species (`Fin 1`) Marle BGK equation at `(t₀, x₀)`. -/
theorem totalDist_solves_single_marle {N : ℕ} [NeZero N] {c m₀ τ₀ : ℝ} {m τ : Fin N → ℝ}
    {f : Fin N → ℝ → Mom → Mom → ℝ} {df_dt : Fin N → Mom → ℝ}
    {df_dx : Fin N → Mom → (Mom →L[ℝ] ℝ)} {t₀ : ℝ} {x₀ : Mom}
    (hc : 0 < c) (hm₀ : 0 < m₀) (hτ₀ : 0 < τ₀) (hm_eq : ∀ i : Fin N, m i = m₀)
    (hτ_eq : ∀ i : Fin N, τ i = τ₀) (hf_int : ∀ i, Integrable (f i t₀ x₀))
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i t₀ x₀) (hf_ne : ∀ i, ¬ (f i t₀ x₀ =ᵐ[volume] 0))
    (ht_diff : ∀ i p, HasDerivAt (fun t ↦ f i t x₀ p) (df_dt i p) t₀)
    (hx_diff : ∀ i p, HasFDerivAt (fun x ↦ f i t₀ x p) (df_dx i p) x₀)
    (hPDE : ∀ i p, df_dt i p + df_dx i p ((c / energy c (m i) p) • p) =
      marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ (fun j ↦ f j t₀ x₀) i)
        (f i t₀ x₀) p) :
    let F : Fin 1 → ℝ → Mom → Mom → ℝ := ![fun t x p ↦ totalDist (fun i ↦ f i t x) p]
    let dF_dt : Mom → ℝ := fun p ↦ ∑ i : Fin N, df_dt i p
    let dF_dx : Mom → (Mom →L[ℝ] ℝ) := fun p ↦ ∑ i : Fin N, df_dx i p
    (∀ p : Mom, HasDerivAt (fun t ↦ F 0 t x₀ p) (dF_dt p) t₀) ∧
      (∀ p : Mom, HasFDerivAt (fun x ↦ F 0 t₀ x p) (dF_dx p) x₀) ∧
      (∀ p : Mom, dF_dt p + dF_dx p ((c / energy c m₀ p) • p) = marleRelaxationOp c m₀ τ₀
        (equilibriumJuttner c ![m₀] ![τ₀] (fun j ↦ F j t₀ x₀) 0) (F 0 t₀ x₀) p) := by
  intro F dF_dt dF_dx
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [show (fun t ↦ F 0 t x₀ p) = fun t ↦ ∑ i : Fin N, f i t x₀ p from funext fun t ↦
      totalDist_def (fun i ↦ f i t x₀) p]; exact HasDerivAt.fun_sum fun i _ ↦ ht_diff i p
  · rw [show (fun x ↦ F 0 t₀ x p) = fun x ↦ ∑ i : Fin N, f i t₀ x p from funext fun x ↦
      totalDist_def (fun i ↦ f i t₀ x) p]; exact HasFDerivAt.fun_sum fun i _ ↦ hx_diff i p
  · rw [show (fun j : Fin 1 ↦ F j t₀ x₀) = ![totalDist (fun i ↦ f i t₀ x₀)] from funext fun j ↦
      by rw [Fin.fin_one_eq_zero j]; rfl]
    dsimp only [dF_dt, dF_dx, F, Matrix.cons_val_zero]
    rw [sum_apply, ← Finset.sum_add_distrib, show ∑ i : Fin N, (df_dt i p + df_dx i p
        ((c / energy c m₀ p) • p)) = ∑ i : Fin N, marleRelaxationOp c (m i) (τ i)
        (equilibriumJuttner c m τ (fun j ↦ f j t₀ x₀) i) (f i t₀ x₀) p from
      Finset.sum_congr rfl fun i _ ↦ by rw [← hm_eq i]; exact hPDE i p]
    exact sum_marleRelaxationOp_eq_single hc hm₀ hτ₀ hm_eq hτ_eq hf_int hf_nn hf_ne p

/-! ### Concrete Joint Non-Vacuity Witnesses -/

private lemma gaussian_integrable_exp_neg_norm_sq :
    Integrable (fun p : Mom ↦ Real.exp (-‖p‖ ^ 2)) := by
  refine ((integrable_exp_neg_mul_norm one_pos).const_mul (Real.exp 1)).mono'
    (by fun_prop : Continuous fun p : Mom ↦ Real.exp (-‖p‖ ^ 2)).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖p‖ - 1 / 2)])

private lemma gaussian_integrable_norm_sq_mul_exp :
    Integrable (fun p : Mom ↦ ‖p‖ ^ 2 * Real.exp (-‖p‖ ^ 2)) := by
  refine ((integrable_exp_neg_mul_norm one_pos).const_mul (Real.exp 2)).mono'
    (by fun_prop : Continuous fun p : Mom ↦
      ‖p‖ ^ 2 * Real.exp (-‖p‖ ^ 2)).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le), neg_mul, one_mul]
  calc ‖p‖ ^ 2 * Real.exp (-‖p‖ ^ 2) = 2 * (‖p‖ ^ 2 / 2) * Real.exp (-‖p‖ ^ 2) := by ring
    _ ≤ 2 * Real.exp (‖p‖ ^ 2 / 2) * Real.exp (-‖p‖ ^ 2) := by
        gcongr; linarith [Real.add_one_le_exp (‖p‖ ^ 2 / 2)]
    _ = 2 * Real.exp (-(‖p‖ ^ 2 / 2)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp 1 * Real.exp (1 - ‖p‖) := mul_le_mul (by linarith [Real.add_one_le_exp (1 : ℝ)])
        (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖p‖ - 1)]))
        (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp 2 * Real.exp (-‖p‖) := by
        rw [← Real.exp_add, show 1 + (1 - ‖p‖) = 2 + -‖p‖ by ring, Real.exp_add]

private lemma continuous_minkowskiInner_right (U : Vec4) : Continuous (minkowskiInner U) := by
  rw [show minkowskiInner U = fun v : Vec4 ↦ U.1 * v.1 - ⟪U.2, v.2⟫_ℝ from
    funext fun v ↦ minkowskiInner_def U v]; fun_prop

private lemma integrable_energy_pow_mul_juttner {c m β : ℝ} {U : Vec4} (hc : 0 < c)
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUU : minkowskiInner U U = c ^ 2) (k : ℕ) :
    Integrable (fun p : Mom ↦
      energy c m p ^ k * Real.exp (-β * minkowskiInner U (fourMomentum c m p))) := by
  have hcont : Continuous fun p : Mom ↦ energy c m p ^ k * Real.exp (-β * minkowskiInner U
      (fourMomentum c m p)) := ((continuous_energy c m).pow k).mul (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_minkowskiInner_right U).comp (continuous_fourMomentum c m))))
  refine (integrable_energy_pow_mul_exp_neg (mul_pos hβ (sub_pos.mpr
      (norm_snd_lt_fst_of_minkowskiInner_eq hc hU0 hUU))) c m k).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (energy_nonneg c m p) k) (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (energy_nonneg c m p) k)
  have hcs := (real_inner_le_norm U.2 p).trans (mul_le_mul_of_nonneg_left (norm_le_energy c m p)
    (norm_nonneg _))
  rw [minkowskiInner_def, fourMomentum_fst, fourMomentum_snd]
  nlinarith [mul_le_mul_of_nonpos_left (show (U.1 - ‖U.2‖) * energy c m p ≤
    U.1 * energy c m p - ⟪U.2, p⟫_ℝ by linarith) (neg_nonpos.mpr hβ.le)]

private lemma integrable_juttner_mul_log_const {c m β C D : ℝ} {U : Vec4} (hc : 0 < c)
    (hβ : 0 < β) (hU0 : 0 < U.1) (hUU : minkowskiInner U U = c ^ 2) (hC : 0 < C) (hD : 0 < D) :
    Integrable (fun p : Mom ↦ (C * Real.exp (-β * minkowskiInner U (fourMomentum c m p))) *
      Real.log ((C * Real.exp (-β * minkowskiInner U (fourMomentum c m p))) * D)) := by
  have hf_c : Continuous fun p : Mom ↦ C * Real.exp (-β * minkowskiInner U (fourMomentum c m p)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_minkowskiInner_right U).comp (continuous_fourMomentum c m))))
  refine (((integrable_energy_pow_mul_juttner hc hβ hU0 hUU 0 (m := m)).const_mul
      (C * |Real.log (C * D)|)).add ((integrable_energy_pow_mul_juttner hc hβ hU0 hUU 1
      (m := m)).const_mul (C * β * (U.1 + ‖U.2‖)))).mono'
    (hf_c.mul (Real.continuousOn_log.comp_continuous (hf_c.mul continuous_const) fun _ ↦
      (mul_pos (mul_pos hC (Real.exp_pos _)) hD).ne')).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  have hmink : |minkowskiInner U (fourMomentum c m p)| ≤ (U.1 + ‖U.2‖) * energy c m p := by
    rw [minkowskiInner_def, fourMomentum_fst, fourMomentum_snd]
    have := mul_le_mul_of_nonneg_left (norm_le_energy c m p) (norm_nonneg U.2)
    have := abs_real_inner_le_norm U.2 p; have := abs_of_nonneg (mul_nonneg hU0.le
      (energy_nonneg c m p)); linarith [(abs_sub (U.1 * energy c m p) ⟪U.2, p⟫_ℝ)]
  have hlog : Real.log ((C * Real.exp (-β * minkowskiInner U (fourMomentum c m p))) * D) =
      Real.log (C * D) - β * minkowskiInner U (fourMomentum c m p) := by
    rw [show C * Real.exp (-β * minkowskiInner U (fourMomentum c m p)) * D = (C * D) * Real.exp
      (-β * minkowskiInner U (fourMomentum c m p)) by ring, Real.log_mul (mul_pos hC hD).ne'
      (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hC (Real.exp_pos _)), hlog]
  have htri : |Real.log (C * D) - β * minkowskiInner U (fourMomentum c m p)| ≤
      |Real.log (C * D)| + β * (U.1 + ‖U.2‖) * energy c m p := (abs_sub _ _).trans (by
    rw [abs_mul, abs_of_pos hβ]; linarith [mul_le_mul_of_nonneg_left hmink hβ.le])
  exact (mul_le_mul_of_nonneg_left htri (mul_pos hC (Real.exp_pos _)).le).trans_eq (by
    simp only [Pi.add_apply, pow_zero, one_mul, pow_one]; ring)

private lemma two_species_gaussian_setup :
    let m : Fin 2 → ℝ := ![1, 2]; let τ : Fin 2 → ℝ := ![1, 3]; let g_s : Fin 2 → ℝ := ![2, 3]
    let f : Fin 2 → Mom → ℝ := fun _ p ↦ Real.exp (-‖p‖ ^ 2); let c : ℝ := 2
    (0 < c) ∧ (0 < (1 : ℝ)) ∧ (∀ i, 0 < g_s i) ∧ (∀ i, 0 < m i) ∧ (∀ i, 0 < τ i) ∧
      (∀ i, Integrable (f i)) ∧ (∀ i, ∀ᵐ p : Mom, 0 < f i p) ∧ (∀ i, 0 ≤ᵐ[volume] f i) ∧
      (∀ i, ¬ (f i =ᵐ[volume] 0)) ∧ 0 < equilibriumBeta c m τ f ∧
      0 < (equilibriumU c m τ f).1 ∧
      minkowskiInner (equilibriumU c m τ f) (equilibriumU c m τ f) = c ^ 2 := by
  intro m τ g_s f c
  have hc : 0 < c := by norm_num [c]
  have hm : ∀ i, 0 < m i := Fin.forall_fin_two.mpr ⟨by norm_num [m], by norm_num [m]⟩
  have hτ : ∀ i, 0 < τ i := Fin.forall_fin_two.mpr ⟨by norm_num [τ], by norm_num [τ]⟩
  have hf : ∀ i, Integrable (f i) := fun _ ↦ gaussian_integrable_exp_neg_norm_sq
  have hp : ∀ i : Fin 2, ∀ᵐ p : Mom, 0 < f i p := fun _ ↦
    Eventually.of_forall fun _ ↦ Real.exp_pos _
  have hnn : ∀ i, 0 ≤ᵐ[volume] f i := fun i ↦ (nonneg_ae_and_ne_zero_of_pos_ae (hp i)).1
  have hne : ∀ i, ¬ (f i =ᵐ[volume] 0) := fun i ↦ (nonneg_ae_and_ne_zero_of_pos_ae (hp i)).2
  exact ⟨hc, by norm_num, Fin.forall_fin_two.mpr ⟨by norm_num [g_s], by norm_num [g_s]⟩, hm, hτ,
    hf, hp, hnn, hne, equilibriumBeta_pos hc hm hτ hf hnn hne, equilibriumU_fst_pos hc hm hτ hf
    hnn hne, minkowskiInner_equilibriumU_self hc hm hτ hf hnn hne⟩

/-- Joint non-vacuity witness on the two-species Gaussian mixture from `gaussianMixture_witness`,
verifying `log`-integrability of `Q̃_i * ln f_i` and all H-theorem and dissipation inequalities
for the multi-species Marle model. -/
theorem properties_gaussian_witness :
    let m : Fin 2 → ℝ := ![1, 2]; let τ : Fin 2 → ℝ := ![1, 3]; let g_s : Fin 2 → ℝ := ![2, 3]
    let f : Fin 2 → Mom → ℝ := fun _ p ↦ Real.exp (-‖p‖ ^ 2); let c : ℝ := 2; let h : ℝ := 1
    (∀ i : Fin 2, Integrable (fun p : Mom ↦ marleRelaxationOp c (m i) (τ i)
      (equilibriumJuttner c m τ f i) (f i) p * Real.log (f i p))) ∧
      (∑ i : Fin 2, ∫ p : Mom, marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i)
        (f i) p * Real.log (f i p) ≤ 0) ∧
      (∑ i : Fin 2, ∫ p : Mom, marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i)
        (f i) p * Real.log (f i p * h ^ 3 / g_s i) ≤ 0) ∧
      (∑ i : Fin 2, ∫ p : Mom, marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i)
        (f i) p * Real.log (equilibriumJuttner c m τ f i p) = 0) := by
  intro m τ g_s f c h
  obtain ⟨hc, hh, hg, hm, hτ, hf_int, hf_pos, hf_nn, hf_ne, hβ, hU0, hUU⟩ :=
    two_species_gaussian_setup
  have hf_log_int : ∀ i : Fin 2, Integrable (fun p : Mom ↦ marleRelaxationOp c (m i) (τ i)
      (equilibriumJuttner c m τ f i) (f i) p * Real.log (f i p)) := fun i ↦ by
    set C_i := (∫ q : Mom, f i q / energy c (m i) q) /
      juttnerMtilde c (m i) (equilibriumBeta c m τ f)
    have hJc : Continuous fun p : Mom ↦ equilibriumJuttner c m τ f i p := by
      simp_rw [equilibriumJuttner_def, juttnerCanonical_def]
      exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_minkowskiInner_right _).comp (continuous_fourMomentum c (m i)))))
    have hJ_term : Integrable (fun p : Mom ↦
        (equilibriumJuttner c m τ f i p / energy c (m i) p) * (-‖p‖ ^ 2)) := by
      refine ((integrable_energy_pow_mul_juttner hc hβ hU0 hUU 1 (m := m i)).const_mul C_i).mono'
        ((hJc.div (continuous_energy c (m i)) fun p ↦ (energy_pos hc (hm i) p).ne').mul
          (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
      have he0 := energy_pos hc (hm i) p
      have hC0 : 0 ≤ C_i := (div_pos (integral_div_energy_pos hc (hm i) (hf_int i) (hf_nn i)
        (hf_ne i)) (juttnerMtilde_pos hc (hm i) hβ)).le
      have hle : ‖p‖ ^ 2 / energy c (m i) p ≤ energy c (m i) p := (div_le_iff₀ he0).mpr
        (by nlinarith [norm_le_energy c (m i) p, norm_nonneg p])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (equilibriumJuttner_pos hc hm hτ
          hf_int hf_nn hf_ne i p).le he0.le), abs_neg, abs_of_nonneg (sq_nonneg _),
        equilibriumJuttner_def, juttnerCanonical_def]
      exact (show _ = C_i * ((‖p‖ ^ 2 / energy c (m i) p) * Real.exp (-equilibriumBeta c m τ f *
        minkowskiInner (equilibriumU c m τ f) (fourMomentum c (m i) p))) by
        dsimp only [C_i]; ring).trans_le (by rw [pow_one]; gcongr)
    have hf_term : Integrable (fun p : Mom ↦ (f i p / energy c (m i) p) * (-‖p‖ ^ 2)) := by
      refine (gaussian_integrable_norm_sq_mul_exp.div_const (c * m i)).mono'
        (((Real.continuous_exp.comp (by fun_prop : Continuous fun p : Mom ↦ -‖p‖ ^ 2)).div
          (continuous_energy c (m i)) fun p ↦ (energy_pos hc (hm i) p).ne').mul
          (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (Real.exp_pos _).le
          (energy_pos hc (hm i) p).le), abs_neg, abs_of_nonneg (sq_nonneg _), show f i p /
          energy c (m i) p * ‖p‖ ^ 2 = ‖p‖ ^ 2 * Real.exp (-‖p‖ ^ 2) / energy c (m i) p by
        dsimp only [f]; ring]
      exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (mul_pos hc (hm i)) (mul_le_energy hc.le (hm i).le p)
    rw [show (fun p : Mom ↦ marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ f i) (f i) p *
          Real.log (f i p)) = fun p : Mom ↦ (c * m i / τ i) * ((equilibriumJuttner c m τ f i p /
          energy c (m i) p) * (-‖p‖ ^ 2) - (f i p / energy c (m i) p) * (-‖p‖ ^ 2)) from
      funext fun p ↦ by rw [marleRelaxationOp_def]; dsimp only [f]; rw [Real.log_exp]; ring]
    exact (hJ_term.sub hf_term).const_mul _
  exact ⟨hf_log_int, sum_integral_marleRelaxationOp_mul_log_nonpos hc hm hτ hf_int hf_nn hf_ne
      hf_pos hf_log_int, sum_integral_marleRelaxationOp_mul_log_div_nonpos hc hh hg hm hτ hf_int
      hf_nn hf_ne hf_pos hf_log_int,
    sum_integral_marleRelaxationOp_mul_log_juttner_eq_zero hc hm hτ hf_int hf_nn hf_ne⟩

private lemma equilibriumJuttner_idem {N : ℕ} [NeZero N] {c : ℝ} {m τ : Fin N → ℝ}
    {f₀ : Fin N → Mom → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf₀_int : ∀ i, Integrable (f₀ i)) (hf₀_nn : ∀ i, 0 ≤ᵐ[volume] f₀ i)
    (hf₀_ne : ∀ i, ¬ (f₀ i =ᵐ[volume] 0)) : ∀ i : Fin N,
    equilibriumJuttner c m τ (equilibriumJuttner c m τ f₀) i = equilibriumJuttner c m τ f₀ i := by
  set J := equilibriumJuttner c m τ f₀; set β₀ := equilibriumBeta c m τ f₀
  set U₀ := equilibriumU c m τ f₀
  have hβ₀ := equilibriumBeta_pos hc hm hτ hf₀_int hf₀_nn hf₀_ne
  have hU₀0 := equilibriumU_fst_pos hc hm hτ hf₀_int hf₀_nn hf₀_ne
  have hU₀U₀ := minkowskiInner_equilibriumU_self hc hm hτ hf₀_int hf₀_nn hf₀_ne
  have hJ_int : ∀ i, Integrable (J i) := fun i ↦ by
    rw [show J i = fun p ↦ ((∫ q : Mom, f₀ i q / energy c (m i) q) / juttnerMtilde c (m i) β₀) *
        (energy c (m i) p ^ 0 * Real.exp (-β₀ * minkowskiInner U₀ (fourMomentum c (m i) p))) from
      funext fun p ↦ by simp [J, equilibriumJuttner_def, juttnerCanonical_def, β₀, U₀]]
    exact (integrable_energy_pow_mul_juttner hc hβ₀ hU₀0 hU₀U₀ 0 (m := m i)).const_mul _
  have hJ_pos : ∀ i, ∀ᵐ p : Mom, 0 < J i p := fun i ↦
    Eventually.of_forall fun p ↦ equilibriumJuttner_pos hc hm hτ hf₀_int hf₀_nn hf₀_ne i p
  have hJ_nn : ∀ i, 0 ≤ᵐ[volume] J i := fun i ↦ (nonneg_ae_and_ne_zero_of_pos_ae (hJ_pos i)).1
  have hJ_ne : ∀ i, ¬ (J i =ᵐ[volume] 0) := fun i ↦ (nonneg_ae_and_ne_zero_of_pos_ae (hJ_pos i)).2
  have hattr : (fun i ↦ juttnerAttractor 1 1 (equilibriumMu c 1 (fun _ ↦ 1) m τ f₀ i)
      β₀ U₀ c (m i)) = J := funext fun i ↦
    juttnerAttractor_equilibrium_eq hc one_pos (fun _ ↦ one_pos) hm hτ hf₀_int hf₀_nn hf₀_ne i
  have hiff := (conservationConstraints_juttnerAttractor_iff hc hm hτ hf₀_int hβ₀ hU₀0 hU₀U₀).mp
    (by rw [hattr]; exact conservationConstraints_equilibriumJuttner hc hm hτ hf₀_int hf₀_nn hf₀_ne)
  have hnum : ∀ i, ∫ p : Mom, J i p / energy c (m i) p = ∫ p : Mom, f₀ i p / energy c (m i) p :=
    fun i ↦ by simpa only [← hattr] using hiff.1 i
  have hS_eq : equilibriumMomentumSum c m τ J = equilibriumMomentumSum c m τ f₀ := by
    rw [equilibriumMomentumSum_eq_sum_particleFourFlow hc hm hJ_int hJ_nn hJ_ne,
      equilibriumMomentumSum_eq_sum_particleFourFlow hc hm hf₀_int hf₀_nn hf₀_ne]
    simp_rw [particleFourFlow_eq_integral hc (hm _) (hJ_int _), particleFourFlow_eq_integral hc
      (hm _) (hf₀_int _), smul_comm (m _ / τ _) c, ← Finset.smul_sum]
    congr 1; simpa only [← hattr] using hiff.2
  have hU_idem : equilibriumU c m τ J = U₀ := by rw [equilibriumU_def, hS_eq]; rfl
  have hβ_idem : equilibriumBeta c m τ J = β₀ := by
    refine (equilibriumBeta_eq hc hm hτ hJ_int hJ_nn hJ_ne hβ₀ ?_).symm
    rw [equilibriumBetaLHS_def, equilibriumBetaRHS_def, hS_eq]
    simp_rw [hnum]; exact equilibriumBeta_spec hc hm hτ hf₀_int hf₀_nn hf₀_ne
  intro i; ext p; rw [equilibriumJuttner_def, juttnerCanonical_def, hU_idem, hβ_idem, hnum i]; rfl

/-- Joint non-vacuity witness for the spacetime PDE conservation, equilibrium, and H-theorem
results on a stationary two-species Jüttner equilibrium solution. -/
theorem properties_equilibrium_pde_witness :
    let m : Fin 2 → ℝ := ![1, 2]; let τ : Fin 2 → ℝ := ![1, 3]; let g_s : Fin 2 → ℝ := ![2, 3]
    let f₀ : Fin 2 → Mom → ℝ := fun _ p ↦ Real.exp (-‖p‖ ^ 2); let c : ℝ := 2
    let k : ℝ := 1; let h : ℝ := 1; let t₀ : ℝ := 0; let x₀ : Mom := 0
    let f : Fin 2 → ℝ → Mom → Mom → ℝ := fun i _ _ p ↦ equilibriumJuttner c m τ f₀ i p
    (∀ i : Fin 2, spacetimeDiv c (fun t x ↦ particleFourFlow c (m i) (f i t x)) t₀ x₀ = 0) ∧
      (∀ μ : Fin 4,
        spacetimeDiv c (fun t x ↦ totalEnergyMomentumRow c m (fun i ↦ f i t x) μ) t₀ x₀ = 0) ∧
      (0 ≤ spacetimeDiv c (fun t x ↦ entropyFourFlow k h c g_s m (fun i ↦ f i t x)) t₀ x₀) ∧
      ((∀ i : Fin 2, f i t₀ x₀ =ᵐ[volume] equilibriumJuttner c m τ (fun j ↦ f j t₀ x₀) i) ∧
        (∀ i : Fin 2, eckartFourVelocity c (m i) (f i t₀ x₀) =
          equilibriumU c m τ (fun j ↦ f j t₀ x₀)) ∧
        (∀ i : Fin 2, speciesBeta c (m i) (f i t₀ x₀) =
          equilibriumBeta c m τ (fun j ↦ f j t₀ x₀))) := by
  intro m τ g_s f₀ c k h t₀ x₀ f
  obtain ⟨hc, hh, hg, hm, hτ, hf₀_int, hf₀_pos, hf₀_nn, hf₀_ne, hβ₀, hU₀0, hU₀U₀⟩ :=
    two_species_gaussian_setup
  have hk : 0 < k := by norm_num [k]
  set β₀ := equilibriumBeta c m τ f₀; set U₀ := equilibriumU c m τ f₀
  have hf_pos : ∀ i, ∀ᵐ p : Mom, 0 < f i t₀ x₀ p := fun i ↦
    Eventually.of_forall fun p ↦ equilibriumJuttner_pos hc hm hτ hf₀_int hf₀_nn hf₀_ne i p
  have hf_nn : ∀ i, 0 ≤ᵐ[volume] f i t₀ x₀ := fun i ↦ (nonneg_ae_and_ne_zero_of_pos_ae (hf_pos i)).1
  have hf_ne : ∀ i, ¬ (f i t₀ x₀ =ᵐ[volume] 0) := fun i ↦
    (nonneg_ae_and_ne_zero_of_pos_ae (hf_pos i)).2
  have hf_energy_int : ∀ i, Integrable (fun p : Mom ↦ energy c (m i) p * f i t₀ x₀ p) := fun i ↦ by
    rw [show (fun p : Mom ↦ energy c (m i) p * f i t₀ x₀ p) = fun p : Mom ↦ ((∫ q : Mom,
        f₀ i q / energy c (m i) q) / juttnerMtilde c (m i) β₀) * (energy c (m i) p ^ 1 *
        Real.exp (-β₀ * minkowskiInner U₀ (fourMomentum c (m i) p))) from funext fun p ↦ by
      simp only [f, equilibriumJuttner_def, juttnerCanonical_def, pow_one, β₀, U₀]; ring]
    exact (integrable_energy_pow_mul_juttner hc hβ₀ hU₀0 hU₀U₀ 1 (m := m i)).const_mul _
  have hf_int i := integrable_of_integrable_energy_mul hc (hm i) (hf_energy_int i)
  have hJ_idem := equilibriumJuttner_idem hc hm hτ hf₀_int hf₀_nn hf₀_ne
  have hPDE : ∀ i p, (0 : ℝ) + (0 : Mom →L[ℝ] ℝ) ((c / energy c (m i) p) • p) = marleRelaxationOp
      c (m i) (τ i) (equilibriumJuttner c m τ (fun j ↦ f j t₀ x₀) i) (f i t₀ x₀) p := fun i p ↦
    by dsimp only [f, c, m, τ, f₀]; rw [hJ_idem i, marleRelaxationOp_def]; simp
  have hf_log_int : ∀ i, Integrable (fun p : Mom ↦ f i t₀ x₀ p * Real.log (f i t₀ x₀ p * h ^ 3 /
      g_s i)) := fun i ↦ (integrable_juttner_mul_log_const hc hβ₀ hU₀0 hU₀U₀ (div_pos
      (integral_div_energy_pos hc (hm i) (hf₀_int i) (hf₀_nn i) (hf₀_ne i))
      (juttnerMtilde_pos hc (hm i) hβ₀)) (m := m i) (div_pos (pow_pos hh 3) (hg i))).congr
      (Eventually.of_forall fun p ↦ by simp only [f, equilibriumJuttner_def, juttnerCanonical_def,
        β₀, U₀, c, m, τ, f₀, h, g_s, mul_div_assoc])
  have hQ_ae : ∀ i : Fin 2, marleRelaxationOp c (m i) (τ i) (equilibriumJuttner c m τ
      (fun j ↦ f j t₀ x₀) i) (f i t₀ x₀) =ᵐ[volume] 0 := fun i ↦ Eventually.of_forall fun p ↦ by
    change marleRelaxationOp c (m i) (τ i) _ _ p = 0; dsimp only [f, c, m, τ, f₀]
    rw [hJ_idem i, marleRelaxationOp_def]; simp
  let hz := integrable_zero Mom ℝ volume
  let hcm : AEStronglyMeasurable (fun _ : Mom ↦ (0 : ℝ)) volume := by fun_prop
  let hdxm : AEStronglyMeasurable (fun _ : Mom ↦ (0 : Mom →L[ℝ] ℝ)) volume := by fun_prop
  let hm_f := fun i ↦ Eventually.of_forall (f := 𝓝 t₀) fun _ ↦ (hf_int i).aestronglyMeasurable
  let hm_x := fun i ↦ Eventually.of_forall (f := 𝓝 x₀) fun _ ↦ (hf_int i).aestronglyMeasurable
  refine ⟨fun i ↦ spacetimeDiv_particleFourFlow_eq_zero i hc hm hτ hf_int hf_nn hf_ne
      Filter.univ_mem (hm_f i) hcm (Eventually.of_forall fun _ _ _ ↦ by simp) hz
      (fun _ _ _ ↦ hasDerivAt_const _ _) Filter.univ_mem (hm_x i) hdxm
      (Eventually.of_forall fun _ _ _ ↦ by simp) hz (fun _ _ _ ↦ hasFDerivAt_const _ _) (hPDE i),
    fun μ ↦ spacetimeDiv_totalEnergyMomentumRow_eq_zero hc hm hτ hf_energy_int hf_nn hf_ne
      Filter.univ_mem hm_f (fun _ ↦ hcm) (fun _ ↦ Eventually.of_forall fun _ _ _ ↦ by simp) (fun _ ↦
      hz) (fun _ _ _ _ ↦ hasDerivAt_const _ _) Filter.univ_mem hm_x (fun _ ↦ hdxm) (fun _ ↦
      Eventually.of_forall fun _ _ _ ↦ by simp) (fun _ ↦ hz) (fun _ _ _ _ ↦ hasFDerivAt_const _ _)
      hPDE μ,
    spacetimeDiv_entropyFourFlow_nonneg hc hk hh hg hm hτ hf_int hf_log_int Filter.univ_mem
      (fun i ↦ (hf_pos i).mono fun p hp _ _ ↦ hp) hm_f (fun _ ↦ hcm) (fun _ ↦ Eventually.of_forall
      fun _ _ _ ↦ by simp) (fun _ ↦ hz) (fun _ _ _ _ ↦ hasDerivAt_const _ _) Filter.univ_mem
      (fun i ↦ (hf_pos i).mono fun p hp _ _ ↦ hp) hm_x (fun _ ↦ hdxm) (fun _ ↦ Eventually.of_forall
      fun _ _ _ ↦ by simp) (fun _ ↦ hz) (fun _ _ _ _ ↦ hasFDerivAt_const _ _) hPDE,
    equilibria_of_marleRelaxationOp_ae_zero hc hm hτ hf_int hf_nn hf_ne hQ_ae⟩

end Papers.arxiv_2306_05349
