module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Benettin, Giuseppe Orsatti,
   Antonio Ponno, "On the role of the Integrable Toda model in one-dimensional molecular
   dynamics", arXiv:2307.00596 (v1), https://arxiv.org/abs/2307.00596v1, DOI:
   https://doi.org/10.1007/s10955-023-03147-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00596.SymplecticValence
public import Papers.arxiv_2307_00596.TodaCharacterization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2307_00596.HardCoreConvergence
import TauCeti.Dynamics.Flow.Variational

/-!
# Three-Particle Periodic Ring, Hénon's Third Integral, and Hénon–Heiles Reduction

Formalization of the three-particle periodic ring Hamiltonian, conservation of total momentum,
Hénon's conserved third integral for the three-particle Toda ring, and the Ford–Stoddard–Turner
Jacobi reduction relating the cubic-truncated Toda ring `\mathcal{T}_3` at `\lambda = -2` to the
planar Hénon–Heiles Hamiltonian up to the exact energy factor `6` from Giancarlo Benettin, Giuseppe
Orsatti, and Antonio Ponno, *On the role of the integrable Toda model in one-dimensional molecular
dynamics* (`arXiv:2307.00596v1`), Section 3C.

## Main declarations

- **Three-particle periodic ring**: `Ring3PhaseSpace`, `threeParticleRingHamiltonian`,
  `threeParticleTotalMomentum`, `threeParticleBarycenter`,
  `poissonBracket_threeParticleRingHamiltonian_totalMomentum`,
  `threeParticleTotalMomentum_conserved`,
  `threeParticleRing_hamiltonianVectorField_mem_zeroSubspace`.
- **Hénon's third integral**: `henonTodaThirdIntegral`,
  `poissonBracket_threeParticleToda_henonTodaThirdIntegral`,
  `poissonBracket_threeParticleRing_todaPotential_henonTodaThirdIntegral`,
  `poissonBracket_totalMomentum_henonTodaThirdIntegral`,
  `henonTodaThirdIntegral_conserved`, `henonTodaThirdIntegral_conserved_todaPotential`.
- **Ford–Stoddard–Turner Jacobi reduction to Hénon–Heiles**: `henonHeilesHamiltonian`,
  `henonHeilesToRing3`, `ring3ToHenonHeiles`, `range_henonHeilesToRing3`,
  `isCanonicalWithValence_henonHeilesToRing3`,
  `threeParticleRingHamiltonian_cubic_henonHeilesToRing3`,
  `threeParticleRingHamiltonian_todaTrunc_three_henonHeilesToRing3`,
  `hasDerivAt_henonHeilesToRing3_iff`, `hasDerivAt_henonHeilesToRing3_todaTrunc_three_iff`.

## Source correspondence (`role_of_toda.tex`, `arXiv:2307.00596v1`)

- Section 3C (, lines 675–713): three-particle periodic ring Hamiltonian,
  integrability via Hénon's conserved third integral, and exact factor-`6` energy relation between
  `\mathcal{T}_3` (at `\lambda = -2`) and the Hénon–Heiles Hamiltonian.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2307_00596

section ThreeParticleRing

/-- Phase space `(ζ, η) ∈ ℝ³ × ℝ³` of three particles on a periodic ring. -/
abbrev Ring3PhaseSpace : Type :=
  EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)

private lemma vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := by rfl
private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := by rfl
private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := by rfl

@[simp]
private lemma vecHead_vecCons {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) :
    Matrix.vecHead (Matrix.vecCons a v) = a := by rfl

private lemma proj_apply_ofLp {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.proj (𝕜 := ℝ) i x = x.ofLp i := by rfl

/-- Hamiltonian `H(ζ, η) = ∑_{i = 0}^2 (η_i² / 2 + V(ζ_{(i + 1) mod 3} - ζ_i))` of three unit-mass
particles on a periodic ring. -/
noncomputable def threeParticleRingHamiltonian (V : ℝ → ℝ) (z : Ring3PhaseSpace) : ℝ :=
  ∑ i : Fin 3, ((z.2.ofLp i) ^ 2 / 2 + V (z.1.ofLp ⟨((i : ℕ) + 1) % 3, by omega⟩ - z.1.ofLp i))

theorem threeParticleRingHamiltonian_def (V : ℝ → ℝ) (z : Ring3PhaseSpace) :
    threeParticleRingHamiltonian V z =
      ∑ i : Fin 3,
        ((z.2.ofLp i) ^ 2 / 2 + V (z.1.ofLp ⟨((i : ℕ) + 1) % 3, by omega⟩ - z.1.ofLp i)) := by rfl

/-- Explicit three-bond expansion of `threeParticleRingHamiltonian`. -/
theorem threeParticleRingHamiltonian_eq (V : ℝ → ℝ) (z : Ring3PhaseSpace) :
    threeParticleRingHamiltonian V z =
      ((z.2.ofLp 0) ^ 2 / 2 + V (z.1.ofLp 1 - z.1.ofLp 0)) +
      ((z.2.ofLp 1) ^ 2 / 2 + V (z.1.ofLp 2 - z.1.ofLp 1)) +
      ((z.2.ofLp 2) ^ 2 / 2 + V (z.1.ofLp 0 - z.1.ofLp 2)) := by
  unfold threeParticleRingHamiltonian
  rw [Fin.sum_univ_three]
  rfl

/-- Total momentum `η_0 + η_1 + η_2` of the three-particle periodic ring. -/
def threeParticleTotalMomentum (z : Ring3PhaseSpace) : ℝ :=
  ∑ i : Fin 3, z.2.ofLp i

theorem threeParticleTotalMomentum_def (z : Ring3PhaseSpace) :
    threeParticleTotalMomentum z = ∑ i : Fin 3, z.2.ofLp i := by rfl

theorem threeParticleTotalMomentum_eq (z : Ring3PhaseSpace) :
    threeParticleTotalMomentum z = z.2.ofLp 0 + z.2.ofLp 1 + z.2.ofLp 2 := by
  rw [threeParticleTotalMomentum_def, Fin.sum_univ_three]

/-- Coordinate sum `ζ_0 + ζ_1 + ζ_2` (three times the center of mass) on `Ring3PhaseSpace`. -/
def threeParticleBarycenter (z : Ring3PhaseSpace) : ℝ :=
  ∑ i : Fin 3, z.1.ofLp i

theorem threeParticleBarycenter_def (z : Ring3PhaseSpace) :
    threeParticleBarycenter z = ∑ i : Fin 3, z.1.ofLp i := by rfl

theorem threeParticleBarycenter_eq (z : Ring3PhaseSpace) :
    threeParticleBarycenter z = z.1.ofLp 0 + z.1.ofLp 1 + z.1.ofLp 2 := by
  rw [threeParticleBarycenter_def, Fin.sum_univ_three]

private lemma hasFDerivAt_fst_coord {n : ℕ} (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.1.ofLp i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hasFDerivAt_fst

private lemma hasFDerivAt_snd_coord {n : ℕ} (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.2.ofLp i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hasFDerivAt_snd

private lemma hasFDerivAt_snd_sq_half {n : ℕ} (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.2.ofLp i ^ 2 / 2)
      (z.2.ofLp i • (EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))) z := by
  have h1d : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) (z.2.ofLp i) (z.2.ofLp i) := by
    convert ((hasDerivAt_pow 2 (z.2.ofLp i)).div_const 2) using 1
    ring
  exact h1d.comp_hasFDerivAt z (hasFDerivAt_snd_coord i z)

private lemma hasFDerivAt_threeParticleRingHamiltonian {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    (z : Ring3PhaseSpace) :
    HasFDerivAt (threeParticleRingHamiltonian V)
      ((innerSL ℝ (WithLp.toLp 2 ![
          deriv V (z.1.ofLp 0 - z.1.ofLp 2) - deriv V (z.1.ofLp 1 - z.1.ofLp 0),
          deriv V (z.1.ofLp 1 - z.1.ofLp 0) - deriv V (z.1.ofLp 2 - z.1.ofLp 1),
          deriv V (z.1.ofLp 2 - z.1.ofLp 1) - deriv V (z.1.ofLp 0 - z.1.ofLp 2)])).coprod
        (innerSL ℝ z.2)) z := by
  have hq0 := hasFDerivAt_fst_coord 0 z
  have hq1 := hasFDerivAt_fst_coord 1 z
  have hq2 := hasFDerivAt_fst_coord 2 z
  have hv0 := (hV (z.1.ofLp 1 - z.1.ofLp 0)).hasDerivAt.comp_hasFDerivAt z (hq1.sub hq0)
  have hv1 := (hV (z.1.ofLp 2 - z.1.ofLp 1)).hasDerivAt.comp_hasFDerivAt z (hq2.sub hq1)
  have hv2 := (hV (z.1.ofLp 0 - z.1.ofLp 2)).hasDerivAt.comp_hasFDerivAt z (hq0.sub hq2)
  have hsum := (((hasFDerivAt_snd_sq_half 0 z).add hv0).add
    ((hasFDerivAt_snd_sq_half 1 z).add hv1)).add ((hasFDerivAt_snd_sq_half 2 z).add hv2)
  rw [show threeParticleRingHamiltonian V = fun w : Ring3PhaseSpace ↦
      ((w.2.ofLp 0 ^ 2 / 2 + V (w.1.ofLp 1 - w.1.ofLp 0)) +
        (w.2.ofLp 1 ^ 2 / 2 + V (w.1.ofLp 2 - w.1.ofLp 1))) +
      (w.2.ofLp 2 ^ 2 / 2 + V (w.1.ofLp 0 - w.1.ofLp 2)) from
    funext (threeParticleRingHamiltonian_eq V)]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial,
    add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', proj_apply_ofLp, smul_eq_mul]
  ring

/-- If `V` is differentiable, then `threeParticleRingHamiltonian V` is differentiable. -/
theorem differentiable_threeParticleRingHamiltonian {V : ℝ → ℝ} (hV : Differentiable ℝ V) :
    Differentiable ℝ (threeParticleRingHamiltonian V) :=
  fun z ↦ (hasFDerivAt_threeParticleRingHamiltonian hV z).differentiableAt

private lemma hasFDerivAt_threeParticleTotalMomentum (z : Ring3PhaseSpace) :
    HasFDerivAt threeParticleTotalMomentum
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin 3))).coprod
        (innerSL ℝ (WithLp.toLp 2 ![1, 1, 1]))) z := by
  have hsum := ((hasFDerivAt_snd_coord 0 z).add (hasFDerivAt_snd_coord 1 z)).add
    (hasFDerivAt_snd_coord 2 z)
  rw [show threeParticleTotalMomentum =
      fun w : Ring3PhaseSpace ↦ w.2.ofLp 0 + w.2.ofLp 1 + w.2.ofLp 2 from
    funext threeParticleTotalMomentum_eq]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_three, WithLp.ofLp_zero, Pi.zero_apply, vec3_zero, vec3_one, vec3_two,
    RCLike.inner_apply, conj_trivial, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', proj_apply_ofLp]
  ring

/-- Total momentum `threeParticleTotalMomentum` is differentiable on `Ring3PhaseSpace`. -/
theorem differentiable_threeParticleTotalMomentum :
    Differentiable ℝ threeParticleTotalMomentum :=
  fun z ↦ (hasFDerivAt_threeParticleTotalMomentum z).differentiableAt

/-- For any differentiable pair potential `V`, the three-particle periodic ring Hamiltonian
Poisson-commutes with the total momentum `threeParticleTotalMomentum`. -/
theorem poissonBracket_threeParticleRingHamiltonian_totalMomentum {V : ℝ → ℝ}
    (hV : Differentiable ℝ V) (z : Ring3PhaseSpace) :
    TauCeti.stdSymplecticForm.poissonBracket (threeParticleRingHamiltonian V)
      threeParticleTotalMomentum z = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket
    (hasFDerivAt_threeParticleRingHamiltonian hV z)
    (hasFDerivAt_threeParticleTotalMomentum z)]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_zero, Pi.zero_apply,
    vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial]
  ring

/-- Total momentum is conserved along every Hamiltonian trajectory of the three-particle periodic
ring for any differentiable pair potential `V`. -/
theorem threeParticleTotalMomentum_conserved {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    {γ : ℝ → Ring3PhaseSpace}
    (hγ : ∀ t, HasDerivAt γ
      (TauCeti.stdSymplecticForm.hamiltonianVectorField (threeParticleRingHamiltonian V) (γ t)) t)
    (t₁ t₂ : ℝ) :
    threeParticleTotalMomentum (γ t₁) = threeParticleTotalMomentum (γ t₂) :=
  apply_eq_of_poissonBracket_eq_zero TauCeti.stdSymplecticForm
    differentiable_threeParticleTotalMomentum
    (fun t ↦ poissonBracket_threeParticleRingHamiltonian_totalMomentum hV (γ t)) hγ t₁ t₂

/-- For any differentiable pair potential `V`, the Hamiltonian vector field of the three-particle
ring has zero total-momentum component everywhere, and zero barycenter component wherever the total
momentum vanishes. -/
theorem threeParticleRing_hamiltonianVectorField_mem_zeroSubspace {V : ℝ → ℝ}
    (hV : Differentiable ℝ V) {z : Ring3PhaseSpace} (hp : threeParticleTotalMomentum z = 0) :
    threeParticleBarycenter
        (TauCeti.stdSymplecticForm.hamiltonianVectorField (threeParticleRingHamiltonian V) z) = 0 ∧
      threeParticleTotalMomentum
        (TauCeti.stdSymplecticForm.hamiltonianVectorField (threeParticleRingHamiltonian V) z) =
          0 := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_threeParticleRingHamiltonian hV z),
    threeParticleBarycenter_eq, threeParticleTotalMomentum_eq]
  rw [threeParticleTotalMomentum_eq] at hp
  refine ⟨hp, ?_⟩
  simp only [WithLp.ofLp_neg, Pi.neg_apply, vec3_zero, vec3_one, vec3_two]
  ring

/-- **Hénon's Conserved Third Integral** for the three-particle periodic Toda ring with parameter
`lam`:
`I₃(ζ, η) = η₀ η₁ η₂ - lam⁻² (η₀ e^{lam(ζ₂ - ζ₁)} + η₁ e^{lam(ζ₀ - ζ₂)} + η₂ e^{lam(ζ₁ - ζ₀)})`. -/
noncomputable def henonTodaThirdIntegral (lam : ℝ) (z : Ring3PhaseSpace) : ℝ :=
  z.2.ofLp 0 * z.2.ofLp 1 * z.2.ofLp 2 -
    lam⁻¹ ^ 2 *
      (z.2.ofLp 0 * Real.exp (lam * (z.1.ofLp 2 - z.1.ofLp 1)) +
        z.2.ofLp 1 * Real.exp (lam * (z.1.ofLp 0 - z.1.ofLp 2)) +
        z.2.ofLp 2 * Real.exp (lam * (z.1.ofLp 1 - z.1.ofLp 0)))

theorem henonTodaThirdIntegral_def (lam : ℝ) (z : Ring3PhaseSpace) :
    henonTodaThirdIntegral lam z =
      z.2.ofLp 0 * z.2.ofLp 1 * z.2.ofLp 2 -
        lam⁻¹ ^ 2 *
          (z.2.ofLp 0 * Real.exp (lam * (z.1.ofLp 2 - z.1.ofLp 1)) +
            z.2.ofLp 1 * Real.exp (lam * (z.1.ofLp 0 - z.1.ofLp 2)) +
            z.2.ofLp 2 * Real.exp (lam * (z.1.ofLp 1 - z.1.ofLp 0))) := by rfl

private lemma hasFDerivAt_henonTodaThirdIntegral (lam : ℝ) (hlam : lam ≠ 0)
    (z : Ring3PhaseSpace) :
    let E0 := Real.exp (lam * (z.1.ofLp 1 - z.1.ofLp 0))
    let E1 := Real.exp (lam * (z.1.ofLp 2 - z.1.ofLp 1))
    let E2 := Real.exp (lam * (z.1.ofLp 0 - z.1.ofLp 2))
    HasFDerivAt (henonTodaThirdIntegral lam)
      ((innerSL ℝ (WithLp.toLp 2 ![
          -lam⁻¹ * (z.2.ofLp 1 * E2 - z.2.ofLp 2 * E0),
          -lam⁻¹ * (z.2.ofLp 2 * E0 - z.2.ofLp 0 * E1),
          -lam⁻¹ * (z.2.ofLp 0 * E1 - z.2.ofLp 1 * E2)])).coprod
        (innerSL ℝ (WithLp.toLp 2 ![
          z.2.ofLp 1 * z.2.ofLp 2 - lam⁻¹ ^ 2 * E1,
          z.2.ofLp 2 * z.2.ofLp 0 - lam⁻¹ ^ 2 * E2,
          z.2.ofLp 0 * z.2.ofLp 1 - lam⁻¹ ^ 2 * E0]))) z := by
  intro E0 E1 E2
  have hq0 := hasFDerivAt_fst_coord 0 z
  have hq1 := hasFDerivAt_fst_coord 1 z
  have hq2 := hasFDerivAt_fst_coord 2 z
  have hp0 := hasFDerivAt_snd_coord 0 z
  have hp1 := hasFDerivAt_snd_coord 1 z
  have hp2 := hasFDerivAt_snd_coord 2 z
  have he0 := (Real.hasDerivAt_exp (lam * (z.1.ofLp 1 - z.1.ofLp 0))).comp_hasFDerivAt z
    ((hq1.sub hq0).const_smul lam)
  have he1 := (Real.hasDerivAt_exp (lam * (z.1.ofLp 2 - z.1.ofLp 1))).comp_hasFDerivAt z
    ((hq2.sub hq1).const_smul lam)
  have he2 := (Real.hasDerivAt_exp (lam * (z.1.ofLp 0 - z.1.ofLp 2))).comp_hasFDerivAt z
    ((hq0.sub hq2).const_smul lam)
  have htot := ((hp0.mul hp1).mul hp2).sub
    ((((hp0.mul he1).add (hp1.mul he2)).add (hp2.mul he0)).const_smul (lam⁻¹ ^ 2))
  have heq : henonTodaThirdIntegral lam = fun w : Ring3PhaseSpace ↦
      w.2.ofLp 0 * w.2.ofLp 1 * w.2.ofLp 2 -
        (lam⁻¹ ^ 2) •
          (w.2.ofLp 0 * Real.exp (lam • (w.1.ofLp 2 - w.1.ofLp 1)) +
            w.2.ofLp 1 * Real.exp (lam • (w.1.ofLp 0 - w.1.ofLp 2)) +
            w.2.ofLp 2 * Real.exp (lam • (w.1.ofLp 1 - w.1.ofLp 0))) := by
    ext w; simp [henonTodaThirdIntegral]
  rw [heq]
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial,
    add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', proj_apply_ofLp, smul_eq_mul,
    Pi.mul_apply, Function.comp_apply, Pi.smul_apply, Pi.sub_apply]
  dsimp only [E0, E1, E2]
  field_simp
  ring

/-- Hénon's third integral `henonTodaThirdIntegral lam` is differentiable on `Ring3PhaseSpace`. -/
theorem differentiable_henonTodaThirdIntegral (lam : ℝ) :
    Differentiable ℝ (henonTodaThirdIntegral lam) := by
  unfold henonTodaThirdIntegral
  have hq : ∀ i : Fin 3, Differentiable ℝ (fun z : Ring3PhaseSpace ↦ z.1.ofLp i) :=
    fun i z ↦ (hasFDerivAt_fst_coord i z).differentiableAt
  have hp : ∀ i : Fin 3, Differentiable ℝ (fun z : Ring3PhaseSpace ↦ z.2.ofLp i) :=
    fun i z ↦ (hasFDerivAt_snd_coord i z).differentiableAt
  refine (((hp 0).mul (hp 1)).mul (hp 2)).sub ?_
  exact ((((hp 0).mul (Real.differentiable_exp.comp (((hq 2).sub (hq 1)).const_mul lam))).add
    ((hp 1).mul (Real.differentiable_exp.comp (((hq 0).sub (hq 2)).const_mul lam)))).add
    ((hp 2).mul (Real.differentiable_exp.comp (((hq 1).sub (hq 0)).const_mul lam)))).const_mul _

private lemma deriv_todaPotential_inv_mul {lam : ℝ} (hlam : lam ≠ 0) (ξ : ℝ) :
    deriv (fun r ↦ (Real.exp (lam * r) - lam * r - 1) / lam ^ 2) ξ =
      lam⁻¹ * (Real.exp (lam * ξ) - 1) := by
  have hlin : HasDerivAt (fun r ↦ lam * r) lam ξ := by
    simpa using (hasDerivAt_id ξ).const_mul lam
  have hexp : HasDerivAt (fun r ↦ Real.exp (lam * r)) (Real.exp (lam * ξ) * lam) ξ :=
    (Real.hasDerivAt_exp (lam * ξ)).comp ξ hlin
  have hd : HasDerivAt (fun r ↦ (Real.exp (lam * r) - lam * r - 1) / lam ^ 2)
      ((Real.exp (lam * ξ) * lam - lam) / lam ^ 2) ξ :=
    ((hexp.sub hlin).sub_const 1).div_const (lam ^ 2)
  rw [hd.deriv]
  field_simp

/-- **Hénon's Third Integral Involution with the Toda Ring Hamiltonian.** For `lam ≠ 0`,
`henonTodaThirdIntegral lam` Poisson-commutes with the three-particle exponential Toda ring
Hamiltonian everywhere on `Ring3PhaseSpace`. -/
theorem poissonBracket_threeParticleToda_henonTodaThirdIntegral {lam : ℝ} (hlam : lam ≠ 0)
    (z : Ring3PhaseSpace) :
    TauCeti.stdSymplecticForm.poissonBracket
      (threeParticleRingHamiltonian (fun ξ ↦ (Real.exp (lam * ξ) - lam * ξ - 1) / lam ^ 2))
      (henonTodaThirdIntegral lam) z = 0 := by
  have hV : Differentiable ℝ (fun ξ ↦ (Real.exp (lam * ξ) - lam * ξ - 1) / lam ^ 2) := by
    have hg := ((Real.differentiable_exp.comp (differentiable_id.const_mul lam)).sub
      (differentiable_id.const_mul lam)).sub_const 1
    simpa [div_eq_inv_mul] using hg.const_mul (lam ^ 2)⁻¹
  rw [TauCeti.stdSymplecticForm_poissonBracket
    (hasFDerivAt_threeParticleRingHamiltonian hV z)
    (hasFDerivAt_henonTodaThirdIntegral lam hlam z)]
  simp only [deriv_todaPotential_inv_mul hlam, PiLp.inner_apply, Fin.sum_univ_three,
    vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial]
  ring

/-- **Hénon's Third Integral Involution with Total Momentum.** For `lam ≠ 0`,
`henonTodaThirdIntegral lam` Poisson-commutes with `threeParticleTotalMomentum`. -/
theorem poissonBracket_totalMomentum_henonTodaThirdIntegral {lam : ℝ} (hlam : lam ≠ 0)
    (z : Ring3PhaseSpace) :
    TauCeti.stdSymplecticForm.poissonBracket
      threeParticleTotalMomentum (henonTodaThirdIntegral lam) z = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket
    (hasFDerivAt_threeParticleTotalMomentum z)
    (hasFDerivAt_henonTodaThirdIntegral lam hlam z)]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, WithLp.ofLp_zero, Pi.zero_apply,
    vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial]
  ring

/-- **Conservation of Hénon's Third Integral.** For `lam ≠ 0`, `henonTodaThirdIntegral lam` is
constant along every integral curve of the three-particle exponential Toda ring. -/
theorem henonTodaThirdIntegral_conserved {lam : ℝ} (hlam : lam ≠ 0) {γ : ℝ → Ring3PhaseSpace}
    (hγ : ∀ t, HasDerivAt γ
      (TauCeti.stdSymplecticForm.hamiltonianVectorField
        (threeParticleRingHamiltonian (fun ξ ↦ (Real.exp (lam * ξ) - lam * ξ - 1) / lam ^ 2))
        (γ t)) t)
    (t₁ t₂ : ℝ) :
    henonTodaThirdIntegral lam (γ t₁) = henonTodaThirdIntegral lam (γ t₂) :=
  apply_eq_of_poissonBracket_eq_zero TauCeti.stdSymplecticForm
    (differentiable_henonTodaThirdIntegral lam)
    (fun t ↦ poissonBracket_threeParticleToda_henonTodaThirdIntegral hlam (γ t)) hγ t₁ t₂

/-- The planar **Hénon–Heiles Hamiltonian**
`H_{HH}(q, p) = (p₀² + p₁²) / 2 + (q₀² + q₁²) / 2 + q₀² q₁ - q₁³ / 3` on `ℝ² × ℝ²`. -/
noncomputable def henonHeilesHamiltonian
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((z.2.ofLp 0) ^ 2 + (z.2.ofLp 1) ^ 2) / 2 +
    ((z.1.ofLp 0) ^ 2 + (z.1.ofLp 1) ^ 2) / 2 +
    (z.1.ofLp 0) ^ 2 * (z.1.ofLp 1) - (z.1.ofLp 1) ^ 3 / 3

theorem henonHeilesHamiltonian_def
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    henonHeilesHamiltonian z =
      ((z.2.ofLp 0) ^ 2 + (z.2.ofLp 1) ^ 2) / 2 +
        ((z.1.ofLp 0) ^ 2 + (z.1.ofLp 1) ^ 2) / 2 +
        (z.1.ofLp 0) ^ 2 * (z.1.ofLp 1) - (z.1.ofLp 1) ^ 3 / 3 := by rfl

/-- **Ford–Stoddard–Turner Jacobi Embedding** from planar Hénon–Heiles phase space `ℝ² × ℝ²` into
the zero-barycenter, zero-momentum subspace of `Ring3PhaseSpace`, defined by
`ζ = ((2 / √3) q₀, -(1 / √3) q₀ - q₁, -(1 / √3) q₀ + q₁)` and
`η = (2 p₀, -p₀ - √3 p₁, -p₀ + √3 p₁)`. -/
noncomputable def henonHeilesToRing3
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : Ring3PhaseSpace :=
  (WithLp.toLp 2 ![
      2 * (Real.sqrt 3)⁻¹ * z.1.ofLp 0,
      -(Real.sqrt 3)⁻¹ * z.1.ofLp 0 - z.1.ofLp 1,
      -(Real.sqrt 3)⁻¹ * z.1.ofLp 0 + z.1.ofLp 1],
    WithLp.toLp 2 ![
      2 * z.2.ofLp 0,
      -z.2.ofLp 0 - Real.sqrt 3 * z.2.ofLp 1,
      -z.2.ofLp 0 + Real.sqrt 3 * z.2.ofLp 1])

theorem henonHeilesToRing3_def
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    henonHeilesToRing3 z =
      (WithLp.toLp 2 ![
          2 * (Real.sqrt 3)⁻¹ * z.1.ofLp 0,
          -(Real.sqrt 3)⁻¹ * z.1.ofLp 0 - z.1.ofLp 1,
          -(Real.sqrt 3)⁻¹ * z.1.ofLp 0 + z.1.ofLp 1],
        WithLp.toLp 2 ![
          2 * z.2.ofLp 0,
          -z.2.ofLp 0 - Real.sqrt 3 * z.2.ofLp 1,
          -z.2.ofLp 0 + Real.sqrt 3 * z.2.ofLp 1]) := by rfl

/-- Linear Jacobi projection `Ring3PhaseSpace → ℝ² × ℝ²` inverting `henonHeilesToRing3` on the
zero-barycenter, zero-momentum subspace. -/
noncomputable def ring3ToHenonHeiles (z : Ring3PhaseSpace) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 ![Real.sqrt 3 / 2 * z.1.ofLp 0, (z.1.ofLp 2 - z.1.ofLp 1) / 2],
    WithLp.toLp 2 ![z.2.ofLp 0 / 2, (z.2.ofLp 2 - z.2.ofLp 1) / (2 * Real.sqrt 3)])

theorem ring3ToHenonHeiles_def (z : Ring3PhaseSpace) :
    ring3ToHenonHeiles z =
      (WithLp.toLp 2 ![Real.sqrt 3 / 2 * z.1.ofLp 0, (z.1.ofLp 2 - z.1.ofLp 1) / 2],
        WithLp.toLp 2 ![z.2.ofLp 0 / 2, (z.2.ofLp 2 - z.2.ofLp 1) / (2 * Real.sqrt 3)]) := by rfl

@[simp]
theorem ring3ToHenonHeiles_henonHeilesToRing3
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ring3ToHenonHeiles (henonHeilesToRing3 z) = z := by
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i <;> fin_cases i <;> simp [ring3ToHenonHeiles, henonHeilesToRing3] <;> field_simp; ring

@[simp]
theorem threeParticleBarycenter_henonHeilesToRing3
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    threeParticleBarycenter (henonHeilesToRing3 z) = 0 := by
  rw [threeParticleBarycenter_eq, henonHeilesToRing3_def]
  simp only [vec3_zero, vec3_one, vec3_two]
  ring

@[simp]
theorem threeParticleTotalMomentum_henonHeilesToRing3
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    threeParticleTotalMomentum (henonHeilesToRing3 z) = 0 := by
  rw [threeParticleTotalMomentum_eq, henonHeilesToRing3_def]
  simp only [vec3_zero, vec3_one, vec3_two]
  ring

/-- The Ford–Stoddard–Turner Jacobi embedding `henonHeilesToRing3` is injective. -/
theorem injective_henonHeilesToRing3 : Function.Injective henonHeilesToRing3 :=
  Function.LeftInverse.injective ring3ToHenonHeiles_henonHeilesToRing3

/-- On `{z | threeParticleBarycenter z = 0 ∧ threeParticleTotalMomentum z = 0}`,
`henonHeilesToRing3` is right-inverted by `ring3ToHenonHeiles`. -/
theorem henonHeilesToRing3_ring3ToHenonHeiles {z : Ring3PhaseSpace}
    (hb : threeParticleBarycenter z = 0) (hp : threeParticleTotalMomentum z = 0) :
    henonHeilesToRing3 (ring3ToHenonHeiles z) = z := by
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [threeParticleBarycenter_eq] at hb
  rw [threeParticleTotalMomentum_eq] at hp
  ext i <;> fin_cases i <;> simp [henonHeilesToRing3, ring3ToHenonHeiles] <;>
    field_simp <;> linarith

/-- The range of `henonHeilesToRing3` is precisely the zero-barycenter, zero-total-momentum
subspace of `Ring3PhaseSpace`. -/
theorem range_henonHeilesToRing3 :
    Set.range henonHeilesToRing3 =
      {z : Ring3PhaseSpace | threeParticleBarycenter z = 0 ∧ threeParticleTotalMomentum z = 0} := by
  ext z
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ ⟨threeParticleBarycenter_henonHeilesToRing3 w,
      threeParticleTotalMomentum_henonHeilesToRing3 w⟩,
    fun ⟨hb, hp⟩ ↦ ⟨ring3ToHenonHeiles z, henonHeilesToRing3_ring3ToHenonHeiles hb hp⟩⟩

private noncomputable def henonHeilesToRing3CLM :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] Ring3PhaseSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := henonHeilesToRing3
      map_add' := fun x y ↦ by ext i <;> fin_cases i <;> simp [henonHeilesToRing3] <;> ring
      map_smul' := fun c x ↦ by ext i <;> fin_cases i <;> simp [henonHeilesToRing3] <;> ring }

private lemma differentiable_ring3ToHenonHeiles : Differentiable ℝ ring3ToHenonHeiles := by
  let L : (Ring3PhaseSpace →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    { toFun := ring3ToHenonHeiles
      map_add' := fun x y ↦ by ext i <;> fin_cases i <;> simp [ring3ToHenonHeiles] <;> ring
      map_smul' := fun c x ↦ by ext i <;> fin_cases i <;> simp [ring3ToHenonHeiles] <;> ring }
  exact L.toContinuousLinearMap.differentiable

/-- **Canonical Valence of the Ford–Stoddard–Turner Embedding.** `henonHeilesToRing3` is canonical
with valence `2 * √3` with respect to `TauCeti.stdSymplecticForm` on `ℝ² × ℝ²` and `ℝ³ × ℝ³`. -/
theorem isCanonicalWithValence_henonHeilesToRing3 :
    IsCanonicalWithValence TauCeti.stdSymplecticForm TauCeti.stdSymplecticForm
      (2 * Real.sqrt 3) henonHeilesToRing3 := by
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hclm : henonHeilesToRing3 = ⇑henonHeilesToRing3CLM := by rfl
  rw [isCanonicalWithValence_def]
  refine ⟨henonHeilesToRing3CLM.differentiable, fun z u v ↦ ?_⟩
  rw [hclm, henonHeilesToRing3CLM.fderiv]
  change TauCeti.stdSymplecticForm (henonHeilesToRing3 u) (henonHeilesToRing3 v) =
    2 * Real.sqrt 3 * TauCeti.stdSymplecticForm u v
  simp only [TauCeti.stdSymplecticForm_apply, henonHeilesToRing3_def, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_two, vec3_zero, vec3_one, vec3_two,
    RCLike.inner_apply, conj_trivial]
  field_simp
  linear_combination -2 * (u.1.ofLp 0 * v.2.ofLp 0 - u.2.ofLp 0 * v.1.ofLp 0) * hsq3

/-- **Exact Factor-`6` Energy Identity.** Evaluating the three-particle ring Hamiltonian with the
cubic-truncated Toda potential `V₃(ξ) = ξ² / 2 - ξ³ / 3` (at `λ = -2`) along `henonHeilesToRing3`
yields `6 * henonHeilesHamiltonian z`. -/
theorem threeParticleRingHamiltonian_cubic_henonHeilesToRing3
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    threeParticleRingHamiltonian (fun ξ ↦ ξ ^ 2 / 2 - ξ ^ 3 / 3) (henonHeilesToRing3 z) =
      6 * henonHeilesHamiltonian z := by
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [threeParticleRingHamiltonian_eq, henonHeilesToRing3_def, henonHeilesHamiltonian_def]
  simp only [vec3_zero, vec3_one, vec3_two]
  have hd0 : -(Real.sqrt 3)⁻¹ * z.1.ofLp 0 - z.1.ofLp 1 - 2 * (Real.sqrt 3)⁻¹ * z.1.ofLp 0 =
      -Real.sqrt 3 * z.1.ofLp 0 - z.1.ofLp 1 := by
    field_simp
    linear_combination z.1.ofLp 0 * hsq3
  have hd1 : -(Real.sqrt 3)⁻¹ * z.1.ofLp 0 + z.1.ofLp 1 -
      (-(Real.sqrt 3)⁻¹ * z.1.ofLp 0 - z.1.ofLp 1) = 2 * z.1.ofLp 1 := by ring
  have hd2 : 2 * (Real.sqrt 3)⁻¹ * z.1.ofLp 0 - (-(Real.sqrt 3)⁻¹ * z.1.ofLp 0 + z.1.ofLp 1) =
      Real.sqrt 3 * z.1.ofLp 0 - z.1.ofLp 1 := by
    field_simp
    linear_combination -z.1.ofLp 0 * hsq3
  rw [hd0, hd1, hd2]
  linear_combination
    (z.2.ofLp 1 ^ 2 + z.1.ofLp 0 ^ 2 + 2 * z.1.ofLp 0 ^ 2 * z.1.ofLp 1) * hsq3

/-- **Exact Hénon–Heiles to Three-Particle Cubic Ring Dynamics Equivalence.** A planar curve `γ`
solves Hamilton's equations for `henonHeilesHamiltonian` in time `t` if and only if
`τ ↦ henonHeilesToRing3 (γ (√3 * τ))` solves Hamilton's equations for the cubic-truncated Toda
three-particle ring in ring time `τ`. -/
theorem hasDerivAt_henonHeilesToRing3_iff
    (γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (∀ t, HasDerivAt γ
        (TauCeti.stdSymplecticForm.hamiltonianVectorField henonHeilesHamiltonian (γ t)) t) ↔
      (∀ τ, HasDerivAt (fun τ ↦ henonHeilesToRing3 (γ (Real.sqrt 3 * τ)))
        (TauCeti.stdSymplecticForm.hamiltonianVectorField
          (threeParticleRingHamiltonian (fun ξ ↦ ξ ^ 2 / 2 - ξ ^ 3 / 3))
          (henonHeilesToRing3 (γ (Real.sqrt 3 * τ)))) τ) := by
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσμ : (Real.sqrt 3)⁻¹ * 6 = 2 * Real.sqrt 3 := by
    field_simp; linear_combination -2 * hsq3
  have hV3 : Differentiable ℝ (fun ξ : ℝ ↦ ξ ^ 2 / 2 - ξ ^ 3 / 3) := by
    rw [show (fun ξ : ℝ ↦ ξ ^ 2 / 2 - ξ ^ 3 / 3) =
        fun ξ : ℝ ↦ ξ ^ 2 * (2 : ℝ)⁻¹ - ξ ^ 3 * (3 : ℝ)⁻¹ from funext fun _ ↦ by ring]
    exact ((differentiable_id.pow 2).mul_const _).sub ((differentiable_id.pow 3).mul_const _)
  have hrange : ∀ w, TauCeti.stdSymplecticForm.hamiltonianVectorField
      (threeParticleRingHamiltonian (fun ξ ↦ ξ ^ 2 / 2 - ξ ^ 3 / 3)) (henonHeilesToRing3 w) ∈
      Set.range (fderiv ℝ henonHeilesToRing3 w) := by
    intro w
    rw [show fderiv ℝ henonHeilesToRing3 w = henonHeilesToRing3CLM from
      henonHeilesToRing3CLM.fderiv]
    change _ ∈ Set.range henonHeilesToRing3
    rw [range_henonHeilesToRing3]
    exact threeParticleRing_hamiltonianVectorField_mem_zeroSubspace hV3
      (threeParticleTotalMomentum_henonHeilesToRing3 w)
  have hiff := isCanonicalWithValence_henonHeilesToRing3.hasDerivAt_iff_of_leftInverse_mem_range
    (σ := (Real.sqrt 3)⁻¹) (μ := 6) (c₀ := 0) (mul_ne_zero two_ne_zero hs3)
    differentiable_ring3ToHenonHeiles ring3ToHenonHeiles_henonHeilesToRing3
    (differentiable_threeParticleRingHamiltonian hV3)
    (fun w ↦ by rw [add_zero]; exact threeParticleRingHamiltonian_cubic_henonHeilesToRing3 w)
    hσμ hrange (γ := γ)
  have htime : ∀ τ : ℝ, τ / (Real.sqrt 3)⁻¹ = Real.sqrt 3 * τ := fun τ ↦ by
    rw [div_inv_eq_mul, mul_comm]
  simpa [htime] using hiff


/-- **Involution of the Three-Particle `todaPotential` Ring with Hénon's Third Integral.** -/
theorem poissonBracket_threeParticleRing_todaPotential_henonTodaThirdIntegral
    {lam : ℝ} (hlam : lam ≠ 0) (z : Ring3PhaseSpace) :
    TauCeti.stdSymplecticForm.poissonBracket
      (threeParticleRingHamiltonian (todaPotential lam)) (henonTodaThirdIntegral lam) z = 0 := by
  rw [funext (todaPotential_def lam)]
  exact poissonBracket_threeParticleToda_henonTodaThirdIntegral hlam z

/-- **Conservation of Hénon's Third Integral along Three-Particle `todaPotential` Ring Flows.** -/
theorem henonTodaThirdIntegral_conserved_todaPotential {lam : ℝ} (hlam : lam ≠ 0)
    {γ : ℝ → Ring3PhaseSpace}
    (hγ : ∀ t, HasDerivAt γ
      (TauCeti.stdSymplecticForm.hamiltonianVectorField
        (threeParticleRingHamiltonian (todaPotential lam)) (γ t)) t)
    (t₁ t₂ : ℝ) :
    henonTodaThirdIntegral lam (γ t₁) = henonTodaThirdIntegral lam (γ t₂) := by
  rw [funext (todaPotential_def lam)] at hγ
  exact henonTodaThirdIntegral_conserved hlam hγ t₁ t₂


/-- **Direct Factor-`6` Energy Bridge for `todaTrunc (-2) 3` and Hénon–Heiles.** -/
theorem threeParticleRingHamiltonian_todaTrunc_three_henonHeilesToRing3
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    threeParticleRingHamiltonian (todaTrunc (-2) 3) (henonHeilesToRing3 z) =
      6 * henonHeilesHamiltonian z := by
  rw [todaTrunc_neg_two_three]; exact threeParticleRingHamiltonian_cubic_henonHeilesToRing3 z

/-- **Direct Trajectory Equivalence between Hénon–Heiles and the `todaTrunc (-2) 3` Ring.** -/
theorem hasDerivAt_henonHeilesToRing3_todaTrunc_three_iff
    (γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (∀ t, HasDerivAt γ
        (TauCeti.stdSymplecticForm.hamiltonianVectorField henonHeilesHamiltonian (γ t)) t) ↔
      (∀ τ, HasDerivAt (fun τ ↦ henonHeilesToRing3 (γ (Real.sqrt 3 * τ)))
        (TauCeti.stdSymplecticForm.hamiltonianVectorField
          (threeParticleRingHamiltonian (todaTrunc (-2) 3))
          (henonHeilesToRing3 (γ (Real.sqrt 3 * τ)))) τ) := by
  rw [todaTrunc_neg_two_three]; exact hasDerivAt_henonHeilesToRing3_iff γ


end ThreeParticleRing

end Papers.arxiv_2307_00596
