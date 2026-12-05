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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Dynamics.Flow.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Rescale
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Dynamics.Flow.Variational

/-!
# Canonical Transformations with Valence and Finite-Time / Asymptotic Lyapunov Indicators

Formalization of canonical transformations with valence on symplectic vector spaces, Hamiltonian
vector-field and trajectory intertwining under simultaneous time and energy rescaling, and
finite-time and asymptotic Lyapunov indicators with `O(\log t / t)` integrable decay under
polynomial tangent growth from Giancarlo Benettin, Giuseppe Orsatti, and Antonio Ponno, *On the role
of the integrable Toda model in one-dimensional molecular dynamics* (`arXiv:2307.00596v1`),
Sections 2.3 and 3D.

## Main declarations

- **Canonical transformations with valence (`TauCeti.SymplecticForm`)**: `IsCanonicalWithValence`,
  `IsCanonicalWithValence.fderivLinearEquiv`,
  `IsCanonicalWithValence.isSymplectomorphism_fderivLinearEquiv`, `isCanonicalWithValence_id`,
  `IsCanonicalWithValence.comp`, `isCanonicalWithValence_affineRescale`,
  `IsCanonicalWithValence.fderiv_hamiltonianVectorField`,
  `IsCanonicalWithValence.hasDerivAt_iff_of_differentiable`,
  `IsCanonicalWithValence.hasDerivAt_iff_of_leftInverse_mem_range`,
  `IsCanonicalWithValence.hasDerivAt_iff_of_leftInverse`,
  `IsCanonicalWithValence.hasDerivAt_iff_of_leftInverse_at`,
  `apply_eq_of_poissonBracket_eq_zero`.
- **Finite-time and asymptotic Lyapunov indicators**: `finiteTimeLyapunov`,
  `sampleAvgFiniteTimeLyapunov`, `finiteTimeLyapunov_smul`, `fderiv_flow_apply_ne_zero`,
  `finiteTimeLyapunov_add_mul`, `finiteTimeLyapunov_eq_zero_of_norm_eq`, `HasLyapunovExponent`,
  `HasLyapunovExponent.unique`, `tendsto_sampleAvgFiniteTimeLyapunov`,
  `sampleAvgFiniteTimeLyapunov_isBigO_log_div`,
  `finiteTimeLyapunov_isBigO_log_div_of_polynomial_growth`,
  `hasLyapunovExponent_zero_of_polynomial_growth`.

## Source correspondence (`role_of_toda.tex`, `arXiv:2307.00596v1`)

- Section 2.3 (, lines 495–536): canonical transformations with valence and
  time–energy rescaling of Hamilton's equations.
- Section 3D (, lines 725–764): finite-time Lyapunov indicator `\chi(t, z, u)`,
  sample average `\overline\chi(t)`, asymptotic Lyapunov exponent `\chi(z, u)`, and `\log t / t`
  decay rate for integrable polynomial tangent growth.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2307_00596

section CanonicalValence

variable {V₁ V₂ V₃ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]

/-- A map `Φ : V₁ → V₂` between symplectic vector spaces `(V₁, ω₁)` and `(V₂, ω₂)` is canonical
with valence `ν` if `Φ` is differentiable and its Fréchet derivative pulls `ω₂` back to `ν • ω₁`
at every point. -/
def IsCanonicalWithValence (ω₁ : TauCeti.SymplecticForm V₁) (ω₂ : TauCeti.SymplecticForm V₂)
    (ν : ℝ) (Φ : V₁ → V₂) : Prop :=
  Differentiable ℝ Φ ∧ ∀ z u v, ω₂ (fderiv ℝ Φ z u) (fderiv ℝ Φ z v) = ν * ω₁ u v

theorem isCanonicalWithValence_def (ω₁ : TauCeti.SymplecticForm V₁)
    (ω₂ : TauCeti.SymplecticForm V₂) (ν : ℝ) (Φ : V₁ → V₂) :
    IsCanonicalWithValence ω₁ ω₂ ν Φ ↔
      Differentiable ℝ Φ ∧ ∀ z u v, ω₂ (fderiv ℝ Φ z u) (fderiv ℝ Φ z v) = ν * ω₁ u v := by rfl

/-- A canonical map with valence `ν` is differentiable everywhere. -/
theorem IsCanonicalWithValence.differentiable {ω₁ : TauCeti.SymplecticForm V₁}
    {ω₂ : TauCeti.SymplecticForm V₂} {ν : ℝ} {Φ : V₁ → V₂}
    (hΦ : IsCanonicalWithValence ω₁ ω₂ ν Φ) : Differentiable ℝ Φ :=
  hΦ.1

/-- Pointwise symplectic pullback identity for the derivative of a canonical map with valence. -/
theorem IsCanonicalWithValence.fderiv_apply {ω₁ : TauCeti.SymplecticForm V₁}
    {ω₂ : TauCeti.SymplecticForm V₂} {ν : ℝ} {Φ : V₁ → V₂}
    (hΦ : IsCanonicalWithValence ω₁ ω₂ ν Φ) (z u v : V₁) :
    ω₂ (fderiv ℝ Φ z u) (fderiv ℝ Φ z v) = ν * ω₁ u v :=
  hΦ.2 z u v

/-- Every canonical transformation with nonzero valence has an injective Fréchet derivative at
each point, by nondegeneracy of the domain symplectic form. -/
theorem IsCanonicalWithValence.injective_fderiv {ω₁ : TauCeti.SymplecticForm V₁}
    {ω₂ : TauCeti.SymplecticForm V₂} {ν : ℝ} {Φ : V₁ → V₂}
    (hΦ : IsCanonicalWithValence ω₁ ω₂ ν Φ) (hν : ν ≠ 0) (z : V₁) :
    Function.Injective (fderiv ℝ Φ z) := by
  intro u₁ u₂ hu
  suffices u₁ - u₂ = 0 from sub_eq_zero.mp this
  refine ω₁.separatingLeft (u₁ - u₂) fun v ↦ ?_
  have hsub : fderiv ℝ Φ z (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
  have h0 : ν * ω₁ (u₁ - u₂) v = 0 := by
    rw [← hΦ.fderiv_apply z (u₁ - u₂) v, hsub]
    exact ω₂.toBilinForm.map_zero₂ _
  exact (mul_eq_zero.mp h0).resolve_left hν

/-- The identity map on a symplectic normed space is canonical with valence `1`. -/
@[simp]
theorem isCanonicalWithValence_id (ω : TauCeti.SymplecticForm V₁) :
    IsCanonicalWithValence ω ω 1 (id : V₁ → V₁) :=
  ⟨differentiable_id, fun _ _ _ ↦ by simp⟩

/-- Composition of canonical maps multiplies their valences. -/
theorem IsCanonicalWithValence.comp {ω₁ : TauCeti.SymplecticForm V₁}
    {ω₂ : TauCeti.SymplecticForm V₂} {ω₃ : TauCeti.SymplecticForm V₃}
    {ν₁ ν₂ : ℝ} {Φ₁ : V₁ → V₂} {Φ₂ : V₂ → V₃}
    (h₂ : IsCanonicalWithValence ω₂ ω₃ ν₂ Φ₂) (h₁ : IsCanonicalWithValence ω₁ ω₂ ν₁ Φ₁) :
    IsCanonicalWithValence ω₁ ω₃ (ν₂ * ν₁) (Φ₂ ∘ Φ₁) := by
  refine ⟨h₂.differentiable.comp h₁.differentiable, fun z u v ↦ ?_⟩
  rw [fderiv_comp z (h₂.differentiable (Φ₁ z)) (h₁.differentiable z),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    h₂.fderiv_apply (Φ₁ z), h₁.fderiv_apply z, mul_assoc]

/-- On `V × V` equipped with `TauCeti.stdSymplecticForm`, an affine coordinate-momentum rescaling
`(q, p) ↦ (q₀ + cq • q, p₀ + cp • p)` is canonical with valence `cq * cp`. -/
theorem isCanonicalWithValence_affineRescale {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (q₀ p₀ : V) (cq cp : ℝ) :
    IsCanonicalWithValence TauCeti.stdSymplecticForm TauCeti.stdSymplecticForm (cq * cp)
      (fun z : V × V ↦ (q₀ + cq • z.1, p₀ + cp • z.2)) := by
  have hfd : ∀ z : V × V, HasFDerivAt (fun w : V × V ↦ (q₀ + cq • w.1, p₀ + cp • w.2))
      ((cq • ContinuousLinearMap.fst ℝ V V).prod (cp • ContinuousLinearMap.snd ℝ V V)) z := by
    intro z
    have h1 : HasFDerivAt (fun w : V × V ↦ q₀ + cq • w.1)
        (cq • ContinuousLinearMap.fst ℝ V V) z := by
      simpa using ((hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V)).const_smul cq).const_add q₀
    have h2 : HasFDerivAt (fun w : V × V ↦ p₀ + cp • w.2)
        (cp • ContinuousLinearMap.snd ℝ V V) z := by
      simpa using ((hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V)).const_smul cp).const_add p₀
    exact h1.prodMk h2
  refine ⟨fun z ↦ (hfd z).differentiableAt, fun z u v ↦ ?_⟩
  rw [(hfd z).fderiv]
  simp only [ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', TauCeti.stdSymplecticForm_apply, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial]
  ring

private lemma hasFDerivAt_pullback_of_energy_eq {Φ : V₁ → V₂} {H : V₂ → ℝ} {K : V₁ → ℝ}
    {μ c₀ : ℝ} {z : V₁} (hΦz : DifferentiableAt ℝ Φ z) (hμ : μ ≠ 0)
    (hH : DifferentiableAt ℝ H (Φ z)) (hHK : ∀ w, H (Φ w) = μ * K w + c₀) :
    HasFDerivAt K (μ⁻¹ • (fderiv ℝ H (Φ z)).comp (fderiv ℝ Φ z)) z := by
  have hK : K = μ⁻¹ • fun w ↦ H (Φ w) - c₀ := by
    ext w
    simp only [Pi.smul_apply, smul_eq_mul, hHK w, add_sub_cancel_right]
    rw [← mul_assoc, inv_mul_cancel₀ hμ, one_mul]
  rw [hK]
  exact ((hH.hasFDerivAt.comp z hΦz.hasFDerivAt).sub_const c₀).const_smul μ⁻¹

private lemma hasDerivAt_comp_div {γ : ℝ → V₁} {u : V₁} {σ t : ℝ}
    (hγ : HasDerivAt γ u (t / σ)) :
    HasDerivAt (fun s ↦ γ (s / σ)) (σ⁻¹ • u) t := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / σ) σ⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const σ⁻¹
  exact hγ.scomp t hdiv

end CanonicalValence

section FiniteDimensionalValence

variable {V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]

/-- When `Φ` is canonical with nonzero valence `ν` between finite-dimensional spaces of equal
dimension, `fderiv ℝ Φ z` is a linear isomorphism `V₁ ≃ₗ[ℝ] V₂`. -/
noncomputable def IsCanonicalWithValence.fderivLinearEquiv {ω₁ : TauCeti.SymplecticForm V₁}
    {ω₂ : TauCeti.SymplecticForm V₂} {ν : ℝ} {Φ : V₁ → V₂}
    (hΦ : IsCanonicalWithValence ω₁ ω₂ ν Φ) (hν : ν ≠ 0)
    (hdim : Module.finrank ℝ V₁ = Module.finrank ℝ V₂) (z : V₁) : V₁ ≃ₗ[ℝ] V₂ :=
  LinearEquiv.ofBijective (fderiv ℝ Φ z).toLinearMap
    ⟨hΦ.injective_fderiv hν z,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
        (hΦ.injective_fderiv hν z)⟩

@[simp]
theorem IsCanonicalWithValence.fderivLinearEquiv_apply {ω₁ : TauCeti.SymplecticForm V₁}
    {ω₂ : TauCeti.SymplecticForm V₂} {ν : ℝ} {Φ : V₁ → V₂}
    (hΦ : IsCanonicalWithValence ω₁ ω₂ ν Φ) (hν : ν ≠ 0)
    (hdim : Module.finrank ℝ V₁ = Module.finrank ℝ V₂) (z u : V₁) :
    hΦ.fderivLinearEquiv hν hdim z u = fderiv ℝ Φ z u := by rfl

/-- For a canonical transformation with nonzero valence `ν` between spaces of equal finite
dimension, its derivative linear equivalence at any point is a linear symplectomorphism from the
rescaled symplectic form `ω₁.rescale ν hν` to `ω₂`. -/
theorem IsCanonicalWithValence.isSymplectomorphism_fderivLinearEquiv
    {ω₁ : TauCeti.SymplecticForm V₁} {ω₂ : TauCeti.SymplecticForm V₂} {ν : ℝ} {Φ : V₁ → V₂}
    (hΦ : IsCanonicalWithValence ω₁ ω₂ ν Φ) (hν : ν ≠ 0)
    (hdim : Module.finrank ℝ V₁ = Module.finrank ℝ V₂) (z : V₁) :
    (ω₁.rescale ν hν).IsSymplectomorphism ω₂ (hΦ.fderivLinearEquiv hν hdim z) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro u v
  simp [hΦ.fderiv_apply z u v]

/-- **General Valence–Time–Energy Vector-Field Intertwining (Invariant-Range Form).**
If `Φ : V₁ → V₂` is canonical with nonzero valence `ν`, `H (Φ w) = μ * K w + c₀`, `σ * μ = ν`,
and `X_H(Φ z)` belongs to the range of `fderiv ℝ Φ z`, then
`fderiv ℝ Φ z (X_K z) = σ • X_H (Φ z)`. -/
theorem IsCanonicalWithValence.fderiv_hamiltonianVectorField_of_mem_range
    {ω₁ : TauCeti.SymplecticForm V₁} {ω₂ : TauCeti.SymplecticForm V₂}
    {ν μ σ c₀ : ℝ} {Φ : V₁ → V₂} {H : V₂ → ℝ} {K : V₁ → ℝ} {z : V₁}
    (hΦ : IsCanonicalWithValence ω₁ ω₂ ν Φ) (hν : ν ≠ 0)
    (hH : DifferentiableAt ℝ H (Φ z)) (hHK : ∀ w, H (Φ w) = μ * K w + c₀) (hσμ : σ * μ = ν)
    (hrange : ω₂.hamiltonianVectorField H (Φ z) ∈ Set.range (fderiv ℝ Φ z)) :
    fderiv ℝ Φ z (ω₁.hamiltonianVectorField K z) = σ • ω₂.hamiltonianVectorField H (Φ z) := by
  have hμ : μ ≠ 0 := right_ne_zero_of_mul (hσμ.trans_ne hν)
  have hK := hasFDerivAt_pullback_of_energy_eq (hΦ.differentiable z) hμ hH hHK
  obtain ⟨u₀, hu₀⟩ := hrange
  have hu_eq : ω₁.hamiltonianVectorField K z = σ • u₀ := by
    rw [eq_comm, ω₁.eq_hamiltonianVectorField_iff]
    intro v
    have hsmul : ω₂ (σ • ω₂.hamiltonianVectorField H (Φ z)) (fderiv ℝ Φ z v) =
        σ * ω₂ (ω₂.hamiltonianVectorField H (Φ z)) (fderiv ℝ Φ z v) :=
      ω₂.toBilinForm.map_smul₂ σ _ _
    have hpair : ν * ω₁ (σ • u₀) v = ν * fderiv ℝ K z v := by
      rw [← hΦ.fderiv_apply z (σ • u₀) v, map_smul, hu₀, hsmul,
        ω₂.apply_hamiltonianVectorField, hK.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      rw [← hσμ, mul_assoc, ← mul_assoc μ μ⁻¹, mul_inv_cancel₀ hμ, one_mul]
    exact mul_left_cancel₀ hν hpair
  rw [hu_eq, map_smul, hu₀]

/-- **Valence–Time–Energy Theorem (Vector-Field Intertwining).**
If `Φ : V₁ → V₂` is canonical with nonzero valence `ν` between finite-dimensional spaces of equal
dimension, `H` is differentiable at `Φ z`, `∀ w, H (Φ w) = μ * K w + c₀`, and `σ * μ = ν`, then
`fderiv ℝ Φ z (X_K z) = σ • X_H (Φ z)`. -/
theorem IsCanonicalWithValence.fderiv_hamiltonianVectorField
    {ω₁ : TauCeti.SymplecticForm V₁} {ω₂ : TauCeti.SymplecticForm V₂}
    {ν μ σ c₀ : ℝ} {Φ : V₁ → V₂} {H : V₂ → ℝ} {K : V₁ → ℝ} {z : V₁}
    (hΦ : IsCanonicalWithValence ω₁ ω₂ ν Φ) (hν : ν ≠ 0)
    (hdim : Module.finrank ℝ V₁ = Module.finrank ℝ V₂)
    (hH : DifferentiableAt ℝ H (Φ z)) (hHK : ∀ w, H (Φ w) = μ * K w + c₀) (hσμ : σ * μ = ν) :
    fderiv ℝ Φ z (ω₁.hamiltonianVectorField K z) = σ • ω₂.hamiltonianVectorField H (Φ z) :=
  hΦ.fderiv_hamiltonianVectorField_of_mem_range hν hH hHK hσμ
    ⟨(hΦ.fderivLinearEquiv hν hdim z).symm (ω₂.hamiltonianVectorField H (Φ z)),
      (hΦ.fderivLinearEquiv hν hdim z).apply_symm_apply _⟩

private lemma hasDerivAt_comp_div_of_intertwine {ω₁ : TauCeti.SymplecticForm V₁}
    {ω₂ : TauCeti.SymplecticForm V₂} {σ : ℝ} {Φ : V₁ → V₂} {H : V₂ → ℝ} {K : V₁ → ℝ}
    {γ : ℝ → V₁} (hΦ : Differentiable ℝ Φ) (hσ : σ ≠ 0)
    (hint : ∀ z, fderiv ℝ Φ z (ω₁.hamiltonianVectorField K z) =
      σ • ω₂.hamiltonianVectorField H (Φ z))
    (hγ : ∀ τ, HasDerivAt γ (ω₁.hamiltonianVectorField K (γ τ)) τ) (t : ℝ) :
    HasDerivAt (fun s ↦ Φ (γ (s / σ))) (ω₂.hamiltonianVectorField H (Φ (γ (t / σ)))) t := by
  refine ((hΦ (γ (t / σ))).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_comp_div (hγ (t / σ)))).congr_deriv ?_
  rw [map_smul, hint (γ (t / σ)), smul_smul, inv_mul_cancel₀ hσ, one_smul]

private lemma hasDerivAt_iff_of_intertwine_of_differentiable
    {ω₁ : TauCeti.SymplecticForm V₁} {ω₂ : TauCeti.SymplecticForm V₂}
    {σ : ℝ} {Φ : V₁ → V₂} {H : V₂ → ℝ} {K : V₁ → ℝ} {γ : ℝ → V₁}
    (hΦ : Differentiable ℝ Φ) (hinj : ∀ z, Function.Injective (fderiv ℝ Φ z)) (hσ : σ ≠ 0)
    (hint : ∀ z, fderiv ℝ Φ z (ω₁.hamiltonianVectorField K z) =
      σ • ω₂.hamiltonianVectorField H (Φ z)) (hγ : Differentiable ℝ γ) :
    (∀ τ, HasDerivAt γ (ω₁.hamiltonianVectorField K (γ τ)) τ) ↔
      (∀ t, HasDerivAt (fun t ↦ Φ (γ (t / σ)))
        (ω₂.hamiltonianVectorField H (Φ (γ (t / σ)))) t) := by
  refine ⟨hasDerivAt_comp_div_of_intertwine hΦ hσ hint, fun h τ ↦ ?_⟩
  have hτ : (σ * τ) / σ = τ := mul_div_cancel_left₀ τ hσ
  have hγd : HasDerivAt γ (deriv γ τ) τ := (hγ τ).hasDerivAt
  have h1 : HasDerivAt (fun s ↦ Φ (γ (s / σ)))
      (fderiv ℝ Φ (γ ((σ * τ) / σ)) (σ⁻¹ • deriv γ τ)) (σ * τ) :=
    (hΦ (γ ((σ * τ) / σ))).hasFDerivAt.comp_hasDerivAt (σ * τ)
      (hasDerivAt_comp_div (hτ.symm ▸ hγd))
  have heq : fderiv ℝ Φ (γ τ) (σ⁻¹ • deriv γ τ) = ω₂.hamiltonianVectorField H (Φ (γ τ)) := by
    have hu := h1.unique (h (σ * τ))
    rwa [hτ] at hu
  have heq' : fderiv ℝ Φ (γ τ) (σ • (σ⁻¹ • deriv γ τ)) =
      fderiv ℝ Φ (γ τ) (ω₁.hamiltonianVectorField K (γ τ)) := by
    rw [map_smul, heq, ← hint (γ τ)]
  rw [smul_smul, mul_inv_cancel₀ hσ, one_smul] at heq'
  rwa [← hinj (γ τ) heq']

/-- **Valence–Time–Energy Trajectory Equivalence (Differentiable Curves).**
Under a canonical transformation `Φ` with nonzero valence `ν` between spaces of equal finite
dimension, `H (Φ w) = μ * K w + c₀`, and `σ * μ = ν`, a differentiable curve `γ : ℝ → V₁` solves
Hamilton's equations for `K` in time `τ` if and only if `t ↦ Φ (γ (t / σ))` solves Hamilton's
equations for `H` in rescaled time `t = σ * τ`. -/
theorem IsCanonicalWithValence.hasDerivAt_iff_of_differentiable
    {ω₁ : TauCeti.SymplecticForm V₁} {ω₂ : TauCeti.SymplecticForm V₂}
    {ν μ σ c₀ : ℝ} {Φ : V₁ → V₂} {H : V₂ → ℝ} {K : V₁ → ℝ} {γ : ℝ → V₁}
    (hΦ : IsCanonicalWithValence ω₁ ω₂ ν Φ) (hν : ν ≠ 0)
    (hdim : Module.finrank ℝ V₁ = Module.finrank ℝ V₂)
    (hH : Differentiable ℝ H) (hHK : ∀ w, H (Φ w) = μ * K w + c₀)
    (hσμ : σ * μ = ν) (hγ : Differentiable ℝ γ) :
    (∀ τ, HasDerivAt γ (ω₁.hamiltonianVectorField K (γ τ)) τ) ↔
      (∀ t, HasDerivAt (fun t ↦ Φ (γ (t / σ)))
        (ω₂.hamiltonianVectorField H (Φ (γ (t / σ)))) t) :=
  hasDerivAt_iff_of_intertwine_of_differentiable hΦ.differentiable (hΦ.injective_fderiv hν)
    (left_ne_zero_of_mul (hσμ.trans_ne hν))
    (fun z ↦ hΦ.fderiv_hamiltonianVectorField hν hdim (hH (Φ z)) hHK hσμ) hγ

/-- **Valence–Time–Energy Trajectory Equivalence (Left-Invertible Invariant-Range Form).**
If `Φ : V₁ → V₂` is canonical with nonzero valence `ν` and admits a differentiable left inverse
`Ψ : V₂ → V₁`, `H (Φ w) = μ * K w + c₀`, `σ * μ = ν`, and `X_H(Φ z) ∈ Set.range (fderiv ℝ Φ z)`
for all `z`, then any curve `γ : ℝ → V₁` solves Hamilton's equations for `K` in time `τ` if and
only if `t ↦ Φ (γ (t / σ))` solves Hamilton's equations for `H` in time `t = σ * τ`. -/
theorem IsCanonicalWithValence.hasDerivAt_iff_of_leftInverse_mem_range
    {ω₁ : TauCeti.SymplecticForm V₁} {ω₂ : TauCeti.SymplecticForm V₂}
    {ν μ σ c₀ : ℝ} {Φ : V₁ → V₂} {Ψ : V₂ → V₁} {H : V₂ → ℝ} {K : V₁ → ℝ} {γ : ℝ → V₁}
    (hΦ : IsCanonicalWithValence ω₁ ω₂ ν Φ) (hν : ν ≠ 0)
    (hΨ : Differentiable ℝ Ψ) (hleft : Function.LeftInverse Ψ Φ)
    (hH : Differentiable ℝ H) (hHK : ∀ w, H (Φ w) = μ * K w + c₀) (hσμ : σ * μ = ν)
    (hrange : ∀ z, ω₂.hamiltonianVectorField H (Φ z) ∈ Set.range (fderiv ℝ Φ z)) :
    (∀ τ, HasDerivAt γ (ω₁.hamiltonianVectorField K (γ τ)) τ) ↔
      (∀ t, HasDerivAt (fun t ↦ Φ (γ (t / σ)))
        (ω₂.hamiltonianVectorField H (Φ (γ (t / σ)))) t) := by
  have hσ : σ ≠ 0 := left_ne_zero_of_mul (hσμ.trans_ne hν)
  have hint : ∀ z, fderiv ℝ Φ z (ω₁.hamiltonianVectorField K z) =
      σ • ω₂.hamiltonianVectorField H (Φ z) :=
    fun z ↦ hΦ.fderiv_hamiltonianVectorField_of_mem_range hν (hH (Φ z)) hHK hσμ (hrange z)
  refine ⟨hasDerivAt_comp_div_of_intertwine hΦ.differentiable hσ hint, fun h ↦ ?_⟩
  have hF_diff : Differentiable ℝ (fun s ↦ Φ (γ (s / σ))) := fun s ↦ (h s).differentiableAt
  have hmul_diff : Differentiable ℝ (fun r : ℝ ↦ σ * r) :=
    fun r ↦ ((hasDerivAt_id r).const_mul σ).differentiableAt
  have hγ_diff : Differentiable ℝ γ := by
    have hγ_eq : γ = Ψ ∘ (fun s ↦ Φ (γ (s / σ))) ∘ (fun r : ℝ ↦ σ * r) := by
      ext r
      simp [Function.comp_apply, mul_div_cancel_left₀ r hσ, hleft (γ r)]
    rw [hγ_eq]
    exact hΨ.comp (hF_diff.comp hmul_diff)
  exact (hasDerivAt_iff_of_intertwine_of_differentiable hΦ.differentiable
    (hΦ.injective_fderiv hν) hσ hint hγ_diff).mpr h

/-- **Valence–Time–Energy Trajectory Equivalence (Left-Invertible Equal-Dimension Form).**
If `Φ : V₁ → V₂` is canonical with nonzero valence `ν` between spaces of equal finite dimension
and admits a differentiable left inverse `Ψ : V₂ → V₁`, `H (Φ w) = μ * K w + c₀`, and `σ * μ = ν`,
then any curve `γ : ℝ → V₁` solves Hamilton's equations for `K` in time `τ` if and only if
`t ↦ Φ (γ (t / σ))` solves Hamilton's equations for `H` in time `t = σ * τ`. -/
theorem IsCanonicalWithValence.hasDerivAt_iff_of_leftInverse
    {ω₁ : TauCeti.SymplecticForm V₁} {ω₂ : TauCeti.SymplecticForm V₂}
    {ν μ σ c₀ : ℝ} {Φ : V₁ → V₂} {Ψ : V₂ → V₁} {H : V₂ → ℝ} {K : V₁ → ℝ} {γ : ℝ → V₁}
    (hΦ : IsCanonicalWithValence ω₁ ω₂ ν Φ) (hν : ν ≠ 0)
    (hdim : Module.finrank ℝ V₁ = Module.finrank ℝ V₂)
    (hΨ : Differentiable ℝ Ψ) (hleft : Function.LeftInverse Ψ Φ)
    (hH : Differentiable ℝ H) (hHK : ∀ w, H (Φ w) = μ * K w + c₀) (hσμ : σ * μ = ν) :
    (∀ τ, HasDerivAt γ (ω₁.hamiltonianVectorField K (γ τ)) τ) ↔
      (∀ t, HasDerivAt (fun t ↦ Φ (γ (t / σ)))
        (ω₂.hamiltonianVectorField H (Φ (γ (t / σ)))) t) :=
  hΦ.hasDerivAt_iff_of_leftInverse_mem_range hν hΨ hleft hH hHK hσμ fun z ↦
    ⟨(hΦ.fderivLinearEquiv hν hdim z).symm (ω₂.hamiltonianVectorField H (Φ z)),
      (hΦ.fderivLinearEquiv hν hdim z).apply_symm_apply _⟩

/-- **Conservation of Poisson-Commuting Observables.** Any differentiable observable `G : V₁ → ℝ`
satisfying `ω.poissonBracket H G (γ t) = 0` along an integral curve `γ` of `X_H` is constant in
time. -/
theorem apply_eq_of_poissonBracket_eq_zero (ω : TauCeti.SymplecticForm V₁) {H G : V₁ → ℝ}
    {γ : ℝ → V₁} (hG : Differentiable ℝ G) (hpb : ∀ t, ω.poissonBracket H G (γ t) = 0)
    (hγ : ∀ t, HasDerivAt γ (ω.hamiltonianVectorField H (γ t)) t) (t₁ t₂ : ℝ) :
    G (γ t₁) = G (γ t₂) := by
  have hd : ∀ t ∈ (Set.univ : Set ℝ), HasDerivWithinAt (G ∘ γ) 0 Set.univ t := by
    intro t _
    rw [hasDerivWithinAt_univ]
    refine ((hG (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)).congr_deriv ?_
    have hp := hpb t
    rw [ω.poissonBracket_eq_neg_fderiv] at hp
    exact neg_eq_zero.mp hp
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G ∘ γ) (f' := fun _ ↦ 0)
    (C := 0) hd (fun _ _ ↦ by simp) convex_univ (Set.mem_univ t₂) (Set.mem_univ t₁)
  simpa [sub_eq_zero] using h

/-- **Collision-Free Valence–Time–Energy Trajectory Equivalence.** Requires differentiability of `H`
only along `{Φ (γ τ) | τ : ℝ}`. -/
theorem IsCanonicalWithValence.hasDerivAt_iff_of_leftInverse_at
    {ω₁ : TauCeti.SymplecticForm V₁} {ω₂ : TauCeti.SymplecticForm V₂}
    {ν μ σ c₀ : ℝ} {Φ : V₁ → V₂} {Ψ : V₂ → V₁} {H : V₂ → ℝ} {K : V₁ → ℝ} {γ : ℝ → V₁}
    (hΦ : IsCanonicalWithValence ω₁ ω₂ ν Φ) (hν : ν ≠ 0)
    (hdim : Module.finrank ℝ V₁ = Module.finrank ℝ V₂)
    (hΨ : Differentiable ℝ Ψ) (hleft : Function.LeftInverse Ψ Φ)
    (hH : ∀ τ, DifferentiableAt ℝ H (Φ (γ τ)))
    (hHK : ∀ w, H (Φ w) = μ * K w + c₀) (hσμ : σ * μ = ν) :
    (∀ τ, HasDerivAt γ (ω₁.hamiltonianVectorField K (γ τ)) τ) ↔
      (∀ t, HasDerivAt (fun t ↦ Φ (γ (t / σ)))
        (ω₂.hamiltonianVectorField H (Φ (γ (t / σ)))) t) := by
  have hσ : σ ≠ 0 := left_ne_zero_of_mul (hσμ.trans_ne hν)
  have hint : ∀ τ, fderiv ℝ Φ (γ τ) (ω₁.hamiltonianVectorField K (γ τ)) =
      σ • ω₂.hamiltonianVectorField H (Φ (γ τ)) :=
    fun τ ↦ hΦ.fderiv_hamiltonianVectorField hν hdim (hH τ) hHK hσμ
  constructor
  · intro hγ t
    refine ((hΦ.differentiable (γ (t / σ))).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_comp_div (hγ (t / σ)))).congr_deriv ?_
    rw [map_smul, hint (t / σ), smul_smul, inv_mul_cancel₀ hσ, one_smul]
  · intro h τ
    have hF_diff : Differentiable ℝ (fun s ↦ Φ (γ (s / σ))) := fun s ↦ (h s).differentiableAt
    have hmul_diff : Differentiable ℝ (fun r : ℝ ↦ σ * r) :=
      fun r ↦ ((hasDerivAt_id r).const_mul σ).differentiableAt
    have hγ_diff : Differentiable ℝ γ := by
      rw [show γ = Ψ ∘ (fun s ↦ Φ (γ (s / σ))) ∘ (fun r : ℝ ↦ σ * r) by
        ext r; simp [Function.comp_apply, mul_div_cancel_left₀ r hσ, hleft (γ r)]]
      exact hΨ.comp (hF_diff.comp hmul_diff)
    have hτ : (σ * τ) / σ = τ := mul_div_cancel_left₀ τ hσ
    have hγd : HasDerivAt γ (deriv γ τ) τ := (hγ_diff τ).hasDerivAt
    have h1 := (hΦ.differentiable (γ ((σ * τ) / σ))).hasFDerivAt.comp_hasDerivAt (σ * τ)
      (hasDerivAt_comp_div (hτ.symm ▸ hγd))
    have heq : fderiv ℝ Φ (γ τ) (σ⁻¹ • deriv γ τ) = ω₂.hamiltonianVectorField H (Φ (γ τ)) := by
      have hu := h1.unique (h (σ * τ)); rwa [hτ] at hu
    have heq' : fderiv ℝ Φ (γ τ) (σ • (σ⁻¹ • deriv γ τ)) =
        fderiv ℝ Φ (γ τ) (ω₁.hamiltonianVectorField K (γ τ)) := by rw [map_smul, heq, ← hint τ]
    rw [smul_smul, mul_inv_cancel₀ hσ, one_smul] at heq'
    rw [← hΦ.injective_fderiv hν (γ τ) heq']; exact hγd


end FiniteDimensionalValence

/-! ### Finite-time Lyapunov indicator -/

section FiniteTimeLyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Finite-Time Lyapunov Indicator.** For a continuous-time flow `F : Flow ℝ E`,
`finiteTimeLyapunov F t z u = t⁻¹ * log (‖DF_z^t u‖ / ‖u‖)`. -/
noncomputable def finiteTimeLyapunov (F : Flow ℝ E) (t : ℝ) (z u : E) : ℝ :=
  t⁻¹ * Real.log (‖fderiv ℝ (F t) z u‖ / ‖u‖)

theorem finiteTimeLyapunov_def (F : Flow ℝ E) (t : ℝ) (z u : E) :
    finiteTimeLyapunov F t z u = t⁻¹ * Real.log (‖fderiv ℝ (F t) z u‖ / ‖u‖) := by rfl

/-- Sample-averaged finite-time Lyapunov indicator `χ̄(t)` over a finite family `sample : ι → E` of
initial phase-space points. -/
noncomputable def sampleAvgFiniteTimeLyapunov {ι : Type*} [Fintype ι] (F : Flow ℝ E) (t : ℝ)
    (sample : ι → E) (u : E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, finiteTimeLyapunov F t (sample i) u

theorem sampleAvgFiniteTimeLyapunov_def {ι : Type*} [Fintype ι] (F : Flow ℝ E) (t : ℝ)
    (sample : ι → E) (u : E) :
    sampleAvgFiniteTimeLyapunov F t sample u =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, finiteTimeLyapunov F t (sample i) u := by rfl

/-- Tangent-vector scale invariance of `finiteTimeLyapunov` for nonzero scalar multiples `c ≠ 0`. -/
theorem finiteTimeLyapunov_smul (F : Flow ℝ E) (t : ℝ) (z u : E) {c : ℝ} (hc : c ≠ 0) :
    finiteTimeLyapunov F t z (c • u) = finiteTimeLyapunov F t z u := by
  by_cases hu : u = 0
  · simp [hu]
  · unfold finiteTimeLyapunov
    rw [map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Tangent-vector scale invariance of the sample-averaged finite-time Lyapunov indicator. -/
theorem sampleAvgFiniteTimeLyapunov_smul {ι : Type*} [Fintype ι] (F : Flow ℝ E) (t : ℝ)
    (sample : ι → E) (u : E) {c : ℝ} (hc : c ≠ 0) :
    sampleAvgFiniteTimeLyapunov F t sample (c • u) = sampleAvgFiniteTimeLyapunov F t sample u := by
  simp only [sampleAvgFiniteTimeLyapunov_def, finiteTimeLyapunov_smul F t _ u hc]

/-- When `F t` is differentiable at `z` and the reverse time map `F (-t)` is differentiable at
`F t z`, every nonzero tangent vector `u ≠ 0` evolves to a nonzero tangent vector
`fderiv ℝ (F t) z u ≠ 0`. -/
theorem fderiv_flow_apply_ne_zero {F : Flow ℝ E} {t : ℝ} {z u : E}
    (ht : DifferentiableAt ℝ (F t) z) (hnt : DifferentiableAt ℝ (F (-t)) (F t z)) (hu : u ≠ 0) :
    fderiv ℝ (F t) z u ≠ 0 := by
  intro h0
  have hid := congrArg (fun L : E →L[ℝ] E ↦ L u) (F.fderiv_neg_comp hnt ht)
  simp only [ContinuousLinearMap.comp_apply, h0, map_zero, ContinuousLinearMap.id_apply] at hid
  exact hu hid.symm

/-- **Exact Cocycle Additivity of the Finite-Time Lyapunov Indicator.** Along a flow whose forward
and backward time maps are differentiable at the orbit points,
`(s + t) * χ(s + t, z, u) = t * χ(t, z, u) + s * χ(s, F^t z, DF_z^t u)`. -/
theorem finiteTimeLyapunov_add_mul {F : Flow ℝ E} {s t : ℝ} {z u : E}
    (hs : s ≠ 0) (ht : t ≠ 0) (hst : s + t ≠ 0) (hu : u ≠ 0)
    (hdt : DifferentiableAt ℝ (F t) z) (hdnt : DifferentiableAt ℝ (F (-t)) (F t z))
    (hds : DifferentiableAt ℝ (F s) (F t z))
    (hdns : DifferentiableAt ℝ (F (-s)) (F s (F t z))) :
    (s + t) * finiteTimeLyapunov F (s + t) z u =
      t * finiteTimeLyapunov F t z u +
        s * finiteTimeLyapunov F s (F t z) (fderiv ℝ (F t) z u) := by
  have hv1 : fderiv ℝ (F t) z u ≠ 0 := fderiv_flow_apply_ne_zero hdt hdnt hu
  have hv2 : fderiv ℝ (F s) (F t z) (fderiv ℝ (F t) z u) ≠ 0 :=
    fderiv_flow_apply_ne_zero hds hdns hv1
  unfold finiteTimeLyapunov
  rw [← mul_assoc, mul_inv_cancel₀ hst, one_mul,
    ← mul_assoc, mul_inv_cancel₀ ht, one_mul,
    ← mul_assoc, mul_inv_cancel₀ hs, one_mul,
    F.fderiv_add hds hdt, ContinuousLinearMap.comp_apply]
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hnv1 : ‖fderiv ℝ (F t) z u‖ ≠ 0 := norm_ne_zero_iff.mpr hv1
  have hnv2 : ‖fderiv ℝ (F s) (F t z) (fderiv ℝ (F t) z u)‖ ≠ 0 := norm_ne_zero_iff.mpr hv2
  have hprod : ‖fderiv ℝ (F s) (F t z) (fderiv ℝ (F t) z u)‖ / ‖u‖ =
      (‖fderiv ℝ (F t) z u‖ / ‖u‖) *
        (‖fderiv ℝ (F s) (F t z) (fderiv ℝ (F t) z u)‖ / ‖fderiv ℝ (F t) z u‖) := by field_simp
  rw [hprod, Real.log_mul (div_ne_zero hnv1 hnu) (div_ne_zero hnv2 hnv1)]

/-- If the linearized flow preserves the norm of a nonzero tangent vector `u`, its finite-time
Lyapunov indicator vanishes. -/
theorem finiteTimeLyapunov_eq_zero_of_norm_eq {F : Flow ℝ E} {t : ℝ} {z u : E}
    (hiso : ‖fderiv ℝ (F t) z u‖ = ‖u‖) (hu : u ≠ 0) :
    finiteTimeLyapunov F t z u = 0 := by
  unfold finiteTimeLyapunov
  rw [hiso, div_self (norm_ne_zero_iff.mpr hu), Real.log_one, mul_zero]

/-- If the linearized flow preserves the norm of `u ≠ 0` at every sample point, the sample-averaged
finite-time Lyapunov indicator vanishes. -/
theorem sampleAvgFiniteTimeLyapunov_eq_zero_of_norm_eq {ι : Type*} [Fintype ι]
    {F : Flow ℝ E} {t : ℝ} {sample : ι → E} {u : E}
    (hiso : ∀ i, ‖fderiv ℝ (F t) (sample i) u‖ = ‖u‖) (hu : u ≠ 0) :
    sampleAvgFiniteTimeLyapunov F t sample u = 0 := by
  simp [sampleAvgFiniteTimeLyapunov_def,
    fun i ↦ finiteTimeLyapunov_eq_zero_of_norm_eq (hiso i) hu]

end FiniteTimeLyapunov

/-! ### 4. Asymptotic Lyapunov Exponent and Integrable Decay (`Section 3D`) -/

section LyapunovAsymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Asymptotic Lyapunov Exponent.** Convergence of `finiteTimeLyapunov F t z u` to `χ` as
`t → ∞`. -/
def HasLyapunovExponent (F : Flow ℝ E) (z u : E) (χ : ℝ) : Prop :=
  Filter.Tendsto (fun t ↦ finiteTimeLyapunov F t z u) Filter.atTop (𝓝 χ)

theorem hasLyapunovExponent_def (F : Flow ℝ E) (z u : E) (χ : ℝ) :
    HasLyapunovExponent F z u χ =
      Filter.Tendsto (fun t ↦ finiteTimeLyapunov F t z u) Filter.atTop (𝓝 χ) := by rfl

@[simp, grind =]
theorem hasLyapunovExponent_iff {F : Flow ℝ E} {z u : E} {χ : ℝ} :
    HasLyapunovExponent F z u χ ↔
      Filter.Tendsto (fun t ↦ finiteTimeLyapunov F t z u) Filter.atTop (𝓝 χ) := by rfl

/-- Uniqueness of the asymptotic Lyapunov exponent. -/
theorem HasLyapunovExponent.unique {F : Flow ℝ E} {z u : E} {χ₁ χ₂ : ℝ}
    (h₁ : HasLyapunovExponent F z u χ₁) (h₂ : HasLyapunovExponent F z u χ₂) : χ₁ = χ₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Tangent-vector scale invariance of `HasLyapunovExponent` for `c ≠ 0`. -/
theorem HasLyapunovExponent.smul {F : Flow ℝ E} {z u : E} {χ c : ℝ} (hc : c ≠ 0)
    (h : HasLyapunovExponent F z u χ) : HasLyapunovExponent F z (c • u) χ := by
  rw [hasLyapunovExponent_iff] at h ⊢; simpa [finiteTimeLyapunov_smul F _ z u hc] using h

/-- Sample-averaged finite-time Lyapunov indicator of a constant sample. -/
theorem sampleAvgFiniteTimeLyapunov_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : Flow ℝ E) (t : ℝ) (z u : E) :
    sampleAvgFiniteTimeLyapunov F t (fun _ : ι ↦ z) u = finiteTimeLyapunov F t z u := by
  rw [sampleAvgFiniteTimeLyapunov_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card ι : ℝ) ≠ 0)]

/-- Sample-averaged finite-time Lyapunov indicator converges to the average of pointwise limits. -/
theorem tendsto_sampleAvgFiniteTimeLyapunov {ι : Type*} [Fintype ι]
    {F : Flow ℝ E} {sample : ι → E} {u : E} {χ : ι → ℝ}
    (hχ : ∀ i, HasLyapunovExponent F (sample i) u (χ i)) :
    Filter.Tendsto (fun t ↦ sampleAvgFiniteTimeLyapunov F t sample u) Filter.atTop
      (𝓝 ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, χ i)) := by
  rw [funext fun t ↦ sampleAvgFiniteTimeLyapunov_def F t sample u]
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ ↦ hχ i)

/-- Sample-averaged finite-time Lyapunov indicator inherits any pointwise asymptotic rate `r t`. -/
theorem sampleAvgFiniteTimeLyapunov_isBigO_of_forall {ι : Type*} [Fintype ι]
    {F : Flow ℝ E} {sample : ι → E} {u : E} {r : ℝ → ℝ}
    (hr : ∀ i, (fun t ↦ finiteTimeLyapunov F t (sample i) u) =O[Filter.atTop] r) :
    (fun t ↦ sampleAvgFiniteTimeLyapunov F t sample u) =O[Filter.atTop] r := by
  rw [funext fun t ↦ sampleAvgFiniteTimeLyapunov_def F t sample u]
  have h0 := Asymptotics.IsBigO.sum (s := (Finset.univ : Finset ι))
    (A := fun i t ↦ finiteTimeLyapunov F t (sample i) u) fun i _ ↦ hr i
  exact (show (fun t ↦ ∑ i : ι, finiteTimeLyapunov F t (sample i) u) =O[Filter.atTop] r by
    convert h0 using 1; ext t; simp).const_mul_left _

/-- Specialization of `sampleAvgFiniteTimeLyapunov_isBigO_of_forall` to `O(log t / t)`. -/
theorem sampleAvgFiniteTimeLyapunov_isBigO_log_div {ι : Type*} [Fintype ι]
    {F : Flow ℝ E} {sample : ι → E} {u : E}
    (hr : ∀ i, (fun t ↦ finiteTimeLyapunov F t (sample i) u) =O[Filter.atTop]
      (fun t ↦ Real.log t / t)) :
    (fun t ↦ sampleAvgFiniteTimeLyapunov F t sample u) =O[Filter.atTop] (fun t ↦ Real.log t / t) :=
  sampleAvgFiniteTimeLyapunov_isBigO_of_forall hr

/-- **Integrable `O(log t / t)` Decay Rate.** Under polynomial tangent growth
`c₁ ≤ ‖DF_z^t u‖ ≤ C * t ^ k` (`0 < c₁`, `0 < C`), `finiteTimeLyapunov F t z u = O(log t / t)`. -/
theorem finiteTimeLyapunov_isBigO_log_div_of_polynomial_growth
    {F : Flow ℝ E} {z u : E} (hu : u ≠ 0) {c₁ C : ℝ} (hc₁ : 0 < c₁) (hC : 0 < C) (k : ℕ)
    (hlb : ∀ᶠ t in Filter.atTop, c₁ ≤ ‖fderiv ℝ (F t) z u‖)
    (hub : ∀ᶠ t in Filter.atTop, ‖fderiv ℝ (F t) z u‖ ≤ C * t ^ k) :
    (fun t ↦ finiteTimeLyapunov F t z u) =O[Filter.atTop] (fun t ↦ Real.log t / t) := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set K₀ := max |Real.log (c₁ / ‖u‖)| |Real.log (C / ‖u‖)|
  have hk0 : 0 ≤ K₀ := le_trans (abs_nonneg _) (le_max_left _ _)
  refine Asymptotics.IsBigO.of_bound (K₀ + k + 1) ?_
  filter_upwards [hlb, hub, eventually_ge_atTop (Real.exp 1)] with t htlb htub ht_exp
  have ht_pos : 0 < t := zero_lt_one.trans ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le ht_exp)
  have hlog_ge : 1 ≤ Real.log t :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) ht_exp)
  have hlog_lb := Real.log_le_log (div_pos hc₁ hnu) (div_le_div_of_nonneg_right htlb hnu.le)
  have hlog_ub : Real.log (‖fderiv ℝ (F t) z u‖ / ‖u‖) ≤
      Real.log (C / ‖u‖) + (k : ℝ) * Real.log t := by
    have hrub : ‖fderiv ℝ (F t) z u‖ / ‖u‖ ≤ (C / ‖u‖) * t ^ k :=
      (div_le_div_of_nonneg_right htub hnu.le).trans_eq (by ring)
    have h1 := Real.log_le_log (div_pos (hc₁.trans_le htlb) hnu) hrub
    rwa [Real.log_mul (div_pos hC hnu).ne' (pow_ne_zero k ht_pos.ne'), Real.log_pow] at h1
  have habs_log : |Real.log (‖fderiv ℝ (F t) z u‖ / ‖u‖)| ≤ (K₀ + k + 1) * Real.log t := by
    have h1 : -K₀ ≤ Real.log (c₁ / ‖u‖) := by
      linarith [neg_abs_le (Real.log (c₁ / ‖u‖)),
        le_max_left |Real.log (c₁ / ‖u‖)| |Real.log (C / ‖u‖)|]
    have h2 : Real.log (C / ‖u‖) ≤ K₀ := (le_abs_self _).trans (le_max_right _ _)
    exact abs_le.mpr ⟨((by nlinarith : -((K₀ + k + 1) * Real.log t) ≤ -K₀).trans h1).trans hlog_lb,
      hlog_ub.trans (by nlinarith)⟩
  rw [finiteTimeLyapunov_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_pos ht_pos, abs_of_pos (div_pos (zero_lt_one.trans_le hlog_ge) ht_pos)]
  exact (mul_le_mul_of_nonneg_left habs_log (inv_nonneg.mpr ht_pos.le)).trans_eq (by ring)

/-- **Zero Asymptotic Lyapunov Exponent under Polynomial Tangent Growth.** -/
theorem hasLyapunovExponent_zero_of_polynomial_growth
    {F : Flow ℝ E} {z u : E} (hu : u ≠ 0) {c₁ C : ℝ} (hc₁ : 0 < c₁) (hC : 0 < C) (k : ℕ)
    (hlb : ∀ᶠ t in Filter.atTop, c₁ ≤ ‖fderiv ℝ (F t) z u‖)
    (hub : ∀ᶠ t in Filter.atTop, ‖fderiv ℝ (F t) z u‖ ≤ C * t ^ k) :
    HasLyapunovExponent F z u 0 :=
  hasLyapunovExponent_iff.mpr
    ((finiteTimeLyapunov_isBigO_log_div_of_polynomial_growth hu hc₁ hC k hlb hub).trans_tendsto
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)

end LyapunovAsymptotics

end Papers.arxiv_2307_00596
