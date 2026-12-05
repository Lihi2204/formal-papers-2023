module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Shavit, Oliver Bühler, Jalal Shatah,
   "The role of sign indefinite invariants in shaping turbulent cascades", arXiv:2311.04183
   (v1), https://arxiv.org/abs/2311.04183, DOI: https://doi.org/10.1103/PhysRevLett.133.014001.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2311_04183.KineticReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Steady Power-Law Spectra, Homogeneity Scaling, and Finite Capacity

Formalizes the scaling analysis for steady power-law spectra `n_α = K^{-w} n_α^Ω(θ_k)`
(`eq:spectrum`, `eq:KZ spectra internal`, `eq:KZ spectra internal PM`, `eq:KZ spectra`,
`eq:PM spectrum`) in `d` spatial dimensions (`main.tex` lines 372–425):
- Vector homogeneity of degree `w_ω` for dispersion relations `ω : EuclideanSpace ℝ (Fin d) → ℝ`
  under `k ↦ λ k` (`λ > 0`, `main.tex` line 375) and degree `w_V` for three-wave interaction
  coefficients `V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  → ℝ` (`main.tex` line 377), instantiated directly on the 2D Boussinesq dispersion (`w_ω = 0`)
  and interaction vertex `boussinesqVertex` (`w_V = 1`).
- Separable steady spectrum `separableSpectrum w n_ang k = ‖k‖ ^ (-w) * n_ang (‖k‖⁻¹ • k)`
  (`eq:spectrum`, line 381) and its exact rescaling `λ ^ (-w)` under `k ↦ λ k` (`λ > 0`).
- Exact scaling laws under `(k_a, k_b, k_g) ↦ (λ k_a, λ k_b, λ k_g)` for the simplified collision
  integrand `simplifiedCollisionIntegrand`, the resonant-manifold collision rate (including the
  `d`-dimensional measure and `δ(ω_a + ω_b + ω_g)` factor `λ ^ (d - w_ω)`), the radial energy
  flux (`λ ^ d` sphere volume factor), and the single-branch radial pseudomomentum flux
  (`λ ^ (d + 1 - w_ω)` slowness-weighted sphere volume factor).
- Constant energy flux exponent `w_E^F = w_V + d - w_ω / 2` (`eq:KZ spectra`), its shift
  `w_E^F - w_{KZ} = w_ω / 2` relative to isotropic Kolmogorov–Zakharov scaling
  `w_{KZ} = d + w_V - w_ω`, and the single-branch pseudomomentum cascade exponent
  `w_{PM}^F = w_V + d + (1 - 2 w_ω) / 2` (`eq:PM spectrum`).
- Specialization to 2D internal gravity waves (`d = 2, w_V = 1, w_ω = 0`), giving `w_E^F = 3`
  and `w_{PM}^F = 3.5`, and Lebesgue integrability (`∫_{K₀}^∞ K^{d - 1 - w} dK < ∞`) proving
  finite total energy capacity (`main.tex` line 407).

## Main declarations
- `Papers.arxiv_2311_04183.IsHomogeneousDispersionVec`,
  `Papers.arxiv_2311_04183.IsHomogeneousVertexVec`: `d`-dimensional vector homogeneity predicates.
- `Papers.arxiv_2311_04183.separableSpectrum`,
  `Papers.arxiv_2311_04183.separableSpectrum_rescale`: separable steady spectrum (`eq:spectrum`).
- `Papers.arxiv_2311_04183.simplifiedCollisionIntegrand_rescale`,
  `Papers.arxiv_2311_04183.collisionExponent`,
  `Papers.arxiv_2311_04183.energyFluxExponent`,
  `Papers.arxiv_2311_04183.pseudomomentumFluxExponent`: collision kernel and radial flux scaling.
- `Papers.arxiv_2311_04183.energyCascadeExponent`,
  `Papers.arxiv_2311_04183.pseudomomentumCascadeExponent`,
  `Papers.arxiv_2311_04183.isotropicKZExponent`,
  `Papers.arxiv_2311_04183.energyFluxExponent_eq_zero_iff`,
  `Papers.arxiv_2311_04183.pseudomomentumFluxExponent_eq_zero_iff`: stationary cascade exponents
  (`eq:KZ spectra`, `eq:PM spectrum`).
- `Papers.arxiv_2311_04183.boussinesqDispersion_isHomogeneousVec`,
  `Papers.arxiv_2311_04183.boussinesqVertex_isHomogeneousVec`,
  `Papers.arxiv_2311_04183.boussinesq_2d_energy_exponent`,
  `Papers.arxiv_2311_04183.boussinesq_2d_pseudomomentum_exponent`,
  `Papers.arxiv_2311_04183.boussinesq_2d_finite_capacity`: 2D internal gravity wave homogeneity,
  exponents `(3, 7/2)`, and UV finite capacity.

## Source correspondence
- `main.tex` (`arXiv:2311.04183v1`), lines 372–425:
  `eq:spectrum`, `eq:KZ spectra internal`, `eq:KZ spectra internal PM`, `eq:KZ spectra`,
  `eq:PM spectrum`, and finite-capacity spectral integrability.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2311_04183

open MeasureTheory Set

/-- Homogeneity of degree `w_ω` of a `d`-dimensional dispersion relation
`ω : EuclideanSpace ℝ (Fin d) → ℝ` under positive wavevector scaling `k ↦ λ k` (`λ > 0`,
`main.tex` line 375). -/
def IsHomogeneousDispersionVec {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (w_ω : ℝ) : Prop :=
  ∀ {k : EuclideanSpace ℝ (Fin d)} {lam : ℝ}, k ≠ 0 → 0 < lam →
    ω (lam • k) = lam ^ w_ω * ω k

lemma isHomogeneousDispersionVec_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin d) → ℝ) (w_ω : ℝ) :
    IsHomogeneousDispersionVec ω w_ω ↔
      ∀ {k : EuclideanSpace ℝ (Fin d)} {lam : ℝ}, k ≠ 0 → 0 < lam →
        ω (lam • k) = lam ^ w_ω * ω k := by
  unfold IsHomogeneousDispersionVec; exact Iff.rfl

/-- Homogeneity of degree `w_V` of a three-wave interaction vertex
`V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ` under
simultaneous positive wavevector scaling `(k_a, k_b, k_g) ↦ (λ k_a, λ k_b, λ k_g)` (`λ > 0`,
`main.tex` line 377). -/
def IsHomogeneousVertexVec {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (w_V : ℝ) : Prop :=
  ∀ {k_a k_b k_g : EuclideanSpace ℝ (Fin d)} {lam : ℝ},
    k_a ≠ 0 → k_b ≠ 0 → k_g ≠ 0 → 0 < lam →
    V (lam • k_a) (lam • k_b) (lam • k_g) = lam ^ w_V * V k_a k_b k_g

lemma isHomogeneousVertexVec_def {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (w_V : ℝ) :
    IsHomogeneousVertexVec V w_V ↔
      ∀ {k_a k_b k_g : EuclideanSpace ℝ (Fin d)} {lam : ℝ},
        k_a ≠ 0 → k_b ≠ 0 → k_g ≠ 0 → 0 < lam →
        V (lam • k_a) (lam • k_b) (lam • k_g) = lam ^ w_V * V k_a k_b k_g := by
  unfold IsHomogeneousVertexVec; exact Iff.rfl

/-- Separable steady spectrum `n_α = K^{-w} n_α^Ω(θ_k)` in `d` spatial dimensions (`eq:spectrum`,
`main.tex` lines 381–383), where `‖k‖⁻¹ • k` is the unit direction vector `k / ‖k‖`. -/
noncomputable def separableSpectrum {d : ℕ} (w : ℝ)
    (n_ang : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖k‖ ^ (-w) * n_ang (‖k‖⁻¹ • k)

/-- Exact radial rescaling of a separable power-law spectrum (`eq:spectrum`):
for `k ≠ 0` and `λ > 0`,
`separableSpectrum w n_ang (λ • k) = λ^{-w} separableSpectrum w n_ang k`. -/
theorem separableSpectrum_rescale {d : ℕ} (w : ℝ) (n_ang : EuclideanSpace ℝ (Fin d) → ℝ)
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    separableSpectrum w n_ang (lam • k) = lam ^ (-w) * separableSpectrum w n_ang k := by
  have hK_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hunit : ‖lam • k‖⁻¹ • (lam • k) = ‖k‖⁻¹ • k := by
    rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_inv_rev, smul_smul]
    congr 1
    field_simp [hlam.ne', hK_pos.ne']
  unfold separableSpectrum
  rw [hunit, norm_smul, Real.norm_of_nonneg hlam.le, Real.mul_rpow hlam.le hK_pos.le]
  ring

/-- Rescaling of the simplified three-wave collision integrand (`eq:kin sim`) under
`(k_a, k_b, k_g) ↦ (λ k_a, λ k_b, λ k_g)` (`λ > 0`) for homogeneous `ω` of degree `w_ω`,
homogeneous `V` of degree `w_V` (`Γ_i = V_i / ω_i` of degree `w_V - w_ω`), and separable power-law
spectra `n_i(k) = K^{-w} n_i^Ω(k / K)`: the integrand rescales by `λ^{2 w_V - 2 w}`. -/
theorem simplifiedCollisionIntegrand_rescale {d : ℕ}
    {ω_a ω_b ω_g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {n_a n_b n_g : EuclideanSpace ℝ (Fin d) → ℝ}
    {w_V w_ω w : ℝ}
    (hω_a : IsHomogeneousDispersionVec ω_a w_ω)
    (hω_b : IsHomogeneousDispersionVec ω_b w_ω)
    (hω_g : IsHomogeneousDispersionVec ω_g w_ω)
    (hΓ : IsHomogeneousVertexVec Γ (w_V - w_ω))
    {k_a k_b k_g : EuclideanSpace ℝ (Fin d)}
    (hka : k_a ≠ 0) (hkb : k_b ≠ 0) (hkg : k_g ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    simplifiedCollisionIntegrand
      (Γ (lam • k_a) (lam • k_b) (lam • k_g))
      (ω_a (lam • k_a)) (ω_b (lam • k_b)) (ω_g (lam • k_g))
      (separableSpectrum w n_a (lam • k_a))
      (separableSpectrum w n_b (lam • k_b))
      (separableSpectrum w n_g (lam • k_g)) =
    lam ^ (2 * w_V - 2 * w) *
      simplifiedCollisionIntegrand
        (Γ k_a k_b k_g) (ω_a k_a) (ω_b k_b) (ω_g k_g)
        (separableSpectrum w n_a k_a)
        (separableSpectrum w n_b k_b)
        (separableSpectrum w n_g k_g) := by
  rw [hΓ hka hkb hkg hlam, hω_a hka hlam, hω_b hkb hlam, hω_g hkg hlam,
    separableSpectrum_rescale w n_a hka hlam,
    separableSpectrum_rescale w n_b hkb hlam,
    separableSpectrum_rescale w n_g hkg hlam,
    simplifiedCollisionIntegrand_def, simplifiedCollisionIntegrand_def]
  have hpow : lam ^ w_ω * (lam ^ (w_V - w_ω)) ^ 2 * (lam ^ w_ω * lam ^ (-w) * lam ^ (-w)) =
      lam ^ (2 * w_V - 2 * w) := by
    rw [← Real.rpow_natCast (lam ^ (w_V - w_ω)) 2, ← Real.rpow_mul hlam.le,
      ← Real.rpow_add hlam, ← Real.rpow_add hlam, ← Real.rpow_add hlam, ← Real.rpow_add hlam]
    congr 1
    ring
  calc (lam ^ w_ω * ω_a k_a) * (lam ^ (w_V - w_ω) * Γ k_a k_b k_g) ^ 2 *
        ((lam ^ w_ω * ω_a k_a) * (lam ^ (-w) * separableSpectrum w n_b k_b) *
          (lam ^ (-w) * separableSpectrum w n_g k_g) +
         (lam ^ w_ω * ω_b k_b) * (lam ^ (-w) * separableSpectrum w n_a k_a) *
          (lam ^ (-w) * separableSpectrum w n_g k_g) +
         (lam ^ w_ω * ω_g k_g) * (lam ^ (-w) * separableSpectrum w n_a k_a) *
          (lam ^ (-w) * separableSpectrum w n_b k_b))
      = (lam ^ w_ω * (lam ^ (w_V - w_ω)) ^ 2 * (lam ^ w_ω * lam ^ (-w) * lam ^ (-w))) *
          (ω_a k_a * Γ k_a k_b k_g ^ 2 *
            (ω_a k_a * separableSpectrum w n_b k_b * separableSpectrum w n_g k_g +
             ω_b k_b * separableSpectrum w n_a k_a * separableSpectrum w n_g k_g +
             ω_g k_g * separableSpectrum w n_a k_a * separableSpectrum w n_b k_b)) := by ring
    _ = lam ^ (2 * w_V - 2 * w) *
          (ω_a k_a * Γ k_a k_b k_g ^ 2 *
            (ω_a k_a * separableSpectrum w n_b k_b * separableSpectrum w n_g k_g +
             ω_b k_b * separableSpectrum w n_a k_a * separableSpectrum w n_g k_g +
             ω_g k_g * separableSpectrum w n_a k_a * separableSpectrum w n_b k_b)) := by rw [hpow]

/-- Homogeneity degree of the three-wave collision integral `∂_t n_α` in `d` dimensions for a
power-law spectrum `n_α ∝ K^{-w}`: combining the resonant-manifold measure
`d^{2d} k / (d^d k · dω) ∼ λ^{d - w_ω}` with the collision kernel scaling
`ω_α Γ_{αβγ}² ω_β n_i n_j ∼ λ^{2 w_V - 2 w}` gives `μ(w) = d + 2 w_V - w_ω - 2 w`. -/
def collisionExponent (d w_V w_ω w : ℝ) : ℝ :=
  d + 2 * w_V - w_ω - 2 * w

/-- Decomposition of `collisionExponent` into the resonant-manifold measure exponent `d - w_ω`
and the collision-kernel scaling `2 w_V - 2 w`. -/
lemma collisionExponent_eq_measure_add_integrand (d w_V w_ω w : ℝ) :
    (d - w_ω) + (2 * w_V - 2 * w) = collisionExponent d w_V w_ω w := by
  unfold collisionExponent
  ring

/-- Homogeneity degree of the radial spectral energy flux `Π_E(K) ∼ ∫ K^{d - 1} ∂_t n_α dK`:
multiplying `∂_t n_α ∼ λ^{collisionExponent}` by the `d`-dimensional spherical volume element
`K^{d - 1} dK ∼ λ^d` gives `d + μ(w) = 2 d + 2 w_V - w_ω - 2 w`. -/
def energyFluxExponent (d w_V w_ω w : ℝ) : ℝ :=
  d + collisionExponent d w_V w_ω w

/-- Homogeneity degree of the radial spectral pseudomomentum flux `Π_{PM}(K)` on a single branch
where slowness `s_α = k_x / ω_α` has degree `1 - w_ω`: multiplying `∂_t n_α` by
`s_α K^{d - 1} dK ∼ λ^{d + 1 - w_ω}` gives
`d + (1 - w_ω) + μ(w) = 2 d + 2 w_V + 1 - 2 w_ω - 2 w`. -/
def pseudomomentumFluxExponent (d w_V w_ω w : ℝ) : ℝ :=
  d + (1 - w_ω) + collisionExponent d w_V w_ω w

/-- Stationary energy cascade spectral exponent (`eq:KZ spectra`, line 413):
`w_E^F = w_V + d - w_ω / 2`. -/
noncomputable def energyCascadeExponent (d w_V w_ω : ℝ) : ℝ :=
  w_V + d - w_ω / 2

lemma energyCascadeExponent_def (d w_V w_ω : ℝ) :
    energyCascadeExponent d w_V w_ω = w_V + d - w_ω / 2 := by
  unfold energyCascadeExponent; rfl

/-- Classical Kolmogorov–Zakharov spectral exponent for isotropic three-wave systems
(`main.tex` line 418): `w_{KZ} = d + w_V - w_ω`. -/
def isotropicKZExponent (d w_V w_ω : ℝ) : ℝ :=
  d + w_V - w_ω

/-- Stationary single-branch pseudomomentum cascade spectral exponent (`eq:PM spectrum`, line 422):
`w_{PM}^F = w_V + d + (1 - 2 w_ω) / 2`. -/
noncomputable def pseudomomentumCascadeExponent (d w_V w_ω : ℝ) : ℝ :=
  w_V + d + (1 - 2 * w_ω) / 2

lemma pseudomomentumCascadeExponent_def (d w_V w_ω : ℝ) :
    pseudomomentumCascadeExponent d w_V w_ω = w_V + d + (1 - 2 * w_ω) / 2 := by
  unfold pseudomomentumCascadeExponent; rfl

/-- Scale invariance of the radial spectral energy flux (`energyFluxExponent = 0`) holds if and
only if `w = w_E^F = w_V + d - w_ω / 2` (`eq:KZ spectra`, `main.tex` line 413). -/
theorem energyFluxExponent_eq_zero_iff (d w_V w_ω w : ℝ) :
    energyFluxExponent d w_V w_ω w = 0 ↔ w = energyCascadeExponent d w_V w_ω := by
  unfold energyFluxExponent collisionExponent energyCascadeExponent
  constructor <;> intro h <;> linarith

/-- Scale invariance of the radial spectral pseudomomentum flux (`pseudomomentumFluxExponent = 0`)
holds if and only if `w = w_{PM}^F = w_V + d + (1 - 2 w_ω) / 2` (`eq:PM spectrum`,
`main.tex` line 422). -/
theorem pseudomomentumFluxExponent_eq_zero_iff (d w_V w_ω w : ℝ) :
    pseudomomentumFluxExponent d w_V w_ω w = 0 ↔
      w = pseudomomentumCascadeExponent d w_V w_ω := by
  unfold pseudomomentumFluxExponent collisionExponent pseudomomentumCascadeExponent
  constructor <;> intro h <;> linarith

/-- Anisotropic shift between `w_E^F` and the isotropic Kolmogorov–Zakharov exponent `w_{KZ}`
(`main.tex` line 418): `w_E^F = w_{KZ} + w_ω / 2`. -/
theorem energyCascadeExponent_sub_isotropicKZ (d w_V w_ω : ℝ) :
    energyCascadeExponent d w_V w_ω - isotropicKZExponent d w_V w_ω = w_ω / 2 := by
  unfold energyCascadeExponent isotropicKZExponent
  ring

/-- The 2D internal gravity wave dispersion relation `boussinesqDispersion N ⟨σ, ·⟩` is
vector-homogeneous of degree `w_ω = 0` (`main.tex` line 375). -/
theorem boussinesqDispersion_isHomogeneousVec (N : ℝ) (σ : WaveBranch) :
    IsHomogeneousDispersionVec
      (fun k : EuclideanSpace ℝ (Fin 2) ↦ boussinesqDispersion N ⟨σ, k⟩) 0 := by
  intro k lam _ hlam
  dsimp only
  rw [boussinesqDispersion_homogeneous N ⟨σ, k⟩ hlam, Real.rpow_zero, one_mul]

/-- The 2D internal gravity wave interaction vertex `boussinesqVertex N` is vector-homogeneous of
degree `w_V = 1` under `(k_a, k_b, k_g) ↦ (λ k_a, λ k_b, λ k_g)` (`λ > 0`, `main.tex` line 377). -/
theorem boussinesqVertex_isHomogeneousVec (N : ℝ) (σ_a σ_b σ_g : WaveBranch) :
    IsHomogeneousVertexVec
      (fun k_a k_b k_g : EuclideanSpace ℝ (Fin 2) ↦
        boussinesqVertex N ⟨σ_a, k_a⟩ ⟨σ_b, k_b⟩ ⟨σ_g, k_g⟩) 1 := by
  intro k_a k_b k_g lam hka hkb hkg hlam
  have hK_scale : ∀ (σ : WaveBranch) (k : EuclideanSpace ℝ (Fin 2)),
      (⟨σ, lam • k⟩ : WaveMode2D).wavenumber = lam * (⟨σ, k⟩ : WaveMode2D).wavenumber := by
    intro σ k
    simp only [WaveMode2D.wavenumber_def]
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
  have hs_scale : ∀ (σ : WaveBranch) (k : EuclideanSpace ℝ (Fin 2)),
      horizontalSlowness N ⟨σ, lam • k⟩ = lam * horizontalSlowness N ⟨σ, k⟩ := by
    intro σ k
    simp only [horizontalSlowness_def, WaveMode2D.kx_def,
      boussinesqDispersion_homogeneous N ⟨σ, k⟩ hlam]
    rw [PiLp.smul_apply, smul_eq_mul]
    ring
  have hKa : (⟨σ_a, k_a⟩ : WaveMode2D).wavenumber ≠ 0 :=
    ((⟨σ_a, k_a⟩ : WaveMode2D).wavenumber_pos hka).ne'
  have hKb : (⟨σ_b, k_b⟩ : WaveMode2D).wavenumber ≠ 0 :=
    ((⟨σ_b, k_b⟩ : WaveMode2D).wavenumber_pos hkb).ne'
  have hKg : (⟨σ_g, k_g⟩ : WaveMode2D).wavenumber ≠ 0 :=
    ((⟨σ_g, k_g⟩ : WaveMode2D).wavenumber_pos hkg).ne'
  have hs8 : Real.sqrt 8 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hlam_ne : lam ≠ 0 := hlam.ne'
  dsimp only
  rw [boussinesqVertex_def, boussinesqVertex_def, wavevectorCross_smul,
    hK_scale σ_a k_a, hK_scale σ_b k_b, hK_scale σ_g k_g,
    hs_scale σ_a k_a, hs_scale σ_b k_b, hs_scale σ_g k_g, Real.rpow_one]
  field_simp [hKa, hKb, hKg, hs8, hlam_ne]

/-- Two-dimensional internal gravity wave energy cascade exponent (`eq:KZ spectra internal`,
line 401): derived from `d = 2`, `w_V = 1` (`boussinesqVertex_isHomogeneousVec`), and `w_ω = 0`
(`boussinesqDispersion_isHomogeneousVec`), `w_E^F = 3` (`n_E^r(K) = K^{-3}`). -/
theorem boussinesq_2d_energy_exponent :
    energyCascadeExponent 2 1 0 = 3 := by
  rw [energyCascadeExponent_def]
  norm_num

/-- Two-dimensional internal gravity wave pseudomomentum cascade exponent
(`eq:KZ spectra internal PM`, line 405): derived from `d = 2`, `w_V = 1`, and `w_ω = 0`,
`w_{PM}^F = 3.5 = 7/2` (`n_{PM}^r(K) = K^{-3.5}`). -/
theorem boussinesq_2d_pseudomomentum_exponent :
    pseudomomentumCascadeExponent 2 1 0 = 7 / 2 := by
  rw [pseudomomentumCascadeExponent_def]
  norm_num

/-- Finite total energy capacity (`main.tex` line 407): in `d = 2` dimensions, the radial
energy density `K^{d - 1} K^{-w} = K^{1 - w}` is Lebesgue integrable on `(K₀, ∞)` for every
`K₀ > 0` whenever `w > 2`, in particular for both `w = 3` (`w_E^F`) and `w = 7/2` (`w_{PM}^F`). -/
theorem boussinesq_2d_finite_capacity {K₀ : ℝ} (hK₀ : 0 < K₀) :
    IntegrableOn (fun K : ℝ ↦ K ^ ((2 : ℝ) - 1 - 3)) (Ioi K₀) ∧
    IntegrableOn (fun K : ℝ ↦ K ^ ((2 : ℝ) - 1 - (7 / 2 : ℝ))) (Ioi K₀) := by
  constructor
  · have hlt : (2 : ℝ) - 1 - 3 < -1 := by norm_num
    exact integrableOn_Ioi_rpow_of_lt hlt hK₀
  · have hlt : (2 : ℝ) - 1 - (7 / 2 : ℝ) < -1 := by norm_num
    exact integrableOn_Ioi_rpow_of_lt hlt hK₀

end Papers.arxiv_2311_04183
