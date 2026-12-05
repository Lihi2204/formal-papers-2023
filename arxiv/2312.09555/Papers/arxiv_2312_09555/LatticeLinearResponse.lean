module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roshan Maharana, Kabir Ramola, "Stress
   correlations in near-crystalline packings", arXiv:2312.09555 (v1),
   https://arxiv.org/abs/2312.09555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2312_09555.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linearized Force Balance, Lattice DFT, and Exact Green's Matrices (`arXiv:2312.09555v1`)

Linear-response theory on periodic Bravais lattices for Maharana and Ramola,
*"Stress correlations in near-crystalline packings"* (`arXiv:2312.09555v1`).

## Main declarations

- `harmonicForceVec_twoMul_eq`, `harmonicForceDeriv`, `hasFDerivAt_harmonicForceVec`:
  Exact Fréchet derivative of `(r, a) ↦ harmonicForceVec K a r` at `(Δ, 2 * a₀)` reproducing
  `bondStiffnessMatrix` and `bondSizeSensitivity` (Eqs. 210, 321).
- `sum_latticeChar_mul_star`, `latticeInvDFT_latticeDFT`, `latticeDFT_shift`,
  `latticeDFT_convolution`, `latticeDFT_mul`: Finite periodic `ZMod L` Bravais lattice DFT
  orthogonality, inversion, shift, and convolution identities via `AddChar.sum_apply_eq_ite`.
- `forceBalance_sizeDisorder_dft_eq`, `forceBalance_pointForce_dft_eq`,
  `lj_bilinear_dft_convolution`, `lj_linear_reduction`: Exact Fourier diagonalization of
  linearized force balance and Lennard-Jones bilinear reduction (Eqs. 309–425, 817–825).
- `virialStress_linearization`, `localStressChange_dft_eq`, `localPressureChange_dft_eq`,
  `dispGreenSize_eq_dispGreenForce_mulVec`, `stressGreenSize_eq_sum_stressGreenForce`:
  Linearized virial stress, local stress/pressure DFTs, and size-to-force Green's function
  bridge identities (Eqs. 447–498, 831–855).
- `dynMatrix_triangular_eq`, `dispGreenForce_triangular_eq`, `sizeSourceVec_triangular_eq`,
  `dynMatrix_fcc_eq`, `dispGreenForce_fcc_eq`, `sizeSourceVec_fcc_eq`,
  `errata_fcc_adjugate_det_sign`: Exact 2D triangular and 3D FCC Fourier dynamical matrices,
  inverses, size-source vectors, and Appendix A sign/factor errata.

## Source correspondence

Corresponds to Sections 5, 6.1–6.2, 7.1, and Appendix A.1 of
`stress_correlation.tex` (`arXiv:2312.09555v1`).
-/

public section

namespace Papers.arxiv_2312_09555

open Complex Matrix Real

/-! ### Exact Fréchet Linearization of the Harmonic Bond Force -/

/-- Under the `2 * K` force-constant convention, the reference crystalline harmonic bond force
equals `(K / a₀) * (1 - R₀ / (2 * a₀)) • u` along the unit bond vector `u = R₀⁻¹ • Δ`. -/
theorem harmonicForceVec_twoMul_eq {d : ℕ} {K a₀ R₀ : ℝ} {Δ : EuclideanSpace ℝ (Fin d)}
    (ha₀ : 0 < a₀) (hR₀ : 0 < R₀) (hΔ : ‖Δ‖ = R₀) (hlt : R₀ < 2 * a₀) :
    harmonicForceVec (2 * K) (2 * a₀) Δ =
      ((K / a₀) * (1 - R₀ / (2 * a₀))) • (R₀⁻¹ • Δ) := by
  have hΔ_ne : Δ ≠ 0 := norm_pos_iff.mp (hΔ ▸ hR₀)
  rw [harmonicForceVec_of_lt (hΔ ▸ hlt) hΔ_ne, hΔ, smul_smul]
  congr 1
  field_simp [ha₀.ne', hR₀.ne']

/-- Explicit continuous linear differential `(δr, δa) ↦ C *ᵥ δr + δa • Ca` of the harmonic
bond force with respect to relative displacement `δr` and interaction length change `δa`. -/
noncomputable def harmonicForceDeriv {d : ℕ} (K a₀ R₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦
        WithLp.toLp 2
          (bondStiffnessMatrix K a₀ R₀ u *ᵥ p.1.ofLp + p.2 • bondSizeSensitivity K a₀ R₀ u)
      map_add' := fun p q ↦ by ext μ; simp [Matrix.mulVec_add, add_smul]; abel
      map_smul' := fun c p ↦ by ext μ; simp [Matrix.mulVec_smul, smul_smul] }

/-- Definitional expansion of `harmonicForceDeriv`. -/
theorem harmonicForceDeriv_def {d : ℕ} (K a₀ R₀ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    harmonicForceDeriv K a₀ R₀ u =
      LinearMap.toContinuousLinearMap
        { toFun := fun p ↦
            WithLp.toLp 2
              (bondStiffnessMatrix K a₀ R₀ u *ᵥ p.1.ofLp +
                p.2 • bondSizeSensitivity K a₀ R₀ u)
          map_add' := fun p q ↦ by ext μ; simp [Matrix.mulVec_add, add_smul]; abel
          map_smul' := fun c p ↦ by ext μ; simp [Matrix.mulVec_smul, smul_smul] } := by
  rfl

/-- Pointwise evaluation of `harmonicForceDeriv` on `(δr, δa)`. -/
@[simp]
theorem harmonicForceDeriv_apply {d : ℕ} (K a₀ R₀ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (δr : EuclideanSpace ℝ (Fin d)) (δa : ℝ) :
    harmonicForceDeriv K a₀ R₀ u (δr, δa) =
      WithLp.toLp 2
        (bondStiffnessMatrix K a₀ R₀ u *ᵥ δr.ofLp + δa • bondSizeSensitivity K a₀ R₀ u) := by
  rw [harmonicForceDeriv_def]
  rfl

/-- Exact joint Fréchet derivative of `(r, a) ↦ harmonicForceVec K a r` at `(Δ, 2 * a₀)`
for an overlapping bond `0 < ‖Δ‖ = R₀ < 2 * a₀`. -/
theorem hasFDerivAt_harmonicForceVec {d : ℕ} {K a₀ R₀ : ℝ} {Δ : EuclideanSpace ℝ (Fin d)}
    (ha₀ : 0 < a₀) (hR₀ : 0 < R₀) (hΔ : ‖Δ‖ = R₀) (hlt : R₀ < 2 * a₀) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ harmonicForceVec K p.2 p.1)
      (harmonicForceDeriv K a₀ R₀ (R₀⁻¹ • Δ)) (Δ, 2 * a₀) := by
  have hΔ_ne : Δ ≠ 0 := norm_pos_iff.mp (hΔ ▸ hR₀)
  have ha2_ne : (2 * a₀) ≠ 0 := by linarith
  let U : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | ‖p.1‖ < p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}
  have h_open : IsOpen U :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_snd).inter
      ((isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd))
  have h_mem : (Δ, 2 * a₀) ∈ U := ⟨hΔ ▸ hlt, hΔ_ne, ha2_ne⟩
  have hev : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ harmonicForceVec K p.2 p.1) =ᶠ[
      nhds (Δ, 2 * a₀)]
      fun p ↦ (K * (p.2 * √(‖p.1‖ ^ 2))⁻¹ - K * (p.2 * p.2)⁻¹) • p.1 := by
    filter_upwards [h_open.mem_nhds h_mem] with p hp
    have hp_norm_ne : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.mpr hp.2.1
    rw [harmonicForceVec_of_lt hp.1 hp.2.1, Real.sqrt_sq (norm_nonneg p.1)]
    congr 1; field_simp [hp.2.2, hp_norm_ne]
  have hf : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ) (Δ, 2 * a₀) := hasFDerivAt_fst
  have hs : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ) (Δ, 2 * a₀) := hasFDerivAt_snd
  have h_norm := (hf.norm_sq).sqrt (pow_ne_zero 2 (hΔ ▸ hR₀.ne'))
  have h_prod_ne : (2 * a₀) * √(‖Δ‖ ^ 2) ≠ 0 := by
    rw [hΔ, Real.sqrt_sq hR₀.le]; exact mul_ne_zero ha2_ne hR₀.ne'
  have h_t1 := ((hasDerivAt_inv h_prod_ne).comp_hasFDerivAt (Δ, 2 * a₀)
    (hs.mul h_norm)).const_mul K
  have h_t2 := ((hasDerivAt_inv (mul_ne_zero ha2_ne ha2_ne)).comp_hasFDerivAt (Δ, 2 * a₀)
    (hs.mul hs)).const_mul K
  refine (((h_t1.sub h_t2).smul hf).congr_of_eventuallyEq hev).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨δr, δa⟩ ↦ ?_
  ext μ
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Pi.sub_apply, Function.comp_apply, Pi.mul_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    harmonicForceDeriv_apply, bondStiffnessMatrix_apply, bondSizeSensitivity_apply,
    PiLp.add_apply, PiLp.smul_apply, Matrix.mulVec, dotProduct,
    Pi.add_apply, Pi.smul_apply, sub_mul]
  have hsqrt : √(‖Δ‖ ^ 2) = R₀ := by rw [hΔ, Real.sqrt_sq hR₀.le]
  have h_inner : inner ℝ Δ δr = ∑ x : Fin d, Δ.ofLp x * δr.ofLp x := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun ν _ ↦ mul_comm _ _
  have h_rhs :
      (∑ x : Fin d,
        K / (2 * a₀ * R₀) *
          ((if μ = x then 1 - R₀ / (2 * a₀) else 0) - R₀⁻¹ * Δ.ofLp μ * (R₀⁻¹ * Δ.ofLp x)) *
          δr.ofLp x) =
        K / (2 * a₀ * R₀) * (1 - R₀ / (2 * a₀)) * δr.ofLp μ -
          (K / (2 * a₀ * R₀) * (R₀⁻¹ * Δ.ofLp μ) * R₀⁻¹) *
            ∑ x : Fin d, Δ.ofLp x * δr.ofLp x := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single μ]
      · simp; ring
      · intro ν _ hν; simp [Ne.symm hν]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ μ))
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
  rw [hsqrt, h_inner, h_rhs]
  field_simp [ha₀.ne', hR₀.ne']; ring

/-- Joint Fréchet derivative of `(r, a) ↦ harmonicForceVec (2 * K) a r` under the `2 * K`
force-constant convention. -/
theorem hasFDerivAt_harmonicForceVec_twoMul {d : ℕ} {K a₀ R₀ : ℝ}
    {Δ : EuclideanSpace ℝ (Fin d)} (ha₀ : 0 < a₀) (hR₀ : 0 < R₀) (hΔ : ‖Δ‖ = R₀)
    (hlt : R₀ < 2 * a₀) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ harmonicForceVec (2 * K) p.2 p.1)
      (harmonicForceDeriv (2 * K) a₀ R₀ (R₀⁻¹ • Δ)) (Δ, 2 * a₀) :=
  hasFDerivAt_harmonicForceVec ha₀ hR₀ hΔ hlt

/-! ### Finite Periodic Lattice DFT API, Convolution, and Diagonalization -/

private noncomputable def latticeAddChar {d : ℕ} (L : ℕ) [NeZero L]
    (r : Fin d → ZMod L) : AddChar (Fin d → ZMod L) ℂ where
  toFun k := latticeChar L r k
  map_zero_eq_one' := latticeChar_zero_right L r
  map_add_eq_mul' k₁ k₂ := by
    simp only [latticeChar_def, Pi.add_apply, mul_add, AddChar.map_add_eq_mul,
      Finset.prod_mul_distrib]

private lemma latticeAddChar_apply {d : ℕ} (L : ℕ) [NeZero L] (r k : Fin d → ZMod L) :
    latticeAddChar L r k = latticeChar L r k := rfl

private lemma latticeAddChar_bijective {d : ℕ} (L : ℕ) [NeZero L] :
    Function.Bijective (latticeAddChar (d := d) L) := by
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, AddChar.card_eq.symm⟩
  intro r₁ r₂ h
  ext μ
  let eμ : Fin d → ZMod L := Pi.single μ (1 : ZMod L)
  have h1 := DFunLike.congr_fun h eμ
  simp only [latticeAddChar_apply, latticeChar_def] at h1
  have hprod : ∀ r : Fin d → ZMod L,
      (∏ ν : Fin d, ZMod.stdAddChar (r ν * eμ ν)) = ZMod.stdAddChar (r μ) := fun r ↦ by
    rw [Finset.prod_eq_single μ]
    · simp [eμ]
    · intro ν _ hν; simp [eμ, Pi.single_eq_of_ne hν]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ μ))
  rw [hprod r₁, hprod r₂] at h1
  exact ZMod.injective_stdAddChar h1

/-- Symmetry `latticeChar L r k = latticeChar L k r`. -/
theorem latticeChar_comm {d : ℕ} (L : ℕ) [NeZero L] (r k : Fin d → ZMod L) :
    latticeChar L r k = latticeChar L k r := by
  simp only [latticeChar_def]
  exact Finset.prod_congr rfl fun μ _ ↦ by rw [mul_comm]

/-- Additivity of `latticeChar` in the spatial argument. -/
theorem latticeChar_add_left {d : ℕ} (L : ℕ) [NeZero L] (r₁ r₂ k : Fin d → ZMod L) :
    latticeChar L (r₁ + r₂) k = latticeChar L r₁ k * latticeChar L r₂ k := by
  simp only [latticeChar_def, Pi.add_apply, add_mul, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]

/-- Additivity of `latticeChar` in the wavevector argument. -/
theorem latticeChar_add_right {d : ℕ} (L : ℕ) [NeZero L] (r k₁ k₂ : Fin d → ZMod L) :
    latticeChar L r (k₁ + k₂) = latticeChar L r k₁ * latticeChar L r k₂ := by
  rw [latticeChar_comm, latticeChar_add_left, latticeChar_comm L k₁ r, latticeChar_comm L k₂ r]

/-- Complex conjugation negates the exponent of `latticeChar`. -/
theorem star_latticeChar {d : ℕ} (L : ℕ) [NeZero L] (r k : Fin d → ZMod L) :
    star (latticeChar L r k) = latticeChar L (-r) k := by
  have hneg : ∀ x : ZMod L, star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := fun x ↦ by
    have hnorm : ‖ZMod.stdAddChar x‖ = 1 := by
      rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
    rw [Complex.star_def, ← Complex.inv_eq_conj hnorm, ← AddChar.map_neg_eq_inv]
  simp only [latticeChar_def, star_prod, Pi.neg_apply, neg_mul]
  exact Finset.prod_congr rfl fun μ _ ↦ hneg (r μ * k μ)

/-- Conjugating `latticeChar` also negates its wavevector argument. -/
theorem star_latticeChar_eq_neg_right {d : ℕ} (L : ℕ) [NeZero L] (r k : Fin d → ZMod L) :
    star (latticeChar L r k) = latticeChar L r (-k) := by
  rw [star_latticeChar, latticeChar_comm, latticeChar_comm L r (-k)]
  simp only [latticeChar_def, Pi.neg_apply, neg_mul, mul_neg]

/-- Multiplicative property of `latticeChar` under spatial subtraction. -/
theorem latticeChar_sub_left {d : ℕ} (L : ℕ) [NeZero L] (r₁ r₂ k : Fin d → ZMod L) :
    latticeChar L (r₁ - r₂) k = latticeChar L r₁ k * star (latticeChar L r₂ k) := by
  rw [sub_eq_add_neg, latticeChar_add_left, star_latticeChar]

/-- Sum of `latticeChar L r k` over all wavevectors `k`, proved via
`AddChar.sum_apply_eq_ite`. -/
theorem sum_latticeChar_eq_ite {d : ℕ} (L : ℕ) [NeZero L] (r : Fin d → ZMod L) :
    ∑ k : Fin d → ZMod L, latticeChar L r k =
      if r = 0 then ((L ^ d : ℕ) : ℂ) else 0 := by
  classical
  have hcard : Fintype.card (Fin d → ZMod L) = L ^ d := by simp [ZMod.card, Fintype.card_fin]
  have hsum :
      (∑ k : Fin d → ZMod L, latticeChar L r k) =
        ∑ ψ : AddChar (Fin d → ZMod L) ℂ, ψ r :=
    Fintype.sum_bijective (latticeAddChar (d := d) L) (latticeAddChar_bijective L) _ _
      fun k ↦ by rw [latticeAddChar_apply, latticeChar_comm]
  rw [hsum, AddChar.sum_apply_eq_ite, hcard]

/-- Sum of `latticeChar L r k` over all lattice sites `r`. -/
theorem sum_latticeChar_left_eq_ite {d : ℕ} (L : ℕ) [NeZero L] (k : Fin d → ZMod L) :
    ∑ r : Fin d → ZMod L, latticeChar L r k =
      if k = 0 then ((L ^ d : ℕ) : ℂ) else 0 := by
  classical
  simpa only [latticeChar_comm] using sum_latticeChar_eq_ite L k

/-- Character orthogonality over wavevectors on `Fin d → ZMod L`. -/
theorem sum_latticeChar_mul_star {d : ℕ} (L : ℕ) [NeZero L] (r r' : Fin d → ZMod L) :
    ∑ k : Fin d → ZMod L, latticeChar L r k * star (latticeChar L r' k) =
      if r = r' then ((L ^ d : ℕ) : ℂ) else 0 := by
  classical
  simp_rw [← latticeChar_sub_left, sum_latticeChar_eq_ite, sub_eq_zero]

/-- Dual character orthogonality over lattice sites on `Fin d → ZMod L`. -/
theorem sum_star_latticeChar_mul_latticeChar {d : ℕ} (L : ℕ) [NeZero L]
    (k k' : Fin d → ZMod L) :
    ∑ r : Fin d → ZMod L, star (latticeChar L r k) * latticeChar L r k' =
      if k = k' then ((L ^ d : ℕ) : ℂ) else 0 := by
  classical
  simp_rw [star_latticeChar_eq_neg_right, ← latticeChar_add_right,
    add_comm (-k) k', ← sub_eq_add_neg, sum_latticeChar_left_eq_ite, sub_eq_zero, eq_comm]

private lemma latticeCard_ne_zero {d : ℕ} (L : ℕ) [NeZero L] :
    ((L ^ d : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (pow_ne_zero d (NeZero.ne L))

/-- Exact inversion of the finite Bravais lattice discrete Fourier transform. -/
theorem latticeInvDFT_latticeDFT {d : ℕ} (L : ℕ) [NeZero L]
    (g : (Fin d → ZMod L) → ℂ) (r : Fin d → ZMod L) :
    latticeInvDFT L (latticeDFT L g) r = g r := by
  classical
  rw [latticeInvDFT_def]
  have hsum :
      (∑ k : Fin d → ZMod L, star (latticeChar L r k) * latticeDFT L g k) =
        ((L ^ d : ℕ) : ℂ) * g r := by
    simp_rw [latticeDFT_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hin : ∀ r' : Fin d → ZMod L,
        (∑ k : Fin d → ZMod L, star (latticeChar L r k) * (latticeChar L r' k * g r')) =
          if r' = r then ((L ^ d : ℕ) : ℂ) * g r else 0 := fun r' ↦ by
      have hmul :
          (∑ k : Fin d → ZMod L, star (latticeChar L r k) * (latticeChar L r' k * g r')) =
            (∑ k : Fin d → ZMod L, latticeChar L r' k * star (latticeChar L r k)) * g r' := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul, sum_latticeChar_mul_star]
      split_ifs with h <;> simp [h]
    simp_rw [hin]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (latticeCard_ne_zero (d := d) L), one_mul]

/-- Forward DFT of the inverse DFT recovers the original Fourier coefficients. -/
theorem latticeDFT_latticeInvDFT {d : ℕ} (L : ℕ) [NeZero L]
    (gHat : (Fin d → ZMod L) → ℂ) (k : Fin d → ZMod L) :
    latticeDFT L (latticeInvDFT L gHat) k = gHat k := by
  classical
  rw [latticeDFT_def]
  simp_rw [latticeInvDFT_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hin : ∀ k' : Fin d → ZMod L,
      (∑ r : Fin d → ZMod L,
        latticeChar L r k * (((L ^ d : ℕ) : ℂ)⁻¹ * (star (latticeChar L r k') * gHat k'))) =
        ((L ^ d : ℕ) : ℂ)⁻¹ * if k' = k then ((L ^ d : ℕ) : ℂ) * gHat k else 0 := fun k' ↦ by
    have hmul :
        (∑ r : Fin d → ZMod L,
          latticeChar L r k * (((L ^ d : ℕ) : ℂ)⁻¹ * (star (latticeChar L r k') * gHat k'))) =
          ((L ^ d : ℕ) : ℂ)⁻¹ *
            ((∑ r : Fin d → ZMod L,
              star (latticeChar L r k') * latticeChar L r k) * gHat k') := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hmul, sum_star_latticeChar_mul_latticeChar]
    split_ifs with h <;> simp [h]
  simp_rw [hin]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc, inv_mul_cancel₀ (latticeCard_ne_zero (d := d) L), one_mul]

/-- Linearity of `latticeDFT` under finite sums. -/
theorem latticeDFT_sum {d : ℕ} (L : ℕ) [NeZero L] {ι : Type*} (s : Finset ι)
    (f : ι → (Fin d → ZMod L) → ℂ) (k : Fin d → ZMod L) :
    latticeDFT L (fun r ↦ ∑ j ∈ s, f j r) k = ∑ j ∈ s, latticeDFT L (f j) k := by
  simp only [latticeDFT_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Linearity of `latticeDFT` under addition. -/
theorem latticeDFT_add {d : ℕ} (L : ℕ) [NeZero L]
    (f g : (Fin d → ZMod L) → ℂ) (k : Fin d → ZMod L) :
    latticeDFT L (fun r ↦ f r + g r) k = latticeDFT L f k + latticeDFT L g k := by
  simp only [latticeDFT_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `latticeDFT` under subtraction. -/
theorem latticeDFT_sub {d : ℕ} (L : ℕ) [NeZero L]
    (f g : (Fin d → ZMod L) → ℂ) (k : Fin d → ZMod L) :
    latticeDFT L (fun r ↦ f r - g r) k = latticeDFT L f k - latticeDFT L g k := by
  simp only [latticeDFT_def, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `latticeDFT` under left scalar multiplication. -/
theorem latticeDFT_const_mul {d : ℕ} (L : ℕ) [NeZero L] (c : ℂ)
    (g : (Fin d → ZMod L) → ℂ) (k : Fin d → ZMod L) :
    latticeDFT L (fun r ↦ c * g r) k = c * latticeDFT L g k := by
  simp only [latticeDFT_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Linearity of `latticeDFT` under right scalar multiplication. -/
theorem latticeDFT_mul_const {d : ℕ} (L : ℕ) [NeZero L]
    (g : (Fin d → ZMod L) → ℂ) (c : ℂ) (k : Fin d → ZMod L) :
    latticeDFT L (fun r ↦ g r * c) k = c * latticeDFT L g k := by
  simp only [latticeDFT_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Lattice shift property of the discrete Fourier transform. -/
theorem latticeDFT_shift {d : ℕ} (L : ℕ) [NeZero L] (g : (Fin d → ZMod L) → ℂ)
    (s k : Fin d → ZMod L) :
    latticeDFT L (fun r ↦ g (r + s)) k = star (latticeChar L s k) * latticeDFT L g k := by
  rw [latticeDFT_def, latticeDFT_def, Finset.mul_sum]
  refine Fintype.sum_bijective (fun r ↦ r + s) (AddGroup.addRight_bijective s) _ _ fun r ↦ ?_
  have hchar : latticeChar L r k = latticeChar L (r + s) k * star (latticeChar L s k) := by
    rw [← latticeChar_sub_left, add_sub_cancel_right]
  rw [hchar]
  ring

/-- Discrete Fourier transform of a bond difference `g (r + s) - g r`. -/
theorem latticeDFT_diff {d : ℕ} (L : ℕ) [NeZero L] (g : (Fin d → ZMod L) → ℂ)
    (s k : Fin d → ZMod L) :
    latticeDFT L (fun r ↦ g (r + s) - g r) k =
      (star (latticeChar L s k) - 1) * latticeDFT L g k := by
  rw [latticeDFT_sub, latticeDFT_shift]
  ring

/-- Discrete Fourier transform of a bond sum `g (r + s) + g r`. -/
theorem latticeDFT_add_shift {d : ℕ} (L : ℕ) [NeZero L] (g : (Fin d → ZMod L) → ℂ)
    (s k : Fin d → ZMod L) :
    latticeDFT L (fun r ↦ g (r + s) + g r) k =
      (star (latticeChar L s k) + 1) * latticeDFT L g k := by
  rw [latticeDFT_add, latticeDFT_shift]
  ring

/-- Convolution theorem for the inverse DFT of a pointwise Fourier product. -/
theorem latticeDFT_convolution {d : ℕ} (L : ℕ) [NeZero L] (f g : (Fin d → ZMod L) → ℂ)
    (r : Fin d → ZMod L) :
    latticeInvDFT L (fun k ↦ latticeDFT L f k * latticeDFT L g k) r =
      ∑ r' : Fin d → ZMod L, f (r - r') * g r' := by
  classical
  rw [latticeInvDFT_def]
  simp_rw [latticeDFT_def]
  have hsplit : ∀ k : Fin d → ZMod L,
      star (latticeChar L r k) *
        ((∑ r₁ : Fin d → ZMod L, latticeChar L r₁ k * f r₁) *
          (∑ r₂ : Fin d → ZMod L, latticeChar L r₂ k * g r₂)) =
        ∑ r₂ : Fin d → ZMod L, ∑ r₁ : Fin d → ZMod L,
          (latticeChar L (r₁ + r₂) k * star (latticeChar L r k)) * (f r₁ * g r₂) := fun k ↦ by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [latticeChar_add_left]; ring
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  have h2 : ∀ r₂ : Fin d → ZMod L,
      (∑ k : Fin d → ZMod L, ∑ r₁ : Fin d → ZMod L,
        (latticeChar L (r₁ + r₂) k * star (latticeChar L r k)) * (f r₁ * g r₂)) =
        ((L ^ d : ℕ) : ℂ) * (f (r - r₂) * g r₂) := fun r₂ ↦ by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_latticeChar_mul_star]
    rw [Finset.sum_eq_single (r - r₂)]
    · simp
    · intro r₁ _ hr₁; have hne : r₁ + r₂ ≠ r := fun h ↦ hr₁ (eq_sub_of_add_eq h); simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [h2, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ (latticeCard_ne_zero (d := d) L), one_mul]

/-- Discrete Fourier transform of a pointwise real-space product equals the normalized
convolution of the Fourier transforms. -/
theorem latticeDFT_mul {d : ℕ} (L : ℕ) [NeZero L] (f g : (Fin d → ZMod L) → ℂ)
    (k : Fin d → ZMod L) :
    latticeDFT L (fun r ↦ f r * g r) k =
      ((L ^ d : ℕ) : ℂ)⁻¹ *
        ∑ k' : Fin d → ZMod L, latticeDFT L f k' * latticeDFT L g (k - k') := by
  classical
  simp_rw [latticeDFT_def]
  have hsplit : ∀ k' : Fin d → ZMod L,
      (∑ r₁ : Fin d → ZMod L, latticeChar L r₁ k' * f r₁) *
        (∑ r₂ : Fin d → ZMod L, latticeChar L r₂ (k - k') * g r₂) =
        ∑ r₂ : Fin d → ZMod L, ∑ r₁ : Fin d → ZMod L,
          (latticeChar L r₁ k' * star (latticeChar L r₂ k')) *
            (latticeChar L r₂ k * (f r₁ * g r₂)) := fun k' ↦ by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [sub_eq_add_neg, latticeChar_add_right, ← star_latticeChar_eq_neg_right]; ring
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  have h2 : ∀ r₂ : Fin d → ZMod L,
      (∑ k' : Fin d → ZMod L, ∑ r₁ : Fin d → ZMod L,
        (latticeChar L r₁ k' * star (latticeChar L r₂ k')) *
          (latticeChar L r₂ k * (f r₁ * g r₂))) =
        ((L ^ d : ℕ) : ℂ) * (latticeChar L r₂ k * (f r₂ * g r₂)) := fun r₂ ↦ by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_latticeChar_mul_star]
    simp
  simp_rw [h2, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ (latticeCard_ne_zero (d := d) L), one_mul]

/-- Compatibility between continuous shift phases `latticeShiftPhase k_cont Δ` and
periodic lattice characters `star (latticeChar L s k)` on a Bravais lattice with
primitive basis `a` and reciprocal wavevector condition `⟪k_cont, a μ⟫ = 2π (k μ).val / L`. -/
theorem latticeShiftPhase_eq_star_latticeChar {d L : ℕ} [NeZero L]
    (a : Fin d → EuclideanSpace ℝ (Fin d)) (sZ : Fin d → ℤ)
    (k_cont : EuclideanSpace ℝ (Fin d)) (k : Fin d → ZMod L)
    (hk : ∀ μ : Fin d, inner ℝ k_cont (a μ) = 2 * Real.pi * ((k μ).val : ℝ) / L) :
    latticeShiftPhase k_cont (∑ μ : Fin d, (sZ μ : ℝ) • a μ) =
      star (latticeChar L (fun μ ↦ (sZ μ : ZMod L)) k) := by
  rw [latticeShiftPhase_def, star_latticeChar, latticeChar_def]
  have h_inner :
      inner ℝ k_cont (∑ μ : Fin d, (sZ μ : ℝ) • a μ) =
        ∑ μ : Fin d, 2 * Real.pi * (sZ μ : ℝ) * ((k μ).val : ℝ) / L := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [real_inner_smul_right, hk μ]; ring
  rw [h_inner, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  have hcast : (-(sZ μ : ZMod L) * k μ) = (((-(sZ μ) * ((k μ).val : ℤ) : ℤ) : ZMod L)) := by
    push_cast; simp
  rw [Pi.neg_apply, hcast, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

/-- Lattice shift property for real-valued fields cast to `ℂ`. -/
theorem latticeDFT_shift_ofReal {d : ℕ} (L : ℕ) [NeZero L] (g : (Fin d → ZMod L) → ℝ)
    (s k : Fin d → ZMod L) :
    latticeDFT L (fun r ↦ (g (r + s) : ℂ)) k =
      star (latticeChar L s k) * latticeDFT L (fun r ↦ (g r : ℂ)) k :=
  latticeDFT_shift L (fun r ↦ (g r : ℂ)) s k

private lemma latticeDFT_shift_vec {d L M : ℕ} [NeZero L]
    (v : (Fin d → ZMod L) → Fin M → ℝ) (s k : Fin d → ZMod L) (ν : Fin M) :
    latticeDFT L (fun r ↦ (v (r + s) ν : ℂ)) k =
      star (latticeChar L s k) * latticeDFT L (fun r ↦ (v r ν : ℂ)) k :=
  latticeDFT_shift L (fun r ↦ (v r ν : ℂ)) s k

/-- Exact Fourier-space diagonalization of linearized force balance with particle-size
disorder: `-A(k) *ᵥ δr̃(k) = -D(k) * δã(k)` cancels minus signs to
`A(k) *ᵥ δr̃(k) = δã(k) • D(k)` (reconciling Eqs. 329, 339, 372, and 381). -/
theorem forceBalance_sizeDisorder_dft_eq {d L M : ℕ} [NeZero L]
    (Δ : Fin M → EuclideanSpace ℝ (Fin d)) (s : Fin M → Fin d → ZMod L)
    (C : Fin M → Matrix (Fin d) (Fin d) ℝ) (Ca : Fin M → Fin d → ℝ)
    (dr : (Fin d → ZMod L) → Fin d → ℝ) (da : (Fin d → ZMod L) → ℝ)
    (k_cont : EuclideanSpace ℝ (Fin d)) (k : Fin d → ZMod L)
    (hk : ∀ j : Fin M, latticeShiftPhase k_cont (Δ j) = star (latticeChar L (s j) k))
    (hbal : ∀ (r : Fin d → ZMod L) (μ : Fin d),
      ∑ j : Fin M,
        ((∑ ν : Fin d, C j μ ν * (dr (r + s j) ν - dr r ν)) +
          Ca j μ * (da (r + s j) + da r)) = 0) :
    dynMatrix Δ C k_cont *ᵥ (fun ν ↦ latticeDFT L (fun r ↦ (dr r ν : ℂ)) k) =
      latticeDFT L (fun r ↦ (da r : ℂ)) k • sizeSourceVec Δ Ca k_cont := by
  ext μ
  set drHat : Fin d → ℂ := fun ν ↦ latticeDFT L (fun r ↦ (dr r ν : ℂ)) k
  set daHat : ℂ := latticeDFT L (fun r ↦ (da r : ℂ)) k
  have hdft_zero :
      latticeDFT L (fun r ↦ ∑ j : Fin M,
        ((∑ ν : Fin d, (C j μ ν : ℂ) * ((dr (r + s j) ν : ℂ) - (dr r ν : ℂ))) +
          (Ca j μ : ℂ) * ((da (r + s j) : ℂ) + (da r : ℂ)))) k = 0 := by
    rw [latticeDFT_def]
    exact Finset.sum_eq_zero fun r _ ↦ mul_eq_zero_of_right _ (by exact_mod_cast hbal r μ)
  simp only [latticeDFT_sum, latticeDFT_add, latticeDFT_const_mul, latticeDFT_sub,
    latticeDFT_shift_ofReal, latticeDFT_shift_vec] at hdft_zero
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, dynMatrix_apply,
    sizeSourceVec_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrew :
      (∑ j : Fin M, ((∑ ν : Fin d, (C j μ ν : ℂ) *
            (star (latticeChar L (s j) k) * drHat ν - drHat ν)) +
          (Ca j μ : ℂ) * (star (latticeChar L (s j) k) * daHat + daHat))) =
        -(∑ j : Fin M, ∑ ν : Fin d,
            (1 - latticeShiftPhase k_cont (Δ j)) * (C j μ ν : ℂ) * drHat ν) +
          ∑ j : Fin M, daHat * ((1 + latticeShiftPhase k_cont (Δ j)) * (Ca j μ : ℂ)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hk j]
    refine congrArg₂ (· + ·) ?_ (by ring)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring
  rw [hrew] at hdft_zero
  exact neg_add_eq_zero.mp hdft_zero

/-- Under invertibility of `dynMatrix Δ C k_cont`, Fourier force balance yields
`δr̃(k) = δã(k) • dispGreenSize Δ C Ca k_cont` (with `+A⁻¹ D`). -/
theorem drHat_eq_dispGreenSize_of_forceBalance {d L M : ℕ} [NeZero L]
    (Δ : Fin M → EuclideanSpace ℝ (Fin d)) (s : Fin M → Fin d → ZMod L)
    (C : Fin M → Matrix (Fin d) (Fin d) ℝ) (Ca : Fin M → Fin d → ℝ)
    (dr : (Fin d → ZMod L) → Fin d → ℝ) (da : (Fin d → ZMod L) → ℝ)
    (k_cont : EuclideanSpace ℝ (Fin d)) (k : Fin d → ZMod L)
    (hk : ∀ j : Fin M, latticeShiftPhase k_cont (Δ j) = star (latticeChar L (s j) k))
    (hdet : IsUnit (dynMatrix Δ C k_cont).det)
    (hbal : ∀ (r : Fin d → ZMod L) (μ : Fin d),
      ∑ j : Fin M,
        ((∑ ν : Fin d, C j μ ν * (dr (r + s j) ν - dr r ν)) +
          Ca j μ * (da (r + s j) + da r)) = 0) :
    (fun ν ↦ latticeDFT L (fun r ↦ (dr r ν : ℂ)) k) =
      latticeDFT L (fun r ↦ (da r : ℂ)) k • dispGreenSize Δ C Ca k_cont := by
  have heq := forceBalance_sizeDisorder_dft_eq Δ s C Ca dr da k_cont k hk hbal
  have hinv := congrArg ((dynMatrix Δ C k_cont)⁻¹ *ᵥ ·) heq
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_smul, ← dispGreenForce_def, ← dispGreenSize_def] at hinv
  exact hinv

/-- Exact Fourier-space diagonalization of linearized force balance with external quenched
forces `fa`: `A(k) *ᵥ δr̃(k) = + f̃_a(k)` (consistent with Eq. 817 and Eq. 836, vs `-A⁻¹` in
Eq. 824). -/
theorem forceBalance_pointForce_dft_eq {d L M : ℕ} [NeZero L]
    (Δ : Fin M → EuclideanSpace ℝ (Fin d)) (s : Fin M → Fin d → ZMod L)
    (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (dr : (Fin d → ZMod L) → Fin d → ℝ) (fa : (Fin d → ZMod L) → Fin d → ℝ)
    (k_cont : EuclideanSpace ℝ (Fin d)) (k : Fin d → ZMod L)
    (hk : ∀ j : Fin M, latticeShiftPhase k_cont (Δ j) = star (latticeChar L (s j) k))
    (hbal : ∀ (r : Fin d → ZMod L) (μ : Fin d),
      ∑ j : Fin M, ∑ ν : Fin d, C j μ ν * (dr (r + s j) ν - dr r ν) = -fa r μ) :
    dynMatrix Δ C k_cont *ᵥ (fun ν ↦ latticeDFT L (fun r ↦ (dr r ν : ℂ)) k) =
      fun μ ↦ latticeDFT L (fun r ↦ (fa r μ : ℂ)) k := by
  ext μ
  set drHat : Fin d → ℂ := fun ν ↦ latticeDFT L (fun r ↦ (dr r ν : ℂ)) k
  have hdft_eq :
      latticeDFT L (fun r ↦ ∑ j : Fin M, ∑ ν : Fin d,
        (C j μ ν : ℂ) * ((dr (r + s j) ν : ℂ) - (dr r ν : ℂ))) k =
        latticeDFT L (fun r ↦ -(fa r μ : ℂ)) k := by
    congr 1; ext r; exact_mod_cast hbal r μ
  simp only [latticeDFT_sum, latticeDFT_const_mul, latticeDFT_sub,
    latticeDFT_shift_vec] at hdft_eq
  have hneg : latticeDFT L (fun r ↦ -(fa r μ : ℂ)) k =
      -latticeDFT L (fun r ↦ (fa r μ : ℂ)) k := by
    simpa using latticeDFT_const_mul L (-1) (fun r ↦ (fa r μ : ℂ)) k
  rw [hneg] at hdft_eq
  simp only [Matrix.mulVec, dotProduct, dynMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hrew :
      (∑ j : Fin M, ∑ ν : Fin d, (C j μ ν : ℂ) *
        (star (latticeChar L (s j) k) * drHat ν - drHat ν)) =
        -(∑ j : Fin M, ∑ ν : Fin d,
          (1 - latticeShiftPhase k_cont (Δ j)) * (C j μ ν : ℂ) * drHat ν) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [hk j]; ring
  rw [hrew] at hdft_eq
  exact neg_inj.mp hdft_eq

/-- Under invertibility of `dynMatrix Δ C k_cont`, point-force Fourier balance yields
`δr̃(k) = +dispGreenForce Δ C k_cont *ᵥ f̃_a(k)`. -/
theorem drHat_eq_dispGreenForce_of_forceBalance {d L M : ℕ} [NeZero L]
    (Δ : Fin M → EuclideanSpace ℝ (Fin d)) (s : Fin M → Fin d → ZMod L)
    (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (dr : (Fin d → ZMod L) → Fin d → ℝ) (fa : (Fin d → ZMod L) → Fin d → ℝ)
    (k_cont : EuclideanSpace ℝ (Fin d)) (k : Fin d → ZMod L)
    (hk : ∀ j : Fin M, latticeShiftPhase k_cont (Δ j) = star (latticeChar L (s j) k))
    (hdet : IsUnit (dynMatrix Δ C k_cont).det)
    (hbal : ∀ (r : Fin d → ZMod L) (μ : Fin d),
      ∑ j : Fin M, ∑ ν : Fin d, C j μ ν * (dr (r + s j) ν - dr r ν) = -fa r μ) :
    (fun ν ↦ latticeDFT L (fun r ↦ (dr r ν : ℂ)) k) =
      dispGreenForce Δ C k_cont *ᵥ fun μ ↦ latticeDFT L (fun r ↦ (fa r μ : ℂ)) k := by
  have heq := forceBalance_pointForce_dft_eq Δ s C dr fa k_cont k hk hbal
  have hinv := congrArg ((dynMatrix Δ C k_cont)⁻¹ *ᵥ ·) heq
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    ← dispGreenForce_def] at hinv
  exact hinv

/-- Bidisperse Lennard-Jones Fourier force source `B^μ(k)` as linear plus bilinear
convolution terms (assuming balanced neighbor sensitivity `∑ j, Ca j μ = 0`). -/
theorem lj_bilinear_dft_convolution {d L M : ℕ} [NeZero L]
    (Δ : Fin M → EuclideanSpace ℝ (Fin d)) (s : Fin M → Fin d → ZMod L)
    (Ca : Fin M → Fin d → ℝ) (t : (Fin d → ZMod L) → ℝ)
    (lamSS lamSL lamLL η : ℝ)
    (kPhys : (Fin d → ZMod L) → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j k', latticeShiftPhase (kPhys k') (Δ j) = star (latticeChar L (s j) k'))
    (k : Fin d → ZMod L) (μ : Fin d) (hCa_bal : ∑ j : Fin M, Ca j μ = 0) :
    -latticeDFT L (fun r ↦ ∑ j : Fin M,
      ((Ca j μ * (η * ((t r + t (r + s j)) * (lamSL - lamSS) +
        t r * t (r + s j) * (lamLL + lamSS - 2 * lamSL))) : ℝ) : ℂ)) k =
      (η : ℂ) * (((lamSS - lamSL : ℝ) : ℂ) * sizeSourceVec Δ Ca (kPhys k) μ *
          latticeDFT L (fun r ↦ (t r : ℂ)) k -
        (((lamLL + lamSS - 2 * lamSL : ℝ) : ℂ) / ((L ^ d : ℕ) : ℂ)) *
          ∑ k' : Fin d → ZMod L,
            latticeDFT L (fun r ↦ (t r : ℂ)) k' *
              latticeDFT L (fun r ↦ (t r : ℂ)) (k - k') *
              sizeSourceVec Δ Ca (kPhys (k - k')) μ) := by
  set tHat : (Fin d → ZMod L) → ℂ := fun q ↦ latticeDFT L (fun r ↦ (t r : ℂ)) q
  have hCaC : (∑ j : Fin M, (Ca j μ : ℂ)) = 0 := by exact_mod_cast hCa_bal
  have h_rew :
      (fun r ↦ ∑ j : Fin M,
        ((Ca j μ * (η * ((t r + t (r + s j)) * (lamSL - lamSS) +
          t r * t (r + s j) * (lamLL + lamSS - 2 * lamSL))) : ℝ) : ℂ)) =
        fun r ↦ ∑ j : Fin M,
          ((Ca j μ : ℂ) * (η : ℂ) * ((lamSL - lamSS : ℝ) : ℂ) *
              ((t (r + s j) : ℂ) + (t r : ℂ)) +
            (Ca j μ : ℂ) * (η : ℂ) * ((lamLL + lamSS - 2 * lamSL : ℝ) : ℂ) *
              ((t r : ℂ) * (t (r + s j) : ℂ))) := by
    ext r; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_add]; ring
  rw [h_rew]
  simp only [latticeDFT_sum, latticeDFT_add, latticeDFT_const_mul, latticeDFT_mul,
    latticeDFT_shift_ofReal]
  have h_lin :
      (∑ j : Fin M, (Ca j μ : ℂ) * (η : ℂ) * ((lamSL - lamSS : ℝ) : ℂ) *
        (star (latticeChar L (s j) k) * tHat k + tHat k)) =
        (η : ℂ) * ((lamSL - lamSS : ℝ) : ℂ) * sizeSourceVec Δ Ca (kPhys k) μ * tHat k := by
    rw [sizeSourceVec_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hk j k]; ring
  have h_bilin :
      (∑ j : Fin M, (Ca j μ : ℂ) * (η : ℂ) * ((lamLL + lamSS - 2 * lamSL : ℝ) : ℂ) *
        (((L ^ d : ℕ) : ℂ)⁻¹ * ∑ k' : Fin d → ZMod L,
          tHat k' * (star (latticeChar L (s j) (k - k')) * tHat (k - k')))) =
        (η : ℂ) * (((lamLL + lamSS - 2 * lamSL : ℝ) : ℂ) / ((L ^ d : ℕ) : ℂ)) *
          ∑ k' : Fin d → ZMod L, tHat k' * tHat (k - k') *
            sizeSourceVec Δ Ca (kPhys (k - k')) μ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [sizeSourceVec_apply]
    have hD :
        (∑ j : Fin M, (1 + latticeShiftPhase (kPhys (k - k')) (Δ j)) * (Ca j μ : ℂ)) =
          ∑ j : Fin M, (Ca j μ : ℂ) * star (latticeChar L (s j) (k - k')) := by
      simp_rw [add_mul, one_mul, Finset.sum_add_distrib, hCaC, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hk j (k - k'), mul_comm]
    rw [hD, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_add_distrib, h_lin, h_bilin]
  simp only [Complex.ofReal_sub]; ring

/-- When `lamSL = (lamSS + lamLL) / 2`, the nonlinear convolution term vanishes identically
and the Lennard-Jones bidisperse source reduces to linear disorder. -/
theorem lj_linear_reduction {d L M : ℕ} [NeZero L]
    (Δ : Fin M → EuclideanSpace ℝ (Fin d)) (s : Fin M → Fin d → ZMod L)
    (Ca : Fin M → Fin d → ℝ) (t : (Fin d → ZMod L) → ℝ)
    (lamSS lamSL lamLL η : ℝ) (hmid : lamSL = (lamSS + lamLL) / 2)
    (k_cont : EuclideanSpace ℝ (Fin d)) (k : Fin d → ZMod L)
    (hk : ∀ j : Fin M, latticeShiftPhase k_cont (Δ j) = star (latticeChar L (s j) k))
    (μ : Fin d) :
    -latticeDFT L (fun r ↦ ∑ j : Fin M,
      ((Ca j μ * (η * ((t r + t (r + s j)) * (lamSL - lamSS) +
        t r * t (r + s j) * (lamLL + lamSS - 2 * lamSL))) : ℝ) : ℂ)) k =
      -(η * (lamSL - lamSS) : ℂ) * sizeSourceVec Δ Ca k_cont μ *
        latticeDFT L (fun r ↦ (t r : ℂ)) k := by
  have hzero : lamLL + lamSS - 2 * lamSL = 0 := by linarith
  have h_rew :
      (fun r ↦ ∑ j : Fin M,
        ((Ca j μ * (η * ((t r + t (r + s j)) * (lamSL - lamSS) +
          t r * t (r + s j) * (lamLL + lamSS - 2 * lamSL))) : ℝ) : ℂ)) =
        fun r ↦ ∑ j : Fin M,
          ((Ca j μ : ℂ) * (η : ℂ) * ((lamSL - lamSS : ℝ) : ℂ) *
            ((t (r + s j) : ℂ) + (t r : ℂ))) := by
    ext r; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hzero, mul_zero, add_zero, Complex.ofReal_mul, Complex.ofReal_add]; ring
  rw [h_rew]
  simp only [latticeDFT_sum, latticeDFT_const_mul, latticeDFT_add, latticeDFT_shift_ofReal,
    sizeSourceVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hk j]; simp only [Complex.ofReal_sub]; ring

/-! ### Linearized Virial Stress, Local Stress DFT, and Bridge Identities -/

/-- Exact decomposition of the global virial stress perturbation `Σ - Σ^{(0)}` into the
first-order sum of `localStressChange` (with `1 / (2V)` convention) plus the quadratic
displacement-force remainder. -/
theorem virialStress_linearization {d N M : ℕ} (V : ℝ)
    (Δ : Fin M → EuclideanSpace ℝ (Fin d)) (f0 : Fin M → Fin d → ℝ)
    (C : Fin M → Matrix (Fin d) (Fin d) ℝ) (Ca : Fin M → Fin d → ℝ)
    (dr : Fin N → Fin M → Fin d → ℝ) (da : Fin N → Fin M → ℝ) (α β : Fin d) :
    virialStress V (fun i j μ ↦ Δ j μ + dr i j μ)
        (fun i j μ ↦ f0 j μ + (∑ ν : Fin d, C j μ ν * dr i j ν) + Ca j μ * da i j) α β -
      virialStress (N := N) V (fun _ j μ ↦ Δ j μ) (fun _ j μ ↦ f0 j μ) α β =
      (2 * V)⁻¹ * (∑ i : Fin N, localStressChange Δ f0 C Ca (dr i) (da i) α β) +
        (2 * V)⁻¹ * ∑ i : Fin N, ∑ j : Fin M,
          dr i j α * ((∑ ν : Fin d, C j β ν * dr i j ν) + Ca j β * da i j) := by
  simp only [virialStress_apply, localStressChange_apply]
  rw [← mul_add, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Fourier transform of the linearized local stress change `δσ_{αβ}` equals
`stressGreenSize Δ f0 C Ca k α β * daHat` whenever `drHat = daHat • dispGreenSize`. -/
theorem localStressChange_dft_eq {d L M : ℕ} [NeZero L]
    (Δ : Fin M → EuclideanSpace ℝ (Fin d)) (s : Fin M → Fin d → ZMod L)
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) (dr : (Fin d → ZMod L) → Fin d → ℝ)
    (da : (Fin d → ZMod L) → ℝ)
    (k_cont : EuclideanSpace ℝ (Fin d)) (k : Fin d → ZMod L)
    (hk : ∀ j : Fin M, latticeShiftPhase k_cont (Δ j) = star (latticeChar L (s j) k))
    (hdr : (fun ν ↦ latticeDFT L (fun r ↦ (dr r ν : ℂ)) k) =
      latticeDFT L (fun r ↦ (da r : ℂ)) k • dispGreenSize Δ C Ca k_cont)
    (α β : Fin d) :
    latticeDFT L (fun r ↦
      (localStressChange Δ f0 C Ca
        (fun j ν ↦ dr (r + s j) ν - dr r ν)
        (fun j ↦ da (r + s j) + da r) α β : ℂ)) k =
      stressGreenSize Δ f0 C Ca k_cont α β * latticeDFT L (fun r ↦ (da r : ℂ)) k := by
  set daHat : ℂ := latticeDFT L (fun r ↦ (da r : ℂ)) k
  have h_rew :
      (fun r ↦ (localStressChange Δ f0 C Ca
        (fun j ν ↦ dr (r + s j) ν - dr r ν) (fun j ↦ da (r + s j) + da r) α β : ℂ)) =
        fun r ↦ ∑ j : Fin M,
          ((∑ ν : Fin d, ((Δ j α : ℂ) * (C j β ν : ℂ)) *
              ((dr (r + s j) ν : ℂ) - (dr r ν : ℂ))) +
            ((Δ j α : ℂ) * (Ca j β : ℂ)) * ((da (r + s j) : ℂ) + (da r : ℂ)) +
            (f0 j β : ℂ) * ((dr (r + s j) α : ℂ) - (dr r α : ℂ))) := by
    ext r
    simp only [localStressChange_apply, Complex.ofReal_sum, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_sub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    have hsum :
        (∑ ν : Fin d, (Δ j α : ℂ) * ((C j β ν : ℂ) * ((dr (r + s j) ν : ℂ) - (dr r ν : ℂ)))) =
          ∑ ν : Fin d, ((Δ j α : ℂ) * (C j β ν : ℂ)) *
            ((dr (r + s j) ν : ℂ) - (dr r ν : ℂ)) :=
      Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hsum]; ring
  rw [h_rew, stressGreenSize_apply, Finset.sum_mul]
  simp only [latticeDFT_sum, latticeDFT_add, latticeDFT_const_mul, latticeDFT_sub,
    latticeDFT_shift_ofReal, latticeDFT_shift_vec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdr_fun : ∀ ν : Fin d,
      latticeDFT L (fun r ↦ (dr r ν : ℂ)) k = daHat * dispGreenSize Δ C Ca k_cont ν :=
    fun ν ↦ by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hdr ν
  simp only [hdr_fun]
  rw [← hk j]
  have h_sum_eq :
      (∑ ν : Fin d, (Δ j α : ℂ) * (C j β ν : ℂ) *
        (latticeShiftPhase k_cont (Δ j) * (daHat * dispGreenSize Δ C Ca k_cont ν) -
          daHat * dispGreenSize Δ C Ca k_cont ν)) =
        (latticeShiftPhase k_cont (Δ j) - 1) *
          (∑ ν : Fin d, (Δ j α : ℂ) * (C j β ν : ℂ) * dispGreenSize Δ C Ca k_cont ν) *
          daHat := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring
  rw [h_sum_eq]; ring

/-- Fourier transform of the linearized local pressure change equals
`(d : ℂ)⁻¹ * (∑ α, stressGreenSize Δ f0 C Ca k α α) * daHat`. -/
theorem localPressureChange_dft_eq {d L M : ℕ} [NeZero L]
    (Δ : Fin M → EuclideanSpace ℝ (Fin d)) (s : Fin M → Fin d → ZMod L)
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) (dr : (Fin d → ZMod L) → Fin d → ℝ)
    (da : (Fin d → ZMod L) → ℝ)
    (k_cont : EuclideanSpace ℝ (Fin d)) (k : Fin d → ZMod L)
    (hk : ∀ j : Fin M, latticeShiftPhase k_cont (Δ j) = star (latticeChar L (s j) k))
    (hdr : (fun ν ↦ latticeDFT L (fun r ↦ (dr r ν : ℂ)) k) =
      latticeDFT L (fun r ↦ (da r : ℂ)) k • dispGreenSize Δ C Ca k_cont) :
    (d : ℂ)⁻¹ * ∑ α : Fin d, latticeDFT L (fun r ↦
      (localStressChange Δ f0 C Ca
        (fun j ν ↦ dr (r + s j) ν - dr r ν)
        (fun j ↦ da (r + s j) + da r) α α : ℂ)) k =
      (d : ℂ)⁻¹ * (∑ α : Fin d, stressGreenSize Δ f0 C Ca k_cont α α) *
        latticeDFT L (fun r ↦ (da r : ℂ)) k := by
  simp_rw [localStressChange_dft_eq Δ s f0 C Ca dr da k_cont k hk hdr]
  rw [← Finset.sum_mul]
  ring

/-- Fourier transform of the linearized local stress change due to pinned external forces `fa`
equals `∑ μ, stressGreenForce Δ f0 C k μ α β * faHat μ`. -/
theorem localStressChange_pointForce_dft_eq {d L M : ℕ} [NeZero L]
    (Δ : Fin M → EuclideanSpace ℝ (Fin d)) (s : Fin M → Fin d → ZMod L)
    (f0 : Fin M → Fin d → ℝ) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) (dr : (Fin d → ZMod L) → Fin d → ℝ)
    (fa : (Fin d → ZMod L) → Fin d → ℝ)
    (k_cont : EuclideanSpace ℝ (Fin d)) (k : Fin d → ZMod L)
    (hk : ∀ j : Fin M, latticeShiftPhase k_cont (Δ j) = star (latticeChar L (s j) k))
    (hdr : (fun ν ↦ latticeDFT L (fun r ↦ (dr r ν : ℂ)) k) =
      dispGreenForce Δ C k_cont *ᵥ fun μ ↦ latticeDFT L (fun r ↦ (fa r μ : ℂ)) k)
    (α β : Fin d) :
    latticeDFT L (fun r ↦
      (localStressChange Δ f0 C Ca
        (fun j ν ↦ dr (r + s j) ν - dr r ν) (fun _ ↦ 0) α β : ℂ)) k =
      ∑ μ : Fin d, stressGreenForce Δ f0 C k_cont μ α β *
        latticeDFT L (fun r ↦ (fa r μ : ℂ)) k := by
  set faHat : Fin d → ℂ := fun μ ↦ latticeDFT L (fun r ↦ (fa r μ : ℂ)) k
  have h_rew :
      (fun r ↦ (localStressChange Δ f0 C Ca
        (fun j ν ↦ dr (r + s j) ν - dr r ν) (fun _ ↦ 0) α β : ℂ)) =
        fun r ↦ ∑ j : Fin M,
          ((∑ ν : Fin d, ((Δ j α : ℂ) * (C j β ν : ℂ)) *
              ((dr (r + s j) ν : ℂ) - (dr r ν : ℂ))) +
            ((dr (r + s j) α : ℂ) - (dr r α : ℂ)) * (f0 j β : ℂ)) := by
    ext r
    simp only [localStressChange_apply, mul_zero, add_zero, Complex.ofReal_sum,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun ν _ ↦ by ring)
  rw [h_rew]
  have hdr_fun : ∀ ν : Fin d,
      latticeDFT L (fun r ↦ (dr r ν : ℂ)) k =
        ∑ μ : Fin d, dispGreenForce Δ C k_cont ν μ * faHat μ :=
    fun ν ↦ by simpa [Matrix.mulVec, dotProduct] using congrFun hdr ν
  simp only [latticeDFT_sum, latticeDFT_add, latticeDFT_const_mul, latticeDFT_mul_const,
    latticeDFT_sub, latticeDFT_shift_vec, hdr_fun, stressGreenForce_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hk j]
  have h1 : ∀ ν : Fin d,
      (Δ j α : ℂ) * (C j β ν : ℂ) *
        (latticeShiftPhase k_cont (Δ j) *
            (∑ μ : Fin d, dispGreenForce Δ C k_cont ν μ * faHat μ) -
          ∑ μ : Fin d, dispGreenForce Δ C k_cont ν μ * faHat μ) =
        ∑ μ : Fin d, (latticeShiftPhase k_cont (Δ j) - 1) *
          ((Δ j α : ℂ) * (C j β ν : ℂ) * dispGreenForce Δ C k_cont ν μ) * faHat μ := fun ν ↦ by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  have h2 :
      (f0 j β : ℂ) *
        (latticeShiftPhase k_cont (Δ j) *
            (∑ μ : Fin d, dispGreenForce Δ C k_cont α μ * faHat μ) -
          ∑ μ : Fin d, dispGreenForce Δ C k_cont α μ * faHat μ) =
        ∑ μ : Fin d, (latticeShiftPhase k_cont (Δ j) - 1) *
          ((f0 j β : ℂ) * dispGreenForce Δ C k_cont α μ) * faHat μ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  simp_rw [h1]
  rw [Finset.sum_comm, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]

/-- Exact bridge identity expressing the particle-size displacement Green's vector via the
point-force displacement Green's matrix and the size-source vector. -/
theorem dispGreenSize_eq_dispGreenForce_mulVec {d M : ℕ}
    (Δ : Fin M → EuclideanSpace ℝ (Fin d)) (C : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (Ca : Fin M → Fin d → ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    dispGreenSize Δ C Ca k = dispGreenForce Δ C k *ᵥ sizeSourceVec Δ Ca k :=
  dispGreenSize_def Δ C Ca k

/-- Exact bridge identity expressing `stressGreenSize` as the direct contact term plus the
contraction of `stressGreenForce` with `sizeSourceVec` (correcting Eq. 853, which omits the
direct `(1 + F_j) C_j^{βa} Δ_j^α` term). -/
theorem stressGreenSize_eq_sum_stressGreenForce {d M : ℕ}
    (Δ : Fin M → EuclideanSpace ℝ (Fin d)) (f0 : Fin M → Fin d → ℝ)
    (C : Fin M → Matrix (Fin d) (Fin d) ℝ) (Ca : Fin M → Fin d → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    stressGreenSize Δ f0 C Ca k α β =
      (∑ j : Fin M, (1 + latticeShiftPhase k (Δ j)) * (Ca j β : ℂ) * (Δ j α : ℂ)) +
        ∑ ν : Fin d, stressGreenForce Δ f0 C k ν α β * sizeSourceVec Δ Ca k ν := by
  have hdisp : ∀ ρ : Fin d,
      dispGreenSize Δ C Ca k ρ =
        ∑ ν : Fin d, dispGreenForce Δ C k ρ ν * sizeSourceVec Δ Ca k ν := fun ρ ↦ by
    rw [dispGreenSize_def, Matrix.mulVec, dotProduct]
  rw [stressGreenSize_apply]
  simp_rw [stressGreenForce_apply, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hdisp]
  have hterm1 :
      (latticeShiftPhase k (Δ j) - 1) *
          (∑ ρ : Fin d, (Δ j α : ℂ) * (C j β ρ : ℂ) *
            (∑ ν : Fin d, dispGreenForce Δ C k ρ ν * sizeSourceVec Δ Ca k ν)) =
        ∑ ν : Fin d, (latticeShiftPhase k (Δ j) - 1) *
          (∑ ρ : Fin d, (Δ j α : ℂ) * (C j β ρ : ℂ) * dispGreenForce Δ C k ρ ν) *
          sizeSourceVec Δ Ca k ν := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun ρ _ ↦ by ring
  have hterm2 :
      (latticeShiftPhase k (Δ j) - 1) *
          ((f0 j β : ℂ) * ∑ ν : Fin d, dispGreenForce Δ C k α ν * sizeSourceVec Δ Ca k ν) =
        ∑ ν : Fin d, (latticeShiftPhase k (Δ j) - 1) *
          ((f0 j β : ℂ) * dispGreenForce Δ C k α ν) * sizeSourceVec Δ Ca k ν := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring
  rw [mul_add, hterm1, hterm2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [mul_add, add_mul]

/-! ### Exact 2D Triangular and 3D FCC Lattice Matrices -/

/-- First diagonal cofactor polynomial `m₁` of the 2D triangular dynamical matrix. -/
noncomputable def triangularM1 (a₀ R₀ u v : ℝ) : ℝ :=
  -3 * (R₀ - a₀) + (R₀ - 2 * a₀) * Real.cos (2 * u) +
    (2 * R₀ - a₀) * Real.cos u * Real.cos v

/-- Definitional expansion of `triangularM1`. -/
theorem triangularM1_def (a₀ R₀ u v : ℝ) :
    triangularM1 a₀ R₀ u v =
      -3 * (R₀ - a₀) + (R₀ - 2 * a₀) * Real.cos (2 * u) +
        (2 * R₀ - a₀) * Real.cos u * Real.cos v := by rfl

/-- Second diagonal cofactor polynomial `m₂` of the 2D triangular dynamical matrix. -/
noncomputable def triangularM2 (a₀ R₀ u v : ℝ) : ℝ :=
  -3 * (R₀ - a₀) + R₀ * Real.cos (2 * u) +
    (2 * R₀ - 3 * a₀) * Real.cos u * Real.cos v

/-- Definitional expansion of `triangularM2`. -/
theorem triangularM2_def (a₀ R₀ u v : ℝ) :
    triangularM2 a₀ R₀ u v =
      -3 * (R₀ - a₀) + R₀ * Real.cos (2 * u) +
        (2 * R₀ - 3 * a₀) * Real.cos u * Real.cos v := by rfl

/-- Off-diagonal coupling polynomial `m₃` of the 2D triangular dynamical matrix. -/
noncomputable def triangularM3 (a₀ u v : ℝ) : ℝ :=
  Real.sqrt 3 * a₀ * Real.sin u * Real.sin v

/-- Definitional expansion of `triangularM3`. -/
theorem triangularM3_def (a₀ u v : ℝ) :
    triangularM3 a₀ u v = Real.sqrt 3 * a₀ * Real.sin u * Real.sin v := by rfl

private lemma exp_neg_I_real (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have h : -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I := by ring
  rw [h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma phase_pair_cos (θ : ℝ) (c : ℂ) :
    (1 - Complex.exp (-Complex.I * (θ : ℂ))) * c +
      (1 - Complex.exp (-Complex.I * ((-θ : ℝ) : ℂ))) * c =
      ((2 - 2 * Real.cos θ : ℝ) : ℂ) * c := by
  rw [← add_mul, exp_neg_I_real θ, exp_neg_I_real (-θ), Real.cos_neg, Real.sin_neg]
  simp only [Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

private lemma phase_pair_sin (θ : ℝ) (c : ℂ) :
    (1 + Complex.exp (-Complex.I * (θ : ℂ))) * c +
      (1 + Complex.exp (-Complex.I * ((-θ : ℝ) : ℂ))) * (-c) =
      (-2 * Complex.I * (Real.sin θ : ℂ)) * c := by
  rw [exp_neg_I_real θ, exp_neg_I_real (-θ), Real.cos_neg, Real.sin_neg]
  simp only [Complex.ofReal_neg]
  ring

private lemma bsm_tri_eq {d : ℕ} {K a₀ R₀ : ℝ} (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) (μ ν : Fin d) :
    bondStiffnessMatrix (2 * K) a₀ R₀ u μ ν =
      (K / (R₀ * a₀ ^ 2)) * ((if μ = ν then a₀ - R₀ / 2 else 0) - a₀ * (u μ * u ν)) := by
  rw [bondStiffnessMatrix_apply]
  split_ifs <;> field_simp [ha₀, hR₀]
  ring

private lemma bsm_fcc_eq {d : ℕ} {K a₀ R₀ : ℝ} (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) (μ ν : Fin d) :
    bondStiffnessMatrix (2 * K) a₀ R₀ u μ ν =
      (2 * K / (R₀ * a₀ ^ 2)) *
        ((if μ = ν then (2 * a₀ - R₀) / 4 else 0) - (a₀ / 2) * (u μ * u ν)) := by
  rw [bondStiffnessMatrix_apply]
  split_ifs <;> (field_simp [ha₀, hR₀]; ring)

private lemma bss_tri_eq {d : ℕ} {K a₀ R₀ : ℝ} (ha₀ : a₀ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) (μ : Fin d) :
    bondSizeSensitivity (2 * K) a₀ R₀ u μ =
      (K * (R₀ - a₀) / a₀ ^ 3) * (u μ / 2) := by
  rw [bondSizeSensitivity_apply]
  field_simp [ha₀]
  ring

private lemma bss_fcc_eq {d : ℕ} {K a₀ R₀ : ℝ} (ha₀ : a₀ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) (μ : Fin d) :
    bondSizeSensitivity (2 * K) a₀ R₀ u μ =
      (2 * K * (R₀ - a₀) / (Real.sqrt 2 * a₀ ^ 3)) * ((Real.sqrt 2 / 4) * u μ) := by
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  rw [bondSizeSensitivity_apply]
  field_simp [ha₀, hsqrt2_ne]

private lemma factor_sum3 (c1 c2 c3 P x1 x2 x3 : ℝ) :
    c1 * (P * x1) + c2 * (P * x2) + c3 * (P * x3) = P * (c1 * x1 + c2 * x2 + c3 * x3) := by
  ring

private lemma pull_neg_two_I_3 (s1 s2 s3 c1 c2 c3 : ℝ) :
    (-2 * Complex.I * (s1 : ℂ)) * (c1 : ℂ) + (-2 * Complex.I * (s2 : ℂ)) * (c2 : ℂ) +
        (-2 * Complex.I * (s3 : ℂ)) * (c3 : ℂ) =
      -Complex.I * ((2 * s1 * c1 + 2 * s2 * c2 + 2 * s3 * c3 : ℝ) : ℂ) := by
  push_cast; ring

private lemma pull_neg_two_I_6 (s1 s2 s3 s4 s5 s6 c1 c2 c3 c4 c5 c6 : ℝ) :
    (-2 * Complex.I * (s1 : ℂ)) * (c1 : ℂ) + (-2 * Complex.I * (s2 : ℂ)) * (c2 : ℂ) +
        (-2 * Complex.I * (s3 : ℂ)) * (c3 : ℂ) + (-2 * Complex.I * (s4 : ℂ)) * (c4 : ℂ) +
        (-2 * Complex.I * (s5 : ℂ)) * (c5 : ℂ) + (-2 * Complex.I * (s6 : ℂ)) * (c6 : ℂ) =
      -Complex.I * ((2 * s1 * c1 + 2 * s2 * c2 + 2 * s3 * c3 +
        2 * s4 * c4 + 2 * s5 * c5 + 2 * s6 * c6 : ℝ) : ℂ) := by
  push_cast; ring

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | 0 => h0 | 1 => h1

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2

private lemma triangular_inners (R₀ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    let u := k 0 * R₀ / 2
    let v := k 1 * Real.sqrt 3 * R₀ / 2
    inner ℝ k (triangularNeighbors R₀ 0) = 2 * u ∧
      inner ℝ k (triangularNeighbors R₀ 1) = u + v ∧
      inner ℝ k (triangularNeighbors R₀ 2) = v - u ∧
      inner ℝ k (triangularNeighbors R₀ 3) = -(2 * u) ∧
      inner ℝ k (triangularNeighbors R₀ 4) = -(u + v) ∧
      inner ℝ k (triangularNeighbors R₀ 5) = -(v - u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring)

private lemma triangular_opp (R₀ : ℝ) :
    triangularNeighbors R₀ 3 = -triangularNeighbors R₀ 0 ∧
      triangularNeighbors R₀ 4 = -triangularNeighbors R₀ 1 ∧
      triangularNeighbors R₀ 5 = -triangularNeighbors R₀ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)

private lemma triangular_inv_mul {R₀ : ℝ} (hR₀ : R₀ ≠ 0) :
    R₀⁻¹ * R₀ = 1 ∧ R₀⁻¹ * (R₀ / 2) = 1 / 2 ∧ R₀⁻¹ * -(R₀ / 2) = -(1 / 2) ∧
      R₀⁻¹ * (R₀ * Real.sqrt 3 / 2) = Real.sqrt 3 / 2 :=
  ⟨inv_mul_cancel₀ hR₀, by field_simp [hR₀], by field_simp [hR₀], by field_simp [hR₀]⟩

private lemma fin6_pair_sum (f : Fin 6 → ℂ) :
    (∑ j : Fin 6, f j) = (f 0 + f 3) + (f 1 + f 4) + (f 2 + f 5) := by
  rw [Fin.sum_univ_six]; ring

/-- Exact 2D triangular dynamical matrix under the `2 * K` force-constant convention with
dimensionless wavevectors `u = k_x R₀ / 2`, `v = k_y √3 R₀ / 2`. -/
theorem dynMatrix_triangular_eq {K a₀ R₀ : ℝ} (hR₀ : R₀ ≠ 0)
    (k : EuclideanSpace ℝ (Fin 2)) :
    dynMatrix (triangularNeighbors R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j)) k =
      ((K / (R₀ * a₀ ^ 2) : ℝ) : ℂ) •
        !![((triangularM2 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) : ℝ) : ℂ),
           -((triangularM3 a₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) : ℝ) : ℂ);
           -((triangularM3 a₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) : ℝ) : ℂ),
           ((triangularM1 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) : ℝ) : ℂ)] := by
  by_cases ha₀ : a₀ = 0
  · subst ha₀; ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [dynMatrix_apply, bondStiffnessMatrix_apply]
  rcases triangular_inners R₀ k with ⟨hi0, hi1, hi2, hi3, hi4, hi5⟩
  rcases triangular_opp R₀ with ⟨ho3, ho4, ho5⟩
  rcases triangular_inv_mul hR₀ with ⟨hr1, hr2, hr3, hr4⟩
  have hC_neg : ∀ j j' : Fin 6, triangularNeighbors R₀ j' = -triangularNeighbors R₀ j →
      bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j') =
        bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j) := fun j j' hj ↦ by
    ext μ ν
    simp only [bondStiffnessMatrix_apply, hj, smul_neg, PiLp.neg_apply, neg_mul, mul_neg,
      neg_neg]
  have hsq3 : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 3 / 4 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext μ ν
  rw [dynMatrix_apply, fin6_pair_sum]
  simp only [latticeShiftPhase_def, hi0, hi1, hi2, hi3, hi4, hi5]
  rw [hC_neg 0 3 ho3, hC_neg 1 4 ho4, hC_neg 2 5 ho5,
    phase_pair_cos, phase_pair_cos, phase_pair_cos]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
  revert μ ν
  refine forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_) <;>
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, triangularM1_def, triangularM2_def, triangularM3_def,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul]
      refine congrArg Complex.ofReal ?_
      simp only [bsm_tri_eq ha₀ hR₀, triangularNeighbors_zero, triangularNeighbors_one,
        triangularNeighbors_two, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte, hr1, hr2, hr3, hr4, hsq3]
      rw [factor_sum3]; congr 1
      rw [Real.cos_add, Real.cos_sub]
      ring

/-- Exact inverse of the 2D triangular dynamical matrix matching Appendix A. -/
theorem dispGreenForce_triangular_eq {K a₀ R₀ : ℝ} (hK : K ≠ 0) (ha₀ : a₀ ≠ 0)
    (hR₀ : R₀ ≠ 0) (k : EuclideanSpace ℝ (Fin 2))
    (hdet :
      triangularM1 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) *
          triangularM2 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) -
        triangularM3 a₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) ^ 2 ≠ 0) :
    dispGreenForce (triangularNeighbors R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j)) k =
      (((R₀ * a₀ ^ 2 / K) /
        (triangularM1 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) *
            triangularM2 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) -
          triangularM3 a₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) ^ 2) : ℝ) : ℂ) •
        !![((triangularM1 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) : ℝ) : ℂ),
           ((triangularM3 a₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) : ℝ) : ℂ);
           ((triangularM3 a₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) : ℝ) : ℂ),
           ((triangularM2 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) : ℝ) : ℂ)] := by
  rw [dispGreenForce_def, dynMatrix_triangular_eq hR₀]
  refine Matrix.inv_eq_right_inv ?_
  set m1 := triangularM1 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2)
  set m2 := triangularM2 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2)
  set m3 := triangularM3 a₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2)
  have hdetC : ((m1 : ℂ) * (m2 : ℂ) - (m3 : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hdet
  have hdetC' : ((m2 : ℂ) * (m1 : ℂ) - (m3 : ℂ) ^ 2) ≠ 0 := by rw [mul_comm]; exact hdetC
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte]
      push_cast; field_simp [hK, ha₀, hR₀, hdetC, hdetC']; ring

/-- Exact 2D triangular size-disorder source vector `D(k)` under the `2 * K` convention
(showing the `-i` factor absent in Appendix A's real formula). -/
theorem sizeSourceVec_triangular_eq {K a₀ R₀ : ℝ} (hR₀ : R₀ ≠ 0)
    (k : EuclideanSpace ℝ (Fin 2)) :
    sizeSourceVec (triangularNeighbors R₀)
        (fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j)) k =
      (-Complex.I * ((K * (R₀ - a₀) / a₀ ^ 3 : ℝ) : ℂ)) •
        ![(((2 * Real.cos (k 0 * R₀ / 2) +
              Real.cos (k 1 * Real.sqrt 3 * R₀ / 2)) *
            Real.sin (k 0 * R₀ / 2) : ℝ) : ℂ),
          ((Real.sqrt 3 * Real.cos (k 0 * R₀ / 2) *
            Real.sin (k 1 * Real.sqrt 3 * R₀ / 2) : ℝ) : ℂ)] := by
  by_cases ha₀ : a₀ = 0
  · subst ha₀; ext μ; fin_cases μ <;> simp [sizeSourceVec_apply, bondSizeSensitivity_apply]
  rcases triangular_inners R₀ k with ⟨hi0, hi1, hi2, hi3, hi4, hi5⟩
  rcases triangular_opp R₀ with ⟨ho3, ho4, ho5⟩
  rcases triangular_inv_mul hR₀ with ⟨hr1, hr2, hr3, hr4⟩
  have hCa_neg : ∀ j j' : Fin 6, triangularNeighbors R₀ j' = -triangularNeighbors R₀ j →
      ∀ μ : Fin 2,
        (bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j') μ : ℂ) =
          -(bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j) μ : ℂ) :=
    fun j j' hj μ ↦ by simp only [bondSizeSensitivity_apply, hj, smul_neg, PiLp.neg_apply,
      mul_neg, Complex.ofReal_neg]
  ext μ
  rw [sizeSourceVec_apply, fin6_pair_sum]
  simp only [latticeShiftPhase_def, hi0, hi1, hi2, hi3, hi4, hi5]
  rw [hCa_neg 0 3 ho3 μ, hCa_neg 1 4 ho4 μ, hCa_neg 2 5 ho5 μ,
    phase_pair_sin, phase_pair_sin, phase_pair_sin, pull_neg_two_I_3]
  revert μ
  refine forall_fin2 ?_ ?_ <;>
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_assoc, ← Complex.ofReal_mul]
      refine congrArg (-Complex.I * Complex.ofReal ·) ?_
      simp only [bss_tri_eq ha₀, triangularNeighbors_zero, triangularNeighbors_one,
        triangularNeighbors_two, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, hr1, hr2, hr3, hr4, mul_zero,
        Real.sin_two_mul, Real.sin_add, Real.sin_sub]
      ring

/-- Diagonal polynomial `p_α` of the 3D FCC dynamical matrix. -/
noncomputable def fccP (a₀ R₀ ka kb kc : ℝ) : ℝ :=
  -3 * R₀ + 4 * a₀ + (R₀ - 2 * a₀) * Real.cos kb * Real.cos kc +
    (R₀ - a₀) * Real.cos ka * (Real.cos kb + Real.cos kc)

/-- Definitional expansion of `fccP`. -/
theorem fccP_def (a₀ R₀ ka kb kc : ℝ) :
    fccP a₀ R₀ ka kb kc =
      -3 * R₀ + 4 * a₀ + (R₀ - 2 * a₀) * Real.cos kb * Real.cos kc +
        (R₀ - a₀) * Real.cos ka * (Real.cos kb + Real.cos kc) := by rfl

/-- Off-diagonal coupling polynomial `q_α` of the 3D FCC dynamical matrix. -/
noncomputable def fccQ (a₀ kb kc : ℝ) : ℝ :=
  a₀ * Real.sin kb * Real.sin kc

/-- Definitional expansion of `fccQ`. -/
theorem fccQ_def (a₀ kb kc : ℝ) :
    fccQ a₀ kb kc = a₀ * Real.sin kb * Real.sin kc := by rfl

/-- Normalized symmetric 3D FCC matrix with diagonal `(px, py, pz)` and off-diagonal
`(-qz, -qy, -qx)`. -/
def fccSymMat (px py pz qx qy qz : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![px, -qz, -qy; -qz, py, -qx; -qy, -qx, pz]

/-- Definitional expansion of `fccSymMat`. -/
theorem fccSymMat_def (px py pz qx qy qz : ℝ) :
    fccSymMat px py pz qx qy qz = !![px, -qz, -qy; -qz, py, -qx; -qy, -qx, pz] := by rfl

/-- Exact determinant polynomial `h = p_x p_y p_z - 2 q_x q_y q_z - p_x q_x^2 - ...`
of `fccSymMat`. -/
def fccDet (px py pz qx qy qz : ℝ) : ℝ :=
  px * py * pz - 2 * qx * qy * qz - px * qx ^ 2 - py * qy ^ 2 - pz * qz ^ 2

/-- Definitional expansion of `fccDet`. -/
theorem fccDet_def (px py pz qx qy qz : ℝ) :
    fccDet px py pz qx qy qz =
      px * py * pz - 2 * qx * qy * qz - px * qx ^ 2 - py * qy ^ 2 - pz * qz ^ 2 := by rfl

/-- Determinant of `fccSymMat` equals `fccDet`. -/
theorem fccSymMat_det (px py pz qx qy qz : ℝ) :
    (fccSymMat px py pz qx qy qz).det = fccDet px py pz qx qy qz := by
  rw [fccSymMat_def, fccDet_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Explicit adjugate of `fccSymMat`, with off-diagonal entries `p_γ q_γ + q_α q_β`. -/
theorem fccSymMat_adjugate (px py pz qx qy qz : ℝ) :
    (fccSymMat px py pz qx qy qz).adjugate =
      !![py * pz - qx ^ 2, pz * qz + qx * qy, py * qy + qx * qz;
         pz * qz + qx * qy, px * pz - qy ^ 2, px * qx + qy * qz;
         py * qy + qx * qz, px * qx + qy * qz, px * py - qz ^ 2] := by
  rw [fccSymMat_def, Matrix.adjugate_fin_three_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Errata refuting the Appendix A sign errors in the 3D FCC determinant (`+ 2 q_x q_y q_z` vs
`- 2 q_x q_y q_z`) and off-diagonal adjugate (`p_γ q_γ - q_α q_β` vs `p_γ q_γ + q_α q_β`). -/
theorem errata_fcc_adjugate_det_sign {px py pz qx qy qz : ℝ}
    (hqx : qx ≠ 0) (hqy : qy ≠ 0) (hqz : qz ≠ 0) :
    (fccSymMat px py pz qx qy qz).det ≠
      px * py * pz + 2 * qx * qy * qz - px * qx ^ 2 - py * qy ^ 2 - pz * qz ^ 2 ∧
      (fccSymMat px py pz qx qy qz).adjugate 0 1 ≠ pz * qz - qx * qy := by
  rw [fccSymMat_det, fccDet_def, fccSymMat_adjugate]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq]
  constructor <;> intro h
  · have : 4 * qx * qy * qz = 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hqx) hqy) hqz this
  · have : 2 * (qx * qy) = 0 := by linarith
    exact mul_ne_zero (by norm_num) (mul_ne_zero hqx hqy) this

private lemma fccN_vals (R₀ : ℝ) :
    fccNeighbors R₀ 0 = !₂[R₀ / Real.sqrt 2, R₀ / Real.sqrt 2, 0] ∧
    fccNeighbors R₀ 1 = !₂[R₀ / Real.sqrt 2, -(R₀ / Real.sqrt 2), 0] ∧
    fccNeighbors R₀ 4 = !₂[R₀ / Real.sqrt 2, 0, R₀ / Real.sqrt 2] ∧
    fccNeighbors R₀ 5 = !₂[R₀ / Real.sqrt 2, 0, -(R₀ / Real.sqrt 2)] ∧
    fccNeighbors R₀ 8 = !₂[0, R₀ / Real.sqrt 2, R₀ / Real.sqrt 2] ∧
    fccNeighbors R₀ 9 = !₂[0, R₀ / Real.sqrt 2, -(R₀ / Real.sqrt 2)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [fccNeighbors_def]; rfl)

private lemma fcc_inners (R₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    let kx := k 0 * R₀ / Real.sqrt 2
    let ky := k 1 * R₀ / Real.sqrt 2
    let kz := k 2 * R₀ / Real.sqrt 2
    (inner ℝ k (fccNeighbors R₀ 0) = kx + ky ∧ inner ℝ k (fccNeighbors R₀ 1) = kx - ky ∧
      inner ℝ k (fccNeighbors R₀ 2) = -(kx - ky) ∧ inner ℝ k (fccNeighbors R₀ 3) = -(kx + ky) ∧
      inner ℝ k (fccNeighbors R₀ 4) = kx + kz ∧ inner ℝ k (fccNeighbors R₀ 5) = kx - kz) ∧
      (inner ℝ k (fccNeighbors R₀ 6) = -(kx - kz) ∧ inner ℝ k (fccNeighbors R₀ 7) = -(kx + kz) ∧
      inner ℝ k (fccNeighbors R₀ 8) = ky + kz ∧ inner ℝ k (fccNeighbors R₀ 9) = ky - kz ∧
      inner ℝ k (fccNeighbors R₀ 10) = -(ky - kz) ∧
      inner ℝ k (fccNeighbors R₀ 11) = -(ky + kz)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    · rw [PiLp.inner_apply, Fin.sum_univ_three, fccNeighbors_def]; simp; ring

private lemma fcc_opp (R₀ : ℝ) :
    (fccNeighbors R₀ 3 = -fccNeighbors R₀ 0 ∧ fccNeighbors R₀ 2 = -fccNeighbors R₀ 1 ∧
      fccNeighbors R₀ 7 = -fccNeighbors R₀ 4) ∧
      (fccNeighbors R₀ 6 = -fccNeighbors R₀ 5 ∧ fccNeighbors R₀ 11 = -fccNeighbors R₀ 8 ∧
      fccNeighbors R₀ 10 = -fccNeighbors R₀ 9) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (ext i; revert i; refine forall_fin3 ?_ ?_ ?_ <;> simp [fccNeighbors_def])

private lemma fcc_inv_sqrt2 (R₀ : ℝ) (hR₀ : R₀ ≠ 0) :
    R₀⁻¹ * (R₀ / Real.sqrt 2) = (Real.sqrt 2)⁻¹ := by field_simp [hR₀]

private lemma fcc_inv_sqrt2_neg (R₀ : ℝ) (hR₀ : R₀ ≠ 0) :
    R₀⁻¹ * -(R₀ / Real.sqrt 2) = -(Real.sqrt 2)⁻¹ := by field_simp [hR₀]

private lemma fcc_inv_sqrt2_sq :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

private lemma fcc_sqrt2_div4_inv :
    (Real.sqrt 2 / 4) * (Real.sqrt 2)⁻¹ = (1 / 4 : ℝ) := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]

private lemma fin12_pair_sum (f : Fin 12 → ℂ) :
    (∑ j : Fin 12, f j) =
      (f 0 + f 3) + (f 1 + f 2) + (f 4 + f 7) + (f 5 + f 6) + (f 8 + f 11) + (f 9 + f 10) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, Fin.isValue, add_zero]
  ring

/-- Exact 3D FCC dynamical matrix under the `2 * K` force-constant convention with
dimensionless wavevectors `k_α = k_phys,α * R₀ / √2`. -/
theorem dynMatrix_fcc_eq {K a₀ R₀ : ℝ} (hR₀ : R₀ ≠ 0)
    (k : EuclideanSpace ℝ (Fin 3)) :
    dynMatrix (fccNeighbors R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j)) k =
      ((2 * K / (R₀ * a₀ ^ 2) : ℝ) : ℂ) •
        (fccSymMat
          (fccP a₀ R₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2)
            (k 2 * R₀ / Real.sqrt 2))
          (fccP a₀ R₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2)
            (k 0 * R₀ / Real.sqrt 2))
          (fccP a₀ R₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2)
            (k 1 * R₀ / Real.sqrt 2))
          (fccQ a₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2))
          (fccQ a₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2))
          (fccQ a₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2))).map
          Complex.ofRealHom := by
  by_cases ha₀ : a₀ = 0
  · subst ha₀; ext μ ν; fin_cases μ <;> fin_cases ν <;>
      simp [dynMatrix_apply, bondStiffnessMatrix_apply, fccSymMat_def]
  rcases fcc_inners R₀ k with ⟨⟨hi0, hi1, hi2, hi3, hi4, hi5⟩, ⟨hi6, hi7, hi8, hi9, hi10, hi11⟩⟩
  rcases fcc_opp R₀ with ⟨⟨ho3, ho2, ho7⟩, ⟨ho6, ho11, ho10⟩⟩
  rcases fccN_vals R₀ with ⟨hn0, hn1, hn4, hn5, hn8, hn9⟩
  have hC_neg : ∀ j j' : Fin 12, fccNeighbors R₀ j' = -fccNeighbors R₀ j →
      bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j') =
        bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j) := fun j j' hj ↦ by
    ext μ ν
    simp only [bondStiffnessMatrix_apply, hj, smul_neg, PiLp.neg_apply, neg_mul, mul_neg,
      neg_neg]
  ext μ ν
  rw [dynMatrix_apply, fin12_pair_sum]
  simp only [latticeShiftPhase_def, hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11]
  rw [hC_neg 0 3 ho3, hC_neg 1 2 ho2, hC_neg 4 7 ho7, hC_neg 5 6 ho6, hC_neg 8 11 ho11,
    hC_neg 9 10 ho10]
  rw [phase_pair_cos, phase_pair_cos, phase_pair_cos,
    phase_pair_cos, phase_pair_cos, phase_pair_cos]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
  revert μ ν
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        ← Complex.ofReal_mul, fccSymMat_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        fccP_def, fccQ_def]
      refine congrArg Complex.ofReal ?_
      simp only [bsm_fcc_eq ha₀ hR₀, hn0, hn1, hn4, hn5, hn8, hn9,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceEq, ↓reduceIte,
        fcc_inv_sqrt2 R₀ hR₀, fcc_inv_sqrt2_neg R₀ hR₀, mul_neg, neg_mul,
        neg_neg, zero_mul, mul_zero, fcc_inv_sqrt2_sq, Real.cos_add, Real.cos_sub]
      ring

/-- Exact inverse of the 3D FCC dynamical matrix matching the corrected determinant and
adjugate signs (noting the factor of `2` paired with `dynMatrix_fcc_eq`). -/
theorem dispGreenForce_fcc_eq {K a₀ R₀ : ℝ} (hK : K ≠ 0) (ha₀ : a₀ ≠ 0)
    (hR₀ : R₀ ≠ 0) (k : EuclideanSpace ℝ (Fin 3))
    (hdet :
      fccDet
        (fccP a₀ R₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2)
          (k 2 * R₀ / Real.sqrt 2))
        (fccP a₀ R₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2)
          (k 0 * R₀ / Real.sqrt 2))
        (fccP a₀ R₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2)
          (k 1 * R₀ / Real.sqrt 2))
        (fccQ a₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2))
        (fccQ a₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2))
        (fccQ a₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2)) ≠ 0) :
    dispGreenForce (fccNeighbors R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j)) k =
      (((R₀ * a₀ ^ 2 / (2 * K)) /
        fccDet
          (fccP a₀ R₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2)
            (k 2 * R₀ / Real.sqrt 2))
          (fccP a₀ R₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2)
            (k 0 * R₀ / Real.sqrt 2))
          (fccP a₀ R₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2)
            (k 1 * R₀ / Real.sqrt 2))
          (fccQ a₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2))
          (fccQ a₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2))
          (fccQ a₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2)) : ℝ) : ℂ) •
        (fccSymMat
          (fccP a₀ R₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2)
            (k 2 * R₀ / Real.sqrt 2))
          (fccP a₀ R₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2)
            (k 0 * R₀ / Real.sqrt 2))
          (fccP a₀ R₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2)
            (k 1 * R₀ / Real.sqrt 2))
          (fccQ a₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2))
          (fccQ a₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2))
          (fccQ a₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2))).adjugate.map
          Complex.ofRealHom := by
  rw [dispGreenForce_def, dynMatrix_fcc_eq hR₀]
  refine Matrix.inv_eq_right_inv ?_
  set kx := k 0 * R₀ / Real.sqrt 2
  set ky := k 1 * R₀ / Real.sqrt 2
  set kz := k 2 * R₀ / Real.sqrt 2
  set M := fccSymMat (fccP a₀ R₀ kx ky kz) (fccP a₀ R₀ ky kz kx) (fccP a₀ R₀ kz kx ky)
    (fccQ a₀ ky kz) (fccQ a₀ kz kx) (fccQ a₀ kx ky)
  have hM : M * M.adjugate = M.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := Matrix.mul_adjugate M
  have hMC :
      (M.map Complex.ofRealHom) * (M.adjugate.map Complex.ofRealHom) =
        (M.det : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hM i) j)
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Complex.ofReal_add, Complex.ofReal_mul] at hij ⊢
    split_ifs at hij ⊢ <;> exact_mod_cast hij
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hMC, smul_smul, fccSymMat_det]
  have hdetC : (M.det : ℂ) ≠ 0 := by rw [fccSymMat_det]; exact_mod_cast hdet
  have h_scalar :
      ((2 * K / (R₀ * a₀ ^ 2) : ℝ) : ℂ) *
          (((R₀ * a₀ ^ 2 / (2 * K)) / M.det : ℝ) : ℂ) * (M.det : ℂ) = 1 := by
    push_cast; rw [fccSymMat_det] at hdetC ⊢; field_simp [hK, ha₀, hR₀, hdetC]
  rw [fccSymMat_det] at h_scalar
  rw [h_scalar, one_smul]

/-- Exact 3D FCC size-disorder source vector `D(k)` under the `2 * K` convention
(showing the `-2 i` prefactor relative to Appendix A's real formula). -/
theorem sizeSourceVec_fcc_eq {K a₀ R₀ : ℝ} (hR₀ : R₀ ≠ 0)
    (k : EuclideanSpace ℝ (Fin 3)) :
    sizeSourceVec (fccNeighbors R₀)
        (fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j)) k =
      (-Complex.I * ((2 * K * (R₀ - a₀) / (Real.sqrt 2 * a₀ ^ 3) : ℝ) : ℂ)) •
        ![(((Real.cos (k 1 * R₀ / Real.sqrt 2) + Real.cos (k 2 * R₀ / Real.sqrt 2)) *
              Real.sin (k 0 * R₀ / Real.sqrt 2) : ℝ) : ℂ),
          (((Real.cos (k 2 * R₀ / Real.sqrt 2) + Real.cos (k 0 * R₀ / Real.sqrt 2)) *
              Real.sin (k 1 * R₀ / Real.sqrt 2) : ℝ) : ℂ),
          (((Real.cos (k 0 * R₀ / Real.sqrt 2) + Real.cos (k 1 * R₀ / Real.sqrt 2)) *
              Real.sin (k 2 * R₀ / Real.sqrt 2) : ℝ) : ℂ)] := by
  by_cases ha₀ : a₀ = 0
  · subst ha₀; ext μ; fin_cases μ <;> simp [sizeSourceVec_apply, bondSizeSensitivity_apply]
  rcases fcc_inners R₀ k with ⟨⟨hi0, hi1, hi2, hi3, hi4, hi5⟩, ⟨hi6, hi7, hi8, hi9, hi10, hi11⟩⟩
  rcases fcc_opp R₀ with ⟨⟨ho3, ho2, ho7⟩, ⟨ho6, ho11, ho10⟩⟩
  rcases fccN_vals R₀ with ⟨hn0, hn1, hn4, hn5, hn8, hn9⟩
  have hCa_neg : ∀ j j' : Fin 12, fccNeighbors R₀ j' = -fccNeighbors R₀ j →
      ∀ μ : Fin 3,
        (bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j') μ : ℂ) =
          -(bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j) μ : ℂ) :=
    fun j j' hj μ ↦ by simp only [bondSizeSensitivity_apply, hj, smul_neg, PiLp.neg_apply,
      mul_neg, Complex.ofReal_neg]
  ext μ
  rw [sizeSourceVec_apply, fin12_pair_sum]
  simp only [latticeShiftPhase_def, hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11]
  rw [hCa_neg 0 3 ho3 μ, hCa_neg 1 2 ho2 μ, hCa_neg 4 7 ho7 μ, hCa_neg 5 6 ho6 μ,
    hCa_neg 8 11 ho11 μ, hCa_neg 9 10 ho10 μ]
  rw [phase_pair_sin, phase_pair_sin, phase_pair_sin,
    phase_pair_sin, phase_pair_sin, phase_pair_sin, pull_neg_two_I_6]
  revert μ
  refine forall_fin3 ?_ ?_ ?_ <;>
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_assoc, ← Complex.ofReal_mul]
      refine congrArg (-Complex.I * Complex.ofReal ·) ?_
      simp only [bss_fcc_eq ha₀, hn0, hn1, hn4, hn5, hn8, hn9, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, fcc_inv_sqrt2 R₀ hR₀,
        fcc_inv_sqrt2_neg R₀ hR₀, mul_neg, mul_zero, fcc_sqrt2_div4_inv,
        Real.sin_add, Real.sin_sub]
      ring

end Papers.arxiv_2312_09555

end
