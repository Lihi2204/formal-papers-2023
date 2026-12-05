module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02856.LatticeInfrastructure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# One-Dimensional Lattice Quantum Dynamics and Low-Energy Velocity Bounds

This module formalizes one-dimensional lattice quantum mechanics and low-energy locality bounds on
the Hilbert space `ℓ²(ℤ) = lp (fun _ : ℤ ↦ ℂ) 2` in Lean under standard Lean axioms, building on
the `ℓ²(ι)` operator and perturbation infrastructure in `LatticeInfrastructure` and the spectral
projection calculus in `SpectralLowEnergy`.

## Main declarations

* **One-dimensional lattice kinematics on `ℓ²(ℤ)`**:
  * `latticeDeriv`, `latticeDeriv_apply`, `adjoint_latticeDeriv_eq`, `adjoint_latticeDeriv_apply`,
    `latticePos`, `isSelfAdjoint_latticePos`: discrete derivative `∇` and unbounded position `x`.
  * `latticePos_latticeDeriv_comm`, `latticePos_adjoint_latticeDeriv_comm`: modified lattice
    canonical commutation relations `[x, ∇] = i I - ∇` and `[x, ∇†] = i I + ∇†`.
  * `inner_lpKet_comm_lpRealDiag_eq_zero_pmap`, `not_exists_pmap_comm_lpRealDiag_eq_I`,
    `not_exists_clm_comm_latticePos_eq_I`: vanishing diagonal matrix elements of `[Γ, x]` and
    countable-space canonical commutation relation no-go theorems.
  * `latticeLaplacian`, `latticeLaplacian_apply`, `latticeLaplacian_eq_sub_shifts`,
    `commute_adjoint_latticeDeriv`, `adjoint_latticeDeriv_pow_comp_pow`,
    `isSelfAdjoint_latticeLaplacian`, `isPositive_latticeLaplacian`,
    `re_inner_latticeLaplacian_pow`: discrete Laplacian `∇† ∇` and normality of `∇`.
* **Lattice Hamiltonians for arbitrary `V ≥ 0`, velocity commutators, and low-energy bounds**:
  * `latticeKinetic`, `latticeHamiltonian`, `isSelfAdjoint_latticeHamiltonian`,
    `isNonnegative_latticeHamiltonian`, `kinetic_le_latticeHamiltonian`,
    `re_inner_latticeLaplacian_pow_sub_lowEnergyProj_le`: self-adjointness, nonnegativity, and
    Laplacian power bounds for arbitrary nonnegative `V : ℤ → ℝ` without upper-bound assumptions.
  * `latticeVelocity`, `latticeCommutatorDomain`, `neg_I_smul_latticePos_latticeHamiltonian_comm`,
    `latticePos_latticeHamiltonian_comm`, `erratum_lattice_commutator_sign_counterexample`:
    algebraic velocity commutator `-i [x, H] = v` on the joint domain and sign counterexample.
  * `norm_inner_lowEnergyProj_heisenbergObs_latticeVelocity_le`: main 1D lattice low-energy
    velocity bound for arbitrary nonnegative `V : ℤ → ℝ`.
  * `latticeHamiltonianBounded`, `latticeHamiltonian_eq_toPMap_top_of_bounded`,
    `timeEvolution_latticeHamiltonian_mem_latticePos_domain`,
    `hasDerivAt_inner_timeEvolution_latticePos`,
    `hasDerivAt_and_bound_inner_latticePos_lowEnergyProj`: Schrödinger-picture Ehrenfest
    differentiability when `V` is bounded above.
* **Single-band hopping model, dispersion, and unbounded-potential witness**:
  * `singleBandHopping`, `singleBandHopping_apply`, `singleBandHopping_lpKet`,
    `singleBandHopping_eq_latticeHamiltonian`, `isSelfAdjoint_singleBandHopping`,
    `isNonnegative_singleBandHopping`, `norm_inner_singleBandHopping_lowEnergy_le`: single-band
    hopping Hamiltonian and low-energy velocity bound for arbitrary `c : ℤ → ℝ` with `2 ≤ c n`.
  * `latticePlaneWave`, `latticePlaneWave_dispersion`, `hasDerivAt_singleBandDispersion`,
    `exists_lattice_lowEnergy_witness`: plane-wave dispersion `2 (1 - cos k)`, group velocity
    `2 sin k`, and non-vacuity witness with non-constant `f` and unbounded `V(n) = n²`.

## Source correspondence

Corresponds to Section 3 (`\label{sec:lattice}`, lines 370–460) of
`main.tex` (`arXiv:2310.02856v1`):
* Discrete derivative `∇`, position `x`, modified CCR, and CCR no-go
  argument (lines 374–396).
* Lattice Hamiltonian, kinetic and Laplacian moment bounds, and normality of `∇` (lines 398–424).
* Lattice velocity commutator and low-energy Ehrenfest velocity bound
  (`\label{eqn:latticeb}`, lines 426–449).
* Single-band hopping model, plane-wave dispersion `2(1 - cos k)`, and
  group velocity `2 sin k` (lines 450–460).

## Formalization Notes

* In `arXiv:2310.02856v1` Section 3 (`\label{eqn:latticecom}`, line 428), the commutator identity
  is written with `+i [x, H]` on the left-hand side instead of `-i [x, H]` (equivalently
  `+i [H, x]`). On `ℓ²(ℤ)` with `α = 1`, `f = 1`, `V = 0`, and `ψ = |0⟩`,
  `erratum_lattice_commutator_sign_counterexample` shows that `i [x, H] |0⟩ ≠ (∇† + ∇) |0⟩`, while
  `neg_I_smul_latticePos_latticeHamiltonian_comm` proves `-i [x, H] = latticeVelocity` for all
  `α ≥ 1`, leaving the magnitude bound unchanged.
-/

public section
noncomputable section

open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal LinearPMap

namespace Papers.arxiv_2310_02856

/-! ### 1. One-Dimensional Lattice Kinematics on `ℓ²(ℤ)` -/

section LatticeKinematics

private lemma equiv_addRight_one_symm :
    (Equiv.addRight (1 : ℤ)).symm = Equiv.addRight (-1 : ℤ) :=
  Equiv.ext fun n ↦ (Equiv.addRight (1 : ℤ)).symm_apply_eq.mpr (by simp)

private lemma equiv_addRight_neg_one_symm :
    (Equiv.addRight (-1 : ℤ)).symm = Equiv.addRight (1 : ℤ) :=
  Equiv.ext fun n ↦ (Equiv.addRight (-1 : ℤ)).symm_apply_eq.mpr (by simp)

/-- Discrete lattice derivative `∇ = -i ∑_n (-|n⟩⟨n| + |n⟩⟨n+1|)` on `ℓ²(ℤ)`:
`(∇ ψ) n = -i * (ψ (n + 1) - ψ n)`. -/
def latticeDeriv : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (-Complex.I) • (lpShiftEquiv (Equiv.addRight (1 : ℤ)) -
    ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2))

/-- Pointwise coordinate evaluation `(∇ ψ) n = -i * (ψ (n + 1) - ψ n)`. -/
@[simp, grind =]
theorem latticeDeriv_apply (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    latticeDeriv ψ n = (-Complex.I) * (ψ (n + 1) - ψ n) := by
  change ((-Complex.I) • (lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ - ψ)) n = _
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply, smul_eq_mul,
    lpShiftEquiv_apply, Equiv.coe_addRight]

/-- Action of `∇` on a site ket: `∇ |m⟩ = -i • (|m - 1⟩ - |m⟩)`. -/
theorem latticeDeriv_lpKet (m : ℤ) :
    latticeDeriv (lpKet ℤ m) = (-Complex.I) • (lpKet ℤ (m - 1) - lpKet ℤ m) := by
  simp only [latticeDeriv, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    lpShiftEquiv_lpKet, equiv_addRight_one_symm, Equiv.coe_addRight, ← sub_eq_add_neg]

/-- Hilbert-space adjoint `∇† = i • (S⁻¹ - I)` of `latticeDeriv`. -/
theorem adjoint_latticeDeriv_eq :
    ContinuousLinearMap.adjoint latticeDeriv =
      Complex.I • (lpShiftEquiv (Equiv.addRight (-1 : ℤ)) -
        ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)) := by
  have hI : star (-Complex.I) = Complex.I := by simp
  rw [latticeDeriv, ← ContinuousLinearMap.star_eq_adjoint, star_smul, star_sub, hI,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    adjoint_lpShiftEquiv, equiv_addRight_one_symm, ContinuousLinearMap.adjoint_id]

/-- Pointwise coordinate evaluation `(∇† ψ) n = i * (ψ (n - 1) - ψ n)`. -/
@[simp, grind =]
theorem adjoint_latticeDeriv_apply (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    ContinuousLinearMap.adjoint latticeDeriv ψ n = Complex.I * (ψ (n - 1) - ψ n) := by
  rw [adjoint_latticeDeriv_eq]
  change (Complex.I • (lpShiftEquiv (Equiv.addRight (-1 : ℤ)) ψ - ψ)) n = _
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply, smul_eq_mul,
    lpShiftEquiv_apply, Equiv.coe_addRight, ← sub_eq_add_neg]

/-- Action of `∇†` on a site ket: `∇† |m⟩ = i • (|m + 1⟩ - |m⟩)`. -/
theorem adjoint_latticeDeriv_lpKet (m : ℤ) :
    ContinuousLinearMap.adjoint latticeDeriv (lpKet ℤ m) =
      Complex.I • (lpKet ℤ (m + 1) - lpKet ℤ m) := by
  rw [adjoint_latticeDeriv_eq]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply, lpShiftEquiv_lpKet,
    equiv_addRight_neg_one_symm, Equiv.coe_addRight]

/-- Unbounded self-adjoint lattice position operator `x = ∑_n n |n⟩⟨n|` on `ℓ²(ℤ)`. -/
@[expose] def latticePos : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  lpRealDiag (fun n : ℤ ↦ (n : ℝ))

/-- Domain membership criterion for `latticePos`. -/
theorem mem_latticePos_domain_iff (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ψ ∈ latticePos.domain ↔ Memℓp (fun n : ℤ ↦ (n : ℂ) * ψ n) 2 := by
  simp only [latticePos, mem_lpRealDiag_domain_iff, Complex.ofReal_intCast]

/-- Pointwise coordinate action `(x ψ) n = (n : ℂ) * ψ n` on `D(x)`. -/
@[simp, grind =]
theorem latticePos_apply (ψ : latticePos.domain) (n : ℤ) :
    latticePos ψ n = (n : ℂ) * (ψ : lp (fun _ : ℤ ↦ ℂ) 2) n := by
  simpa only [latticePos, Complex.ofReal_intCast] using lpRealDiag_apply (fun k : ℤ ↦ (k : ℝ)) ψ n

/-- Every site ket `|n⟩` belongs to `D(x)`. -/
theorem lpKet_mem_latticePos_domain (n : ℤ) : lpKet ℤ n ∈ latticePos.domain :=
  lpKet_mem_lpRealDiag_domain _ n

/-- Eigenket relation `x |n⟩ = n • |n⟩`. -/
theorem latticePos_lpKet (n : ℤ) :
    latticePos ⟨lpKet ℤ n, lpKet_mem_latticePos_domain n⟩ = (n : ℂ) • lpKet ℤ n := by
  simpa only [latticePos, Complex.ofReal_intCast] using lpRealDiag_lpKet (fun k : ℤ ↦ (k : ℝ)) n

/-- The domain of `latticePos` is dense in `ℓ²(ℤ)`. -/
theorem dense_latticePos_domain : Dense (latticePos.domain : Set (lp (fun _ : ℤ ↦ ℂ) 2)) :=
  dense_lpRealDiag_domain _

/-- `latticePos` is self-adjoint on `ℓ²(ℤ)`. -/
theorem isSelfAdjoint_latticePos : IsSelfAdjoint latticePos := isSelfAdjoint_lpRealDiag _

/-- `latticeDeriv` preserves `D(x)`. -/
theorem latticeDeriv_mem_latticePos_domain {ψ : lp (fun _ : ℤ ↦ ℂ) 2}
    (hψ : ψ ∈ latticePos.domain) :
    latticeDeriv ψ ∈ latticePos.domain := by
  have hS : lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ ∈ latticePos.domain :=
    lpShiftEquiv_mem_lpRealDiag_domain (fun n : ℤ ↦ (n : ℝ)) (Equiv.addRight (1 : ℤ)) (C := 1)
      (fun n ↦ by simp) hψ
  change (-Complex.I) • (lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ - ψ) ∈ latticePos.domain
  exact Submodule.smul_mem _ (-Complex.I) (Submodule.sub_mem _ hS hψ)

/-- `ContinuousLinearMap.adjoint latticeDeriv` preserves `D(x)`. -/
theorem adjoint_latticeDeriv_mem_latticePos_domain {ψ : lp (fun _ : ℤ ↦ ℂ) 2}
    (hψ : ψ ∈ latticePos.domain) :
    ContinuousLinearMap.adjoint latticeDeriv ψ ∈ latticePos.domain := by
  rw [adjoint_latticeDeriv_eq]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ hψ)
  exact lpShiftEquiv_mem_lpRealDiag_domain (fun n : ℤ ↦ (n : ℝ)) (Equiv.addRight (-1 : ℤ))
    (C := 1) (fun n ↦ by simp) hψ

/-- **Modified lattice canonical commutation relation**:
`[x, ∇] ψ = (i I - ∇) ψ` on `D(x)`. -/
theorem latticePos_latticeDeriv_comm (ψ : latticePos.domain) :
    latticePos ⟨latticeDeriv ψ.1, latticeDeriv_mem_latticePos_domain ψ.2⟩ -
      latticeDeriv (latticePos ψ) =
      Complex.I • ψ.1 - latticeDeriv ψ.1 := by
  ext n
  simp only [lp.coeFn_sub, Pi.sub_apply, latticePos_apply, latticeDeriv_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Adjoint modified lattice canonical commutation relation:
`[x, ∇†] ψ = (i I + ∇†) ψ` on `D(x)`. -/
theorem latticePos_adjoint_latticeDeriv_comm (ψ : latticePos.domain) :
    latticePos ⟨ContinuousLinearMap.adjoint latticeDeriv ψ.1,
        adjoint_latticeDeriv_mem_latticePos_domain ψ.2⟩ -
      ContinuousLinearMap.adjoint latticeDeriv (latticePos ψ) =
      Complex.I • ψ.1 + ContinuousLinearMap.adjoint latticeDeriv ψ.1 := by
  ext n
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply, latticePos_apply,
    adjoint_latticeDeriv_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **Vanishing diagonal matrix elements of `[Γ, lpRealDiag g]`** for any partial linear operator
`Γ` on `ℓ²(ι)` whose domain contains `|n⟩` and maps `|n⟩` into `D(lpRealDiag g)`. -/
theorem inner_lpKet_comm_lpRealDiag_eq_zero_pmap {ι : Type*} (g : ι → ℝ)
    (Γ : lp (fun _ : ι ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ι ↦ ℂ) 2) (n : ι)
    (hnΓ : lpKet ι n ∈ Γ.domain) (hΓn : Γ ⟨lpKet ι n, hnΓ⟩ ∈ (lpRealDiag g).domain) :
    ⟪lpKet ι n,
      Γ ⟨lpRealDiag g ⟨lpKet ι n, lpKet_mem_lpRealDiag_domain g n⟩, by
        rw [lpRealDiag_lpKet]
        exact Submodule.smul_mem _ _ hnΓ⟩ -
      lpRealDiag g ⟨Γ ⟨lpKet ι n, hnΓ⟩, hΓn⟩⟫_ℂ = 0 := by
  rw [inner_sub_right]
  have h1 : Γ ⟨lpRealDiag g ⟨lpKet ι n, lpKet_mem_lpRealDiag_domain g n⟩, by
      rw [lpRealDiag_lpKet]; exact Submodule.smul_mem _ _ hnΓ⟩ =
      (g n : ℂ) • Γ ⟨lpKet ι n, hnΓ⟩ := by
    have harg : (⟨lpRealDiag g ⟨lpKet ι n, lpKet_mem_lpRealDiag_domain g n⟩, by
        rw [lpRealDiag_lpKet]; exact Submodule.smul_mem _ _ hnΓ⟩ : Γ.domain) =
        (g n : ℂ) • ⟨lpKet ι n, hnΓ⟩ := Subtype.ext (lpRealDiag_lpKet g n)
    rw [harg]
    exact Γ.map_smul (g n : ℂ) ⟨lpKet ι n, hnΓ⟩
  rw [h1, inner_smul_right, inner_lpKet_left, inner_lpKet_left, lpRealDiag_apply]
  ring

/-- **Countable-space CCR no-go (partial operators on `ℓ²(ι)`)**: on any nonempty index type `ι`,
no partial linear operator `Γ` on `ℓ²(ι)` with `|n⟩ ∈ D(Γ)` and `Γ |n⟩ ∈ D(lpRealDiag g)` can
satisfy `[Γ, lpRealDiag g] |n⟩ = i |n⟩` for all `n : ι`. -/
theorem not_exists_pmap_comm_lpRealDiag_eq_I {ι : Type*} [Nonempty ι] (g : ι → ℝ) :
    ¬ ∃ Γ : lp (fun _ : ι ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ι ↦ ℂ) 2,
      ∀ n : ι, ∃ (hnΓ : lpKet ι n ∈ Γ.domain) (hΓn : Γ ⟨lpKet ι n, hnΓ⟩ ∈ (lpRealDiag g).domain),
        Γ ⟨lpRealDiag g ⟨lpKet ι n, lpKet_mem_lpRealDiag_domain g n⟩, by
          rw [lpRealDiag_lpKet]; exact Submodule.smul_mem _ _ hnΓ⟩ -
        lpRealDiag g ⟨Γ ⟨lpKet ι n, hnΓ⟩, hΓn⟩ = Complex.I • lpKet ι n := by
  rintro ⟨Γ, hΓ⟩
  obtain ⟨n⟩ := ‹Nonempty ι›
  obtain ⟨hnΓ, hΓn, hcomm⟩ := hΓ n
  have h0 := inner_lpKet_comm_lpRealDiag_eq_zero_pmap g Γ n hnΓ hΓn
  rw [hcomm, inner_smul_right, inner_lpKet_left, lpKet_apply_self, mul_one] at h0
  exact Complex.I_ne_zero h0

/-- **Countable-space CCR no-go (bounded operators on `ℓ²(ℤ)`)**: no bounded operator
`Γ : ℓ²(ℤ) →L[ℂ] ℓ²(ℤ)` mapping site kets into `D(x)` can satisfy `[Γ, x] |n⟩ = i |n⟩` for all
`n : ℤ`. -/
theorem not_exists_clm_comm_latticePos_eq_I :
    ¬ ∃ Γ : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2,
      ∀ n : ℤ, ∃ hΓn : Γ (lpKet ℤ n) ∈ latticePos.domain,
        Γ (latticePos ⟨lpKet ℤ n, lpKet_mem_latticePos_domain n⟩) -
          latticePos ⟨Γ (lpKet ℤ n), hΓn⟩ = Complex.I • lpKet ℤ n := by
  rintro ⟨Γ, hΓ⟩
  refine not_exists_pmap_comm_lpRealDiag_eq_I (fun n : ℤ ↦ (n : ℝ))
    ⟨Γ.toLinearMap.toPMap ⊤, fun n ↦ ?_⟩
  obtain ⟨hΓn, hcomm⟩ := hΓ n
  exact ⟨trivial, hΓn, hcomm⟩

/-- Discrete lattice Laplacian `Δ_lat = ∇† ∘ ∇ = 2 I - S - S⁻¹` on `ℓ²(ℤ)`. -/
def latticeLaplacian : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (ContinuousLinearMap.adjoint latticeDeriv).comp latticeDeriv

/-- Pointwise coordinate formula `(∇† ∇ ψ) n = 2 ψ n - ψ (n + 1) - ψ (n - 1)`. -/
@[simp, grind =]
theorem latticeLaplacian_apply (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    latticeLaplacian ψ n = 2 * ψ n - ψ (n + 1) - ψ (n - 1) := by
  change ContinuousLinearMap.adjoint latticeDeriv (latticeDeriv ψ) n = _
  rw [adjoint_latticeDeriv_apply, latticeDeriv_apply, latticeDeriv_apply,
    show (n - 1 : ℤ) + 1 = n by omega]
  have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  calc Complex.I * (-Complex.I * (ψ n - ψ (n - 1)) - -Complex.I * (ψ (n + 1) - ψ n))
      = (Complex.I * (-Complex.I)) * ((ψ n - ψ (n - 1)) - (ψ (n + 1) - ψ n)) := by ring
    _ = 2 * ψ n - ψ (n + 1) - ψ (n - 1) := by rw [hI]; ring

/-- Shift decomposition `latticeLaplacian = 2 I - S - S⁻¹` on `ℓ²(ℤ)`. -/
theorem latticeLaplacian_eq_sub_shifts :
    latticeLaplacian =
      (2 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2) -
        lpShiftEquiv (Equiv.addRight (1 : ℤ)) -
        lpShiftEquiv (Equiv.addRight (-1 : ℤ)) := by
  ext ψ n
  simp only [latticeLaplacian_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpShiftEquiv_apply,
    Equiv.coe_addRight, ← sub_eq_add_neg]

/-- **Normality of `∇`** (`∇† ∇ = ∇ ∇†` on `ℓ²(ℤ)`). -/
theorem commute_adjoint_latticeDeriv :
    Commute (ContinuousLinearMap.adjoint latticeDeriv) latticeDeriv := by
  change (ContinuousLinearMap.adjoint latticeDeriv).comp latticeDeriv =
    latticeDeriv.comp (ContinuousLinearMap.adjoint latticeDeriv)
  ext ψ n
  change latticeLaplacian ψ n = latticeDeriv (ContinuousLinearMap.adjoint latticeDeriv ψ) n
  rw [latticeLaplacian_apply, latticeDeriv_apply, adjoint_latticeDeriv_apply,
    adjoint_latticeDeriv_apply, show (n + 1 : ℤ) - 1 = n by omega]
  have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  calc 2 * ψ n - ψ (n + 1) - ψ (n - 1)
      = (-Complex.I * Complex.I) * ((ψ n - ψ (n + 1)) - (ψ (n - 1) - ψ n)) := by rw [hI]; ring
    _ = -Complex.I * (Complex.I * (ψ n - ψ (n + 1)) - Complex.I * (ψ (n - 1) - ψ n)) := by ring

/-- Algebraic identity `(∇†)^m ∘ ∇^m = (∇† ∇)^m` from normality of `∇`. -/
theorem adjoint_latticeDeriv_pow_comp_pow (m : ℕ) :
    ((ContinuousLinearMap.adjoint latticeDeriv) ^ m).comp (latticeDeriv ^ m) =
      latticeLaplacian ^ m :=
  (commute_adjoint_latticeDeriv.mul_pow m).symm

/-- `latticeLaplacian` is self-adjoint on `ℓ²(ℤ)`. -/
@[simp]
theorem isSelfAdjoint_latticeLaplacian : IsSelfAdjoint latticeLaplacian := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp only [latticeLaplacian, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- Quadratic form identity `Re ⟪ψ, (∇†)^m ∇^m ψ⟫ = ‖∇^m ψ‖ ^ 2`. -/
theorem re_inner_latticeLaplacian_pow (m : ℕ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    (⟪ψ, (latticeLaplacian ^ m) ψ⟫_ℂ).re = ‖(latticeDeriv ^ m) ψ‖ ^ 2 := by
  have hadj : ContinuousLinearMap.adjoint (latticeDeriv ^ m) =
      (ContinuousLinearMap.adjoint latticeDeriv) ^ m := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  rw [← adjoint_latticeDeriv_pow_comp_pow m, ContinuousLinearMap.comp_apply, ← hadj,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- `latticeLaplacian` is a positive bounded operator on `ℓ²(ℤ)`. -/
theorem isPositive_latticeLaplacian : latticeLaplacian.IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_latticeLaplacian, fun ψ ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm, RCLike.re_to_complex]
  have h1 := re_inner_latticeLaplacian_pow 1 ψ
  rw [pow_one, pow_one] at h1
  rw [h1]
  exact sq_nonneg _

end LatticeKinematics

/-! ### 2. Lattice Hamiltonian (Unbounded `V ≥ 0`), Velocity Commutator & Low-Energy Bounds -/

section LatticeHamiltonianAndBounds

/-- Bounded kinetic operator `K = (∇†)^α f(x) ∇^α` on `ℓ²(ℤ)` for a bounded hopping profile
`0 ≤ a ≤ f(n) ≤ b`. -/
def latticeKinetic (α : ℕ) (f : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  ((ContinuousLinearMap.adjoint latticeDeriv) ^ α).comp
    ((lpBoundedDiag f ha hfa hfb).comp (latticeDeriv ^ α))

/-- Evaluation of `latticeKinetic` on `ψ ∈ ℓ²(ℤ)`. -/
@[simp]
theorem latticeKinetic_apply (α : ℕ) (f : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    latticeKinetic α f ha hfa hfb ψ =
      ((ContinuousLinearMap.adjoint latticeDeriv) ^ α)
        (lpBoundedDiag f ha hfa hfb ((latticeDeriv ^ α) ψ)) :=
  (rfl)

/-- For constant unit profile `f = 1`, `latticeKinetic α` reduces to `latticeLaplacian ^ α`. -/
@[simp]
theorem latticeKinetic_const_one (α : ℕ) :
    latticeKinetic α (fun _ : ℤ ↦ (1 : ℝ)) zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) =
      latticeLaplacian ^ α := by
  have hid : lpBoundedDiag (fun _ : ℤ ↦ (1 : ℝ)) zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) =
      ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2) := by ext ψ n; simp
  rw [latticeKinetic, hid, ContinuousLinearMap.id_comp, adjoint_latticeDeriv_pow_comp_pow]

/-- `latticeKinetic` is self-adjoint as a bounded operator on `ℓ²(ℤ)`. -/
@[simp]
theorem isSelfAdjoint_latticeKinetic (α : ℕ) (f : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) :
    IsSelfAdjoint (latticeKinetic α f ha hfa hfb) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint]
  have hadj_pow : ContinuousLinearMap.adjoint (latticeDeriv ^ α) =
      (ContinuousLinearMap.adjoint latticeDeriv) ^ α := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  have hadj_adj :
      ContinuousLinearMap.adjoint ((ContinuousLinearMap.adjoint latticeDeriv) ^ α) =
        latticeDeriv ^ α := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_adjoint]
  simp only [latticeKinetic, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, adjoint_lpBoundedDiag, hadj_pow, hadj_adj,
    ContinuousLinearMap.comp_assoc]

/-- Sesquilinear form identity `⟪u, K v⟫ = ⟪∇^α u, f(x) ∇^α v⟫` for `latticeKinetic`. -/
theorem inner_latticeKinetic_eq (α : ℕ) (f : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (u v : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪u, latticeKinetic α f ha hfa hfb v⟫_ℂ =
      ⟪(latticeDeriv ^ α) u, lpBoundedDiag f ha hfa hfb ((latticeDeriv ^ α) v)⟫_ℂ := by
  have hadj : ContinuousLinearMap.adjoint (latticeDeriv ^ α) =
      (ContinuousLinearMap.adjoint latticeDeriv) ^ α := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  rw [latticeKinetic_apply, ← hadj, ContinuousLinearMap.adjoint_inner_right]

/-- Lower bound `a * ‖∇^α ψ‖² ≤ Re ⟪ψ, K ψ⟫` for `latticeKinetic`. -/
theorem mul_norm_sq_le_re_inner_latticeKinetic (α : ℕ) (f : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    a * ‖(latticeDeriv ^ α) ψ‖ ^ 2 ≤ (⟪ψ, latticeKinetic α f ha hfa hfb ψ⟫_ℂ).re := by
  rw [inner_latticeKinetic_eq]
  exact (re_inner_lpBoundedDiag_bounds f ha hfa hfb ((latticeDeriv ^ α) ψ)).1

/-- Nonnegativity `0 ≤ Re ⟪ψ, K ψ⟫` of the quadratic form of `latticeKinetic`. -/
theorem re_inner_latticeKinetic_nonneg (α : ℕ) (f : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    0 ≤ (⟪ψ, latticeKinetic α f ha hfa hfb ψ⟫_ℂ).re :=
  (mul_nonneg ha (sq_nonneg _)).trans
    (mul_norm_sq_le_re_inner_latticeKinetic α f ha hfa hfb ψ)

/-- Self-adjoint 1D lattice Hamiltonian on `ℓ²(ℤ)`:
`H = (∇†)^α f(x) ∇^α + V(x)` with domain `(lpRealDiag V).domain`, defined for any bounded kinetic
profile `0 ≤ a ≤ f(n) ≤ b` and any real potential `V : ℤ → ℝ` without upper-bound assumptions. -/
@[expose] def latticeHamiltonian (α : ℕ) (f V : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) :
    lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  boundedAddUnbounded (latticeKinetic α f ha hfa hfb) (lpRealDiag V)

/-- The domain of `latticeHamiltonian α f V ...` is `(lpRealDiag V).domain`. -/
@[simp]
theorem latticeHamiltonian_domain (α : ℕ) (f V : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) :
    (latticeHamiltonian α f V ha hfa hfb).domain = (lpRealDiag V).domain :=
  (rfl)

/-- Action of `latticeHamiltonian` on `u : (lpRealDiag V).domain`. -/
@[simp]
theorem latticeHamiltonian_apply (α : ℕ) (f V : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (u : (lpRealDiag V).domain) :
    latticeHamiltonian α f V ha hfa hfb u =
      latticeKinetic α f ha hfa hfb (u : lp (fun _ : ℤ ↦ ℂ) 2) + lpRealDiag V u :=
  (rfl)

/-- For unit kinetic profile `f = 1`, `latticeHamiltonian` equals `(∇† ∇)^α + V(x)`. -/
theorem latticeHamiltonian_const_one (α : ℕ) (V : ℤ → ℝ) :
    latticeHamiltonian α (fun _ : ℤ ↦ (1 : ℝ)) V zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) =
      boundedAddUnbounded (latticeLaplacian ^ α) (lpRealDiag V) := by
  rw [latticeHamiltonian, latticeKinetic_const_one]

/-- Every site ket `lpKet ℤ n` belongs to `(latticeHamiltonian α f V ...).domain`. -/
theorem lpKet_mem_latticeHamiltonian_domain (α : ℕ) (f V : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (n : ℤ) :
    lpKet ℤ n ∈ (latticeHamiltonian α f V ha hfa hfb).domain :=
  lpKet_mem_lpRealDiag_domain V n

/-- The domain of `latticeHamiltonian` is dense in `ℓ²(ℤ)` for every `V : ℤ → ℝ`. -/
theorem dense_latticeHamiltonian_domain (α : ℕ) (f V : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) :
    Dense ((latticeHamiltonian α f V ha hfa hfb).domain : Set (lp (fun _ : ℤ ↦ ℂ) 2)) :=
  dense_lpRealDiag_domain V

/-- `latticeHamiltonian` is self-adjoint on `ℓ²(ℤ)` for every `V : ℤ → ℝ`. -/
theorem isSelfAdjoint_latticeHamiltonian (α : ℕ) (f V : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) :
    IsSelfAdjoint (latticeHamiltonian α f V ha hfa hfb) :=
  isSelfAdjoint_boundedAddUnbounded (isSelfAdjoint_latticeKinetic α f ha hfa hfb)
    (isSelfAdjoint_lpRealDiag V) (dense_lpRealDiag_domain V)

/-- When `0 ≤ V n` for all `n : ℤ`, `latticeHamiltonian` is nonnegative (`IsNonnegative`). -/
theorem isNonnegative_latticeHamiltonian (α : ℕ) (f V : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (hV_nn : ∀ n, 0 ≤ V n) :
    (latticeHamiltonian α f V ha hfa hfb).IsNonnegative :=
  isNonnegative_boundedAddUnbounded (re_inner_latticeKinetic_nonneg α f ha hfa hfb)
    (isNonnegative_lpRealDiag hV_nn)

/-- Kinetic lower bound `a * ‖∇^α u‖² ≤ Re ⟪∇^α u, f ∇^α u⟫ ≤ Re ⟪u, H u⟫` on `D(H)` for any
nonnegative potential `V ≥ 0`. -/
theorem kinetic_le_latticeHamiltonian (α : ℕ) (f V : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (hV_nn : ∀ n, 0 ≤ V n)
    (u : (latticeHamiltonian α f V ha hfa hfb).domain) :
    a * ‖(latticeDeriv ^ α) (u : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 ≤
      (⟪(latticeDeriv ^ α) (u : lp (fun _ : ℤ ↦ ℂ) 2),
        lpBoundedDiag f ha hfa hfb ((latticeDeriv ^ α) (u : lp (fun _ : ℤ ↦ ℂ) 2))⟫_ℂ).re ∧
      (⟪(latticeDeriv ^ α) (u : lp (fun _ : ℤ ↦ ℂ) 2),
        lpBoundedDiag f ha hfa hfb ((latticeDeriv ^ α) (u : lp (fun _ : ℤ ↦ ℂ) 2))⟫_ℂ).re ≤
        (⟪(u : lp (fun _ : ℤ ↦ ℂ) 2), latticeHamiltonian α f V ha hfa hfb u⟫_ℂ).re := by
  refine ⟨(re_inner_lpBoundedDiag_bounds f ha hfa hfb _).1, ?_⟩
  rw [← inner_latticeKinetic_eq α f ha hfa hfb]
  exact re_inner_boundedAddUnbounded_ge (isNonnegative_lpRealDiag hV_nn) u

/-- Low-energy kinetic and Laplacian power bounds:
for `1 ≤ α`, `n ≤ α`, `0 < a ≤ f(k) ≤ b`, arbitrary `0 ≤ V(k)`, `0 ≤ ε`, and
`ψ_ε := lowEnergyProj H hH ε φ`:
1. `Re ⟪∇^α ψ_ε, f ∇^α ψ_ε⟫ ≤ ε * Re ⟪φ, ψ_ε⟫`
2. `a * Re ⟪ψ_ε, (∇† ∇)^α ψ_ε⟫ ≤ ε * Re ⟪φ, ψ_ε⟫`
3. `Re ⟪ψ_ε, (∇† ∇)^(α - n) ψ_ε⟫ ≤ (ε / a)^(1 - n / α) * Re ⟪φ, ψ_ε⟫`. -/
theorem re_inner_latticeLaplacian_pow_sub_lowEnergyProj_le {α n : ℕ} (hα : 1 ≤ α) (hn : n ≤ α)
    (f V : ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ k, a ≤ f k) (hfb : ∀ k, f k ≤ b)
    (hV_nn : ∀ k, 0 ≤ V k) {ε : ℝ} (hε : 0 ≤ ε) (φ : lp (fun _ : ℤ ↦ ℂ) 2) :
    let H := latticeHamiltonian α f V ha.le hfa hfb
    let hH := isSelfAdjoint_latticeHamiltonian α f V ha.le hfa hfb
    let ψ_ε := lowEnergyProj H hH ε φ
    (⟪(latticeDeriv ^ α) ψ_ε, lpBoundedDiag f ha.le hfa hfb ((latticeDeriv ^ α) ψ_ε)⟫_ℂ).re ≤
        ε * (⟪φ, ψ_ε⟫_ℂ).re ∧
      a * (⟪ψ_ε, (latticeLaplacian ^ α) ψ_ε⟫_ℂ).re ≤ ε * (⟪φ, ψ_ε⟫_ℂ).re ∧
      (⟪ψ_ε, (latticeLaplacian ^ (α - n)) ψ_ε⟫_ℂ).re ≤
        (ε / a) ^ (1 - (n : ℝ) / (α : ℝ)) * (⟪φ, ψ_ε⟫_ℂ).re := by
  intro H hH ψ_ε
  have hH0 := isNonnegative_latticeHamiltonian α f V ha.le hfa hfb hV_nn
  let u_ε : H.domain := ⟨ψ_ε, lowEnergyProj_mem_domain hH hH0 hε φ⟩
  have hE := re_inner_apply_lowEnergyProj_le hH hH0 hε φ
  have hkin := kinetic_le_latticeHamiltonian α f V ha.le hfa hfb hV_nn u_ε
  have hproj : ‖ψ_ε‖ ^ 2 = (⟪φ, ψ_ε⟫_ℂ).re := (re_inner_lowEnergyProj_self H hH ε φ).symm
  have hkin_norm := hkin.2.trans hE
  have hlap_norm : a * (⟪ψ_ε, (latticeLaplacian ^ α) ψ_ε⟫_ℂ).re ≤ ε * ‖ψ_ε‖ ^ 2 := by
    rw [re_inner_latticeLaplacian_pow]
    exact hkin.1.trans hkin_norm
  have hlap_sub := re_inner_normal_pow_sub_le_of_mul_le commute_adjoint_latticeDeriv hα hn ha hε
    ψ_ε hlap_norm
  rw [hproj] at hkin_norm hlap_norm hlap_sub
  exact ⟨hkin_norm, hlap_norm, hlap_sub⟩

/-- Lattice velocity operator on `ℓ²(ℤ)`:
`v = α (∇†)^(α - 1) (∇† f(x) + f(x) ∇) ∇^(α - 1)`. -/
def latticeVelocity (α : ℕ) (f : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (α : ℂ) • (((ContinuousLinearMap.adjoint latticeDeriv) ^ (α - 1)).comp
    ((((ContinuousLinearMap.adjoint latticeDeriv).comp (lpBoundedDiag f ha hfa hfb)) +
      ((lpBoundedDiag f ha hfa hfb).comp latticeDeriv)).comp (latticeDeriv ^ (α - 1))))

/-- `latticeVelocity` is self-adjoint on `ℓ²(ℤ)`. -/
theorem isSelfAdjoint_latticeVelocity (α : ℕ) (f : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) :
    IsSelfAdjoint (latticeVelocity α f ha hfa hfb) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint]
  have hα_star : star (α : ℂ) = (α : ℂ) := by simp
  have hadj_pow : ContinuousLinearMap.adjoint (latticeDeriv ^ (α - 1)) =
      (ContinuousLinearMap.adjoint latticeDeriv) ^ (α - 1) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  have hadj_adj :
      ContinuousLinearMap.adjoint ((ContinuousLinearMap.adjoint latticeDeriv) ^ (α - 1)) =
        latticeDeriv ^ (α - 1) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_adjoint]
  simp only [latticeVelocity, star_smul, hα_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, map_add, ContinuousLinearMap.adjoint_adjoint,
    adjoint_lpBoundedDiag, hadj_pow, hadj_adj, ContinuousLinearMap.comp_assoc, add_comm]

private lemma latticeDeriv_pow_mem_latticePos_domain (m : ℕ) {ψ : lp (fun _ : ℤ ↦ ℂ) 2}
    (hψ : ψ ∈ latticePos.domain) : (latticeDeriv ^ m) ψ ∈ latticePos.domain := by
  induction m with
  | zero => simpa using hψ
  | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact latticeDeriv_mem_latticePos_domain ih

private lemma adjoint_latticeDeriv_pow_mem_latticePos_domain (m : ℕ) {ψ : lp (fun _ : ℤ ↦ ℂ) 2}
    (hψ : ψ ∈ latticePos.domain) :
    ((ContinuousLinearMap.adjoint latticeDeriv) ^ m) ψ ∈ latticePos.domain := by
  induction m with
  | zero => simpa using hψ
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]; exact adjoint_latticeDeriv_mem_latticePos_domain ih

/-- `latticeKinetic` preserves `D(x)`. -/
theorem latticeKinetic_mem_latticePos_domain (α : ℕ) (f : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    {ψ : lp (fun _ : ℤ ↦ ℂ) 2} (hψ : ψ ∈ latticePos.domain) :
    latticeKinetic α f ha hfa hfb ψ ∈ latticePos.domain :=
  adjoint_latticeDeriv_pow_mem_latticePos_domain α
    (lpBoundedDiag_mem_lpRealDiag_domain _ f ha hfa hfb
      (latticeDeriv_pow_mem_latticePos_domain α hψ))

/-- Joint commutator domain `{ψ ∈ D(x) ∩ D(V) | V ψ ∈ D(x)}` on which both `x (H ψ)` and `H (x ψ)`
are defined in `ℓ²(ℤ)` for an arbitrary real potential `V : ℤ → ℝ`. -/
def latticeCommutatorDomain (V : ℤ → ℝ) : Submodule ℂ (lp (fun _ : ℤ ↦ ℂ) 2) :=
  latticePos.domain ⊓ (lpRealDiag V).domain ⊓ (lpRealDiag (fun n : ℤ ↦ (n : ℝ) * V n)).domain

/-- Characterization of `latticeCommutatorDomain V` as `{ψ | ψ ∈ D(x) ∧ ψ ∈ D(V) ∧ V ψ ∈ D(x)}`. -/
@[simp]
theorem mem_latticeCommutatorDomain_iff (V : ℤ → ℝ) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) :
    ψ ∈ latticeCommutatorDomain V ↔
      ψ ∈ latticePos.domain ∧ ∃ hV : ψ ∈ (lpRealDiag V).domain,
        lpRealDiag V ⟨ψ, hV⟩ ∈ latticePos.domain := by
  simp only [latticeCommutatorDomain, Submodule.mem_inf, mem_lpRealDiag_domain_iff,
    mem_latticePos_domain_iff]
  refine ⟨fun ⟨⟨hx, hV⟩, hnV⟩ ↦ ⟨hx, hV, hnV.mono' fun n ↦ le_of_eq ?_⟩,
    fun ⟨hx, hV, hVpos⟩ ↦ ⟨⟨hx, hV⟩, hVpos.mono' fun n ↦ le_of_eq ?_⟩⟩ <;>
    simp only [lpRealDiag_apply, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]

/-- Inclusion `latticeCommutatorDomain V ≤ latticePos.domain`. -/
theorem mem_latticePos_of_commutatorDomain {V : ℤ → ℝ} (ψ : latticeCommutatorDomain V) :
    ψ.1 ∈ latticePos.domain := (Submodule.mem_inf.mp (Submodule.mem_inf.mp ψ.2).1).1

/-- Inclusion `latticeCommutatorDomain V ≤ (lpRealDiag V).domain`. -/
theorem mem_lpRealDiag_of_commutatorDomain {V : ℤ → ℝ} (ψ : latticeCommutatorDomain V) :
    ψ.1 ∈ (lpRealDiag V).domain := (Submodule.mem_inf.mp (Submodule.mem_inf.mp ψ.2).1).2

/-- Every site ket `lpKet ℤ n` belongs to `latticeCommutatorDomain V` for every `V : ℤ → ℝ`. -/
theorem lpKet_mem_latticeCommutatorDomain (V : ℤ → ℝ) (n : ℤ) :
    lpKet ℤ n ∈ latticeCommutatorDomain V := by
  rw [latticeCommutatorDomain, Submodule.mem_inf, Submodule.mem_inf]
  exact ⟨⟨lpKet_mem_latticePos_domain n, lpKet_mem_lpRealDiag_domain V n⟩,
    lpKet_mem_lpRealDiag_domain (fun k : ℤ ↦ (k : ℝ) * V k) n⟩

/-- `latticeCommutatorDomain V` is dense in `ℓ²(ℤ)` for every `V : ℤ → ℝ`. -/
theorem dense_latticeCommutatorDomain (V : ℤ → ℝ) :
    Dense (latticeCommutatorDomain V : Set (lp (fun _ : ℤ ↦ ℂ) 2)) := by
  refine Dense.mono ?_ (dense_span_lpKet ℤ)
  change Submodule.span ℂ (Set.range (lpKet ℤ)) ≤ latticeCommutatorDomain V
  rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; exact lpKet_mem_latticeCommutatorDomain V n

/-- Whenever `V` is bounded (`0 ≤ V n ≤ b_V`), `latticeCommutatorDomain V = latticePos.domain`. -/
theorem latticeCommutatorDomain_eq_latticePos_domain_of_bounded (V : ℤ → ℝ) {b_V : ℝ}
    (hV_nn : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V) :
    latticeCommutatorDomain V = latticePos.domain := by
  ext ψ; rw [mem_latticeCommutatorDomain_iff]
  refine ⟨fun h ↦ h.1, fun hpos ↦ ⟨hpos, ?_⟩⟩
  have hV : ψ ∈ (lpRealDiag V).domain := by
    rw [mem_lpRealDiag_domain_iff]
    exact (lp.memℓp (lpBoundedDiag V le_rfl hV_nn hVb ψ)).mono' fun n ↦ le_of_eq (by simp)
  have heq : lpRealDiag V ⟨ψ, hV⟩ = lpBoundedDiag V le_rfl hV_nn hVb ψ := by ext n; simp
  exact ⟨hV, heq ▸ lpBoundedDiag_mem_lpRealDiag_domain _ V le_rfl hV_nn hVb hpos⟩

/-- For `ψ : latticeCommutatorDomain V`, `H ψ` belongs to `D(x)`. -/
theorem latticeHamiltonian_mem_latticePos_domain (α : ℕ) (f V : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (ψ : latticeCommutatorDomain V) :
    latticeHamiltonian α f V ha hfa hfb ⟨ψ.1, mem_lpRealDiag_of_commutatorDomain ψ⟩ ∈
      latticePos.domain := by
  obtain ⟨hx, _, hVpos⟩ := (mem_latticeCommutatorDomain_iff V ψ.1).mp ψ.2
  exact Submodule.add_mem _ (latticeKinetic_mem_latticePos_domain α f ha hfa hfb hx) hVpos

/-- For `ψ : latticeCommutatorDomain V`, `x ψ` belongs to `D(H) = D(V)`. -/
theorem latticePos_mem_latticeHamiltonian_domain (α : ℕ) (f V : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (ψ : latticeCommutatorDomain V) :
    latticePos ⟨ψ.1, mem_latticePos_of_commutatorDomain ψ⟩ ∈
      (latticeHamiltonian α f V ha hfa hfb).domain := by
  rw [latticeHamiltonian_domain, mem_lpRealDiag_domain_iff]
  refine ((mem_lpRealDiag_domain_iff _ ψ.1).mp (Submodule.mem_inf.mp ψ.2).2).mono' fun n ↦
    le_of_eq ?_
  simp only [latticePos_apply, Complex.ofReal_mul, Complex.ofReal_intCast]; ring_nf

private lemma latticePos_latticeDeriv_pow_comm (m : ℕ) (ψ : latticePos.domain) :
    latticePos ⟨(latticeDeriv ^ m) ψ.1, latticeDeriv_pow_mem_latticePos_domain m ψ.2⟩ -
      (latticeDeriv ^ m) (latticePos ψ) =
      (m : ℂ) • (Complex.I • (latticeDeriv ^ (m - 1)) ψ.1 - (latticeDeriv ^ m) ψ.1) := by
  have happly (k : ℕ) (v : lp (fun _ : ℤ ↦ ℂ) 2) :
      latticeDeriv ((latticeDeriv ^ k) v) = (latticeDeriv ^ (k + 1)) v := by
    rw [pow_succ', mul_apply_eq_comp]
  induction m with
  | zero => simp
  | succ m ih =>
    let u : latticePos.domain :=
      ⟨(latticeDeriv ^ m) ψ.1, latticeDeriv_pow_mem_latticePos_domain m ψ.2⟩
    have hlhs : latticePos ⟨(latticeDeriv ^ (m + 1)) ψ.1,
          latticeDeriv_pow_mem_latticePos_domain (m + 1) ψ.2⟩ =
        latticePos ⟨latticeDeriv u.1, latticeDeriv_mem_latticePos_domain u.2⟩ :=
      congrArg latticePos (Subtype.ext (happly m ψ.1).symm)
    have hstep : latticePos ⟨(latticeDeriv ^ (m + 1)) ψ.1,
            latticeDeriv_pow_mem_latticePos_domain (m + 1) ψ.2⟩ -
          (latticeDeriv ^ (m + 1)) (latticePos ψ) =
        (latticePos ⟨latticeDeriv u.1, latticeDeriv_mem_latticePos_domain u.2⟩ -
            latticeDeriv (latticePos u)) +
          latticeDeriv (latticePos u - (latticeDeriv ^ m) (latticePos ψ)) := by
      rw [hlhs, ← happly m (latticePos ψ), map_sub]; abel
    rw [hstep, latticePos_latticeDeriv_comm u, ih, map_smul, map_sub, map_smul]
    rcases m with _ | m
    · simp [u]
    · dsimp only [u]; simp only [Nat.add_sub_cancel, happly]; push_cast; module

private lemma latticePos_adjoint_latticeDeriv_pow_comm (m : ℕ) (ψ : latticePos.domain) :
    latticePos ⟨((ContinuousLinearMap.adjoint latticeDeriv) ^ m) ψ.1,
        adjoint_latticeDeriv_pow_mem_latticePos_domain m ψ.2⟩ -
      ((ContinuousLinearMap.adjoint latticeDeriv) ^ m) (latticePos ψ) =
      (m : ℂ) • (Complex.I • ((ContinuousLinearMap.adjoint latticeDeriv) ^ (m - 1)) ψ.1 +
        ((ContinuousLinearMap.adjoint latticeDeriv) ^ m) ψ.1) := by
  let D := ContinuousLinearMap.adjoint latticeDeriv
  have happly (k : ℕ) (v : lp (fun _ : ℤ ↦ ℂ) 2) : D ((D ^ k) v) = (D ^ (k + 1)) v := by
    rw [pow_succ', mul_apply_eq_comp]
  induction m with
  | zero => simp
  | succ m ih =>
    let u : latticePos.domain := ⟨(D ^ m) ψ.1, adjoint_latticeDeriv_pow_mem_latticePos_domain m ψ.2⟩
    have hlhs : latticePos ⟨(D ^ (m + 1)) ψ.1,
          adjoint_latticeDeriv_pow_mem_latticePos_domain (m + 1) ψ.2⟩ =
        latticePos ⟨D u.1, adjoint_latticeDeriv_mem_latticePos_domain u.2⟩ :=
      congrArg latticePos (Subtype.ext (happly m ψ.1).symm)
    have hstep : latticePos ⟨(D ^ (m + 1)) ψ.1,
            adjoint_latticeDeriv_pow_mem_latticePos_domain (m + 1) ψ.2⟩ -
          (D ^ (m + 1)) (latticePos ψ) =
        (latticePos ⟨D u.1, adjoint_latticeDeriv_mem_latticePos_domain u.2⟩ - D (latticePos u)) +
          D (latticePos u - (D ^ m) (latticePos ψ)) := by
      rw [hlhs, ← happly m (latticePos ψ), map_sub]; abel
    change latticePos ⟨(D ^ (m + 1)) ψ.1, _⟩ - (D ^ (m + 1)) (latticePos ψ) = _
    rw [hstep, latticePos_adjoint_latticeDeriv_comm u, ih, map_smul, map_add, map_smul]
    rcases m with _ | m
    · simp [u, D]
    · change Complex.I • u.1 + D u.1 +
          ((m + 1 : ℕ) : ℂ) • (Complex.I • D ((D ^ m) ψ.1) + D ((D ^ (m + 1)) ψ.1)) =
        ((m + 1 + 1 : ℕ) : ℂ) • (Complex.I • (D ^ (m + 1)) ψ.1 + (D ^ (m + 1 + 1)) ψ.1)
      dsimp only [u]; simp only [happly]; push_cast; module

private lemma neg_I_smul_latticePos_latticeKinetic_comm {α : ℕ} (hα : 1 ≤ α)
    (f : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (ψ : latticePos.domain) :
    (-Complex.I) •
      (latticePos ⟨latticeKinetic α f ha hfa hfb ψ.1,
          latticeKinetic_mem_latticePos_domain α f ha hfa hfb ψ.2⟩ -
        latticeKinetic α f ha hfa hfb (latticePos ψ)) =
      latticeVelocity α f ha hfa hfb ψ.1 := by
  let D := ContinuousLinearMap.adjoint latticeDeriv
  let F := lpBoundedDiag f ha hfa hfb
  let u : latticePos.domain :=
    ⟨(latticeDeriv ^ α) ψ.1, latticeDeriv_pow_mem_latticePos_domain α ψ.2⟩
  let w : latticePos.domain := ⟨F u.1, lpBoundedDiag_mem_lpRealDiag_domain _ f ha hfa hfb u.2⟩
  have h1 := latticePos_adjoint_latticeDeriv_pow_comm α w
  have h2 := congrArg (fun v ↦ (D ^ α) (F v)) (latticePos_latticeDeriv_pow_comm α ψ)
  have hF_comm : latticePos w - F (latticePos u) = 0 := by
    change lpRealDiag (fun n : ℤ ↦ (n : ℝ)) ⟨F u.1,
        lpBoundedDiag_mem_lpRealDiag_domain _ f ha hfa hfb u.2⟩ -
      F (lpRealDiag (fun n : ℤ ↦ (n : ℝ)) u) = 0
    rw [lpRealDiag_lpBoundedDiag_eq _ f ha hfa hfb u, sub_self]
  have hcomm_split :
      latticePos ⟨latticeKinetic α f ha hfa hfb ψ.1,
          latticeKinetic_mem_latticePos_domain α f ha hfa hfb ψ.2⟩ -
        latticeKinetic α f ha hfa hfb (latticePos ψ) =
      (α : ℂ) • (Complex.I • ((D ^ (α - 1)) (F ((latticeDeriv ^ α) ψ.1)) +
          (D ^ α) (F ((latticeDeriv ^ (α - 1)) ψ.1)))) := by
    have hsplit_main :
        latticePos ⟨latticeKinetic α f ha hfa hfb ψ.1,
            latticeKinetic_mem_latticePos_domain α f ha hfa hfb ψ.2⟩ -
          latticeKinetic α f ha hfa hfb (latticePos ψ) =
        (latticePos ⟨(D ^ α) w.1, adjoint_latticeDeriv_pow_mem_latticePos_domain α w.2⟩ -
            (D ^ α) (latticePos w)) +
          (D ^ α) (latticePos w - F (latticePos u)) +
          (D ^ α) (F (latticePos u - (latticeDeriv ^ α) (latticePos ψ))) := by
      change latticePos ⟨(D ^ α) w.1, adjoint_latticeDeriv_pow_mem_latticePos_domain α w.2⟩ -
          (D ^ α) (F ((latticeDeriv ^ α) (latticePos ψ))) = _
      rw [map_sub, map_sub, map_sub]; dsimp only [u]; abel
    rw [hsplit_main]
    change (latticePos ⟨((ContinuousLinearMap.adjoint latticeDeriv) ^ α) w.1,
            adjoint_latticeDeriv_pow_mem_latticePos_domain α w.2⟩ -
          ((ContinuousLinearMap.adjoint latticeDeriv) ^ α) (latticePos w)) +
        (D ^ α) (latticePos w - F (latticePos u)) +
        (D ^ α) (F (latticePos ⟨(latticeDeriv ^ α) ψ.1,
            latticeDeriv_pow_mem_latticePos_domain α ψ.2⟩ -
          (latticeDeriv ^ α) (latticePos ψ))) = _
    rw [h1, hF_comm, map_zero, add_zero, h2, map_smul, map_smul, map_sub, map_sub, map_smul,
      map_smul]
    dsimp only [w, D]; module
  have hIα : (-Complex.I) * (α : ℂ) * Complex.I = (α : ℂ) := by
    calc (-Complex.I) * (α : ℂ) * Complex.I = (α : ℂ) * (-(Complex.I * Complex.I)) := by ring
      _ = (α : ℂ) := by rw [Complex.I_mul_I, neg_neg, mul_one]
  rw [hcomm_split, smul_smul, smul_smul, hIα]
  have hα_succ : α - 1 + 1 = α := Nat.sub_add_cancel hα
  have hD_succ : D ^ α = (D ^ (α - 1)).comp D := by
    conv_lhs => rw [← hα_succ, pow_succ, ContinuousLinearMap.mul_def]
  have hL_succ : latticeDeriv ^ α = latticeDeriv.comp (latticeDeriv ^ (α - 1)) := by
    conv_lhs => rw [← hα_succ, pow_succ', ContinuousLinearMap.mul_def]
  simp only [latticeVelocity, smul_apply, ContinuousLinearMap.comp_apply, add_apply]
  congr 1
  change (D ^ (α - 1)) (F ((latticeDeriv ^ α) ψ.1)) +
      (D ^ α) (F ((latticeDeriv ^ (α - 1)) ψ.1)) =
    (D ^ (α - 1)) (D (F ((latticeDeriv ^ (α - 1)) ψ.1)) +
      F (latticeDeriv ((latticeDeriv ^ (α - 1)) ψ.1)))
  rw [hD_succ, hL_succ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_add,
    add_comm]

/-- **Repaired lattice velocity commutator identity**:
for `1 ≤ α`, arbitrary `V : ℤ → ℝ`, and `ψ ∈ latticeCommutatorDomain V`,
`-i [x, H] ψ = latticeVelocity α f ha hfa hfb ψ`. The boundary terms `∓ α (∇†)^α f ∇^α` from
`[x, ∇] = i - ∇` and `[x, ∇†] = i + ∇†` cancel identically, as does `[x, V(x)]`. -/
theorem neg_I_smul_latticePos_latticeHamiltonian_comm {α : ℕ} (hα : 1 ≤ α)
    (f V : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (ψ : latticeCommutatorDomain V) :
    (-Complex.I) •
      (latticePos ⟨latticeHamiltonian α f V ha hfa hfb
            ⟨ψ.1, mem_lpRealDiag_of_commutatorDomain ψ⟩,
          latticeHamiltonian_mem_latticePos_domain α f V ha hfa hfb ψ⟩ -
        latticeHamiltonian α f V ha hfa hfb
          ⟨latticePos ⟨ψ.1, mem_latticePos_of_commutatorDomain ψ⟩,
            latticePos_mem_latticeHamiltonian_domain α f V ha hfa hfb ψ⟩) =
      latticeVelocity α f ha hfa hfb ψ.1 := by
  obtain ⟨_, _, hVpos⟩ := (mem_latticeCommutatorDomain_iff V ψ.1).mp ψ.2
  let ψ_pos : latticePos.domain := ⟨ψ.1, mem_latticePos_of_commutatorDomain ψ⟩
  let ψ_V : (lpRealDiag V).domain := ⟨ψ.1, mem_lpRealDiag_of_commutatorDomain ψ⟩
  let xψ_V : (lpRealDiag V).domain :=
    ⟨latticePos ψ_pos, latticePos_mem_latticeHamiltonian_domain α f V ha hfa hfb ψ⟩
  have hV_cancel : latticePos ⟨lpRealDiag V ψ_V, hVpos⟩ - lpRealDiag V xψ_V = 0 := by
    ext n
    simp only [lp.coeFn_sub, Pi.sub_apply, latticePos_apply, lpRealDiag_apply, lp.coeFn_zero,
      Pi.zero_apply, xψ_V]
    ring
  have hadd_pos :
      latticePos ⟨latticeHamiltonian α f V ha hfa hfb ψ_V,
          latticeHamiltonian_mem_latticePos_domain α f V ha hfa hfb ψ⟩ =
        latticePos ⟨latticeKinetic α f ha hfa hfb ψ.1,
            latticeKinetic_mem_latticePos_domain α f ha hfa hfb ψ_pos.2⟩ +
          latticePos ⟨lpRealDiag V ψ_V, hVpos⟩ := by
    have harg : (⟨latticeHamiltonian α f V ha hfa hfb ψ_V,
        latticeHamiltonian_mem_latticePos_domain α f V ha hfa hfb ψ⟩ : latticePos.domain) =
        ⟨latticeKinetic α f ha hfa hfb ψ.1,
            latticeKinetic_mem_latticePos_domain α f ha hfa hfb ψ_pos.2⟩ +
          ⟨lpRealDiag V ψ_V, hVpos⟩ := Subtype.ext rfl
    rw [harg]; exact latticePos.map_add _ _
  have hH_xψ :
      latticeHamiltonian α f V ha hfa hfb
        ⟨latticePos ψ_pos, latticePos_mem_latticeHamiltonian_domain α f V ha hfa hfb ψ⟩ =
      latticeKinetic α f ha hfa hfb (latticePos ψ_pos) + lpRealDiag V xψ_V := (rfl)
  have hsplit :
      latticePos ⟨latticeHamiltonian α f V ha hfa hfb ψ_V,
          latticeHamiltonian_mem_latticePos_domain α f V ha hfa hfb ψ⟩ -
        latticeHamiltonian α f V ha hfa hfb
          ⟨latticePos ψ_pos, latticePos_mem_latticeHamiltonian_domain α f V ha hfa hfb ψ⟩ =
      latticePos ⟨latticeKinetic α f ha hfa hfb ψ.1,
          latticeKinetic_mem_latticePos_domain α f ha hfa hfb ψ_pos.2⟩ -
        latticeKinetic α f ha hfa hfb (latticePos ψ_pos) := by
    rw [hadd_pos, hH_xψ]
    calc (latticePos ⟨latticeKinetic α f ha hfa hfb ψ.1, _⟩ +
            latticePos ⟨lpRealDiag V ψ_V, hVpos⟩) -
          (latticeKinetic α f ha hfa hfb (latticePos ψ_pos) + lpRealDiag V xψ_V)
        = (latticePos ⟨latticeKinetic α f ha hfa hfb ψ.1, _⟩ -
            latticeKinetic α f ha hfa hfb (latticePos ψ_pos)) +
          (latticePos ⟨lpRealDiag V ψ_V, hVpos⟩ - lpRealDiag V xψ_V) := by abel
      _ = _ := by rw [hV_cancel, add_zero]
  change (-Complex.I) • (latticePos ⟨latticeHamiltonian α f V ha hfa hfb ψ_V, _⟩ -
    latticeHamiltonian α f V ha hfa hfb ⟨latticePos ψ_pos, _⟩) = _
  rw [hsplit]
  exact neg_I_smul_latticePos_latticeKinetic_comm hα f ha hfa hfb ψ_pos

/-- Unscaled commutator form `[x, H] ψ = i • latticeVelocity α f ha hfa hfb ψ` on
`latticeCommutatorDomain V`. -/
theorem latticePos_latticeHamiltonian_comm {α : ℕ} (hα : 1 ≤ α)
    (f V : ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (ψ : latticeCommutatorDomain V) :
    latticePos ⟨latticeHamiltonian α f V ha hfa hfb
          ⟨ψ.1, mem_lpRealDiag_of_commutatorDomain ψ⟩,
        latticeHamiltonian_mem_latticePos_domain α f V ha hfa hfb ψ⟩ -
      latticeHamiltonian α f V ha hfa hfb
        ⟨latticePos ⟨ψ.1, mem_latticePos_of_commutatorDomain ψ⟩,
          latticePos_mem_latticeHamiltonian_domain α f V ha hfa hfb ψ⟩ =
      Complex.I • latticeVelocity α f ha hfa hfb ψ.1 := by
  have h := congrArg (fun v ↦ Complex.I • v)
    (neg_I_smul_latticePos_latticeHamiltonian_comm hα f V ha hfa hfb ψ)
  simpa [smul_smul, Complex.I_mul_I] using h

/-- **Source erratum counterexample (`arXiv:2310.02856v1` Section 3,
line 428)**: Eq. (3.13) states `i [x, H] = α (∇†)^{α - 1} (∇† f + f ∇) ∇^{α - 1}` with `+i`
instead of `-i`. For `α = 1`, `f = 1`, `V = 0`, and `ψ = |0⟩`:
`i [x, H] |0⟩ ≠ (∇† + ∇) |0⟩`, whereas `-i [x, H] |0⟩ = (∇† + ∇) |0⟩`. -/
theorem erratum_lattice_commutator_sign_counterexample :
    let f : ℤ → ℝ := fun _ ↦ 1
    let V : ℤ → ℝ := fun _ ↦ 0
    let ψ : latticeCommutatorDomain V := ⟨lpKet ℤ 0, lpKet_mem_latticeCommutatorDomain V 0⟩
    let lhs := Complex.I •
      (latticePos ⟨latticeHamiltonian 1 f V zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
            ⟨ψ.1, mem_lpRealDiag_of_commutatorDomain ψ⟩,
          latticeHamiltonian_mem_latticePos_domain 1 f V zero_le_one (fun _ ↦ le_rfl)
            (fun _ ↦ le_rfl) ψ⟩ -
        latticeHamiltonian 1 f V zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
          ⟨latticePos ⟨ψ.1, mem_latticePos_of_commutatorDomain ψ⟩,
            latticePos_mem_latticeHamiltonian_domain 1 f V zero_le_one (fun _ ↦ le_rfl)
              (fun _ ↦ le_rfl) ψ⟩)
    let rhs := latticeVelocity 1 f zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ψ.1
    lhs ≠ rhs := by
  intro f V ψ lhs rhs h_eq
  have hneg := neg_I_smul_latticePos_latticeHamiltonian_comm le_rfl f V zero_le_one
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ψ
  have hsum : lhs + (-Complex.I) •
      (latticePos ⟨latticeHamiltonian 1 f V zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
            ⟨ψ.1, mem_lpRealDiag_of_commutatorDomain ψ⟩,
          latticeHamiltonian_mem_latticePos_domain 1 f V zero_le_one (fun _ ↦ le_rfl)
            (fun _ ↦ le_rfl) ψ⟩ -
        latticeHamiltonian 1 f V zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
          ⟨latticePos ⟨ψ.1, mem_latticePos_of_commutatorDomain ψ⟩,
            latticePos_mem_latticeHamiltonian_domain 1 f V zero_le_one (fun _ ↦ le_rfl)
              (fun _ ↦ le_rfl) ψ⟩) = 0 := by
    dsimp only [lhs]; rw [← add_smul, add_neg_cancel, zero_smul]
  rw [hneg, h_eq, ← two_smul ℂ rhs] at hsum
  have hrhs0 : rhs = 0 := (smul_eq_zero.mp hsum).resolve_left (by norm_num)
  have hcoord := congrArg (fun φ : lp (fun _ : ℤ ↦ ℂ) 2 ↦ φ 1) hrhs0
  have hid : lpBoundedDiag f zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) =
      ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2) :=
    ContinuousLinearMap.ext fun φ ↦ lp.ext <| funext fun m ↦
      (lpBoundedDiag_apply _ _ _ _ φ m).trans (by simp [f])
  have hvel : latticeVelocity 1 f zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) =
      ContinuousLinearMap.adjoint latticeDeriv + latticeDeriv := by
    simp only [latticeVelocity, Nat.sub_self, pow_zero, Nat.cast_one, one_smul, hid,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
    rfl
  have h1 : rhs 1 = Complex.I := by
    change (latticeVelocity 1 f zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (lpKet ℤ 0)) 1 =
      Complex.I
    rw [hvel, add_apply, adjoint_latticeDeriv_lpKet, latticeDeriv_lpKet]
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub,
      Pi.sub_apply, smul_eq_mul]
    rw [show (0 + 1 : ℤ) = 1 by omega, lpKet_apply_self,
      lpKet_apply_ne (by decide : (1 : ℤ) ≠ 0), lpKet_apply_ne (by decide : (1 : ℤ) ≠ 0 - 1)]
    ring
  rw [h1] at hcoord
  exact Complex.I_ne_zero hcoord

/-- **Main 1D lattice low-energy velocity bound**:
for `1 ≤ α`, `0 < a ≤ f(n) ≤ b`, **arbitrary** nonnegative potential `0 ≤ V(n)` (no upper bound on
`V`), `0 ≤ ε`, any `t : ℝ`, and any `φ ∈ ℓ²(ℤ)`, with `H := latticeHamiltonian α f V ha.le hfa hfb`
and `ψ_ε := lowEnergyProj H hH ε φ`:
`‖⟪φ, ℙ_ε v(t) ℙ_ε φ⟫_ℂ‖ ≤ 2 α √b a^{(1 - α)/(2 α)} ε^{1 - 1/(2 α)} Re ⟪φ, ℙ_ε φ⟫`. -/
theorem norm_inner_lowEnergyProj_heisenbergObs_latticeVelocity_le {α : ℕ} (hα : 1 ≤ α)
    (f V : ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (hV_nn : ∀ n, 0 ≤ V n) {ε : ℝ} (hε : 0 ≤ ε)
    (t : ℝ) (φ : lp (fun _ : ℤ ↦ ℂ) 2) :
    let H := latticeHamiltonian α f V ha.le hfa hfb
    let hH := isSelfAdjoint_latticeHamiltonian α f V ha.le hfa hfb
    let ψ_ε := lowEnergyProj H hH ε φ
    ‖⟪φ, lowEnergyProj H hH ε
        (heisenbergObs H hH (latticeVelocity α f ha.le hfa hfb) t
          (lowEnergyProj H hH ε φ))⟫_ℂ‖ ≤
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        ε ^ (1 - 1 / (2 * (α : ℝ))) * (⟪φ, ψ_ε⟫_ℂ).re := by
  intro H hH ψ_ε
  let U_t := timeEvolution H hH t
  let ψ_t := U_t ψ_ε
  rw [inner_lowEnergyProj_heisenbergObs_eq H hH (latticeVelocity α f ha.le hfa hfb) t ε φ]
  change ‖⟪ψ_t, latticeVelocity α f ha.le hfa hfb ψ_t⟫_ℂ‖ ≤ _
  have hcomm_U : lowEnergyProj H hH ε (U_t φ) = ψ_t :=
    (congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦ T φ)
      (commute_timeEvolution_lowEnergyProj H hH t ε).eq).symm
  have hnorm_proj : (⟪U_t φ, lowEnergyProj H hH ε (U_t φ)⟫_ℂ).re = (⟪φ, ψ_ε⟫_ℂ).re := by
    rw [re_inner_lowEnergyProj_self H hH ε (U_t φ), hcomm_U,
      norm_timeEvolution_apply H hH t ψ_ε, re_inner_lowEnergyProj_self H hH ε φ]
  have hbd := re_inner_latticeLaplacian_pow_sub_lowEnergyProj_le hα hα
    f V ha hfa hfb hV_nn hε (U_t φ)
  have hbd0 : (⟪(latticeDeriv ^ α) ψ_t,
      lpBoundedDiag f ha.le hfa hfb ((latticeDeriv ^ α) ψ_t)⟫_ℂ).re ≤
      ε * (⟪φ, ψ_ε⟫_ℂ).re := by
    have h0 := hbd.1; rwa [hnorm_proj, hcomm_U] at h0
  have hbd1 : (⟪ψ_t, (latticeLaplacian ^ (α - 1)) ψ_t⟫_ℂ).re ≤
      (ε / a) ^ (1 - (1 : ℝ) / (α : ℝ)) * (⟪φ, ψ_ε⟫_ℂ).re := by
    have h1 := hbd.2.2; rwa [hnorm_proj, hcomm_U, Nat.cast_one] at h1
  have hα_succ : α - 1 + 1 = α := Nat.sub_add_cancel hα
  have hD_succ : (ContinuousLinearMap.adjoint latticeDeriv) ^ α =
      ((ContinuousLinearMap.adjoint latticeDeriv) ^ (α - 1)).comp
        (ContinuousLinearMap.adjoint latticeDeriv) := by
    conv_lhs => rw [← hα_succ, pow_succ, ContinuousLinearMap.mul_def]
  have hL_succ : latticeDeriv ^ α = latticeDeriv.comp (latticeDeriv ^ (α - 1)) := by
    conv_lhs => rw [← hα_succ, pow_succ', ContinuousLinearMap.mul_def]
  have hadj_pow : ContinuousLinearMap.adjoint (latticeDeriv ^ (α - 1)) =
      (ContinuousLinearMap.adjoint latticeDeriv) ^ (α - 1) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  let F := lpBoundedDiag f ha.le hfa hfb
  let uα : lp (fun _ : ℤ ↦ ℂ) 2 := (latticeDeriv ^ α) ψ_t
  let u1 : lp (fun _ : ℤ ↦ ℂ) 2 := (latticeDeriv ^ (α - 1)) ψ_t
  have huα_eq : latticeDeriv u1 = uα := by
    dsimp only [u1, uα]; rw [hL_succ, ContinuousLinearMap.comp_apply]
  have hvel_split :
      ⟪ψ_t, latticeVelocity α f ha.le hfa hfb ψ_t⟫_ℂ =
        (α : ℂ) * (⟪uα, F u1⟫_ℂ + ⟪u1, F uα⟫_ℂ) := by
    simp only [latticeVelocity, smul_apply, ContinuousLinearMap.comp_apply, add_apply,
      map_add, inner_smul_right, inner_add_right]
    congr 1
    have hterm1 : ⟪ψ_t, ((ContinuousLinearMap.adjoint latticeDeriv) ^ (α - 1))
          (ContinuousLinearMap.adjoint latticeDeriv (F u1))⟫_ℂ = ⟪uα, F u1⟫_ℂ := by
      have hadjα : ContinuousLinearMap.adjoint (latticeDeriv ^ α) =
          (ContinuousLinearMap.adjoint latticeDeriv) ^ α := by
        rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
      rw [← ContinuousLinearMap.comp_apply, ← hD_succ, ← hadjα,
        ContinuousLinearMap.adjoint_inner_right]
    have hterm2 : ⟪ψ_t, ((ContinuousLinearMap.adjoint latticeDeriv) ^ (α - 1))
          (F (latticeDeriv u1))⟫_ℂ = ⟪u1, F uα⟫_ℂ := by
      rw [← hadj_pow, ContinuousLinearMap.adjoint_inner_right, huα_eq]
    exact congrArg₂ (· + ·) hterm1 hterm2
  have hnorm_sym : ‖⟪u1, F uα⟫_ℂ‖ = ‖⟪uα, F u1⟫_ℂ‖ := by
    have heq : ⟪u1, F uα⟫_ℂ = conj ⟪uα, F u1⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_lpBoundedDiag, inner_conj_symm]
    rw [heq, RCLike.norm_conj]
  have hcs := norm_inner_lpBoundedDiag_le_sqrt f ha.le hfa hfb uα u1
  have hb_nn : 0 ≤ b := le_trans ha.le ((hfa 0).trans (hfb 0))
  have hre_u1 : (⟪u1, F u1⟫_ℂ).re ≤
      b * (ε / a) ^ (1 - (1 : ℝ) / (α : ℝ)) * (⟪φ, ψ_ε⟫_ℂ).re := by
    have h1 := (re_inner_lpBoundedDiag_bounds f ha.le hfa hfb u1).2
    have hu1_sq : ‖u1‖ ^ 2 ≤ (ε / a) ^ (1 - (1 : ℝ) / (α : ℝ)) * (⟪φ, ψ_ε⟫_ℂ).re := by
      simpa only [u1, re_inner_latticeLaplacian_pow] using hbd1
    simpa only [mul_assoc] using h1.trans (mul_le_mul_of_nonneg_left hu1_sq hb_nn)
  have hre_u1_nn : 0 ≤ (⟪u1, F u1⟫_ℂ).re :=
    (mul_nonneg ha.le (sq_nonneg _)).trans (re_inner_lpBoundedDiag_bounds f ha.le hfa hfb u1).1
  have hre_proj_nn : 0 ≤ (⟪φ, ψ_ε⟫_ℂ).re := by
    rw [re_inner_lowEnergyProj_self H hH ε φ]; exact sq_nonneg _
  have hα_ne : (α : ℝ) ≠ 0 := (Nat.cast_pos.mpr hα).ne'
  have hprod : (⟪uα, F uα⟫_ℂ).re * (⟪u1, F u1⟫_ℂ).re ≤
      (b * a ^ ((1 - (α : ℝ)) / (α : ℝ)) * ε ^ (2 - 1 / (α : ℝ))) * ((⟪φ, ψ_ε⟫_ℂ).re) ^ 2 := by
    have hexp_eq : 1 + (1 - (1 : ℝ) / (α : ℝ)) = 2 - 1 / (α : ℝ) := by ring
    have ha_pow : (ε / a) ^ (1 - (1 : ℝ) / (α : ℝ)) =
        a ^ ((1 - (α : ℝ)) / (α : ℝ)) * ε ^ (1 - (1 : ℝ) / (α : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hε (inv_nonneg.mpr ha.le),
        Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, mul_comm]
      congr 1; congr 1; field_simp [hα_ne]; ring
    have hε_mul : ε * ε ^ (1 - (1 : ℝ) / (α : ℝ)) = ε ^ (2 - 1 / (α : ℝ)) := by
      rcases hε.eq_or_lt with rfl | hε_pos
      · have hpos1 : (0 : ℝ) < 2 - 1 / (α : ℝ) := by
          have h1 : (1 : ℝ) / (α : ℝ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr hα)]; exact_mod_cast hα
          linarith
        rw [zero_mul, Real.zero_rpow hpos1.ne']
      · rw [← Real.rpow_one_add' hε_pos.le (by
          have h1 : (1 : ℝ) / (α : ℝ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr hα)]; exact_mod_cast hα
          linarith), hexp_eq]
    calc (⟪uα, F uα⟫_ℂ).re * (⟪u1, F u1⟫_ℂ).re
        ≤ (ε * (⟪φ, ψ_ε⟫_ℂ).re) *
            (b * (ε / a) ^ (1 - (1 : ℝ) / (α : ℝ)) * (⟪φ, ψ_ε⟫_ℂ).re) :=
          mul_le_mul hbd0 hre_u1 hre_u1_nn (mul_nonneg hε hre_proj_nn)
      _ = b * (ε * (ε / a) ^ (1 - (1 : ℝ) / (α : ℝ))) * ((⟪φ, ψ_ε⟫_ℂ).re) ^ 2 := by ring
      _ = (b * a ^ ((1 - (α : ℝ)) / (α : ℝ)) * ε ^ (2 - 1 / (α : ℝ))) *
            ((⟪φ, ψ_ε⟫_ℂ).re) ^ 2 := by
          rw [ha_pow, show ε * (a ^ ((1 - (α : ℝ)) / (α : ℝ)) * ε ^ (1 - (1 : ℝ) / (α : ℝ))) =
            a ^ ((1 - (α : ℝ)) / (α : ℝ)) * (ε * ε ^ (1 - (1 : ℝ) / (α : ℝ))) by ring, hε_mul]
          ring
  have hsqrt_le : Real.sqrt ((⟪uα, F uα⟫_ℂ).re * (⟪u1, F u1⟫_ℂ).re) ≤
      Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        ε ^ (1 - 1 / (2 * (α : ℝ))) * (⟪φ, ψ_ε⟫_ℂ).re := by
    refine (Real.sqrt_le_sqrt hprod).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hre_proj_nn,
      Real.sqrt_mul (by positivity), Real.sqrt_mul hb_nn,
      Real.sqrt_eq_rpow (a ^ _), ← Real.rpow_mul ha.le,
      Real.sqrt_eq_rpow (ε ^ _), ← Real.rpow_mul hε]
    congr 1; congr 1
    · congr 1; congr 1; field_simp [hα_ne]
    · congr 1; field_simp [hα_ne]
  calc ‖⟪ψ_t, latticeVelocity α f ha.le hfa hfb ψ_t⟫_ℂ‖
      = ‖(α : ℂ)‖ * ‖⟪uα, F u1⟫_ℂ + ⟪u1, F uα⟫_ℂ‖ := by rw [hvel_split, norm_mul]
    _ ≤ (α : ℝ) * (‖⟪uα, F u1⟫_ℂ‖ + ‖⟪u1, F uα⟫_ℂ‖) := by
        rw [Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg _)
    _ = 2 * (α : ℝ) * ‖⟪uα, F u1⟫_ℂ‖ := by rw [hnorm_sym]; ring
    _ ≤ 2 * (α : ℝ) * Real.sqrt ((⟪uα, F uα⟫_ℂ).re * (⟪u1, F u1⟫_ℂ).re) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ 2 * (α : ℝ) * (Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
          ε ^ (1 - 1 / (2 * (α : ℝ))) * (⟪φ, ψ_ε⟫_ℂ).re) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = 2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
          ε ^ (1 - 1 / (2 * (α : ℝ))) * (⟪φ, ψ_ε⟫_ℂ).re := by ring

/-- Bounded specialization of `latticeHamiltonian` when `0 ≤ V(n) ≤ b_V` for all `n : ℤ`. -/
def latticeHamiltonianBounded (α : ℕ) (f V : ℤ → ℝ) {a b b_V : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (hV_nn : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  latticeKinetic α f ha hfa hfb + lpBoundedDiag V le_rfl hV_nn hVb

/-- `latticeHamiltonianBounded` is self-adjoint as a bounded operator on `ℓ²(ℤ)`. -/
@[simp]
theorem isSelfAdjoint_latticeHamiltonianBounded (α : ℕ) (f V : ℤ → ℝ) {a b b_V : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (hV_nn : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V) :
    IsSelfAdjoint (latticeHamiltonianBounded α f V ha hfa hfb hV_nn hVb) :=
  (isSelfAdjoint_latticeKinetic α f ha hfa hfb).add
    (isSelfAdjoint_lpBoundedDiag V le_rfl hV_nn hVb)

/-- When `0 ≤ V(n) ≤ b_V`, `latticeHamiltonian` coincides with `(latticeHamiltonianBounded ...)`
viewed as an everywhere-defined partial map on `⊤`. -/
theorem latticeHamiltonian_eq_toPMap_top_of_bounded (α : ℕ) (f V : ℤ → ℝ) {a b b_V : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (hV_nn : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V) :
    latticeHamiltonian α f V ha hfa hfb =
      ((latticeHamiltonianBounded α f V ha hfa hfb hV_nn hVb :
        lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)).toPMap ⊤ := by
  have hle : latticeHamiltonian α f V ha hfa hfb ≤
      ((latticeHamiltonianBounded α f V ha hfa hfb hV_nn hVb :
        lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)).toPMap ⊤ :=
    ⟨le_top, fun u y huy ↦ by
      let uV : (lpRealDiag V).domain := ⟨u.1, u.2⟩
      ext n
      change (latticeKinetic α f ha hfa hfb u.1 + lpRealDiag V uV) n =
        (latticeKinetic α f ha hfa hfb y.1 + lpBoundedDiag V le_rfl hV_nn hVb y.1) n
      simp only [lp.coeFn_add, Pi.add_apply, lpRealDiag_apply, lpBoundedDiag_apply, uV, ← huy]⟩
  have hdom : (latticeHamiltonian α f V ha hfa hfb).domain = ⊤ :=
    le_antisymm le_top fun ψ _ ↦ by
      rw [latticeHamiltonian_domain, mem_lpRealDiag_domain_iff]
      exact (lp.memℓp (lpBoundedDiag V le_rfl hV_nn hVb ψ)).mono' fun n ↦ le_of_eq (by simp)
  exact LinearPMap.eq_of_le_of_domain_eq hle hdom

private lemma latticeHamiltonianBounded_mem_latticePos_domain (α : ℕ) (f V : ℤ → ℝ) {a b b_V : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (hV_nn : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V)
    {ψ : lp (fun _ : ℤ ↦ ℂ) 2} (hψ : ψ ∈ latticePos.domain) :
    latticeHamiltonianBounded α f V ha hfa hfb hV_nn hVb ψ ∈ latticePos.domain :=
  Submodule.add_mem _ (latticeKinetic_mem_latticePos_domain α f ha hfa hfb hψ)
    (lpBoundedDiag_mem_lpRealDiag_domain _ V le_rfl hV_nn hVb hψ)

private lemma neg_I_smul_latticePos_latticeHamiltonianBounded_comm {α : ℕ} (hα : 1 ≤ α)
    (f V : ℤ → ℝ) {a b b_V : ℝ} (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (hV_nn : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V) (ψ : latticePos.domain) :
    (-Complex.I) •
      (latticePos ⟨latticeHamiltonianBounded α f V ha hfa hfb hV_nn hVb ψ.1,
          latticeHamiltonianBounded_mem_latticePos_domain α f V ha hfa hfb hV_nn hVb ψ.2⟩ -
        latticeHamiltonianBounded α f V ha hfa hfb hV_nn hVb (latticePos ψ)) =
      latticeVelocity α f ha hfa hfb ψ.1 := by
  have hmem : ψ.1 ∈ latticeCommutatorDomain V := by
    rw [latticeCommutatorDomain_eq_latticePos_domain_of_bounded V hV_nn hVb]; exact ψ.2
  let ψc : latticeCommutatorDomain V := ⟨ψ.1, hmem⟩
  have h1 : (⟨latticeHamiltonianBounded α f V ha hfa hfb hV_nn hVb ψ.1,
      latticeHamiltonianBounded_mem_latticePos_domain α f V ha hfa hfb hV_nn hVb ψ.2⟩ :
      latticePos.domain) =
      ⟨latticeHamiltonian α f V ha hfa hfb ⟨ψc.1, mem_lpRealDiag_of_commutatorDomain ψc⟩,
        latticeHamiltonian_mem_latticePos_domain α f V ha hfa hfb ψc⟩ := by
    apply Subtype.ext; ext n
    change (latticeKinetic α f ha hfa hfb ψ.1 + lpBoundedDiag V le_rfl hV_nn hVb ψ.1) n =
      (latticeKinetic α f ha hfa hfb ψc.1 +
        lpRealDiag V ⟨ψc.1, mem_lpRealDiag_of_commutatorDomain ψc⟩) n
    simp only [lp.coeFn_add, Pi.add_apply, lpBoundedDiag_apply, lpRealDiag_apply, ψc]
  have h2 : latticeHamiltonianBounded α f V ha hfa hfb hV_nn hVb (latticePos ψ) =
      latticeHamiltonian α f V ha hfa hfb
        ⟨latticePos ⟨ψc.1, mem_latticePos_of_commutatorDomain ψc⟩,
          latticePos_mem_latticeHamiltonian_domain α f V ha hfa hfb ψc⟩ := by
    let xψV : (lpRealDiag V).domain :=
      ⟨latticePos ⟨ψc.1, mem_latticePos_of_commutatorDomain ψc⟩,
        latticePos_mem_latticeHamiltonian_domain α f V ha hfa hfb ψc⟩
    ext n
    change (latticeKinetic α f ha hfa hfb (latticePos ψ) +
        lpBoundedDiag V le_rfl hV_nn hVb (latticePos ψ)) n =
      (latticeKinetic α f ha hfa hfb (latticePos ⟨ψc.1, _⟩) + lpRealDiag V xψV) n
    simp only [lp.coeFn_add, Pi.add_apply, lpBoundedDiag_apply, lpRealDiag_apply, xψV, ψc]
  rw [h1, h2]
  exact neg_I_smul_latticePos_latticeHamiltonian_comm hα f V ha hfa hfb ψc

private lemma timeEvolution_latticeHamiltonian_eq_of_bounded (α : ℕ) (f V : ℤ → ℝ)
    {a b b_V : ℝ} (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (hV_nn : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V) (t : ℝ) :
    timeEvolution (latticeHamiltonian α f V ha hfa hfb)
        (isSelfAdjoint_latticeHamiltonian α f V ha hfa hfb) t =
      timeEvolution
        ((latticeHamiltonianBounded α f V ha hfa hfb hV_nn hVb :
          lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2).toPMap ⊤)
        (LinearPMap.isSelfAdjoint_toPMap_top
          (isSelfAdjoint_latticeHamiltonianBounded α f V ha hfa hfb hV_nn hVb)) t := by
  have heq := latticeHamiltonian_eq_toPMap_top_of_bounded α f V ha hfa hfb hV_nn hVb
  exact (show ∀ (P : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
      (hP : IsSelfAdjoint P), latticeHamiltonian α f V ha hfa hfb = P →
      timeEvolution (latticeHamiltonian α f V ha hfa hfb)
        (isSelfAdjoint_latticeHamiltonian α f V ha hfa hfb) t = timeEvolution P hP t by
    rintro _ hP rfl; congr 1) _ _ heq

/-- Domain invariance of `latticePos` under unitary evolution by `latticeHamiltonian` when
`0 ≤ V(n) ≤ b_V`. -/
theorem timeEvolution_latticeHamiltonian_mem_latticePos_domain {α : ℕ} (hα : 1 ≤ α)
    (f V : ℤ → ℝ) {a b b_V : ℝ} (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (hV_nn : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V)
    (ψ₀ : latticePos.domain) (t : ℝ) :
    timeEvolution (latticeHamiltonian α f V ha hfa hfb)
      (isSelfAdjoint_latticeHamiltonian α f V ha hfa hfb) t ψ₀.1 ∈
      latticePos.domain := by
  rw [timeEvolution_latticeHamiltonian_eq_of_bounded α f V ha hfa hfb hV_nn hVb t]
  exact timeEvolution_mem_lpRealDiag_domain
    (isSelfAdjoint_latticeHamiltonianBounded α f V ha hfa hfb hV_nn hVb)
    (fun _ hψ ↦ latticeHamiltonianBounded_mem_latticePos_domain α f V ha hfa hfb hV_nn hVb hψ)
    (neg_I_smul_latticePos_latticeHamiltonianBounded_comm hα f V ha hfa hfb hV_nn hVb) ψ₀ t

/-- **1D Lattice Ehrenfest theorem** (bounded potential `0 ≤ V(n) ≤ b_V`): for `1 ≤ α` and
`ψ₀ ∈ D(x)`, `s ↦ ⟪ψ_s, x ψ_s⟫` has derivative `⟪ψ_t, v ψ_t⟫` at every `t : ℝ`. -/
theorem hasDerivAt_inner_timeEvolution_latticePos {α : ℕ} (hα : 1 ≤ α)
    (f V : ℤ → ℝ) {a b b_V : ℝ} (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (hV_nn : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V)
    (ψ₀ : latticePos.domain) (t : ℝ) :
    let H := latticeHamiltonian α f V ha hfa hfb
    let hH := isSelfAdjoint_latticeHamiltonian α f V ha hfa hfb
    let ψ_t := timeEvolution H hH t ψ₀.1
    HasDerivAt
      (fun s : ℝ ↦ ⟪timeEvolution H hH s ψ₀.1,
        latticePos ⟨timeEvolution H hH s ψ₀.1,
          timeEvolution_latticeHamiltonian_mem_latticePos_domain hα f V ha hfa hfb hV_nn hVb
            ψ₀ s⟩⟫_ℂ)
      ⟪ψ_t, latticeVelocity α f ha hfa hfb ψ_t⟫_ℂ t := by
  intro H hH ψ_t
  let H_bd := latticeHamiltonianBounded α f V ha hfa hfb hV_nn hVb
  have hH_bd := isSelfAdjoint_latticeHamiltonianBounded α f V ha hfa hfb hV_nn hVb
  have hdom_bd : ∀ ψ ∈ (lpRealDiag (fun n : ℤ ↦ (n : ℝ))).domain,
      H_bd ψ ∈ (lpRealDiag (fun n : ℤ ↦ (n : ℝ))).domain :=
    fun _ hψ ↦ latticeHamiltonianBounded_mem_latticePos_domain α f V ha hfa hfb hV_nn hVb hψ
  have hcomm_bd := neg_I_smul_latticePos_latticeHamiltonianBounded_comm hα f V ha hfa hfb hV_nn hVb
  have hd := hasDerivAt_inner_timeEvolution_lpRealDiag hH_bd hdom_bd hcomm_bd ψ₀ t
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · have hs : timeEvolution H hH s ψ₀.1 =
        timeEvolution ((H_bd : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2).toPMap ⊤)
          (LinearPMap.isSelfAdjoint_toPMap_top hH_bd) s ψ₀.1 :=
      congrArg (fun T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 ↦ T ψ₀.1)
        (timeEvolution_latticeHamiltonian_eq_of_bounded α f V ha hfa hfb hV_nn hVb s)
    have hpos_eq : latticePos ⟨timeEvolution H hH s ψ₀.1,
        timeEvolution_latticeHamiltonian_mem_latticePos_domain hα f V ha hfa hfb hV_nn hVb ψ₀ s⟩ =
        lpRealDiag (fun n : ℤ ↦ (n : ℝ))
          ⟨_, timeEvolution_mem_lpRealDiag_domain hH_bd hdom_bd hcomm_bd ψ₀ s⟩ :=
      congrArg latticePos (Subtype.ext hs)
    exact congrArg₂ (⟪·, ·⟫_ℂ) hs hpos_eq
  · dsimp only [ψ_t, H_bd]
    rw [timeEvolution_latticeHamiltonian_eq_of_bounded α f V ha hfa hfb hV_nn hVb t]

/-- **Schrödinger-picture 1D lattice Ehrenfest + low-energy velocity bound** for bounded `0 ≤
V(n) ≤ b_V` and `ℙ_ε φ ∈ D(x)`. -/
theorem hasDerivAt_and_bound_inner_latticePos_lowEnergyProj {α : ℕ} (hα : 1 ≤ α)
    (f V : ℤ → ℝ) {a b b_V : ℝ} (ha : 0 < a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b)
    (hV_nn : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V) {ε : ℝ} (hε : 0 ≤ ε)
    (φ : lp (fun _ : ℤ ↦ ℂ) 2)
    (hdom : lowEnergyProj (latticeHamiltonian α f V ha.le hfa hfb)
      (isSelfAdjoint_latticeHamiltonian α f V ha.le hfa hfb) ε φ ∈ latticePos.domain)
    (t : ℝ) :
    let H := latticeHamiltonian α f V ha.le hfa hfb
    let hH := isSelfAdjoint_latticeHamiltonian α f V ha.le hfa hfb
    let ψ_ε := lowEnergyProj H hH ε φ
    let ψ_t := timeEvolution H hH t ψ_ε
    HasDerivAt
        (fun s : ℝ ↦ ⟪timeEvolution H hH s ψ_ε,
          latticePos ⟨timeEvolution H hH s ψ_ε,
            timeEvolution_latticeHamiltonian_mem_latticePos_domain hα f V ha.le hfa hfb hV_nn hVb
              ⟨ψ_ε, hdom⟩ s⟩⟫_ℂ)
        ⟪ψ_t, latticeVelocity α f ha.le hfa hfb ψ_t⟫_ℂ t ∧
      ‖⟪ψ_t, latticeVelocity α f ha.le hfa hfb ψ_t⟫_ℂ‖ ≤
        2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
          ε ^ (1 - 1 / (2 * (α : ℝ))) * (⟪φ, ψ_ε⟫_ℂ).re := by
  intro H hH ψ_ε ψ_t
  refine ⟨hasDerivAt_inner_timeEvolution_latticePos hα f V ha.le hfa hfb hV_nn hVb ⟨ψ_ε, hdom⟩ t,
    ?_⟩
  have hbd := norm_inner_lowEnergyProj_heisenbergObs_latticeVelocity_le hα f V ha hfa hfb hV_nn
    hε t φ
  dsimp only at hbd
  rwa [inner_lowEnergyProj_heisenbergObs_eq] at hbd

end LatticeHamiltonianAndBounds

/-! ### 3. Single-Band Hopping Model, Plane-Wave Dispersion, and Unbounded-`V` Witness -/

section SingleBandHopping

/-- Single-band hopping Hamiltonian on `ℓ²(ℤ)`:
`H = ∑_n (c_n |n⟩⟨n| - |n+1⟩⟨n| - |n⟩⟨n+1|)` implemented as `∇† ∇ + (c(x) - 2)` on
`(lpRealDiag (fun n ↦ c n - 2)).domain` for an arbitrary real sequence `c : ℤ → ℝ`. -/
@[expose] def singleBandHopping (c : ℤ → ℝ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  boundedAddUnbounded latticeLaplacian (lpRealDiag (fun n : ℤ ↦ c n - 2))

/-- The domain of `singleBandHopping c` is `(lpRealDiag (fun n ↦ c n - 2)).domain`. -/
@[simp]
theorem singleBandHopping_domain (c : ℤ → ℝ) :
    (singleBandHopping c).domain = (lpRealDiag (fun n : ℤ ↦ c n - 2)).domain := (rfl)

/-- Coordinate formula `(H ψ) n = c_n ψ_n - ψ_{n+1} - ψ_{n-1}` matching Eq.
for any `ψ : (singleBandHopping c).domain`. -/
@[simp, grind =]
theorem singleBandHopping_apply (c : ℤ → ℝ) (ψ : (singleBandHopping c).domain) (n : ℤ) :
    singleBandHopping c ψ n =
      (c n : ℂ) * (ψ : lp (fun _ : ℤ ↦ ℂ) 2) n -
        (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n + 1) - (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n - 1) := by
  let ψ' : (lpRealDiag (fun k : ℤ ↦ c k - 2)).domain := ⟨ψ.1, ψ.2⟩
  change (latticeLaplacian ψ.1 + lpRealDiag (fun k : ℤ ↦ c k - 2) ψ') n = _
  rw [lp.coeFn_add, Pi.add_apply, latticeLaplacian_apply, lpRealDiag_apply]
  dsimp only [ψ']; push_cast; ring

/-- Every site ket `lpKet ℤ m` belongs to `(singleBandHopping c).domain`. -/
theorem lpKet_mem_singleBandHopping_domain (c : ℤ → ℝ) (m : ℤ) :
    lpKet ℤ m ∈ (singleBandHopping c).domain :=
  lpKet_mem_lpRealDiag_domain (fun n : ℤ ↦ c n - 2) m

/-- Action of `singleBandHopping c` on a site ket: `H |m⟩ = c_m |m⟩ - |m - 1⟩ - |m + 1⟩`. -/
theorem singleBandHopping_lpKet (c : ℤ → ℝ) (m : ℤ) :
    singleBandHopping c ⟨lpKet ℤ m, lpKet_mem_singleBandHopping_domain c m⟩ =
      (c m : ℂ) • lpKet ℤ m - lpKet ℤ (m - 1) - lpKet ℤ (m + 1) := by
  ext n
  simp only [singleBandHopping_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  by_cases h0 : n = m
  · subst h0
    rw [lpKet_apply_self, lpKet_apply_ne (by omega : n + 1 ≠ n),
      lpKet_apply_ne (by omega : n - 1 ≠ n), lpKet_apply_ne (by omega : n ≠ n - 1),
      lpKet_apply_ne (by omega : n ≠ n + 1)]
  · by_cases hm1 : n = m - 1
    · subst hm1
      rw [lpKet_apply_ne h0, lpKet_apply_self, lpKet_apply_ne (by omega : m - 1 - 1 ≠ m),
        lpKet_apply_ne (by omega : m - 1 ≠ m + 1), show m - 1 + 1 = m by omega, lpKet_apply_self]
      ring
    · by_cases hp1 : n = m + 1
      · subst hp1
        rw [lpKet_apply_ne h0, lpKet_apply_self, lpKet_apply_ne (by omega : m + 1 + 1 ≠ m),
          lpKet_apply_ne hm1, show m + 1 - 1 = m by omega, lpKet_apply_self]
        ring
      · rw [lpKet_apply_ne h0, lpKet_apply_ne (by omega : n + 1 ≠ m),
          lpKet_apply_ne (by omega : n - 1 ≠ m), lpKet_apply_ne hm1, lpKet_apply_ne hp1]
        ring

/-- Identification of `singleBandHopping c` with
`latticeHamiltonian 1 (fun _ ↦ 1) (fun n ↦ c n - 2)`. -/
theorem singleBandHopping_eq_latticeHamiltonian (c : ℤ → ℝ) :
    singleBandHopping c =
      latticeHamiltonian 1 (fun _ : ℤ ↦ (1 : ℝ)) (fun n : ℤ ↦ c n - 2) zero_le_one
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) := by
  rw [singleBandHopping, latticeHamiltonian_const_one, pow_one]

/-- `singleBandHopping c` is self-adjoint on `ℓ²(ℤ)` for every `c : ℤ → ℝ`. -/
theorem isSelfAdjoint_singleBandHopping (c : ℤ → ℝ) :
    IsSelfAdjoint (singleBandHopping c) := by
  rw [singleBandHopping_eq_latticeHamiltonian]
  exact isSelfAdjoint_latticeHamiltonian 1 _ _ zero_le_one _ _

/-- When `2 ≤ c n` for all `n : ℤ`, `singleBandHopping c` is nonnegative (`IsNonnegative`). -/
theorem isNonnegative_singleBandHopping {c : ℤ → ℝ} (hc2 : ∀ n, 2 ≤ c n) :
    (singleBandHopping c).IsNonnegative := by
  rw [singleBandHopping_eq_latticeHamiltonian]
  exact isNonnegative_latticeHamiltonian 1 _ _ zero_le_one _ _ (fun n ↦ sub_nonneg.mpr (hc2 n))

/-- Low-energy velocity bound specialized to `singleBandHopping c`:
for **every** `c : ℤ → ℝ` satisfying `∀ n, 2 ≤ c n` (with no upper bound on `c`), `0 ≤ ε`,
`t : ℝ`, and `φ ∈ ℓ²(ℤ)`:
`‖⟪φ, ℙ_ε (∇† + ∇)(t) ℙ_ε φ⟫_ℂ‖ ≤ 2 √ε Re ⟪φ, ℙ_ε φ⟫`. -/
theorem norm_inner_singleBandHopping_lowEnergy_le (c : ℤ → ℝ) (hc2 : ∀ n, 2 ≤ c n)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) (φ : lp (fun _ : ℤ ↦ ℂ) 2) :
    let H := singleBandHopping c
    let hH := isSelfAdjoint_singleBandHopping c
    let ψ_ε := lowEnergyProj H hH ε φ
    ‖⟪φ, lowEnergyProj H hH ε
        (heisenbergObs H hH (ContinuousLinearMap.adjoint latticeDeriv + latticeDeriv) t
          (lowEnergyProj H hH ε φ))⟫_ℂ‖ ≤
      2 * Real.sqrt ε * (⟪φ, ψ_ε⟫_ℂ).re := by
  intro H hH ψ_ε
  have hid : lpBoundedDiag (fun _ : ℤ ↦ (1 : ℝ)) zero_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) =
      ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2) :=
    ContinuousLinearMap.ext fun φ₀ ↦ lp.ext <| funext fun m ↦
      (lpBoundedDiag_apply _ _ _ _ φ₀ m).trans (by simp)
  have hvel : latticeVelocity 1 (fun _ : ℤ ↦ (1 : ℝ)) zero_le_one (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) = ContinuousLinearMap.adjoint latticeDeriv + latticeDeriv := by
    simp only [latticeVelocity, Nat.sub_self, pow_zero, Nat.cast_one, one_smul, hid,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]; rfl
  have hbd := norm_inner_lowEnergyProj_heisenbergObs_latticeVelocity_le (α := 1) le_rfl
    (fun _ ↦ 1) (fun n ↦ c n - 2) zero_lt_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun n ↦ sub_nonneg.mpr (hc2 n)) hε t φ
  simp only [Nat.cast_one, Real.sqrt_one, mul_one, sub_self, zero_div, Real.rpow_zero] at hbd
  rw [show (1 : ℝ) - 1 / 2 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow, hvel] at hbd
  have heq := singleBandHopping_eq_latticeHamiltonian c
  have htr : ∀ (P : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (hP : IsSelfAdjoint P),
      P = singleBandHopping c →
      ‖⟪φ, lowEnergyProj P hP ε (heisenbergObs P hP
          (ContinuousLinearMap.adjoint latticeDeriv + latticeDeriv) t
          (lowEnergyProj P hP ε φ))⟫_ℂ‖ ≤ 2 * Real.sqrt ε * (⟪φ, lowEnergyProj P hP ε φ⟫_ℂ).re →
      ‖⟪φ, lowEnergyProj H hH ε (heisenbergObs H hH
          (ContinuousLinearMap.adjoint latticeDeriv + latticeDeriv) t
          (lowEnergyProj H hH ε φ))⟫_ℂ‖ ≤
        2 * Real.sqrt ε * (⟪φ, ψ_ε⟫_ℂ).re := by
    rintro _ hP rfl h; obtain rfl : hP = hH := Subsingleton.elim _ _; exact h
  exact htr _ _ heq.symm hbd

/-- Plane-wave eigenfunction `k ↦ e^{i k n}` on `ℤ`. -/
def latticePlaneWave (k : ℝ) (n : ℤ) : ℂ := Complex.exp (Complex.I * (k : ℂ) * (n : ℂ))

/-- Pointwise unfolding of `latticePlaneWave`. -/
@[simp]
theorem latticePlaneWave_apply (k : ℝ) (n : ℤ) :
    latticePlaneWave k n = Complex.exp (Complex.I * (k : ℂ) * (n : ℂ)) := (rfl)

/-- Plane-wave eigenvalue relation for the constant-potential single-band hopping operator `c = 2`:
`2 φ_n - φ_{n+1} - φ_{n-1} = 2 (1 - cos k) φ_n`. -/
theorem latticePlaneWave_dispersion (k : ℝ) (n : ℤ) :
    2 * latticePlaneWave k n - latticePlaneWave k (n + 1) - latticePlaneWave k (n - 1) =
      ((2 * (1 - Real.cos k) : ℝ) : ℂ) * latticePlaneWave k n := by
  have hadd : latticePlaneWave k (n + 1) =
      Complex.exp (Complex.I * (k : ℂ)) * latticePlaneWave k n := by
    simp only [latticePlaneWave, Int.cast_add, Int.cast_one, mul_add, mul_one, Complex.exp_add]
    ring
  have hsub : latticePlaneWave k (n - 1) =
      Complex.exp (-Complex.I * (k : ℂ)) * latticePlaneWave k n := by
    simp only [latticePlaneWave, Int.cast_sub, Int.cast_one, mul_sub, mul_one,
      Complex.exp_sub, neg_mul]
    rw [div_eq_mul_inv, ← Complex.exp_neg]; ring
  have hcos : Complex.exp (Complex.I * (k : ℂ)) + Complex.exp (-Complex.I * (k : ℂ)) =
      2 * (Real.cos k : ℂ) := by
    rw [mul_comm Complex.I (k : ℂ), neg_mul, mul_comm Complex.I (k : ℂ), ← neg_mul,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  rw [hadd, hsub]
  calc 2 * latticePlaneWave k n - Complex.exp (Complex.I * (k : ℂ)) * latticePlaneWave k n -
        Complex.exp (-Complex.I * (k : ℂ)) * latticePlaneWave k n
      = (2 - (Complex.exp (Complex.I * (k : ℂ)) + Complex.exp (-Complex.I * (k : ℂ)))) *
          latticePlaneWave k n := by ring
    _ = (2 - 2 * (Real.cos k : ℂ)) * latticePlaneWave k n := by rw [hcos]
    _ = ((2 * (1 - Real.cos k) : ℝ) : ℂ) * latticePlaneWave k n := by push_cast; ring

/-- Group velocity `d/dk (2 (1 - cos k)) = 2 sin k`. -/
theorem hasDerivAt_singleBandDispersion (k : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * (1 - Real.cos x)) (2 * Real.sin k) k := by
  simpa using ((hasDerivAt_const k 1).sub (Real.hasDerivAt_cos k)).const_mul 2

/-- **Intended-domain non-vacuity witness** on `ℓ²(ℤ)` with genuinely non-constant kinetic profile
`f(n) = 1 + (n² + 1)⁻¹` (`a = 1`, `b = 2`) and **unbounded** repulsive harmonic confining potential
`V(n) = n²` (`∀ n, 0 ≤ V(n)`, `¬ BddAbove (range V)`): at `α = 2`, `ε = 34`, and `φ = |0⟩`, the
low-energy projection `ℙ_ε |0⟩` is nonzero and satisfies the 1D lattice velocity bound for all
`t : ℝ`. -/
theorem exists_lattice_lowEnergy_witness :
    let f : ℤ → ℝ := fun n ↦ 1 + ((n : ℝ) ^ 2 + 1)⁻¹
    let V : ℤ → ℝ := fun n ↦ (n : ℝ) ^ 2
    have hfa : ∀ n, 1 ≤ f n := fun n ↦ le_add_of_nonneg_right (inv_nonneg.mpr (by positivity))
    have hfb : ∀ n, f n ≤ 2 := fun n ↦ by
      linarith [inv_le_one_of_one_le₀ (by linarith [sq_nonneg (n : ℝ)] : (1 : ℝ) ≤ (n : ℝ) ^ 2 + 1)]
    let H := latticeHamiltonian 2 f V zero_le_one hfa hfb
    let hH := isSelfAdjoint_latticeHamiltonian 2 f V zero_le_one hfa hfb
    f 0 ≠ f 1 ∧ (∀ n, 0 ≤ V n) ∧ ¬ BddAbove (Set.range V) ∧
      lowEnergyProj H hH 34 (lpKet ℤ 0) ≠ 0 ∧
      ∀ t : ℝ, ‖⟪lpKet ℤ 0, lowEnergyProj H hH 34
          (heisenbergObs H hH (latticeVelocity 2 f zero_le_one hfa hfb) t
            (lowEnergyProj H hH 34 (lpKet ℤ 0)))⟫_ℂ‖ ≤
        2 * (2 : ℝ) * Real.sqrt 2 * (1 : ℝ) ^ ((1 - (2 : ℝ)) / (2 * (2 : ℝ))) *
          (34 : ℝ) ^ (1 - 1 / (2 * (2 : ℝ))) *
          (⟪lpKet ℤ 0, lowEnergyProj H hH 34 (lpKet ℤ 0)⟫_ℂ).re := by
  intro f V hfa hfb H hH
  have hV_nn : ∀ n, 0 ≤ V n := fun n ↦ sq_nonneg (n : ℝ)
  have hf_nc : f 0 ≠ f 1 := by dsimp only [f]; norm_num
  have hV_unbd : ¬ BddAbove (Set.range V) := by
    rw [not_bddAbove_iff]; intro M
    let m : ℤ := Int.ceil (max M 0) + 1
    refine ⟨V m, ⟨m, rfl⟩, ?_⟩
    have hm1 : max M 0 + 1 ≤ (m : ℝ) := by
      dsimp only [m]; push_cast; linarith [Int.le_ceil (max M 0)]
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith [le_max_right M 0]
    have hsq : (m : ℝ) ≤ V m := by dsimp only [V]; nlinarith
    linarith [le_max_left M 0]
  let u₀ : H.domain := ⟨lpKet ℤ 0, lpKet_mem_latticeHamiltonian_domain 2 f V zero_le_one hfa hfb 0⟩
  have hbound : (⟪(u₀ : lp (fun _ : ℤ ↦ ℂ) 2), H u₀⟫_ℂ).re <
      34 * ‖(u₀ : lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 := by
    change (⟪lpKet ℤ 0, latticeKinetic 2 f zero_le_one hfa hfb (lpKet ℤ 0) +
      lpRealDiag V ⟨lpKet ℤ 0, lpKet_mem_lpRealDiag_domain V 0⟩⟫_ℂ).re < 34 * ‖lpKet ℤ 0‖ ^ 2
    rw [norm_lpKet, one_pow, mul_one, lpRealDiag_lpKet, show V 0 = 0 by simp [V],
      Complex.ofReal_zero, zero_smul, add_zero, inner_latticeKinetic_eq]
    have hkin_le := (re_inner_lpBoundedDiag_bounds f zero_le_one hfa hfb
      ((latticeDeriv ^ 2) (lpKet ℤ 0))).2
    have hnorm_D : ∀ ψ : lp (fun _ : ℤ ↦ ℂ) 2, ‖latticeDeriv ψ‖ ≤ 2 * ‖ψ‖ := fun ψ ↦ by
      change ‖(-Complex.I) • (lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ - ψ)‖ ≤ 2 * ‖ψ‖
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_lpShiftEquiv_apply]; ring)
    have hnorm2 : ‖(latticeDeriv ^ 2) (lpKet ℤ 0)‖ ≤ 4 := by
      rw [pow_two, mul_apply_eq_comp]
      exact (hnorm_D _).trans ((mul_le_mul_of_nonneg_left (hnorm_D _) zero_le_two).trans_eq
        (by rw [norm_lpKet]; norm_num))
    have hsq16 := pow_le_pow_left₀ (norm_nonneg _) hnorm2 2
    linarith
  exact ⟨hf_nc, hV_nn, hV_unbd, lowEnergyProj_ne_zero_of_re_inner_lt hH u₀ hbound,
    fun t ↦ norm_inner_lowEnergyProj_heisenbergObs_latticeVelocity_le (by norm_num) f V
      zero_lt_one hfa hfb hV_nn (by norm_num) t (lpKet ℤ 0)⟩

end SingleBandHopping

end Papers.arxiv_2310_02856
end
