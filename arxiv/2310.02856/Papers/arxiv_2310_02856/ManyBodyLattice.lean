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

public import Papers.arxiv_2310_02856.ManyBodyKinematics

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Many-Body Lattice Energy Budgets, Typical Velocity Bounds, and Propagation Time

This module formalizes Section 4 of `arXiv:2310.02856v1` on the `N`-particle configuration Hilbert
space `ℓ²(Fin N → ℤ) = lp (fun _ : Fin N → ℤ ↦ ℂ) 2` in Lean under standard Lean axioms. Building
on `ManyBodyKinematics`, we prove the low-energy single-particle kinetic budget without any upper
bound on the nonnegative potential `V`, the repaired single-particle, arbitrary-subset, and typical
low-energy velocity bounds (in both the sharp `√b` form and the `b`-prefactor form), the root-mean-
square expectation comparison, the mean-displacement propagation-time lower bound, the three-way
prefactor/exponent erratum counterexample, and a genuine unbounded-potential non-vacuity witness.

## Main declarations

* **Extensive energy and low-energy kinetic budget**:
  `extensiveEnergy`, `extensiveEnergy_apply`, `kinetic_le_manyBodyHamiltonianOp`,
  `manyBody_lowEnergy_kinetic_budget_op`, `manyBody_lowEnergy_kinetic_budget`,
  `manyBody_timeEvolution_kinetic_budget_op`, `manyBody_timeEvolution_kinetic_budget`.
* **Single-particle velocity bounds**:
  `norm_inner_manyBodyVelocity_le_sqrt_kinetic`,
  `norm_inner_manyBodyVelocity_le_sqrt_laplacian`,
  `manyBody_single_particle_velocity_bound_sharp`,
  `manyBody_single_particle_velocity_bound_b_form`.
* **Typical velocity, subset velocity, RMS inequality, and propagation time**:
  `manyBodyTypicalVelocity`, `manyBodyTypicalVelocity_apply`,
  `manyBody_subset_velocity_bound_sharp_op`, `manyBody_subset_velocity_bound_sharp`,
  `manyBody_subset_velocity_bound_b_form`,
  `manyBody_typical_velocity_bound_sharp_op`, `manyBody_typical_velocity_bound_sharp`,
  `manyBody_typical_velocity_bound_b_form`,
  `manyBody_extensive_typical_velocity_bound_sharp`,
  `manyBody_extensive_typical_velocity_bound_b_form`,
  `re_inner_sq_le_re_inner_self_sq`,
  `manyBody_propagation_time_lower_bound`.
* **Source erratum counterexample and unbounded-potential witness**:
  `erratum_manyBody_vtyp_prefactor_counterexample`,
  `exists_manyBody_unbounded_potential_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 553–605 and line 627):
* Extensive energy `\mathcal{E} = N \epsilon` and low-energy kinetic budget
  `\sum_i \epsilon_i \le \langle H \rangle \le \mathcal{E}` (lines 553–565).
* Repaired single-particle velocity bounds (lines 578–587).
* Typical velocity definition and concave maximization (`\label{eq:vtyp}`,
  lines 588–593), arbitrary particle-subset velocity bound (line 627), Footnote 1 RMS inequality
  `\langle v \rangle^2 \le \langle v^2 \rangle` (line 604), and mean-displacement propagation-time
  lower bound `T \ge L / v_{\mathrm{typ}}` (line 604).

## Formalization Notes

* **Dropped `2 \alpha` prefactor and extra `1 / a` division in single-particle and typical velocity
  bounds** (`main.tex` lines 579, 586, 589, and 592 `\label{eq:vtypbound}`): line 579 omits `\alpha`
  from `[x_i, H] = i v_i`; line 586 retains `a^{(1-\alpha)/(2\alpha)}` while substituting
  `\langle (\nabla_i^\dagger \nabla_i)^\alpha \rangle = \epsilon_i / a` a second time; and line 592
  further drops the factor `2 \alpha`, writing
  `v_{\mathrm{typ}} \le b a^{1/\alpha - 3/2} (\mathcal{E} / N)^{1 - 1/(2\alpha)}`. All three
  displays (and even `2 \alpha` times line 592) are simultaneously refuted on a normalized low-
  energy product state in `ℓ²(Fin 2 → ℤ)` by `erratum_manyBody_vtyp_prefactor_counterexample`.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal LinearPMap

namespace Papers.arxiv_2310_02856

/-! ### 1. Extensive Energy and Low-Energy Kinetic Budget -/

section KineticBudget

/-- Extensive low-energy threshold `ℰ = N * ε` (`main.tex` line 554). -/
def extensiveEnergy (N : ℕ) (ε : ℝ) : ℝ := (N : ℝ) * ε

/-- Definitional unfolding of `extensiveEnergy`. -/
theorem extensiveEnergy_def (N : ℕ) (ε : ℝ) : extensiveEnergy N ε = (N : ℝ) * ε := (rfl)

/-- Evaluation of `extensiveEnergy N ε`. -/
@[simp]
theorem extensiveEnergy_apply (N : ℕ) (ε : ℝ) : extensiveEnergy N ε = (N : ℝ) * ε := (rfl)

/-- Domain-level kinetic sandwich for `manyBodyHamiltonianOp` with any nonnegative potential
operator `V`: the sum of `a * Re ⟪u, Δ_i^α u⟫` is bounded by the sum of single-particle kinetic
expectations `Re ⟪∇_i^α u, F_i ∇_i^α u⟫`, which is bounded by `Re ⟪u, H u⟫`. -/
theorem kinetic_le_manyBodyHamiltonianOp (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    {V : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2}
    (hV_nn : V.IsNonnegative)
    (u : (manyBodyHamiltonianOp N α f ha hfa hfb V).domain) :
    ∑ i : Fin N,
        a * (⟪(u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2),
          ((manyBodyLaplacian N i) ^ α) (u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2)⟫_ℂ).re ≤
      ∑ i : Fin N,
        (⟪((manyBodyDeriv N i) ^ α) (u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2),
          manyBodyHoppingWeight N f ha hfa hfb i
            (((manyBodyDeriv N i) ^ α) (u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2))⟫_ℂ).re ∧
    ∑ i : Fin N,
        (⟪((manyBodyDeriv N i) ^ α) (u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2),
          manyBodyHoppingWeight N f ha hfa hfb i
            (((manyBodyDeriv N i) ^ α) (u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2))⟫_ℂ).re ≤
      (⟪(u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2),
        manyBodyHamiltonianOp N α f ha hfa hfb V u⟫_ℂ).re := by
  have hsum :
      ∑ i : Fin N,
          (⟪((manyBodyDeriv N i) ^ α) (u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2),
            manyBodyHoppingWeight N f ha hfa hfb i
              (((manyBodyDeriv N i) ^ α) (u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2))⟫_ℂ).re =
        (⟪(u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2),
          manyBodyKinetic N α f ha hfa hfb (u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2)⟫_ℂ).re := by
    rw [inner_manyBodyKinetic_eq_sum, Complex.re_sum]
  rw [hsum]
  exact ⟨sum_mul_re_inner_manyBodyLaplacian_le_kinetic N α f ha hfa hfb u.1,
    re_inner_boundedAddUnbounded_ge hV_nn u⟩

/-- **Low-energy kinetic budget for general nonnegative operator potentials**: for `0 ≤ ℰ`,
densely defined self-adjoint `V ≥ 0`, and
`ψ_ℰ := lowEnergyProj H hH ℰ φ`,
`∑_i a Re ⟪ψ_ℰ, Δ_i^α ψ_ℰ⟫ ≤ ∑_i Re ⟪∇_i^α ψ_ℰ, F_i ∇_i^α ψ_ℰ⟫ ≤ Re ⟪ψ_ℰ, H ψ_ℰ⟫ ≤ ℰ ‖ψ_ℰ‖²`. -/
theorem manyBody_lowEnergy_kinetic_budget_op (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    {V : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2}
    (hV_sa : IsSelfAdjoint V) (hV_dense : Dense (V.domain : Set (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)))
    (hV_nn : V.IsNonnegative) {ℰ : ℝ} (hℰ : 0 ≤ ℰ) (φ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    let H := manyBodyHamiltonianOp N α f ha hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonianOp N α f ha hfa hfb hV_sa hV_dense
    let hH0 := isNonnegative_manyBodyHamiltonianOp N α f ha hfa hfb hV_nn
    let ψ_ℰ := lowEnergyProj H hH ℰ φ
    ∑ i : Fin N, a * (⟪ψ_ℰ, ((manyBodyLaplacian N i) ^ α) ψ_ℰ⟫_ℂ).re ≤
        ∑ i : Fin N,
          (⟪((manyBodyDeriv N i) ^ α) ψ_ℰ,
            manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ α) ψ_ℰ)⟫_ℂ).re ∧
      ∑ i : Fin N,
          (⟪((manyBodyDeriv N i) ^ α) ψ_ℰ,
            manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ α) ψ_ℰ)⟫_ℂ).re ≤
        (⟪ψ_ℰ, H ⟨ψ_ℰ, lowEnergyProj_mem_domain hH hH0 hℰ φ⟩⟫_ℂ).re ∧
      (⟪ψ_ℰ, H ⟨ψ_ℰ, lowEnergyProj_mem_domain hH hH0 hℰ φ⟩⟫_ℂ).re ≤ ℰ * ‖ψ_ℰ‖ ^ 2 := by
  intro H hH hH0 ψ_ℰ
  have hkin := kinetic_le_manyBodyHamiltonianOp N α f ha hfa hfb hV_nn
    ⟨ψ_ℰ, lowEnergyProj_mem_domain hH hH0 hℰ φ⟩
  exact ⟨hkin.1, hkin.2, re_inner_apply_lowEnergyProj_le hH hH0 hℰ φ⟩

/-- **Low-energy kinetic budget for arbitrary nonnegative configuration potentials**:
specialization of `manyBody_lowEnergy_kinetic_budget_op` to
`manyBodyHamiltonian N α f ha hfa hfb V` for any `V : (Fin N → ℤ) → ℝ` satisfying `∀ n, 0 ≤ V n`
(with no upper bound on `V`). -/
theorem manyBody_lowEnergy_kinetic_budget (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) {V : (Fin N → ℤ) → ℝ}
    (hV_nn : ∀ n, 0 ≤ V n) {ℰ : ℝ} (hℰ : 0 ≤ ℰ) (φ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    let H := manyBodyHamiltonian N α f ha hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α f ha hfa hfb V
    let hH0 := isNonnegative_manyBodyHamiltonian N α f ha hfa hfb hV_nn
    let ψ_ℰ := lowEnergyProj H hH ℰ φ
    ∑ i : Fin N, a * (⟪ψ_ℰ, ((manyBodyLaplacian N i) ^ α) ψ_ℰ⟫_ℂ).re ≤
        ∑ i : Fin N,
          (⟪((manyBodyDeriv N i) ^ α) ψ_ℰ,
            manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ α) ψ_ℰ)⟫_ℂ).re ∧
      ∑ i : Fin N,
          (⟪((manyBodyDeriv N i) ^ α) ψ_ℰ,
            manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ α) ψ_ℰ)⟫_ℂ).re ≤
        (⟪ψ_ℰ, H ⟨ψ_ℰ, lowEnergyProj_mem_domain hH hH0 hℰ φ⟩⟫_ℂ).re ∧
      (⟪ψ_ℰ, H ⟨ψ_ℰ, lowEnergyProj_mem_domain hH hH0 hℰ φ⟩⟫_ℂ).re ≤ ℰ * ‖ψ_ℰ‖ ^ 2 :=
  manyBody_lowEnergy_kinetic_budget_op N α f ha hfa hfb (isSelfAdjoint_lpRealDiag V)
    (dense_lpRealDiag_domain V) (isNonnegative_lpRealDiag hV_nn) hℰ φ

/-- Time-evolution invariance of the low-energy kinetic budget for `manyBodyHamiltonianOp`: for all
`t : ℝ`, `ψ_t := timeEvolution H hH t (lowEnergyProj H hH ℰ φ)` has `‖ψ_t‖ = ‖ψ_ℰ‖` and satisfies
the identical kinetic and total-energy bounds bounded by `ℰ * ‖ψ_ℰ‖ ^ 2`. -/
theorem manyBody_timeEvolution_kinetic_budget_op (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    {V : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2}
    (hV_sa : IsSelfAdjoint V) (hV_dense : Dense (V.domain : Set (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)))
    (hV_nn : V.IsNonnegative) {ℰ : ℝ} (hℰ : 0 ≤ ℰ) (φ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (t : ℝ) :
    let H := manyBodyHamiltonianOp N α f ha hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonianOp N α f ha hfa hfb hV_sa hV_dense
    let hH0 := isNonnegative_manyBodyHamiltonianOp N α f ha hfa hfb hV_nn
    let ψ_ℰ := lowEnergyProj H hH ℰ φ
    let ψ_t := timeEvolution H hH t ψ_ℰ
    ‖ψ_t‖ = ‖ψ_ℰ‖ ∧
      ∑ i : Fin N, a * (⟪ψ_t, ((manyBodyLaplacian N i) ^ α) ψ_t⟫_ℂ).re ≤
        ∑ i : Fin N,
          (⟪((manyBodyDeriv N i) ^ α) ψ_t,
            manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ α) ψ_t)⟫_ℂ).re ∧
      ∑ i : Fin N,
          (⟪((manyBodyDeriv N i) ^ α) ψ_t,
            manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ α) ψ_t)⟫_ℂ).re ≤
        (⟪ψ_t, H ⟨ψ_t, timeEvolution_lowEnergyProj_mem_domain hH hH0 hℰ φ t⟩⟫_ℂ).re ∧
      (⟪ψ_t, H ⟨ψ_t, timeEvolution_lowEnergyProj_mem_domain hH hH0 hℰ φ t⟩⟫_ℂ).re ≤
        ℰ * ‖ψ_ℰ‖ ^ 2 := by
  intro H hH hH0 ψ_ℰ ψ_t
  have hnorm : ‖ψ_t‖ = ‖ψ_ℰ‖ := norm_timeEvolution_apply H hH t ψ_ℰ
  have hcomm : lowEnergyProj H hH ℰ (timeEvolution H hH t φ) = ψ_t :=
    (congrArg (fun T : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 ↦ T φ)
      (commute_timeEvolution_lowEnergyProj H hH t ℰ).eq).symm
  have hbd := manyBody_lowEnergy_kinetic_budget_op N α f ha hfa hfb hV_sa hV_dense hV_nn hℰ
    (timeEvolution H hH t φ)
  have hsub :
      (⟨lowEnergyProj H hH ℰ (timeEvolution H hH t φ),
          lowEnergyProj_mem_domain hH hH0 hℰ (timeEvolution H hH t φ)⟩ : H.domain) =
        ⟨ψ_t, timeEvolution_lowEnergyProj_mem_domain hH hH0 hℰ φ t⟩ :=
    Subtype.ext hcomm
  refine ⟨hnorm, ?_, ?_, ?_⟩
  · have h1 :
        ∑ i : Fin N,
            a * (⟪lowEnergyProj H hH ℰ (timeEvolution H hH t φ),
              ((manyBodyLaplacian N i) ^ α)
                (lowEnergyProj H hH ℰ (timeEvolution H hH t φ))⟫_ℂ).re ≤
          ∑ i : Fin N,
            (⟪((manyBodyDeriv N i) ^ α) (lowEnergyProj H hH ℰ (timeEvolution H hH t φ)),
              manyBodyHoppingWeight N f ha hfa hfb i
                (((manyBodyDeriv N i) ^ α)
                  (lowEnergyProj H hH ℰ (timeEvolution H hH t φ)))⟫_ℂ).re := hbd.1
    rwa [hcomm] at h1
  · have h2 := hbd.2.1
    rwa [hsub, hcomm] at h2
  · have h3 := hbd.2.2
    rwa [hsub, hcomm, hnorm] at h3

/-- Time-evolution invariance of the low-energy kinetic budget for `manyBodyHamiltonian` with any
nonnegative configuration potential `V : (Fin N → ℤ) → ℝ` (`∀ n, 0 ≤ V n`). -/
theorem manyBody_timeEvolution_kinetic_budget (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) {V : (Fin N → ℤ) → ℝ}
    (hV_nn : ∀ n, 0 ≤ V n) {ℰ : ℝ} (hℰ : 0 ≤ ℰ) (φ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (t : ℝ) :
    let H := manyBodyHamiltonian N α f ha hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α f ha hfa hfb V
    let hH0 := isNonnegative_manyBodyHamiltonian N α f ha hfa hfb hV_nn
    let ψ_ℰ := lowEnergyProj H hH ℰ φ
    let ψ_t := timeEvolution H hH t ψ_ℰ
    ‖ψ_t‖ = ‖ψ_ℰ‖ ∧
      ∑ i : Fin N, a * (⟪ψ_t, ((manyBodyLaplacian N i) ^ α) ψ_t⟫_ℂ).re ≤
        ∑ i : Fin N,
          (⟪((manyBodyDeriv N i) ^ α) ψ_t,
            manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ α) ψ_t)⟫_ℂ).re ∧
      ∑ i : Fin N,
          (⟪((manyBodyDeriv N i) ^ α) ψ_t,
            manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ α) ψ_t)⟫_ℂ).re ≤
        (⟪ψ_t, H ⟨ψ_t, timeEvolution_lowEnergyProj_mem_domain hH hH0 hℰ φ t⟩⟫_ℂ).re ∧
      (⟪ψ_t, H ⟨ψ_t, timeEvolution_lowEnergyProj_mem_domain hH hH0 hℰ φ t⟩⟫_ℂ).re ≤
        ℰ * ‖ψ_ℰ‖ ^ 2 :=
  manyBody_timeEvolution_kinetic_budget_op N α f ha hfa hfb (isSelfAdjoint_lpRealDiag V)
    (dense_lpRealDiag_domain V) (isNonnegative_lpRealDiag hV_nn) hℰ φ t

end KineticBudget

/-! ### 2. Repaired Single-Particle Velocity Bounds -/

section SingleParticleBounds

/-- Sharp Cauchy–Schwarz single-particle velocity bound in terms of the single-particle kinetic
expectation `Re ⟪∇_i^α ψ, F_i ∇_i^α ψ⟫` and `Re ⟪ψ, Δ_i^{α - 1} ψ⟫`. -/
theorem norm_inner_manyBodyVelocity_le_sqrt_kinetic (N : ℕ) {α : ℕ} (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b) (i : Fin N) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    ‖⟪ψ, manyBodyVelocity N α f ha hfa hfb i ψ⟫_ℂ‖ ≤
      2 * (α : ℝ) *
        Real.sqrt
          (b *
            (⟪((manyBodyDeriv N i) ^ α) ψ,
                manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ α) ψ)⟫_ℂ).re *
            (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re) := by
  let uα := ((manyBodyDeriv N i) ^ α) ψ
  let u1 := ((manyBodyDeriv N i) ^ (α - 1)) ψ
  let F := manyBodyHoppingWeight N f ha hfa hfb i
  have hb_nn : 0 ≤ b := ha.trans ((hfa i 0).trans (hfb i 0))
  have hsym : ‖⟪u1, F uα⟫_ℂ‖ = ‖⟪uα, F u1⟫_ℂ‖ := by
    have heq : ⟪u1, F uα⟫_ℂ = conj ⟪uα, F u1⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left,
        (isSelfAdjoint_manyBodyHoppingWeight N f ha hfa hfb i).adjoint_eq, inner_conj_symm]
    rw [heq, RCLike.norm_conj]
  have hcs : ‖⟪uα, F u1⟫_ℂ‖ ≤ Real.sqrt ((⟪uα, F uα⟫_ℂ).re * (⟪u1, F u1⟫_ℂ).re) := by
    dsimp only [F]
    rw [manyBodyHoppingWeight_def]
    exact norm_inner_lpBoundedDiag_le_sqrt (fun n : Fin N → ℤ ↦ f i (n i)) ha
      (fun n ↦ hfa i (n i)) (fun n ↦ hfb i (n i)) uα u1
  have huα_nn : 0 ≤ (⟪uα, F uα⟫_ℂ).re := by
    dsimp only [F]
    rw [manyBodyHoppingWeight_def]
    exact (mul_nonneg ha (sq_nonneg ‖uα‖)).trans
      (re_inner_lpBoundedDiag_bounds (fun n : Fin N → ℤ ↦ f i (n i)) ha
        (fun n ↦ hfa i (n i)) (fun n ↦ hfb i (n i)) uα).1
  have hu1_le : (⟪u1, F u1⟫_ℂ).re ≤ b * (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re := by
    dsimp only [F]
    rw [manyBodyHoppingWeight_def, re_inner_manyBodyLaplacian_pow]
    exact (re_inner_lpBoundedDiag_bounds (fun n : Fin N → ℤ ↦ f i (n i)) ha
      (fun n ↦ hfa i (n i)) (fun n ↦ hfb i (n i)) u1).2
  calc ‖⟪ψ, manyBodyVelocity N α f ha hfa hfb i ψ⟫_ℂ‖
      = (α : ℝ) * ‖⟪uα, F u1⟫_ℂ + ⟪u1, F uα⟫_ℂ‖ := by
          rw [inner_manyBodyVelocity_eq N hα f ha hfa hfb i ψ, norm_mul, Complex.norm_natCast]
    _ ≤ (α : ℝ) * (‖⟪uα, F u1⟫_ℂ‖ + ‖⟪u1, F uα⟫_ℂ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg _)
    _ = 2 * (α : ℝ) * ‖⟪uα, F u1⟫_ℂ‖ := by rw [hsym]; ring
    _ ≤ 2 * (α : ℝ) * Real.sqrt ((⟪uα, F uα⟫_ℂ).re * (⟪u1, F u1⟫_ℂ).re) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ 2 * (α : ℝ) *
          Real.sqrt
            (b * (⟪uα, F uα⟫_ℂ).re * (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
          calc (⟪uα, F uα⟫_ℂ).re * (⟪u1, F u1⟫_ℂ).re
              ≤ (⟪uα, F uα⟫_ℂ).re * (b * (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re) :=
                mul_le_mul_of_nonneg_left hu1_le huα_nn
            _ = b * (⟪uα, F uα⟫_ℂ).re * (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re := by
                ring

/-- **Repaired single-particle Laplacian Cauchy–Schwarz bound** (`main.tex` line 579 with missing
factor `α` restored):
`‖⟪ψ, v_i ψ⟫_ℂ‖ ≤ 2 α b √(Re ⟪ψ, Δ_i^α ψ⟫ * Re ⟪ψ, Δ_i^{α - 1} ψ⟫)`. -/
theorem norm_inner_manyBodyVelocity_le_sqrt_laplacian (N : ℕ) {α : ℕ} (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b) (i : Fin N) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    ‖⟪ψ, manyBodyVelocity N α f ha hfa hfb i ψ⟫_ℂ‖ ≤
      2 * (α : ℝ) * b *
        Real.sqrt
          ((⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re *
            (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re) := by
  have hb_nn : 0 ≤ b := ha.trans ((hfa i 0).trans (hfb i 0))
  have huα_le :
      (⟪((manyBodyDeriv N i) ^ α) ψ,
          manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ α) ψ)⟫_ℂ).re ≤
        b * (⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re := by
    rw [manyBodyHoppingWeight_def, re_inner_manyBodyLaplacian_pow]
    exact (re_inner_lpBoundedDiag_bounds (fun n : Fin N → ℤ ↦ f i (n i)) ha
      (fun n ↦ hfa i (n i)) (fun n ↦ hfb i (n i)) (((manyBodyDeriv N i) ^ α) ψ)).2
  have hlap1_nn : 0 ≤ (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re := by
    rw [re_inner_manyBodyLaplacian_pow]; exact sq_nonneg _
  refine (norm_inner_manyBodyVelocity_le_sqrt_kinetic N hα f ha hfa hfb i ψ).trans ?_
  have hsq :
      Real.sqrt
          (b *
            (⟪((manyBodyDeriv N i) ^ α) ψ,
                manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ α) ψ)⟫_ℂ).re *
            (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re) ≤
        b * Real.sqrt
          ((⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re *
            (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re) := by
    calc Real.sqrt _
        ≤ Real.sqrt
            (b ^ 2 * ((⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re *
              (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re)) := by
            refine Real.sqrt_le_sqrt ?_
            calc b * _ * (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re
                ≤ b * (b * (⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re) *
                    (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huα_le hb_nn) hlap1_nn
              _ = _ := by ring
      _ = b * Real.sqrt
            ((⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re *
              (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re) := by
            rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb_nn]
  calc 2 * (α : ℝ) * Real.sqrt _
      ≤ 2 * (α : ℝ) * (b * Real.sqrt _) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2 * (α : ℝ) * b * Real.sqrt _ := by ring

private lemma manyBody_laplacian_sub_one_le {N α : ℕ} (hα : 1 ≤ α) {a E : ℝ} (ha : 0 < a)
    (hE : 0 ≤ E) (i : Fin N) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2)
    (hdom : a * (⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re ≤ E) :
    (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re ≤
      (E / a) ^ (1 - 1 / (α : ℝ)) * (‖ψ‖ ^ 2) ^ (1 / (α : ℝ)) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hψ0 : ψ = 0
  · subst hψ0
    rw [norm_zero, sq, zero_mul, Real.zero_rpow (one_div_ne_zero hα_pos.ne'), mul_zero,
      map_zero, inner_zero_right, Complex.zero_re]
  · have hnorm_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ0)
    have hdom' :
        a * (⟪ψ, (((ContinuousLinearMap.adjoint (manyBodyDeriv N i)).comp
          (manyBodyDeriv N i)) ^ α) ψ⟫_ℂ).re ≤ (E / ‖ψ‖ ^ 2) * ‖ψ‖ ^ 2 := by
      rw [div_mul_cancel₀ E hnorm_pos.ne']
      simpa only [manyBodyLaplacian_def] using hdom
    have h1 := re_inner_normal_pow_sub_le_of_mul_le (commute_adjoint_manyBodyDeriv N i)
      hα (Nat.le_refl 1 |>.trans hα) ha (div_nonneg hE hnorm_pos.le) ψ hdom'
    simp only [Nat.cast_one, ← manyBodyLaplacian_def] at h1
    refine h1.trans_eq ?_
    rw [div_right_comm, Real.div_rpow (div_nonneg hE ha.le) hnorm_pos.le, div_eq_mul_inv,
      mul_assoc]
    congr 1
    rw [← Real.rpow_neg hnorm_pos.le, ← Real.rpow_add_one hnorm_pos.ne']
    congr 1
    ring

/-- **Sharp single-particle velocity bound** in terms of the single-particle kinetic expectation
`E_kin_i(ψ) = Re ⟪∇_i^α ψ, F_i ∇_i^α ψ⟫`: for `1 ≤ α` and `0 < a ≤ f i k ≤ b`,
`‖⟪ψ, v_i ψ⟫_ℂ‖ ≤ 2 α √b a^{(1-α)/(2α)} E_kin_i(ψ)^{1 - 1/(2α)} (‖ψ‖²)^{1/(2α)}`. -/
theorem manyBody_single_particle_velocity_bound_sharp (N : ℕ) {α : ℕ} (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b) (i : Fin N) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    let E_kin :=
      (⟪((manyBodyDeriv N i) ^ α) ψ,
        manyBodyHoppingWeight N f ha.le hfa hfb i (((manyBodyDeriv N i) ^ α) ψ)⟫_ℂ).re
    ‖⟪ψ, manyBodyVelocity N α f ha.le hfa hfb i ψ⟫_ℂ‖ ≤
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        E_kin ^ (1 - 1 / (2 * (α : ℝ))) * (‖ψ‖ ^ 2) ^ (1 / (2 * (α : ℝ))) := by
  intro E_kin
  have hb_nn : 0 ≤ b := ha.le.trans ((hfa i 0).trans (hfb i 0))
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_ne : (α : ℝ) ≠ 0 := hα_pos.ne'
  have hE_ge : a * (⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re ≤ E_kin := by
    dsimp only [E_kin]
    rw [manyBodyHoppingWeight_def, re_inner_manyBodyLaplacian_pow]
    exact (re_inner_lpBoundedDiag_bounds (fun n : Fin N → ℤ ↦ f i (n i)) ha.le
      (fun n ↦ hfa i (n i)) (fun n ↦ hfb i (n i)) (((manyBodyDeriv N i) ^ α) ψ)).1
  have hE_nn : 0 ≤ E_kin :=
    (mul_nonneg ha.le (by rw [re_inner_manyBodyLaplacian_pow]; exact sq_nonneg _)).trans hE_ge
  have hlap1 := manyBody_laplacian_sub_one_le hα ha hE_nn i ψ hE_ge
  have ha_pow :
      (E_kin / a) ^ (1 - 1 / (α : ℝ)) =
        a ^ ((1 - (α : ℝ)) / (α : ℝ)) * E_kin ^ (1 - 1 / (α : ℝ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow hE_nn (inv_nonneg.mpr ha.le), Real.inv_rpow ha.le,
      ← Real.rpow_neg ha.le, mul_comm]
    congr 1; congr 1; field_simp [hα_ne]; ring
  have hE_mul : E_kin * E_kin ^ (1 - 1 / (α : ℝ)) = E_kin ^ (2 - 1 / (α : ℝ)) := by
    rcases hE_nn.eq_or_lt with h0 | hE_pos
    · rw [← h0, zero_mul, Real.zero_rpow]
      have h1 : (1 : ℝ) / (α : ℝ) ≤ 1 := by
        rw [div_le_one hα_pos]; exact_mod_cast hα
      linarith
    · rw [← Real.rpow_one_add' hE_pos.le]
      · congr 1; ring
      · have h1 : (1 : ℝ) / (α : ℝ) ≤ 1 := by
          rw [div_le_one hα_pos]; exact_mod_cast hα
        linarith
  have hprod :
      b * E_kin * (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re ≤
        (b * a ^ ((1 - (α : ℝ)) / (α : ℝ)) * E_kin ^ (2 - 1 / (α : ℝ))) *
          (‖ψ‖ ^ 2) ^ (1 / (α : ℝ)) := by
    calc b * E_kin * (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re
        ≤ b * E_kin * ((E_kin / a) ^ (1 - 1 / (α : ℝ)) * (‖ψ‖ ^ 2) ^ (1 / (α : ℝ))) :=
          mul_le_mul_of_nonneg_left hlap1 (mul_nonneg hb_nn hE_nn)
      _ = b * (E_kin * (E_kin / a) ^ (1 - 1 / (α : ℝ))) * (‖ψ‖ ^ 2) ^ (1 / (α : ℝ)) := by ring
      _ = (b * a ^ ((1 - (α : ℝ)) / (α : ℝ)) * E_kin ^ (2 - 1 / (α : ℝ))) *
            (‖ψ‖ ^ 2) ^ (1 / (α : ℝ)) := by
          rw [ha_pow, show E_kin * (a ^ ((1 - (α : ℝ)) / (α : ℝ)) * E_kin ^ (1 - 1 / (α : ℝ))) =
            a ^ ((1 - (α : ℝ)) / (α : ℝ)) * (E_kin * E_kin ^ (1 - 1 / (α : ℝ))) by ring, hE_mul]
          ring
  have hsqrt_le :
      Real.sqrt (b * E_kin * (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re) ≤
        Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
          E_kin ^ (1 - 1 / (2 * (α : ℝ))) * (‖ψ‖ ^ 2) ^ (1 / (2 * (α : ℝ))) := by
    refine (Real.sqrt_le_sqrt hprod).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hb_nn,
      Real.sqrt_eq_rpow (a ^ _), ← Real.rpow_mul ha.le,
      Real.sqrt_eq_rpow (E_kin ^ _), ← Real.rpow_mul hE_nn,
      Real.sqrt_eq_rpow ((‖ψ‖ ^ 2) ^ _), ← Real.rpow_mul (sq_nonneg ‖ψ‖)]
    congr 1
    · congr 1
      · congr 2; field_simp [hα_ne]
      · congr 1; field_simp [hα_ne]
    · congr 1; field_simp [hα_ne]
  refine (norm_inner_manyBodyVelocity_le_sqrt_kinetic N hα f ha.le hfa hfb i ψ).trans ?_
  calc 2 * (α : ℝ) * Real.sqrt (b * E_kin * (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re)
      ≤ 2 * (α : ℝ) * (Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
          E_kin ^ (1 - 1 / (2 * (α : ℝ))) * (‖ψ‖ ^ 2) ^ (1 / (2 * (α : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = _ := by ring

/-- **Repaired single-particle velocity bound in `b`-form** (`main.tex` line 586 repaired):
for `1 ≤ α`, `0 < a ≤ f i k ≤ b`, and `ε_i := a * Re ⟪ψ, Δ_i^α ψ⟫`,
`‖⟪ψ, v_i ψ⟫_ℂ‖ ≤ 2 α b (ε_i / a)^{1 - 1/(2α)} (‖ψ‖²)^{1/(2α)}`
(which equals `2 α b a^{1/(2α) - 1} ε_i^{1 - 1/(2α)}` when `‖ψ‖ = 1`). -/
theorem manyBody_single_particle_velocity_bound_b_form (N : ℕ) {α : ℕ} (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b) (i : Fin N) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    let ε_i := a * (⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re
    ‖⟪ψ, manyBodyVelocity N α f ha.le hfa hfb i ψ⟫_ℂ‖ ≤
      2 * (α : ℝ) * b * (ε_i / a) ^ (1 - 1 / (2 * (α : ℝ))) *
        (‖ψ‖ ^ 2) ^ (1 / (2 * (α : ℝ))) := by
  intro ε_i
  have hb_nn : 0 ≤ b := ha.le.trans ((hfa i 0).trans (hfb i 0))
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_ne : (α : ℝ) ≠ 0 := hα_pos.ne'
  have hlap_nn : 0 ≤ (⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re := by
    rw [re_inner_manyBodyLaplacian_pow]; exact sq_nonneg _
  have hε_nn : 0 ≤ ε_i := mul_nonneg ha.le hlap_nn
  have hdiv_eq : ε_i / a = (⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re :=
    mul_div_cancel_left₀ _ ha.ne'
  have hlap1 := manyBody_laplacian_sub_one_le hα ha hε_nn i ψ (le_refl ε_i)
  have hmul_pow :
      (ε_i / a) * (ε_i / a) ^ (1 - 1 / (α : ℝ)) = (ε_i / a) ^ (2 - 1 / (α : ℝ)) := by
    have hdiv_nn : 0 ≤ ε_i / a := div_nonneg hε_nn ha.le
    rcases hdiv_nn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, Real.zero_rpow]
      have h1 : (1 : ℝ) / (α : ℝ) ≤ 1 := by
        rw [div_le_one hα_pos]; exact_mod_cast hα
      linarith
    · rw [← Real.rpow_one_add' hpos.le]
      · congr 1; ring
      · have h1 : (1 : ℝ) / (α : ℝ) ≤ 1 := by
          rw [div_le_one hα_pos]; exact_mod_cast hα
        linarith
  have hprod :
      (⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re *
          (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re ≤
        (ε_i / a) ^ (2 - 1 / (α : ℝ)) * (‖ψ‖ ^ 2) ^ (1 / (α : ℝ)) := by
    calc (⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re *
            (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re
        ≤ (ε_i / a) * ((ε_i / a) ^ (1 - 1 / (α : ℝ)) * (‖ψ‖ ^ 2) ^ (1 / (α : ℝ))) := by
            rw [← hdiv_eq]
            exact mul_le_mul_of_nonneg_left hlap1 (div_nonneg hε_nn ha.le)
      _ = ((ε_i / a) * (ε_i / a) ^ (1 - 1 / (α : ℝ))) * (‖ψ‖ ^ 2) ^ (1 / (α : ℝ)) := by ring
      _ = (ε_i / a) ^ (2 - 1 / (α : ℝ)) * (‖ψ‖ ^ 2) ^ (1 / (α : ℝ)) := by rw [hmul_pow]
  have hsqrt_le :
      Real.sqrt
          ((⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re *
            (⟪ψ, ((manyBodyLaplacian N i) ^ (α - 1)) ψ⟫_ℂ).re) ≤
        (ε_i / a) ^ (1 - 1 / (2 * (α : ℝ))) * (‖ψ‖ ^ 2) ^ (1 / (2 * (α : ℝ))) := by
    refine (Real.sqrt_le_sqrt hprod).trans_eq ?_
    rw [Real.sqrt_mul (Real.rpow_nonneg (div_nonneg hε_nn ha.le) _),
      Real.sqrt_eq_rpow ((ε_i / a) ^ _), ← Real.rpow_mul (div_nonneg hε_nn ha.le),
      Real.sqrt_eq_rpow ((‖ψ‖ ^ 2) ^ _), ← Real.rpow_mul (sq_nonneg ‖ψ‖)]
    congr 1 <;> (congr 1; field_simp [hα_ne])
  refine (norm_inner_manyBodyVelocity_le_sqrt_laplacian N hα f ha.le hfa hfb i ψ).trans ?_
  calc 2 * (α : ℝ) * b * Real.sqrt _
      ≤ 2 * (α : ℝ) * b *
          ((ε_i / a) ^ (1 - 1 / (2 * (α : ℝ))) * (‖ψ‖ ^ 2) ^ (1 / (2 * (α : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = _ := by ring

end SingleParticleBounds

/-! ### 3. Typical Velocity, Subset Velocity, RMS Comparison, and Propagation Time -/

section TypicalAndSubsetVelocity

/-- Many-body typical particle velocity `v_typ(ψ) = N⁻¹ ∑_{i=1}^N |⟪ψ, v_i ψ⟫|` (`main.tex`
`\label{eq:vtyp}`, line 589). -/
def manyBodyTypicalVelocity (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖⟪ψ, manyBodyVelocity N α f ha hfa hfb i ψ⟫_ℂ‖

/-- Definitional unfolding of `manyBodyTypicalVelocity`. -/
theorem manyBodyTypicalVelocity_def (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    manyBodyTypicalVelocity N α f ha hfa hfb ψ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖⟪ψ, manyBodyVelocity N α f ha hfa hfb i ψ⟫_ℂ‖ := (rfl)

/-- Evaluation of `manyBodyTypicalVelocity`. -/
@[simp]
theorem manyBodyTypicalVelocity_apply (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    manyBodyTypicalVelocity N α f ha hfa hfb ψ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖⟪ψ, manyBodyVelocity N α f ha hfa hfb i ψ⟫_ℂ‖ := (rfl)

private lemma finset_sum_rpow_le {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {x : ι → ℝ} (hx : ∀ i ∈ S, 0 ≤ x i)
    {B : ℝ} (hsum : ∑ i ∈ S, x i ≤ B) :
    ∑ i ∈ S, (x i) ^ p ≤ (S.card : ℝ) * (B / (S.card : ℝ)) ^ p := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hcard : 1 ≤ S.card := Finset.Nonempty.card_pos hS
  have hsum_fin : ∑ j : Fin S.card, x (e j).1 ≤ B := by
    have heq : ∑ j : Fin S.card, x (e j).1 = ∑ i ∈ S, x i := by
      rw [← Finset.sum_coe_sort S]
      exact Equiv.sum_comp e fun i : S ↦ x i.1
    exact heq.trans_le hsum
  have hle := sum_rpow_lowEnergy_le hcard hp0 hp1 (fun j ↦ hx (e j).1 (e j).2) hsum_fin
  have heq_p : ∑ i ∈ S, (x i) ^ p = ∑ j : Fin S.card, (x (e j).1) ^ p := by
    rw [← Finset.sum_coe_sort S]
    exact (Equiv.sum_comp e fun i : S ↦ (x i.1) ^ p).symm
  rwa [heq_p]

private lemma subset_velocity_le_of_kinetic_sum {N α : ℕ} (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b) {S : Finset (Fin N)} (hS : S.Nonempty)
    (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) {ℰ : ℝ} (hℰ : 0 ≤ ℰ)
    (hkin_sum : ∑ i : Fin N,
        (⟪((manyBodyDeriv N i) ^ α) ψ,
          manyBodyHoppingWeight N f ha.le hfa hfb i (((manyBodyDeriv N i) ^ α) ψ)⟫_ℂ).re ≤
      ℰ * ‖ψ‖ ^ 2) :
    (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖⟪ψ, manyBodyVelocity N α f ha.le hfa hfb i ψ⟫_ℂ‖ ≤
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        (ℰ / (S.card : ℝ)) ^ (1 - 1 / (2 * (α : ℝ))) * ‖ψ‖ ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := hS
  have hb_nn : 0 ≤ b := ha.le.trans ((hfa i₀ 0).trans (hfb i₀ 0))
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i₀, hi₀⟩)
  set p : ℝ := 1 - 1 / (2 * (α : ℝ))
  have hp_pos : 0 < p := by
    have h1 : 1 / (2 * (α : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [show (1 : ℝ) ≤ α by exact_mod_cast hα])
    linarith
  have hp1 : p ≤ 1 := by
    dsimp only [p]; linarith [div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 2 * α)]
  let E_kin : Fin N → ℝ := fun i ↦
    (⟪((manyBodyDeriv N i) ^ α) ψ,
      manyBodyHoppingWeight N f ha.le hfa hfb i (((manyBodyDeriv N i) ^ α) ψ)⟫_ℂ).re
  have hE_nn (i : Fin N) : 0 ≤ E_kin i := by
    dsimp only [E_kin]
    rw [manyBodyHoppingWeight_def]
    exact (mul_nonneg ha.le (sq_nonneg ‖((manyBodyDeriv N i) ^ α) ψ‖)).trans
      (re_inner_lpBoundedDiag_bounds (fun n : Fin N → ℤ ↦ f i (n i)) ha.le
        (fun n ↦ hfa i (n i)) (fun n ↦ hfb i (n i)) (((manyBodyDeriv N i) ^ α) ψ)).1
  have hS_sum : ∑ i ∈ S, E_kin i ≤ ℰ * ‖ψ‖ ^ 2 :=
    (Finset.sum_le_univ_sum_of_nonneg hE_nn).trans hkin_sum
  have hconc := finset_sum_rpow_le ⟨i₀, hi₀⟩ hp_pos.le hp1 (fun i _ ↦ hE_nn i) hS_sum
  set C : ℝ := 2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ)))
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hsum_vel :
      ∑ i ∈ S, ‖⟪ψ, manyBodyVelocity N α f ha.le hfa hfb i ψ⟫_ℂ‖ ≤
        C * (∑ i ∈ S, (E_kin i) ^ p) * (‖ψ‖ ^ 2) ^ (1 / (2 * (α : ℝ))) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact manyBody_single_particle_velocity_bound_sharp N hα f ha hfa hfb i ψ
  have hrpow_norm :
      ((ℰ * ‖ψ‖ ^ 2) / (S.card : ℝ)) ^ p * (‖ψ‖ ^ 2) ^ (1 / (2 * (α : ℝ))) =
        (ℰ / (S.card : ℝ)) ^ p * ‖ψ‖ ^ 2 := by
    rw [mul_div_right_comm, Real.mul_rpow (div_nonneg hℰ hcard_pos.le) (sq_nonneg ‖ψ‖), mul_assoc]
    congr 1
    by_cases hψ0 : ‖ψ‖ = 0
    · rw [hψ0, sq, zero_mul, Real.zero_rpow hp_pos.ne', zero_mul]
    · have hsq_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_ne_zero hψ0
      rw [← Real.rpow_add hsq_pos]
      have hexp : p + 1 / (2 * (α : ℝ)) = 1 := by dsimp only [p]; ring
      rw [hexp, Real.rpow_one]
  calc (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖⟪ψ, manyBodyVelocity N α f ha.le hfa hfb i ψ⟫_ℂ‖
      ≤ (S.card : ℝ)⁻¹ * (C * (∑ i ∈ S, (E_kin i) ^ p) * (‖ψ‖ ^ 2) ^ (1 / (2 * (α : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_vel (inv_nonneg.mpr hcard_pos.le)
    _ ≤ (S.card : ℝ)⁻¹ *
          (C * ((S.card : ℝ) * ((ℰ * ‖ψ‖ ^ 2) / (S.card : ℝ)) ^ p) *
            (‖ψ‖ ^ 2) ^ (1 / (2 * (α : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard_pos.le)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconc hC_nn)
          (Real.rpow_nonneg (sq_nonneg ‖ψ‖) _)
    _ = C * (((ℰ * ‖ψ‖ ^ 2) / (S.card : ℝ)) ^ p * (‖ψ‖ ^ 2) ^ (1 / (2 * (α : ℝ)))) := by
        field_simp [hcard_pos.ne']
    _ = C * (ℰ / (S.card : ℝ)) ^ p * ‖ψ‖ ^ 2 := by rw [hrpow_norm]; ring

private lemma sharp_le_b_form_prefactor {α : ℕ} (hα : 1 ≤ α) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) ≤
      2 * (α : ℝ) * b * a ^ (1 / (2 * (α : ℝ)) - 1) := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hα_ne : (α : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hsqrt_le : Real.sqrt b ≤ b * a ^ (-(1 / (2 : ℝ))) := by
    have ha_inv : a ^ (-(1 / (2 : ℝ))) = (Real.sqrt a)⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg ha.le]
    have hle_sqrt : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    have hpos_sa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    rw [ha_inv, ← div_eq_mul_inv, le_div_iff₀ hpos_sa]
    calc Real.sqrt b * Real.sqrt a
        ≤ Real.sqrt b * Real.sqrt b := mul_le_mul_of_nonneg_left hle_sqrt (Real.sqrt_nonneg b)
      _ = b := Real.mul_self_sqrt hb_pos.le
  calc 2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ)))
      ≤ 2 * (α : ℝ) * (b * a ^ (-(1 / (2 : ℝ)))) * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
          (Real.rpow_nonneg ha.le _)
    _ = 2 * (α : ℝ) * b * (a ^ (-(1 / (2 : ℝ))) * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ)))) := by ring
    _ = 2 * (α : ℝ) * b * a ^ (1 / (2 * (α : ℝ)) - 1) := by
        rw [← Real.rpow_add ha]
        congr 2
        field_simp [hα_ne]
        ring

/-- **Arbitrary particle-subset low-energy velocity bound (operator potential)** (`main.tex`
line 627): for any nonempty subset `S : Finset (Fin N)` and any densely defined self-adjoint
`V ≥ 0`, the average velocity over `S` at time `t` is bounded by
`2 α √b a^{(1-α)/(2α)} (ℰ / |S|)^{1 - 1/(2α)} ‖ℙ_ℰ φ‖²`. -/
theorem manyBody_subset_velocity_bound_sharp_op {N α : ℕ} (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b)
    {V : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2}
    (hV_sa : IsSelfAdjoint V) (hV_dense : Dense (V.domain : Set (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)))
    (hV_nn : V.IsNonnegative) {S : Finset (Fin N)} (hS : S.Nonempty)
    {ℰ : ℝ} (hℰ : 0 ≤ ℰ) (φ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (t : ℝ) :
    let H := manyBodyHamiltonianOp N α f ha.le hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonianOp N α f ha.le hfa hfb hV_sa hV_dense
    let ψ_ℰ := lowEnergyProj H hH ℰ φ
    let ψ_t := timeEvolution H hH t ψ_ℰ
    (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖⟪ψ_t, manyBodyVelocity N α f ha.le hfa hfb i ψ_t⟫_ℂ‖ ≤
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        (ℰ / (S.card : ℝ)) ^ (1 - 1 / (2 * (α : ℝ))) * ‖ψ_ℰ‖ ^ 2 := by
  intro H hH ψ_ℰ ψ_t
  have hbud := manyBody_timeEvolution_kinetic_budget_op N α f ha.le hfa hfb hV_sa hV_dense
    hV_nn hℰ φ t
  have hkin_sum :
      ∑ i : Fin N,
          (⟪((manyBodyDeriv N i) ^ α) ψ_t,
            manyBodyHoppingWeight N f ha.le hfa hfb i (((manyBodyDeriv N i) ^ α) ψ_t)⟫_ℂ).re ≤
        ℰ * ‖ψ_t‖ ^ 2 := by
    rw [hbud.1]
    exact hbud.2.2.1.trans hbud.2.2.2
  rw [← hbud.1]
  exact subset_velocity_le_of_kinetic_sum hα f ha hfa hfb hS ψ_t hℰ hkin_sum

/-- **Arbitrary particle-subset low-energy velocity bound (sharp form)** (`main.tex` line 627) for
any nonnegative configuration potential `V : (Fin N → ℤ) → ℝ` (`∀ n, 0 ≤ V n`, zero upper bound on
`V`). -/
theorem manyBody_subset_velocity_bound_sharp {N α : ℕ} (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b) {V : (Fin N → ℤ) → ℝ} (hV_nn : ∀ n, 0 ≤ V n)
    {S : Finset (Fin N)} (hS : S.Nonempty) {ℰ : ℝ} (hℰ : 0 ≤ ℰ)
    (φ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (t : ℝ) :
    let H := manyBodyHamiltonian N α f ha.le hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α f ha.le hfa hfb V
    let ψ_ℰ := lowEnergyProj H hH ℰ φ
    let ψ_t := timeEvolution H hH t ψ_ℰ
    (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖⟪ψ_t, manyBodyVelocity N α f ha.le hfa hfb i ψ_t⟫_ℂ‖ ≤
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        (ℰ / (S.card : ℝ)) ^ (1 - 1 / (2 * (α : ℝ))) * ‖ψ_ℰ‖ ^ 2 :=
  manyBody_subset_velocity_bound_sharp_op hα f ha hfa hfb (isSelfAdjoint_lpRealDiag V)
    (dense_lpRealDiag_domain V) (isNonnegative_lpRealDiag hV_nn) hS hℰ φ t

/-- **Arbitrary particle-subset low-energy velocity bound (`b`-form)** (`main.tex` line 627). -/
theorem manyBody_subset_velocity_bound_b_form {N α : ℕ} (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b) {V : (Fin N → ℤ) → ℝ} (hV_nn : ∀ n, 0 ≤ V n)
    {S : Finset (Fin N)} (hS : S.Nonempty) {ℰ : ℝ} (hℰ : 0 ≤ ℰ)
    (φ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (t : ℝ) :
    let H := manyBodyHamiltonian N α f ha.le hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α f ha.le hfa hfb V
    let ψ_ℰ := lowEnergyProj H hH ℰ φ
    let ψ_t := timeEvolution H hH t ψ_ℰ
    (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖⟪ψ_t, manyBodyVelocity N α f ha.le hfa hfb i ψ_t⟫_ℂ‖ ≤
      2 * (α : ℝ) * b * a ^ (1 / (2 * (α : ℝ)) - 1) *
        (ℰ / (S.card : ℝ)) ^ (1 - 1 / (2 * (α : ℝ))) * ‖ψ_ℰ‖ ^ 2 := by
  intro H hH ψ_ℰ ψ_t
  obtain ⟨i₀, hi₀⟩ := hS
  have hab : a ≤ b := (hfa i₀ 0).trans (hfb i₀ 0)
  have hcard_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  refine (manyBody_subset_velocity_bound_sharp hα f ha hfa hfb hV_nn ⟨i₀, hi₀⟩ hℰ φ t).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sharp_le_b_form_prefactor hα ha hab)
      (Real.rpow_nonneg (div_nonneg hℰ hcard_nn) _))
    (sq_nonneg _)

/-- **Many-body typical velocity bound (sharp form, general operator potential)**: for `0 < N`,
`1 ≤ α`, `0 < a ≤ f i k ≤ b`, `0 ≤ ℰ`, and any densely defined self-adjoint `V ≥ 0`,
`v_typ(e^{-i H t} ℙ_ℰ φ) ≤ 2 α √b a^{(1-α)/(2α)} (ℰ / N)^{1 - 1/(2α)} ‖ℙ_ℰ φ‖²`. -/
theorem manyBody_typical_velocity_bound_sharp_op {N α : ℕ} (hN : 0 < N) (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b)
    {V : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2}
    (hV_sa : IsSelfAdjoint V) (hV_dense : Dense (V.domain : Set (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)))
    (hV_nn : V.IsNonnegative) {ℰ : ℝ} (hℰ : 0 ≤ ℰ) (φ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (t : ℝ) :
    let H := manyBodyHamiltonianOp N α f ha.le hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonianOp N α f ha.le hfa hfb hV_sa hV_dense
    manyBodyTypicalVelocity N α f ha.le hfa hfb
        (timeEvolution H hH t (lowEnergyProj H hH ℰ φ)) ≤
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        (ℰ / (N : ℝ)) ^ (1 - 1 / (2 * (α : ℝ))) * ‖lowEnergyProj H hH ℰ φ‖ ^ 2 := by
  simpa only [manyBodyTypicalVelocity_apply, Finset.card_univ, Fintype.card_fin] using
    manyBody_subset_velocity_bound_sharp_op hα f ha hfa hfb hV_sa hV_dense hV_nn
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩ hℰ φ t

/-- **Many-body typical velocity bound (sharp form)** (`\label{eq:vtyp}`, `\label{eq:vtypbound}`
repaired): for `0 < N`, `1 ≤ α`, `0 < a ≤ f i k ≤ b`, `0 ≤ ℰ`, and **arbitrary** nonnegative
configuration potential `V : (Fin N → ℤ) → ℝ` (`∀ n, 0 ≤ V n`, zero upper bound on `V`),
`v_typ(e^{-i H t} ℙ_ℰ φ) ≤ 2 α √b a^{(1-α)/(2α)} (ℰ / N)^{1 - 1/(2α)} ‖ℙ_ℰ φ‖²`. -/
theorem manyBody_typical_velocity_bound_sharp {N α : ℕ} (hN : 0 < N) (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b) {V : (Fin N → ℤ) → ℝ} (hV_nn : ∀ n, 0 ≤ V n)
    {ℰ : ℝ} (hℰ : 0 ≤ ℰ) (φ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (t : ℝ) :
    let H := manyBodyHamiltonian N α f ha.le hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α f ha.le hfa hfb V
    manyBodyTypicalVelocity N α f ha.le hfa hfb
        (timeEvolution H hH t (lowEnergyProj H hH ℰ φ)) ≤
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        (ℰ / (N : ℝ)) ^ (1 - 1 / (2 * (α : ℝ))) * ‖lowEnergyProj H hH ℰ φ‖ ^ 2 :=
  manyBody_typical_velocity_bound_sharp_op hN hα f ha hfa hfb (isSelfAdjoint_lpRealDiag V)
    (dense_lpRealDiag_domain V) (isNonnegative_lpRealDiag hV_nn) hℰ φ t

/-- **Many-body typical velocity bound (`b`-form)** (repaired `\label{eq:vtypbound}`, `main.tex`
line 592): for `0 < N`, `1 ≤ α`, `0 < a ≤ f i k ≤ b`, `0 ≤ ℰ`, and arbitrary `0 ≤ V n`,
`v_typ(e^{-i H t} ℙ_ℰ φ) ≤ 2 α b a^{1/(2α) - 1} (ℰ / N)^{1 - 1/(2α)} ‖ℙ_ℰ φ‖²`. -/
theorem manyBody_typical_velocity_bound_b_form {N α : ℕ} (hN : 0 < N) (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b) {V : (Fin N → ℤ) → ℝ} (hV_nn : ∀ n, 0 ≤ V n)
    {ℰ : ℝ} (hℰ : 0 ≤ ℰ) (φ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (t : ℝ) :
    let H := manyBodyHamiltonian N α f ha.le hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α f ha.le hfa hfb V
    manyBodyTypicalVelocity N α f ha.le hfa hfb
        (timeEvolution H hH t (lowEnergyProj H hH ℰ φ)) ≤
      2 * (α : ℝ) * b * a ^ (1 / (2 * (α : ℝ)) - 1) *
        (ℰ / (N : ℝ)) ^ (1 - 1 / (2 * (α : ℝ))) * ‖lowEnergyProj H hH ℰ φ‖ ^ 2 := by
  simpa only [manyBodyTypicalVelocity_apply, Finset.card_univ, Fintype.card_fin] using
    manyBody_subset_velocity_bound_b_form hα f ha hfa hfb hV_nn ⟨⟨0, hN⟩, Finset.mem_univ _⟩ hℰ φ t

/-- **`N`-independent scaling at extensive energy `ℰ = N ε` (sharp form)** (`main.tex` lines
554, 604): at `ℰ = extensiveEnergy N ε` with `0 < N` and `0 ≤ ε`, `ℰ / N = ε` so the typical
velocity bound depends solely on the intensive energy per particle `ε`. -/
theorem manyBody_extensive_typical_velocity_bound_sharp {N α : ℕ} (hN : 0 < N) (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b) {V : (Fin N → ℤ) → ℝ} (hV_nn : ∀ n, 0 ≤ V n)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (t : ℝ) :
    let H := manyBodyHamiltonian N α f ha.le hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α f ha.le hfa hfb V
    let ℰ := extensiveEnergy N ε
    manyBodyTypicalVelocity N α f ha.le hfa hfb
        (timeEvolution H hH t (lowEnergyProj H hH ℰ φ)) ≤
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        ε ^ (1 - 1 / (2 * (α : ℝ))) * ‖lowEnergyProj H hH ℰ φ‖ ^ 2 := by
  intro H hH ℰ
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hℰ_nn : 0 ≤ ℰ := mul_nonneg (Nat.cast_nonneg N) hε
  have hbd := manyBody_typical_velocity_bound_sharp hN hα f ha hfa hfb hV_nn hℰ_nn φ t
  have hdiv : ℰ / (N : ℝ) = ε := by
    dsimp only [ℰ]
    rw [extensiveEnergy_apply, mul_div_cancel_left₀ ε hN_ne]
  simpa only [hdiv] using hbd

/-- **`N`-independent scaling at extensive energy `ℰ = N ε` (`b`-form)**. -/
theorem manyBody_extensive_typical_velocity_bound_b_form {N α : ℕ} (hN : 0 < N) (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b) {V : (Fin N → ℤ) → ℝ} (hV_nn : ∀ n, 0 ≤ V n)
    {ε : ℝ} (hε : 0 ≤ ε) (φ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (t : ℝ) :
    let H := manyBodyHamiltonian N α f ha.le hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α f ha.le hfa hfb V
    let ℰ := extensiveEnergy N ε
    manyBodyTypicalVelocity N α f ha.le hfa hfb
        (timeEvolution H hH t (lowEnergyProj H hH ℰ φ)) ≤
      2 * (α : ℝ) * b * a ^ (1 / (2 * (α : ℝ)) - 1) *
        ε ^ (1 - 1 / (2 * (α : ℝ))) * ‖lowEnergyProj H hH ℰ φ‖ ^ 2 := by
  intro H hH ℰ
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hℰ_nn : 0 ≤ ℰ := mul_nonneg (Nat.cast_nonneg N) hε
  have hbd := manyBody_typical_velocity_bound_b_form hN hα f ha hfa hfb hV_nn hℰ_nn φ t
  have hdiv : ℰ / (N : ℝ) = ε := by
    dsimp only [ℰ]
    rw [extensiveEnergy_apply, mul_div_cancel_left₀ ε hN_ne]
  simpa only [hdiv] using hbd

/-- **Root-mean-square expectation inequality** (`main.tex` Footnote 1, line 604): for any bounded
self-adjoint observable `A : ℋ →L[ℂ] ℋ` and unit state `‖ψ‖ = 1`,
`(Re ⟪ψ, A ψ⟫)² ≤ Re ⟪ψ, A² ψ⟫` (i.e., `⟨v⟩² ≤ ⟨v²⟩`). -/
theorem re_inner_sq_le_re_inner_self_sq {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {A : ℋ →L[ℂ] ℋ} (hA : IsSelfAdjoint A)
    {ψ : ℋ} (hψ : ‖ψ‖ = 1) :
    ((⟪ψ, A ψ⟫_ℂ).re) ^ 2 ≤ (⟪ψ, (A ^ 2) ψ⟫_ℂ).re := by
  have hsq : (⟪ψ, (A ^ 2) ψ⟫_ℂ).re = ‖A ψ‖ ^ 2 := by
    rw [sq, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, hA.adjoint_eq,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have habs : |(⟪ψ, A ψ⟫_ℂ).re| ≤ ‖A ψ‖ := by
    calc |(⟪ψ, A ψ⟫_ℂ).re|
        ≤ ‖⟪ψ, A ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖ψ‖ * ‖A ψ‖ := norm_inner_le_norm ψ (A ψ)
      _ = ‖A ψ‖ := by rw [hψ, one_mul]
  rw [hsq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma manyBodyHamiltonian_eq_toPMap_top_of_bounded (N α : ℕ) (f : Fin N → ℤ → ℝ)
    {a b b_V : ℝ} (ha : 0 ≤ a) (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    (V : (Fin N → ℤ) → ℝ) (hV0 : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V) :
    let H_bd := manyBodyKinetic N α f ha hfa hfb + lpBoundedDiag V le_rfl hV0 hVb
    manyBodyHamiltonian N α f ha hfa hfb V =
      (H_bd : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2).toPMap ⊤ := by
  intro H_bd
  have hle : manyBodyHamiltonian N α f ha hfa hfb V ≤
      (H_bd : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2).toPMap ⊤ :=
    ⟨le_top, fun u y huy ↦ by
      let uV : (lpRealDiag V).domain := ⟨u.1, u.2⟩
      ext n
      change (manyBodyKinetic N α f ha hfa hfb u.1 + lpRealDiag V uV) n =
        (manyBodyKinetic N α f ha hfa hfb y.1 + lpBoundedDiag V le_rfl hV0 hVb y.1) n
      simp only [lp.coeFn_add, Pi.add_apply, lpRealDiag_apply, lpBoundedDiag_apply, uV, ← huy]⟩
  have hdom : (manyBodyHamiltonian N α f ha hfa hfb V).domain = ⊤ :=
    le_antisymm le_top fun ψ _ ↦ by
      rw [manyBodyHamiltonian_def, manyBodyHamiltonianOp_domain, mem_lpRealDiag_domain_iff]
      exact (lp.memℓp (lpBoundedDiag V le_rfl hV0 hVb ψ)).mono' fun n ↦ le_of_eq (by simp)
  exact LinearPMap.eq_of_le_of_domain_eq hle hdom

private lemma timeEvolution_manyBodyHamiltonian_eq_of_bounded (N α : ℕ) (f : Fin N → ℤ → ℝ)
    {a b b_V : ℝ} (ha : 0 ≤ a) (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    (V : (Fin N → ℤ) → ℝ) (hV0 : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V) (t : ℝ) :
    let H_bd := manyBodyKinetic N α f ha hfa hfb + lpBoundedDiag V le_rfl hV0 hVb
    timeEvolution (manyBodyHamiltonian N α f ha hfa hfb V)
        (isSelfAdjoint_manyBodyHamiltonian N α f ha hfa hfb V) t =
      timeEvolution
        ((H_bd : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2).toPMap ⊤)
        (LinearPMap.isSelfAdjoint_toPMap_top
          ((isSelfAdjoint_manyBodyKinetic N α f ha hfa hfb).add
            (isSelfAdjoint_lpBoundedDiag V le_rfl hV0 hVb))) t := by
  intro H_bd
  have heq := manyBodyHamiltonian_eq_toPMap_top_of_bounded N α f ha hfa hfb V hV0 hVb
  exact (show ∀ (P : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2)
      (hP : IsSelfAdjoint P), manyBodyHamiltonian N α f ha hfa hfb V = P →
      timeEvolution (manyBodyHamiltonian N α f ha hfa hfb V)
        (isSelfAdjoint_manyBodyHamiltonian N α f ha hfa hfb V) t = timeEvolution P hP t by
    rintro _ hP rfl; congr 1) _ _ heq

/-- Domain invariance of `manyBodyPos N i` under `manyBodyHamiltonian` time evolution when the
diagonal configuration potential satisfies `0 ≤ V n ≤ b_V`. -/
theorem timeEvolution_manyBodyHamiltonian_mem_manyBodyPos_domain (N α : ℕ)
    (f : Fin N → ℤ → ℝ) {a b b_V : ℝ} (ha : 0 ≤ a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b) (i : Fin N) (V : (Fin N → ℤ) → ℝ)
    (hV0 : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V)
    (ψ₀ : (manyBodyPos N i).domain) (t : ℝ) :
    timeEvolution (manyBodyHamiltonian N α f ha hfa hfb V)
      (isSelfAdjoint_manyBodyHamiltonian N α f ha hfa hfb V) t ψ₀.1 ∈
      (manyBodyPos N i).domain := by
  rw [timeEvolution_manyBodyHamiltonian_eq_of_bounded N α f ha hfa hfb V hV0 hVb t]
  let V_op := lpBoundedDiag V le_rfl hV0 hVb
  let H_bd := manyBodyKinetic N α f ha hfa hfb + V_op
  have hH_bd : IsSelfAdjoint H_bd :=
    (isSelfAdjoint_manyBodyKinetic N α f ha hfa hfb).add
      (isSelfAdjoint_lpBoundedDiag V le_rfl hV0 hVb)
  have hdom : ∀ ψ ∈ (manyBodyPos N i).domain, H_bd ψ ∈ (manyBodyPos N i).domain := fun ψ hψ ↦
    Submodule.add_mem _ (manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i hψ)
      (lpBoundedDiag_mem_lpRealDiag_domain _ V le_rfl hV0 hVb hψ)
  have hcomm : ∀ ψ : (manyBodyPos N i).domain,
      (-Complex.I) • (manyBodyPos N i ⟨H_bd ψ.1, hdom _ ψ.2⟩ - H_bd (manyBodyPos N i ψ)) =
        manyBodyVelocity N α f ha hfa hfb i ψ.1 := by
    intro ψ
    have hsub :
        (⟨H_bd ψ.1, hdom _ ψ.2⟩ : (manyBodyPos N i).domain) =
          ⟨manyBodyKinetic N α f ha hfa hfb ψ.1,
            manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i ψ.2⟩ +
          ⟨V_op ψ.1, lpBoundedDiag_mem_lpRealDiag_domain _ V le_rfl hV0 hVb ψ.2⟩ :=
      Subtype.ext rfl
    have hV_eq :
        manyBodyPos N i
            ⟨V_op ψ.1,
              lpBoundedDiag_mem_lpRealDiag_domain (fun n : Fin N → ℤ ↦ (n i : ℝ)) V le_rfl hV0 hVb
                ψ.2⟩ =
          V_op (manyBodyPos N i ψ) :=
      lpRealDiag_lpBoundedDiag_eq (fun n : Fin N → ℤ ↦ (n i : ℝ)) V le_rfl hV0 hVb ψ
    have hsplit :
        manyBodyPos N i ⟨H_bd ψ.1, hdom _ ψ.2⟩ - H_bd (manyBodyPos N i ψ) =
        manyBodyPos N i ⟨manyBodyKinetic N α f ha hfa hfb ψ.1,
            manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i ψ.2⟩ -
          manyBodyKinetic N α f ha hfa hfb (manyBodyPos N i ψ) := by
      rw [hsub, LinearPMap.map_add, show H_bd (manyBodyPos N i ψ) =
        manyBodyKinetic N α f ha hfa hfb (manyBodyPos N i ψ) + V_op (manyBodyPos N i ψ) from rfl,
        hV_eq]
      abel
    rw [hsplit]
    exact manyBodyPos_manyBodyKinetic_comm N α f ha hfa hfb i ψ
  exact timeEvolution_mem_lpRealDiag_domain hH_bd hdom hcomm ψ₀ t

/-- **Mean-displacement propagation-time lower bound** (`main.tex` line 604): for bounded
nonnegative potential `0 ≤ V n ≤ b_V`, normalized low-energy state `ψ₀`
(`lowEnergyProj H hH ℰ ψ₀ = ψ₀`, `‖ψ₀‖ = 1`) in `⋂ i, (manyBodyPos N i).domain`, `0 ≤ T`, and
`0 < L`, if the mean particle displacement over `[0, T]` is at least `L`,
`L ≤ N⁻¹ ∑_i ‖⟪ψ_T, x_i ψ_T⟫ - ⟪ψ₀, x_i ψ₀⟫‖`, then `L ≤ v_max * T` and `0 < v_max` and
`L / v_max ≤ T`, where `v_max = 2 α √b a^{(1-α)/(2α)} (ℰ / N)^{1 - 1/(2α)}`. -/
theorem manyBody_propagation_time_lower_bound {N α : ℕ} (hN : 0 < N) (hα : 1 ≤ α)
    (f : Fin N → ℤ → ℝ) {a b b_V : ℝ} (ha : 0 < a) (hfa : ∀ i k, a ≤ f i k)
    (hfb : ∀ i k, f i k ≤ b) (V : (Fin N → ℤ) → ℝ)
    (hV0 : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V)
    {ℰ : ℝ} (hℰ : 0 ≤ ℰ) {ψ₀ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2}
    (hψ₀_norm : ‖ψ₀‖ = 1)
    (hψ₀_low : lowEnergyProj (manyBodyHamiltonian N α f ha.le hfa hfb V)
      (isSelfAdjoint_manyBodyHamiltonian N α f ha.le hfa hfb V) ℰ ψ₀ = ψ₀)
    (hψ₀_pos : ∀ i : Fin N, ψ₀ ∈ (manyBodyPos N i).domain)
    {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L)
    (hdisp :
      L ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖⟪timeEvolution (manyBodyHamiltonian N α f ha.le hfa hfb V)
              (isSelfAdjoint_manyBodyHamiltonian N α f ha.le hfa hfb V) T ψ₀,
            manyBodyPos N i
              ⟨timeEvolution (manyBodyHamiltonian N α f ha.le hfa hfb V)
                  (isSelfAdjoint_manyBodyHamiltonian N α f ha.le hfa hfb V) T ψ₀,
                timeEvolution_manyBodyHamiltonian_mem_manyBodyPos_domain N α f ha.le hfa hfb i V
                  hV0 hVb ⟨ψ₀, hψ₀_pos i⟩ T⟩⟫_ℂ -
          ⟪ψ₀, manyBodyPos N i ⟨ψ₀, hψ₀_pos i⟩⟫_ℂ‖) :
    let v_max :=
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        (ℰ / (N : ℝ)) ^ (1 - 1 / (2 * (α : ℝ)))
    0 < v_max ∧ L ≤ v_max * T ∧ L / v_max ≤ T := by
  intro v_max
  let H := manyBodyHamiltonian N α f ha.le hfa hfb V
  let hH := isSelfAdjoint_manyBodyHamiltonian N α f ha.le hfa hfb V
  have hb_nn : 0 ≤ b := ha.le.trans ((hfa ⟨0, hN⟩ 0).trans (hfb ⟨0, hN⟩ 0))
  have hv_nn : 0 ≤ v_max := by
    dsimp only [v_max]
    exact mul_nonneg (by positivity)
      (Real.rpow_nonneg (div_nonneg hℰ (Nat.cast_nonneg N)) _)
  let g : Fin N → ℝ → ℂ := fun i s ↦
    ⟪timeEvolution H hH s ψ₀,
      manyBodyPos N i ⟨timeEvolution H hH s ψ₀,
        timeEvolution_manyBodyHamiltonian_mem_manyBodyPos_domain N α f ha.le hfa hfb i V
          hV0 hVb ⟨ψ₀, hψ₀_pos i⟩ s⟩⟫_ℂ
  have hg0 (i : Fin N) : g i 0 = ⟪ψ₀, manyBodyPos N i ⟨ψ₀, hψ₀_pos i⟩⟫_ℂ := by
    dsimp only [g]
    have hu0 : timeEvolution H hH 0 ψ₀ = ψ₀ := by simp
    have hsub :
        (⟨timeEvolution H hH 0 ψ₀,
            timeEvolution_manyBodyHamiltonian_mem_manyBodyPos_domain N α f ha.le hfa hfb i V
              hV0 hVb ⟨ψ₀, hψ₀_pos i⟩ 0⟩ : (manyBodyPos N i).domain) = ⟨ψ₀, hψ₀_pos i⟩ :=
      Subtype.ext hu0
    rw [hsub, hu0]
  have hg_deriv (i : Fin N) (s : ℝ) :
      HasDerivAt (g i)
        ⟪timeEvolution H hH s ψ₀,
          manyBodyVelocity N α f ha.le hfa hfb i (timeEvolution H hH s ψ₀)⟫_ℂ s := by
    have hd := hasDerivAt_manyBodyPos_boundedDiag N α f ha.le hfa hfb i V hV0 hVb
      ⟨ψ₀, hψ₀_pos i⟩ s
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · dsimp only [g]
      let H_bd := manyBodyKinetic N α f ha.le hfa hfb + lpBoundedDiag V le_rfl hV0 hVb
      have hr : timeEvolution H hH r ψ₀ =
          timeEvolution
            ((H_bd : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2).toPMap ⊤)
            (LinearPMap.isSelfAdjoint_toPMap_top
              ((isSelfAdjoint_manyBodyKinetic N α f ha.le hfa hfb).add
                (isSelfAdjoint_lpBoundedDiag V le_rfl hV0 hVb))) r ψ₀ :=
        congrArg (fun U : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 ↦ U ψ₀)
          (timeEvolution_manyBodyHamiltonian_eq_of_bounded N α f ha.le hfa hfb V hV0 hVb r)
      exact congrArg₂ (⟪·, ·⟫_ℂ) hr (congrArg (manyBodyPos N i) (Subtype.ext hr))
    · have hs : timeEvolution H hH s ψ₀ = _ :=
        congrArg (fun U : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 ↦ U ψ₀)
          (timeEvolution_manyBodyHamiltonian_eq_of_bounded N α f ha.le hfa hfb V hV0 hVb s)
      exact congrArg₂ (fun x y ↦ ⟪x, manyBodyVelocity N α f ha.le hfa hfb i y⟫_ℂ) hs.symm hs.symm
  let e : Fin N → ℂ := fun i ↦
    if g i T - g i 0 = 0 then 0 else (‖g i T - g i 0‖⁻¹ : ℝ) • (g i T - g i 0)
  have he_norm (i : Fin N) : ‖e i‖ ≤ 1 := by
    dsimp only [e]
    split_ifs with h0
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have he_inner (i : Fin N) : ⟪e i, g i T - g i 0⟫_ℝ = ‖g i T - g i 0‖ := by
    dsimp only [e]
    split_ifs with h0
    · rw [h0, inner_zero_left, norm_zero]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0), one_mul]
  let G : ℝ → ℝ := fun s ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪e i, g i s⟫_ℝ
  have hG_diff : G T - G 0 = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖g i T - g i 0‖ := by
    dsimp only [G]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inner_sub_right, he_inner]
  have hG_deriv (s : ℝ) :
      HasDerivAt G
        ((N : ℝ)⁻¹ * ∑ i : Fin N,
          ⟪e i, ⟪timeEvolution H hH s ψ₀,
            manyBodyVelocity N α f ha.le hfa hfb i (timeEvolution H hH s ψ₀)⟫_ℂ⟫_ℝ) s := by
    have hsum_d :
        HasDerivAt (fun r ↦ ∑ i : Fin N, ⟪e i, g i r⟫_ℝ)
          (∑ i : Fin N,
            ⟪e i, ⟪timeEvolution H hH s ψ₀,
              manyBodyVelocity N α f ha.le hfa hfb i (timeEvolution H hH s ψ₀)⟫_ℂ⟫_ℝ) s := by
      have hd_raw := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) ↦
        (innerSL ℝ (e i)).hasFDerivAt.comp_hasDerivAt s (hg_deriv i s)
      refine hd_raw.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
      simp [Finset.sum_apply]
    exact hsum_d.const_mul (N : ℝ)⁻¹
  have hG'_le (s : ℝ) :
      ‖(N : ℝ)⁻¹ * ∑ i : Fin N,
          ⟪e i, ⟪timeEvolution H hH s ψ₀,
            manyBodyVelocity N α f ha.le hfa hfb i (timeEvolution H hH s ψ₀)⟫_ℂ⟫_ℝ‖ ≤ v_max := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, _|
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |⟪e i, _⟫_ℝ| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖⟪timeEvolution H hH s ψ₀,
              manyBodyVelocity N α f ha.le hfa hfb i (timeEvolution H hH s ψ₀)⟫_ℂ‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg N))
          calc |⟪e i, _⟫_ℝ|
              ≤ ‖e i‖ * ‖_‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right (he_norm i) (norm_nonneg _)
            _ = ‖_‖ := one_mul _
      _ = manyBodyTypicalVelocity N α f ha.le hfa hfb (timeEvolution H hH s ψ₀) := rfl
      _ ≤ v_max := by
          have hbd := manyBody_typical_velocity_bound_sharp hN hα f ha hfa hfb hV0 hℰ ψ₀ s
          simpa only [hψ₀_low, hψ₀_norm, one_pow, mul_one] using hbd
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hG_deriv s).hasDerivWithinAt) (fun s _ ↦ hG'_le s) (convex_Icc 0 T)
    (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)
  have hdisp' : L ≤ G T - G 0 := by
    rw [hG_diff]
    refine hdisp.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hg0 i]
  have hLT : L ≤ v_max * T := by
    calc L ≤ G T - G 0 := hdisp'
      _ ≤ ‖G T - G 0‖ := le_abs_self _
      _ ≤ v_max * ‖T - 0‖ := hmvt
      _ = v_max * T := by rw [sub_zero, Real.norm_of_nonneg hT]
  have hv_pos : 0 < v_max := by
    by_contra hv_le
    push Not at hv_le
    have hv0 : v_max = 0 := le_antisymm hv_le hv_nn
    rw [hv0, zero_mul] at hLT
    linarith
  exact ⟨hv_pos, hLT, (div_le_iff₀ hv_pos).mpr (by linarith)⟩

end TypicalAndSubsetVelocity

/-! ### 4. Source Erratum Counterexample and Unbounded-Potential Witness -/

section CounterexampleAndWitness

private def erratumWavepacket1D : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ((3 : ℝ)⁻¹ : ℂ) • ∑ m ∈ Finset.range 9, (Complex.I ^ m) • lpKet ℤ (m : ℤ)

private lemma erratumWavepacket1D_apply (n : ℤ) :
    erratumWavepacket1D n =
      if 0 ≤ n ∧ n < 9 then (3 : ℂ)⁻¹ * Complex.I ^ n.toNat else 0 := by
  dsimp only [erratumWavepacket1D]
  rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [Complex.ofReal_ofNat, smul_eq_mul, lp.coeFn_smul, Pi.smul_apply, lpKet_apply]
  split_ifs with hn
  · have hmem : n.toNat ∈ Finset.range 9 := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single n.toNat]
    · have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn.1
      simp [hcast]
    · intro m _ hm
      have hne : n ≠ (m : ℤ) := by intro h; apply hm; omega
      simp [hne]
    · intro hnot; exact False.elim (hnot hmem)
  · rw [Finset.sum_eq_zero, mul_zero]
    intro m hm
    rw [Finset.mem_range] at hm
    have hne : n ≠ (m : ℤ) := by omega
    simp [hne]

private lemma erratumWavepacket1D_eq_zero_of_out {n : ℤ} (hn : ¬ (0 ≤ n ∧ n < 9)) :
    erratumWavepacket1D n = 0 := by
  rw [erratumWavepacket1D_apply]
  split_ifs
  rfl

private lemma inner_eq_sum_range_of_support {u w : lp (fun _ : ℤ ↦ ℂ) 2}
    (hu : ∀ n : ℤ, ¬ (-2 ≤ n ∧ n ≤ 9) → u n = 0) :
    ⟪u, w⟫_ℂ = ∑ k ∈ Finset.range 12, conj (u ((k : ℤ) - 2)) * w ((k : ℤ) - 2) := by
  have htsum : ⟪u, w⟫_ℂ = ∑ n ∈ Finset.Icc (-2 : ℤ) 9, conj (u n) * w n := by
    rw [lp.inner_eq_tsum, tsum_eq_sum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [RCLike.inner_apply, mul_comm]
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [RCLike.inner_apply, hu n hn, map_zero, mul_zero]
  rw [htsum]
  symm
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - 2) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun n hn ↦ ⟨(n + 2).toNat, ?_, ?_⟩) (fun _ _ ↦ rfl)
  · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
  · rw [Finset.mem_Icc] at hn; omega

private lemma erratumWavepacket1D_moments :
    ‖erratumWavepacket1D‖ = 1 ∧
      ‖singleParticleDeriv erratumWavepacket1D‖ ^ 2 = 2 ∧
      ‖(singleParticleDeriv ^ 2) erratumWavepacket1D‖ ^ 2 = 40 / 9 ∧
      (⟪(singleParticleDeriv ^ 2) erratumWavepacket1D,
          singleParticleDeriv erratumWavepacket1D⟫_ℂ).re = 16 / 9 := by
  let ψ := erratumWavepacket1D
  let u1 := singleParticleDeriv ψ
  let u2 := (singleParticleDeriv ^ 2) ψ
  have hψ_supp (n : ℤ) (hn : ¬ (-2 ≤ n ∧ n ≤ 9)) : ψ n = 0 :=
    erratumWavepacket1D_eq_zero_of_out (by omega)
  have hu1_supp (n : ℤ) (hn : ¬ (-2 ≤ n ∧ n ≤ 9)) : u1 n = 0 := by
    change singleParticleDeriv ψ n = 0
    rw [singleParticleDeriv_apply, erratumWavepacket1D_eq_zero_of_out (by omega),
      erratumWavepacket1D_eq_zero_of_out (by omega), sub_self, mul_zero]
  have hu2_supp (n : ℤ) (hn : ¬ (-2 ≤ n ∧ n ≤ 9)) : u2 n = 0 := by
    change (singleParticleDeriv ^ 2) ψ n = 0
    rw [sq, mul_apply_eq_comp, singleParticleDeriv_apply, singleParticleDeriv_apply,
      singleParticleDeriv_apply, erratumWavepacket1D_eq_zero_of_out (by omega),
      erratumWavepacket1D_eq_zero_of_out (by omega),
      erratumWavepacket1D_eq_zero_of_out (by omega)]
    ring
  have hnorm_sq_eq (v : lp (fun _ : ℤ ↦ ℂ) 2)
      (hv : ∀ n : ℤ, ¬ (-2 ≤ n ∧ n ≤ 9) → v n = 0) :
      ‖v‖ ^ 2 = (∑ k ∈ Finset.range 12, conj (v ((k : ℤ) - 2)) * v ((k : ℤ) - 2)).re := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex,
      inner_eq_sum_range_of_support hv]
  have hu2_eval (n : ℤ) : u2 n = -Complex.I * (u1 (n + 1) - u1 n) := by
    dsimp only [u2, u1]; rw [sq, mul_apply_eq_comp, singleParticleDeriv_apply]
  have hψ_sq : ‖ψ‖ ^ 2 = 1 := by
    rw [hnorm_sq_eq ψ hψ_supp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [ψ, erratumWavepacket1D_apply, Complex.ext_iff, pow_succ]
  have hu1_sq : ‖u1‖ ^ 2 = 2 := by
    rw [hnorm_sq_eq u1 hu1_supp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [u1, singleParticleDeriv_apply, ψ, erratumWavepacket1D_apply, Complex.ext_iff,
      pow_succ]
  have hu2_sq : ‖u2‖ ^ 2 = 40 / 9 := by
    rw [hnorm_sq_eq u2 hu2_supp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hu2_eval]
    norm_num [u1, singleParticleDeriv_apply, ψ, erratumWavepacket1D_apply, Complex.ext_iff,
      pow_succ]
  have hinner_re : (⟪u2, u1⟫_ℂ).re = 16 / 9 := by
    rw [inner_eq_sum_range_of_support hu2_supp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hu2_eval]
    norm_num [u1, singleParticleDeriv_apply, ψ, erratumWavepacket1D_apply, Complex.ext_iff,
      pow_succ]
  refine ⟨?_, hu1_sq, hu2_sq, hinner_re⟩
  nlinarith [norm_nonneg ψ]

/-- **Three-way source erratum counterexample (`main.tex` lines 579, 586, and 592
`\label{eq:vtypbound}`)** on `ℓ²(Fin 2 → ℤ)` (`N = 2`, `α = 2`, `a = b = 1296`, `V = 0`,
`ℰ = 41472`, `ℰ / 2 = 20736`): there exists a normalized product state `Ψ` fixed by
`lowEnergyProj H hH ℰ` on which:
1. Line 579 (`2 √(b² Re ⟪Ψ, Δ₀² Ψ⟫ Re ⟪Ψ, Δ₀ Ψ⟫)`) fails strictly (`< 7776 < 9216 = ‖⟪Ψ, v₀ Ψ⟫‖`),
2. Line 586 (`2 b a^{(1-α)/(2α)} (ε₀ / a)^{1 - 1/(2α)}`, and even `2 b (ε₀ / a)^{1 - 1/(2α)}`)
   fails strictly, and
3. Line 592 (`b a^{1/α - 3/2} (ℰ / N)^{1 - 1/(2α)} = 1728`, and even `2 α` times line 592 `= 6912`)
   fails strictly against `manyBodyTypicalVelocity ... Ψ = 9216`. -/
theorem erratum_manyBody_vtyp_prefactor_counterexample :
    let a : ℝ := 1296
    let b : ℝ := 1296
    let f : Fin 2 → ℤ → ℝ := fun _ _ ↦ 1296
    let V : (Fin 2 → ℤ) → ℝ := fun _ ↦ 0
    let ℰ : ℝ := 41472
    have ha0 : 0 ≤ a := by norm_num
    have hfa : ∀ i k, a ≤ f i k := fun _ _ ↦ le_rfl
    have hfb : ∀ i k, f i k ≤ b := fun _ _ ↦ le_rfl
    let H := manyBodyHamiltonian 2 2 f ha0 hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonian 2 2 f ha0 hfa hfb V
    ∃ Ψ : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2,
      ‖Ψ‖ = 1 ∧
      lowEnergyProj H hH ℰ Ψ = Ψ ∧
      let v₀ := manyBodyVelocity 2 2 f ha0 hfa hfb 0
      let Δ₀ := manyBodyLaplacian 2 0
      let ε₀ := a * (⟪Ψ, (Δ₀ ^ 2) Ψ⟫_ℂ).re
      2 * Real.sqrt (b ^ 2 * (⟪Ψ, (Δ₀ ^ 2) Ψ⟫_ℂ).re * (⟪Ψ, Δ₀ Ψ⟫_ℂ).re) < ‖⟪Ψ, v₀ Ψ⟫_ℂ‖ ∧
      2 * b * a ^ ((1 - (2 : ℝ)) / (2 * (2 : ℝ))) * (ε₀ / a) ^ (1 - 1 / (2 * (2 : ℝ))) <
        ‖⟪Ψ, v₀ Ψ⟫_ℂ‖ ∧
      2 * b * (ε₀ / a) ^ (1 - 1 / (2 * (2 : ℝ))) < ‖⟪Ψ, v₀ Ψ⟫_ℂ‖ ∧
      b * a ^ (1 / (2 : ℝ) - 3 / 2) * (ℰ / (2 : ℝ)) ^ (1 - 1 / (2 * (2 : ℝ))) <
        manyBodyTypicalVelocity 2 2 f ha0 hfa hfb Ψ ∧
      2 * (2 : ℝ) * b * a ^ (1 / (2 : ℝ) - 3 / 2) * (ℰ / (2 : ℝ)) ^ (1 - 1 / (2 * (2 : ℝ))) <
        manyBodyTypicalVelocity 2 2 f ha0 hfa hfb Ψ := by
  intro a b f V ℰ ha0 hfa hfb H hH
  obtain ⟨hψ_norm, hu1_sq, hu2_sq, hinner_re⟩ := erratumWavepacket1D_moments
  let ψ₁ := erratumWavepacket1D
  let Ψ := manyBodyProductKet (fun _ : Fin 2 ↦ ψ₁)
  have hΨ_norm : ‖Ψ‖ = 1 := by
    rw [norm_manyBodyProductKet, Fin.prod_univ_two, show ‖ψ₁‖ = 1 from hψ_norm, mul_one]
  have hΨ_low : lowEnergyProj H hH ℰ Ψ = Ψ := by
    refine lowEnergyProj_eq_self_of_norm_apply_le hH (M := 41472) (by norm_num) (by norm_num)
      (fun u ↦ ?_) Ψ
    have hVu : lpRealDiag V ⟨u.1, u.2⟩ = 0 := by
      refine lp.ext <| funext fun n ↦ ?_
      simp [V]
    change ‖manyBodyKinetic 2 2 f ha0 hfa hfb u.1 + lpRealDiag V ⟨u.1, u.2⟩‖ ≤ 41472 * ‖u.1‖
    rw [hVu, add_zero]
    calc ‖manyBodyKinetic 2 2 f ha0 hfa hfb u.1‖
        ≤ ‖manyBodyKinetic 2 2 f ha0 hfa hfb‖ * ‖u.1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((2 : ℝ) * max b 0 * (4 : ℝ) ^ 2) * ‖u.1‖ :=
          mul_le_mul_of_nonneg_right (norm_manyBodyKinetic_le 2 2 f ha0 hfa hfb) (norm_nonneg _)
      _ = 41472 * ‖u.1‖ := by dsimp only [b]; norm_num
  have hD1 (i : Fin 2) :
      manyBodyDeriv 2 i Ψ =
        manyBodyProductKet (Function.update (fun _ : Fin 2 ↦ ψ₁) i (singleParticleDeriv ψ₁)) :=
    manyBodyDeriv_productKet i (fun _ : Fin 2 ↦ ψ₁)
  have hD2 (i : Fin 2) :
      ((manyBodyDeriv 2 i) ^ 2) Ψ =
        manyBodyProductKet
          (Function.update (fun _ : Fin 2 ↦ ψ₁) i ((singleParticleDeriv ^ 2) ψ₁)) := by
    rw [sq, mul_apply_eq_comp, hD1 i, manyBodyDeriv_productKet, Function.update_self,
      Function.update_idem, ← mul_apply_eq_comp, ← sq]
  have hF (i : Fin 2) (u : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
      manyBodyHoppingWeight 2 f ha0 hfa hfb i u = (1296 : ℂ) • u := by
    refine lp.ext <| funext fun n ↦ ?_
    rw [manyBodyHoppingWeight_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    simp [f]
  have hvel_eq (i : Fin 2) :
      ‖⟪Ψ, manyBodyVelocity 2 2 f ha0 hfa hfb i Ψ⟫_ℂ‖ = 9216 := by
    have hprod_in :
        ⟪((manyBodyDeriv 2 i) ^ 2) Ψ, (manyBodyDeriv 2 i) Ψ⟫_ℂ =
          ⟪(singleParticleDeriv ^ 2) ψ₁, singleParticleDeriv ψ₁⟫_ℂ := by
      rw [hD2 i, hD1 i, inner_manyBodyProductKet]
      fin_cases i <;> simp [Fin.prod_univ_two, show ‖ψ₁‖ = 1 from hψ_norm]
    have hprod_in' :
        ⟪(manyBodyDeriv 2 i) Ψ, ((manyBodyDeriv 2 i) ^ 2) Ψ⟫_ℂ =
          conj ⟪(singleParticleDeriv ^ 2) ψ₁, singleParticleDeriv ψ₁⟫_ℂ := by
      rw [← inner_conj_symm, hprod_in]
    have hv := inner_manyBodyVelocity_eq 2 (by norm_num : 1 ≤ 2) f ha0 hfa hfb i Ψ
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, hF i, hF i, inner_smul_right, inner_smul_right,
      hprod_in, hprod_in'] at hv
    have hz_conj (z : ℂ) : (1296 : ℂ) * z + (1296 : ℂ) * conj z = ((2592 * z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; ring
    rw [hv, hz_conj, show (⟪(singleParticleDeriv ^ 2) ψ₁, singleParticleDeriv ψ₁⟫_ℂ).re =
      16 / 9 from hinner_re]
    norm_num
  have hΔ0_1 : (⟪Ψ, manyBodyLaplacian 2 0 Ψ⟫_ℂ).re = 2 := by
    have hp := re_inner_manyBodyLaplacian_pow 2 0 1 Ψ
    rw [pow_one, pow_one, hD1 0, norm_manyBodyProductKet, Fin.prod_univ_two] at hp
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hp
    rw [show ‖ψ₁‖ = 1 from hψ_norm, mul_one] at hp
    exact hp.trans hu1_sq
  have hΔ0_2 : (⟪Ψ, ((manyBodyLaplacian 2 0) ^ 2) Ψ⟫_ℂ).re = 40 / 9 := by
    have hp := re_inner_manyBodyLaplacian_pow 2 0 2 Ψ
    rw [hD2 0, norm_manyBodyProductKet, Fin.prod_univ_two] at hp
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hp
    rw [show ‖ψ₁‖ = 1 from hψ_norm, mul_one] at hp
    exact hp.trans hu2_sq
  have hvtyp : manyBodyTypicalVelocity 2 2 f ha0 hfa hfb Ψ = 9216 := by
    rw [manyBodyTypicalVelocity_apply, Fin.sum_univ_two, hvel_eq 0, hvel_eq 1]
    norm_num
  have ha_pow1 : (1296 : ℝ) ^ ((1 - (2 : ℝ)) / (2 * (2 : ℝ))) = 1 / 6 := by
    rw [show (1296 : ℝ) = (6 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ha_pow2 : (1296 : ℝ) ^ (1 / (2 : ℝ) - 3 / 2) = 1 / 1296 := by norm_num
  have hℰ_pow : ((41472 : ℝ) / (2 : ℝ)) ^ (1 - 1 / (2 * (2 : ℝ))) = 1728 := by
    rw [show (41472 : ℝ) / (2 : ℝ) = (12 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hfrac_rpow : ((40 : ℝ) / 9) ^ (1 - 1 / (2 * (2 : ℝ))) < 32 / 9 := by
    have hlt4 : (((40 : ℝ) / 9) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) < ((32 : ℝ) / 9) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast (((40 : ℝ) / 9) ^ ((3 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [show (1 : ℝ) - 1 / (2 * (2 : ℝ)) = 3 / 4 by norm_num]
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) hge 4) hlt4
  refine ⟨Ψ, hΨ_norm, hΨ_low, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [b]
    rw [hΔ0_2, hΔ0_1, hvel_eq 0]
    have hsq_lt : Real.sqrt ((1296 : ℝ) ^ 2 * (40 / 9) * 2) < 3888 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3888)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith
  · dsimp only [a, b]
    rw [hΔ0_2, hvel_eq 0, ha_pow1, show (1296 : ℝ) * (40 / 9) / 1296 = 40 / 9 by norm_num]
    linarith
  · dsimp only [a, b]
    rw [hΔ0_2, hvel_eq 0, show (1296 : ℝ) * (40 / 9) / 1296 = 40 / 9 by norm_num]
    linarith
  · dsimp only [a, b, ℰ]
    rw [hvtyp, ha_pow2, hℰ_pow]
    norm_num
  · dsimp only [a, b, ℰ]
    rw [hvtyp, ha_pow2, hℰ_pow]
    norm_num

/-- **Intended-domain non-vacuity witness** on `ℓ²(Fin 2 → ℤ)` (`N = 2`, `α = 2`) with genuinely
non-constant hopping profile `f i k = 1 + (k² + 1)⁻¹` (`a = 1`, `b = 2`) and **unbounded**
repulsive interaction + harmonic potential `V(n) = (n_0 - n_1)² + n_0²` (`∀ n, 0 ≤ V n`,
`¬ BddAbove (range V)`): for `φ = |0, 0⟩` and `ℰ = 65`, `lowEnergyProj H hH 65 φ ≠ 0` and the
sharp typical velocity bound holds for all `t : ℝ`. -/
theorem exists_manyBody_unbounded_potential_witness :
    let f : Fin 2 → ℤ → ℝ := fun _ k ↦ 1 + ((k : ℝ) ^ 2 + 1)⁻¹
    let V : (Fin 2 → ℤ) → ℝ := fun n ↦ ((n 0 : ℝ) - (n 1 : ℝ)) ^ 2 + (n 0 : ℝ) ^ 2
    have hfa : ∀ i k, 1 ≤ f i k := fun _ _ ↦ le_add_of_nonneg_right (inv_nonneg.mpr (by positivity))
    have hfb : ∀ i k, f i k ≤ 2 := fun _ k ↦ by
      linarith [inv_le_one_of_one_le₀ (by linarith [sq_nonneg (k : ℝ)] : (1 : ℝ) ≤ (k : ℝ) ^ 2 + 1)]
    let H := manyBodyHamiltonian 2 2 f zero_le_one hfa hfb V
    let hH := isSelfAdjoint_manyBodyHamiltonian 2 2 f zero_le_one hfa hfb V
    f 0 0 ≠ f 0 1 ∧
      (∀ n, 0 ≤ V n) ∧
      ¬ BddAbove (Set.range V) ∧
      lowEnergyProj H hH 65 (lpKet (Fin 2 → ℤ) 0) ≠ 0 ∧
      ∀ t : ℝ,
        manyBodyTypicalVelocity 2 2 f zero_le_one hfa hfb
            (timeEvolution H hH t (lowEnergyProj H hH 65 (lpKet (Fin 2 → ℤ) 0))) ≤
          2 * (2 : ℝ) * Real.sqrt 2 * (1 : ℝ) ^ ((1 - (2 : ℝ)) / (2 * (2 : ℝ))) *
            ((65 : ℝ) / (2 : ℝ)) ^ (1 - 1 / (2 * (2 : ℝ))) *
            ‖lowEnergyProj H hH 65 (lpKet (Fin 2 → ℤ) 0)‖ ^ 2 := by
  intro f V hfa hfb H hH
  have hf_nc : f 0 0 ≠ f 0 1 := by dsimp only [f]; norm_num
  have hV_nn : ∀ n, 0 ≤ V n := fun n ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hV_unbd : ¬ BddAbove (Set.range V) := by
    rw [not_bddAbove_iff]
    intro M
    let m : ℤ := Int.ceil (max M 0) + 1
    refine ⟨V ![m, 0], ⟨![m, 0], rfl⟩, ?_⟩
    have hm1 : max M 0 + 1 ≤ (m : ℝ) := by
      dsimp only [m]; push_cast; linarith [Int.le_ceil (max M 0)]
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith [le_max_right M 0]
    have hVm : (m : ℝ) ≤ V ![m, 0] := by
      dsimp only [V]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_zero,
        sub_zero]
      nlinarith
    linarith [le_max_left M 0]
  let φ := lpKet (Fin 2 → ℤ) 0
  let uV₀ : (lpRealDiag V).domain := ⟨φ, lpKet_mem_lpRealDiag_domain V 0⟩
  let u₀ : H.domain := ⟨φ, lpKet_mem_lpRealDiag_domain V 0⟩
  have hlt : (⟪(u₀ : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2), H u₀⟫_ℂ).re < 65 * ‖u₀.1‖ ^ 2 := by
    have hV0 : lpRealDiag V uV₀ = 0 := by
      dsimp only [uV₀, φ]
      rw [lpRealDiag_lpKet, show V 0 = 0 by simp [V], Complex.ofReal_zero, zero_smul]
    change (⟪φ, manyBodyKinetic 2 2 f zero_le_one hfa hfb φ + lpRealDiag V uV₀⟫_ℂ).re <
      65 * ‖φ‖ ^ 2
    rw [hV0, add_zero, norm_lpKet, one_pow, mul_one]
    have hre_le :
        (⟪φ, manyBodyKinetic 2 2 f zero_le_one hfa hfb φ⟫_ℂ).re ≤
          ‖manyBodyKinetic 2 2 f zero_le_one hfa hfb‖ := by
      calc (⟪φ, manyBodyKinetic 2 2 f zero_le_one hfa hfb φ⟫_ℂ).re
          ≤ ‖⟪φ, manyBodyKinetic 2 2 f zero_le_one hfa hfb φ⟫_ℂ‖ :=
            (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ ≤ ‖φ‖ * ‖manyBodyKinetic 2 2 f zero_le_one hfa hfb φ‖ := norm_inner_le_norm _ _
        _ ≤ ‖φ‖ * (‖manyBodyKinetic 2 2 f zero_le_one hfa hfb‖ * ‖φ‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖manyBodyKinetic 2 2 f zero_le_one hfa hfb‖ := by rw [norm_lpKet]; ring
    have hop_le : ‖manyBodyKinetic 2 2 f zero_le_one hfa hfb‖ ≤ 64 :=
      (norm_manyBodyKinetic_le 2 2 f zero_le_one hfa hfb).trans_eq (by norm_num)
    linarith
  exact ⟨hf_nc, hV_nn, hV_unbd, lowEnergyProj_ne_zero_of_re_inner_lt hH u₀ hlt,
    fun t ↦ manyBody_typical_velocity_bound_sharp (by norm_num) (by norm_num) f zero_lt_one
      hfa hfb hV_nn (by norm_num) φ t⟩

end CounterexampleAndWitness

end Papers.arxiv_2310_02856
end
