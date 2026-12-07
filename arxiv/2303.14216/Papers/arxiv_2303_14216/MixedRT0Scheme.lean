/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu, "Two
   Finite Element Approaches for the Porous Medium Equation That Are Positivity Preserving and
   Energy Stable", arXiv:2303.14216v1, https://arxiv.org/abs/2303.14216v1, DOI:
   https://doi.org/10.1007/s10915-024-02642-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2303_14216.Continuous
public import Papers.arxiv_2303_14216.MixedRT0Operators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Euclidean.Volume.Basic

/-!
# Mixed Raviart–Thomas Scheme for the PME: Formulations, Conservation, Energy Stability & CFL

Semi-discrete and fully discrete mixed $P_0 \times RT_0$ finite element schemes for the porous
medium equation in potential-velocity form ((28), (30)), static condensation ((41)), mass
conservation and discrete energy dissipation (Theorem 3.1), and positivity preservation under the
CFL time-step condition (Theorem 3.2, (40)) from Arjun Vijaywargiya and Guosheng Fu, *Two Finite
Element Approaches for the Porous Medium Equation that are Positivity Preserving and Energy Stable*
(`arXiv:2303.14216v1`, `main.tex`).

## Main declarations

- **Semi-discrete mixed scheme & energy**: `SimplicialMesh.exactVelMass`,
  `IsSemiDiscreteMixedRT0`,
  `hasDerivAt_mixedMass_oneP0_zero_of_isSemiDiscreteMixedRT0`,
  `mass_deriv_zero_of_isSemiDiscreteMixedRT0`,
  `mass_eq_of_isSemiDiscreteMixedRT0`,
  `discreteMixedEnergy`, `discreteMixedEnergy_eq_sum`,
  `discreteMixedEnergy_eq_setIntegral`.
- **Fully discrete scheme & static condensation**: `IsMixedRT0Step`, `IsMixedRT0Seq`,
  `isMixedRT0Seq_mem_p0Space`,
  `p0ElemVal_mu_eq_pmePressure_of_isMixedRT0Step`,
  `elem_mass_eqn_of_isMixedRT0Step`,
  `elemVal_eq_of_isMixedRT0Step`, `mixedGradDiv_rt0Basis_right`,
  `totalEdgeWeight_mul_edgeFlux_eq_of_isMixedRT0Step`.
- **Mass conservation & energy dissipation (Theorem 3.1)**:
  `mass_conservation_of_isMixedRT0Step`, `mass_conservation_seq_of_isMixedRT0Seq`,
  `exists_mixedEnergyDensity_taylor`, `mixedEnergyDensity_sub_le`,
  `energy_dissipation_eq_of_isMixedRT0Step`,
  `energy_dissipation_taylor_eq_of_isMixedRT0Step`,
  `energy_dissipation_of_isMixedRT0Step`,
  `energy_dissipation_of_isMixedRT0Step_edges`,
  `energy_dissipation_nonpos_of_isMixedRT0Step`,
  `energy_dissipation_nonpos_of_isMixedRT0Step_of_cfl`,
  `energy_dissipation_seq_of_isMixedRT0Seq`,
  `energy_dissipation_seq_of_isMixedRT0Seq_edges`,
  `energy_antitone_seq_of_isMixedRT0Seq`,
  `energy_antitone_seq_of_isMixedRT0Seq_of_cfl`.
- **CFL positivity preservation (Theorem 3.2, (40))**: `SatisfiesMixedCFL`,
  `elemVal_nonneg_of_isMixedRT0Step_of_cfl`,
  `nonneg_of_isMixedRT0Step_of_cfl`,
  `elemVal_nonneg_seq_of_isMixedRT0Seq_of_cfl`,
  `nonneg_seq_of_isMixedRT0Seq_of_cfl`.

## Source correspondence

- `main.tex`, Section 3 (lines 509–689): (28), (30), Theorem 3.1 ((35a), (35b), (36), (37),
  (38)), and Theorem 3.2 ((40), (41)).

## Formalization notes

- **`main.tex:589–600` (Theorem 3.1 hypotheses & notation)**: the paper states
  energy dissipation assuming only that $\Omega_h$ is a Delaunay triangulation, omitting `1 < m`,
  `0 < Δt`, and nonnegativity `0 ≤ ρPrev`, `0 ≤ ρNext` (which is needed for convexity of
  $U(\rho) = \rho^m / (m - 1)$ at intermediate points $\xi$ when $m \neq 2, 4$, or inferred
  from (40)). Line 597 also prints $\varphi_E(\boldsymbol{\alpha})$ instead of
  $\hat{\rho}_h^{n-1}$ (correct in lines 612, 633), and line 600 calls
  $\frac{m}{m-1}(\rho^n)^{m-1}$ the physical energy (whereas line 462 defines
  $U(\rho) = \rho^m/(m - 1)$).
-/

public section

namespace Papers.arxiv_2303_14216

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace

section SemiDiscreteAndEnergy

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

namespace SimplicialMesh

/-- Exact broken $L^2(\Omega)$ velocity pairing
`∑ K ∈ mesh.elems, ∫ x in K.closedSimplex, ⟪u x, v x⟫` used in Section 3, Eq. (28c). -/
noncomputable def exactVelMass (mesh : SimplicialMesh Ω)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ K ∈ mesh.elems, ∫ x in K.closedSimplex, ⟪u x, v x⟫

/-- Definitional unfolding of `SimplicialMesh.exactVelMass`. -/
theorem exactVelMass_def (mesh : SimplicialMesh Ω)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.exactVelMass u v = ∑ K ∈ mesh.elems, ∫ x in K.closedSimplex, ⟪u x, v x⟫ := by rfl

/-- `mesh.exactVelMass` is symmetric in `u` and `v`. -/
theorem exactVelMass_comm (mesh : SimplicialMesh Ω)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.exactVelMass u v = mesh.exactVelMass v u := by
  simp_rw [mesh.exactVelMass_def, real_inner_comm]

/-- `mesh.exactVelMass u u` is always nonnegative. -/
theorem exactVelMass_self_nonneg (mesh : SimplicialMesh Ω)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ mesh.exactVelMass u u := by
  rw [mesh.exactVelMass_def]
  exact Finset.sum_nonneg fun K _ ↦
    setIntegral_nonneg K.measurableSet_closedSimplex fun _ _ ↦ real_inner_self_nonneg

end SimplicialMesh

/-- Semi-discrete mixed $P_0 \times RT_0$ scheme (Section 3, Eq. (28)) on a 2D conforming mesh:
`(ρ t, μ t, vel t) ∈ Q_h × Q_h × V_h` for `t ≥ 0`, element densities `t ↦ p0ElemVal K (ρ t)`
are differentiable on `(0, ∞)`, and the mixed continuity, Darcy, and pressure equations hold for
every `t > 0`. -/
def IsSemiDiscreteMixedRT0 (mesh : SimplicialMesh Ω) (m : ℝ)
    (ρ μ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (vel : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ t, 0 ≤ t → ρ t ∈ mesh.p0Space ∧ μ t ∈ mesh.p0Space ∧ vel t ∈ mesh.rt0Space) ∧
  (∀ K ∈ mesh.elems, ∀ t, 0 < t → DifferentiableAt ℝ (fun s ↦ p0ElemVal K (ρ s)) t) ∧
  (∀ t, 0 < t → ∀ q ∈ mesh.p0Space,
    mesh.mixedMass (fun x ↦ deriv (fun s ↦ ρ s x) t) q +
      mesh.mixedAdvStiff (mesh.upwindDensity (vel t) (ρ t)) (vel t) q = 0) ∧
  (∀ t, 0 < t → ∀ v ∈ mesh.rt0Space,
    mesh.exactVelMass (vel t) v - mesh.mixedGradDiv (μ t) v = 0) ∧
  ∀ t, 0 < t → ∀ r ∈ mesh.p0Space,
    mesh.mixedMass (fun x ↦ μ t x - PorousMedium.pmePressure m (ρ t x)) r = 0

/-- Characterization of `IsSemiDiscreteMixedRT0`. -/
@[grind =]
theorem isSemiDiscreteMixedRT0_iff (mesh : SimplicialMesh Ω) (m : ℝ)
    (ρ μ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (vel : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsSemiDiscreteMixedRT0 mesh m ρ μ vel ↔
      (∀ t, 0 ≤ t → ρ t ∈ mesh.p0Space ∧ μ t ∈ mesh.p0Space ∧ vel t ∈ mesh.rt0Space) ∧
      (∀ K ∈ mesh.elems, ∀ t, 0 < t → DifferentiableAt ℝ (fun s ↦ p0ElemVal K (ρ s)) t) ∧
      (∀ t, 0 < t → ∀ q ∈ mesh.p0Space,
        mesh.mixedMass (fun x ↦ deriv (fun s ↦ ρ s x) t) q +
          mesh.mixedAdvStiff (mesh.upwindDensity (vel t) (ρ t)) (vel t) q = 0) ∧
      (∀ t, 0 < t → ∀ v ∈ mesh.rt0Space,
        mesh.exactVelMass (vel t) v - mesh.mixedGradDiv (μ t) v = 0) ∧
      ∀ t, 0 < t → ∀ r ∈ mesh.p0Space,
        mesh.mixedMass (fun x ↦ μ t x - PorousMedium.pmePressure m (ρ t x)) r = 0 := by rfl

/-- Element value of the pointwise time derivative equals the time derivative of `p0ElemVal`. -/
theorem p0ElemVal_timeDeriv_eq_deriv_p0ElemVal
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) :
    p0ElemVal K (fun x ↦ deriv (fun s ↦ ρ s x) t) = deriv (fun s ↦ p0ElemVal K (ρ s)) t := by
  simp_rw [p0ElemVal_def]

/-- Pointwise time derivative of `ρ` belongs to `mesh.p0Space` at every `t > 0`. -/
theorem timeDeriv_mem_p0Space_of_p0Space (mesh : SimplicialMesh Ω)
    {ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ∀ t, 0 ≤ t → ρ t ∈ mesh.p0Space)
    {t : ℝ} (ht : 0 < t) :
    (fun x ↦ deriv (fun s ↦ ρ s x) t) ∈ mesh.p0Space := by
  rw [mesh.mem_p0Space_iff]
  refine ⟨fun x hx ↦ ?_, fun K hK ↦ ⟨deriv (fun s ↦ p0ElemVal K (ρ s)) t, fun x hx ↦ ?_⟩⟩
  · have hev : (fun s ↦ ρ s x) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦
        ((mesh.mem_p0Space_iff _).mp (hρ s hs.le)).1 x hx
    rw [hev.deriv_eq, deriv_const']
  · have hev : (fun s ↦ ρ s x) =ᶠ[𝓝 t] fun s ↦ p0ElemVal K (ρ s) :=
      Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦
        mesh.eq_p0ElemVal_of_mem_p0Space (hρ s hs.le) hK hx
    exact hev.deriv_eq

/-- Integral form of `mesh.mixedMass _ q` for the time derivative of `ρ` in Section 3, Eq. (28a). -/
theorem mixedMass_timeDeriv_eq_sum_integrals (mesh : SimplicialMesh Ω)
    {ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ∀ t, 0 ≤ t → ρ t ∈ mesh.p0Space)
    {t : ℝ} (ht : 0 < t) {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : q ∈ mesh.p0Space) :
    mesh.mixedMass (fun x ↦ deriv (fun s ↦ ρ s x) t) q =
      ∑ K ∈ mesh.elems, ∫ x in K.closedSimplex, deriv (fun s ↦ ρ s x) t * q x := by
  have hdt := timeDeriv_mem_p0Space_of_p0Space mesh hρ ht
  rw [mesh.mixedMass_eq_mass_of_mem_p0Space hdt hq, mesh.mass_def]
  have hint : IntegrableOn (fun x ↦ deriv (fun s ↦ ρ s x) t * q x) (closure Ω) := by
    rw [← mesh.cover]
    refine integrableOn_finset_iUnion.mpr fun K hK ↦ ?_
    have hc : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        p0ElemVal K (fun y ↦ deriv (fun s ↦ ρ s y) t) * p0ElemVal K q)
        (interior K.closedSimplex) :=
      integrableOn_const (hs := (lt_of_le_of_lt
        (measure_mono interior_subset) K.isCompact_closedSimplex.measure_lt_top).ne)
    refine (hc.congr_fun (fun x hx ↦ ?_) isOpen_interior.measurableSet).congr_set_ae
      (interior_ae_eq_closedSimplex K).symm
    rw [mesh.eq_p0ElemVal_of_mem_p0Space hdt hK hx, mesh.eq_p0ElemVal_of_mem_p0Space hq hK hx]
  exact mesh.setIntegral_closure_eq_sum_elems hint

/-- Integral form of `mesh.mixedMass _ mesh.oneP0` as the Lebesgue integral over `closure Ω`. -/
theorem mixedMass_oneP0_eq_setIntegral (mesh : SimplicialMesh Ω)
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : q ∈ mesh.p0Space) :
    mesh.mixedMass q mesh.oneP0 = ∫ x in closure Ω, q x := by
  have hint : IntegrableOn q (closure Ω) := by
    rw [← mesh.cover]
    refine integrableOn_finset_iUnion.mpr fun K hK ↦ ?_
    have hc : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ p0ElemVal K q)
        (interior K.closedSimplex) :=
      integrableOn_const (hs := (lt_of_le_of_lt
        (measure_mono interior_subset) K.isCompact_closedSimplex.measure_lt_top).ne)
    exact (hc.congr_fun (fun x hx ↦ (mesh.eq_p0ElemVal_of_mem_p0Space hq hK hx).symm)
      isOpen_interior.measurableSet).congr_set_ae (interior_ae_eq_closedSimplex K).symm
  rw [mesh.setIntegral_closure_eq_sum_elems hint, mesh.mixedMass_def]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [mesh.p0ElemVal_oneP0 hK, mul_one,
    setIntegral_congr_set (interior_ae_eq_closedSimplex K).symm,
    setIntegral_congr_fun isOpen_interior.measurableSet
      (fun x hx ↦ mesh.eq_p0ElemVal_of_mem_p0Space hq hK hx),
    setIntegral_const, smul_eq_mul,
    measureReal_congr (interior_ae_eq_closedSimplex K), volume_real_closedSimplex]

/-- Instantaneous zero time derivative of total mass for a semi-discrete mixed $RT_0$ solution. -/
theorem hasDerivAt_mixedMass_oneP0_zero_of_isSemiDiscreteMixedRT0 (mesh : SimplicialMesh Ω)
    {m : ℝ} {ρ μ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {vel : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hsol : IsSemiDiscreteMixedRT0 mesh m ρ μ vel) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ mesh.mixedMass (ρ s) mesh.oneP0) 0 t := by
  have hsd2 := hsol.2.2.1 t ht mesh.oneP0 mesh.oneP0_mem_p0Space
  rw [mesh.mixedAdvStiff_oneP0_right (hsol.1 t ht.le).2.2, add_zero] at hsd2
  have hsum : HasDerivAt (fun s ↦ mesh.mixedMass (ρ s) mesh.oneP0)
      (mesh.mixedMass (fun x ↦ deriv (fun s ↦ ρ s x) t) mesh.oneP0) t := by
    simp_rw [mesh.mixedMass_def]
    refine HasDerivAt.fun_sum fun K hK ↦ ?_
    have hK_diff : HasDerivAt (fun s ↦ p0ElemVal K (ρ s))
        (p0ElemVal K (fun x ↦ deriv (fun s ↦ ρ s x) t)) t := by
      rw [p0ElemVal_timeDeriv_eq_deriv_p0ElemVal]
      exact (hsol.2.1 K hK t ht).hasDerivAt
    exact ((hK_diff.mul_const (p0ElemVal K mesh.oneP0)).const_mul K.volume).congr_deriv
      (by ring)
  rwa [hsd2] at hsum

/-- Time derivative of total discrete mass vanishes at `t > 0` for `IsSemiDiscreteMixedRT0`. -/
theorem mass_deriv_zero_of_isSemiDiscreteMixedRT0 (mesh : SimplicialMesh Ω)
    {m : ℝ} {ρ μ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {vel : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hsol : IsSemiDiscreteMixedRT0 mesh m ρ μ vel) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ mesh.mixedMass (ρ s) mesh.oneP0) t = 0 :=
  (hasDerivAt_mixedMass_oneP0_zero_of_isSemiDiscreteMixedRT0 mesh hsol ht).deriv

/-- Semi-discrete mass conservation between any two positive times `0 < t₁, t₂`. -/
theorem mass_eq_of_isSemiDiscreteMixedRT0 (mesh : SimplicialMesh Ω)
    {m : ℝ} {ρ μ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {vel : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hsol : IsSemiDiscreteMixedRT0 mesh m ρ μ vel) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    mesh.mixedMass (ρ t₁) mesh.oneP0 = mesh.mixedMass (ρ t₂) mesh.oneP0 := by
  let M : ℝ → ℝ := fun s ↦ mesh.mixedMass (ρ s) mesh.oneP0
  have hconst_le : ∀ {a b : ℝ}, 0 < a → a ≤ b → M b = M a := fun {a b} ha hab ↦
    constant_of_has_deriv_right_zero
      (fun s hs ↦ (hasDerivAt_mixedMass_oneP0_zero_of_isSemiDiscreteMixedRT0 mesh hsol
        (lt_of_lt_of_le ha hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hasDerivAt_mixedMass_oneP0_zero_of_isSemiDiscreteMixedRT0 mesh hsol
        (lt_of_lt_of_le ha hs.1)).hasDerivWithinAt)
      b (Set.right_mem_Icc.mpr hab)
  rcases le_total t₁ t₂ with h | h
  · exact (hconst_le ht₁ h).symm
  · exact hconst_le ht₂ h

/-- Elementwise potential-density relation in the semi-discrete mixed scheme. -/
theorem p0ElemVal_mu_eq_pmePressure_of_isSemiDiscreteMixedRT0 (mesh : SimplicialMesh Ω)
    {m : ℝ} {ρ μ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {vel : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hsol : IsSemiDiscreteMixedRT0 mesh m ρ μ vel) {t : ℝ} (ht : 0 < t)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.elems) :
    p0ElemVal K (μ t) = PorousMedium.pmePressure m (p0ElemVal K (ρ t)) := by
  have heq := hsol.2.2.2.2 t ht (mesh.p0Basis K) (mesh.p0Basis_mem_p0Space K)
  rw [mesh.mixedMass_p0Basis_right _ hK, mul_eq_zero] at heq
  have hzero := heq.resolve_left K.volume_pos.ne'
  rw [p0ElemVal_def] at hzero
  rw [p0ElemVal_def, p0ElemVal_def]
  exact sub_eq_zero.mp hzero

/-- Discrete physical energy $\mathcal{M}_h(U(\rho_h), 1)$ with
$U(\rho) = \rho^m / (m - 1)$. -/
noncomputable def discreteMixedEnergy (mesh : SimplicialMesh Ω) (m : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  mesh.mixedMass (fun x ↦ mixedEnergyDensity m (ρ x)) mesh.oneP0

/-- Definitional unfolding of `discreteMixedEnergy`. -/
theorem discreteMixedEnergy_def (mesh : SimplicialMesh Ω) (m : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    discreteMixedEnergy mesh m ρ =
      mesh.mixedMass (fun x ↦ mixedEnergyDensity m (ρ x)) mesh.oneP0 := by rfl

/-- Element-sum expansion of `discreteMixedEnergy`. -/
theorem discreteMixedEnergy_eq_sum (mesh : SimplicialMesh Ω) (m : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    discreteMixedEnergy mesh m ρ =
      ∑ K ∈ mesh.elems, K.volume * mixedEnergyDensity m (p0ElemVal K ρ) := by
  rw [discreteMixedEnergy_def, mesh.mixedMass_def]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [mesh.p0ElemVal_oneP0 hK, mul_one, p0ElemVal_def, p0ElemVal_def]

/-- Integral representation of `discreteMixedEnergy` for `1 < m` and `ρ ∈ mesh.p0Space`. -/
theorem discreteMixedEnergy_eq_setIntegral (mesh : SimplicialMesh Ω) {m : ℝ} (hm : 1 < m)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ρ ∈ mesh.p0Space) :
    discreteMixedEnergy mesh m ρ = ∫ x in closure Ω, mixedEnergyDensity m (ρ x) := by
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'
  have hp0 : (fun x ↦ mixedEnergyDensity m (ρ x)) ∈ mesh.p0Space := by
    rw [mesh.mem_p0Space_iff]
    refine ⟨fun x hx ↦ ?_, fun K hK ↦
      ⟨mixedEnergyDensity m (p0ElemVal K ρ), fun x hx ↦ ?_⟩⟩
    · rw [((mesh.mem_p0Space_iff _).mp hρ).1 x hx, mixedEnergyDensity_def,
        Real.zero_rpow hm0, zero_div]
    · rw [mesh.eq_p0ElemVal_of_mem_p0Space hρ hK hx]
  exact (discreteMixedEnergy_def mesh m ρ).trans (mixedMass_oneP0_eq_setIntegral mesh hp0)

end SemiDiscreteAndEnergy

section FullyDiscreteScheme

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- One step of the fully discrete mixed $P_0 \times RT_0$ scheme (Section 3, Eq. (30),
(30a)–(30c)). -/
def IsMixedRT0Step (mesh : SimplicialMesh Ω) (m Δt : ℝ)
    (ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ)
    (velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ρPrev ∈ mesh.p0Space ∧ ρNext ∈ mesh.p0Space ∧ μNext ∈ mesh.p0Space ∧
  velNext ∈ mesh.rt0Space ∧
  (∀ q ∈ mesh.p0Space,
    mesh.mixedMass (fun x ↦ (ρNext x - ρPrev x) / Δt) q +
      mesh.mixedAdvStiff (mesh.upwindDensity velNext ρPrev) velNext q = 0) ∧
  (∀ v ∈ mesh.rt0Space,
    mesh.velMass velNext v - mesh.mixedGradDiv μNext v = 0) ∧
  ∀ r ∈ mesh.p0Space,
    mesh.mixedMass (fun x ↦ μNext x - PorousMedium.pmePressure m (ρNext x)) r = 0

/-- Characterization of `IsMixedRT0Step`. -/
@[grind =]
theorem isMixedRT0Step_iff (mesh : SimplicialMesh Ω) (m Δt : ℝ)
    (ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ)
    (velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext ↔
      ρPrev ∈ mesh.p0Space ∧ ρNext ∈ mesh.p0Space ∧ μNext ∈ mesh.p0Space ∧
      velNext ∈ mesh.rt0Space ∧
      (∀ q ∈ mesh.p0Space,
        mesh.mixedMass (fun x ↦ (ρNext x - ρPrev x) / Δt) q +
          mesh.mixedAdvStiff (mesh.upwindDensity velNext ρPrev) velNext q = 0) ∧
      (∀ v ∈ mesh.rt0Space,
        mesh.velMass velNext v - mesh.mixedGradDiv μNext v = 0) ∧
      ∀ r ∈ mesh.p0Space,
        mesh.mixedMass (fun x ↦ μNext x - PorousMedium.pmePressure m (ρNext x)) r = 0 := by rfl

/-- `ℕ`-indexed sequence of iterates `(ρ n, μ n, vel n)_{n : ℕ}` of the fully discrete mixed
$P_0 \times RT_0$ scheme starting from `ρ 0 ∈ mesh.p0Space`, where each transition `n ↦ n + 1`
satisfies `IsMixedRT0Step mesh m Δt (ρ n) (ρ (n + 1)) (μ (n + 1)) (vel (n + 1))`. -/
def IsMixedRT0Seq (mesh : SimplicialMesh Ω) (m Δt : ℝ)
    (ρ μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (vel : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ρ 0 ∈ mesh.p0Space ∧
  ∀ n : ℕ, IsMixedRT0Step mesh m Δt (ρ n) (ρ (n + 1)) (μ (n + 1)) (vel (n + 1))

/-- Characterization of `IsMixedRT0Seq`. -/
@[grind =]
theorem isMixedRT0Seq_iff (mesh : SimplicialMesh Ω) (m Δt : ℝ)
    (ρ μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (vel : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsMixedRT0Seq mesh m Δt ρ μ vel ↔
      ρ 0 ∈ mesh.p0Space ∧
      ∀ n : ℕ, IsMixedRT0Step mesh m Δt (ρ n) (ρ (n + 1)) (μ (n + 1)) (vel (n + 1)) := by rfl

/-- Every iterate `ρ n` of a mixed $P_0 \times RT_0$ sequence lies in `mesh.p0Space`. -/
theorem isMixedRT0Seq_mem_p0Space {mesh : SimplicialMesh Ω} {m Δt : ℝ}
    {ρ μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {vel : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hseq : IsMixedRT0Seq mesh m Δt ρ μ vel) : ∀ n : ℕ, ρ n ∈ mesh.p0Space
  | 0 => hseq.1
  | n + 1 => (hseq.2 n).2.1

/-- Static elimination of potential (Eq. (30c) tested on `mesh.p0Basis K`):
`p0ElemVal K μNext = PorousMedium.pmePressure m (p0ElemVal K ρNext)` for all `K ∈ mesh.elems`. -/
theorem p0ElemVal_mu_eq_pmePressure_of_isMixedRT0Step (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.elems) :
    p0ElemVal K μNext = PorousMedium.pmePressure m (p0ElemVal K ρNext) := by
  have heq := hstep.2.2.2.2.2.2 (mesh.p0Basis K) (mesh.p0Basis_mem_p0Space K)
  rw [mesh.mixedMass_p0Basis_right _ hK, mul_eq_zero] at heq
  have hzero := heq.resolve_left K.volume_pos.ne'
  rw [p0ElemVal_def] at hzero
  rw [p0ElemVal_def, p0ElemVal_def]
  exact sub_eq_zero.mp hzero

/-- Elementwise mass balance Eq. (41) obtained by testing Eq. (30a) against `mesh.p0Basis K`. -/
theorem elem_mass_eqn_of_isMixedRT0Step (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.elems) :
    (K.volume / Δt) * (p0ElemVal K ρNext - p0ElemVal K ρPrev) +
      ∑ e ∈ elemEdges K, mesh.upwindDensity velNext ρPrev K e * mesh.edgeNormalFlux K e velNext =
        0 := by
  have heq := hstep.2.2.2.2.1 (mesh.p0Basis K) (mesh.p0Basis_mem_p0Space K)
  rw [mesh.mixedMass_p0Basis_right _ hK, mesh.mixedAdvStiff_basis_eq _ _ hK, p0ElemVal_def] at heq
  rw [p0ElemVal_def, p0ElemVal_def]
  convert heq using 2
  ring

/-- Explicit elementwise update formula solved from Eq. (41) (`Δt ≠ 0`). -/
theorem elemVal_eq_of_isMixedRT0Step (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hdt : Δt ≠ 0) {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.elems) :
    p0ElemVal K ρNext = p0ElemVal K ρPrev - (Δt / K.volume) *
      ∑ e ∈ elemEdges K,
        mesh.upwindDensity velNext ρPrev K e * mesh.edgeNormalFlux K e velNext := by
  have heqn := elem_mass_eqn_of_isMixedRT0Step mesh hstep hK
  have hk : K.volume ≠ 0 := K.volume_pos.ne'
  have hmul : p0ElemVal K ρNext - p0ElemVal K ρPrev = -((Δt / K.volume) *
      ∑ e ∈ elemEdges K,
        mesh.upwindDensity velNext ρPrev K e * mesh.edgeNormalFlux K e velNext) := by
    have hscaled := congrArg ((Δt / K.volume) * ·) heqn
    rw [mul_zero, mul_add] at hscaled
    have hcoeff :
        (Δt / K.volume) * ((K.volume / Δt) * (p0ElemVal K ρNext - p0ElemVal K ρPrev)) =
          p0ElemVal K ρNext - p0ElemVal K ρPrev := by field_simp
    rw [hcoeff] at hscaled
    linarith
  linarith

/-- Testing `mesh.mixedGradDiv` against an interior-edge basis function `mesh.rt0Basis e₀` yields
the jump of `p0ElemVal K α` across `e₀`. -/
theorem mixedGradDiv_rt0Basis_right (mesh : SimplicialMesh Ω)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) (e₀ : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.mixedGradDiv α (mesh.rt0Basis e₀) =
      ∑ K ∈ mesh.edgeElems e₀, mesh.edgeRelSign K e₀ * p0ElemVal K α := by
  classical
  rw [mesh.mixedGradDiv_def]
  have hK_eq : ∀ K ∈ mesh.elems,
      (∑ e ∈ elemEdges K, p0ElemVal K α * mesh.edgeNormalFlux K e (mesh.rt0Basis e₀)) =
      if e₀ ∈ elemEdges K then mesh.edgeRelSign K e₀ * p0ElemVal K α else 0 := fun K hK ↦ by
    have hterm : ∀ e ∈ elemEdges K,
        p0ElemVal K α * mesh.edgeNormalFlux K e (mesh.rt0Basis e₀) =
          if e = e₀ then mesh.edgeRelSign K e₀ * p0ElemVal K α else 0 := fun e he ↦ by
      rw [mesh.edgeNormalFlux_rt0Basis e₀ hK e]
      by_cases heq : e = e₀
      · subst heq; simp only [he, and_self, ↓reduceIte, mul_comm]
      · simp [heq]
    rw [Finset.sum_congr rfl hterm]
    by_cases he₀ : e₀ ∈ elemEdges K
    · rw [Finset.sum_eq_single e₀]
      · simp [he₀]
      · intro e _ hne; simp [hne]
      · intro hnot; exact absurd he₀ hnot
    · simp only [he₀, ↓reduceIte]
      exact Finset.sum_eq_zero fun e he ↦ by
        have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ he)
        simp [hne]
  rw [Finset.sum_congr rfl hK_eq, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext K; simp [mesh.mem_edgeElems_iff]

/-- Static condensation of the interior-edge velocity flux (Eq. (30b) tested on
`mesh.rt0Basis e₀`):
`mesh.totalEdgeWeight e₀ * mesh.edgeFlux e₀ velNext =
∑ K ∈ mesh.edgeElems e₀, mesh.edgeRelSign K e₀ * p0ElemVal K μNext`. -/
theorem totalEdgeWeight_mul_edgeFlux_eq_of_isMixedRT0Step (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext)
    {e₀ : Sym2 (EuclideanSpace ℝ (Fin 2))} (he₀ : e₀ ∈ mesh.interiorEdges) :
    mesh.totalEdgeWeight e₀ * mesh.edgeFlux e₀ velNext =
      ∑ K ∈ mesh.edgeElems e₀, mesh.edgeRelSign K e₀ * p0ElemVal K μNext := by
  have heq := hstep.2.2.2.2.2.1 (mesh.rt0Basis e₀) (mesh.rt0Basis_mem_rt0Space he₀)
  have hvel : mesh.velMass velNext (mesh.rt0Basis e₀) =
      mesh.totalEdgeWeight e₀ * mesh.edgeFlux e₀ velNext := by
    rw [mesh.velMass_eq_sum_edges hstep.2.2.2.1 (mesh.rt0Basis_mem_rt0Space he₀),
      Finset.sum_eq_single e₀]
    · simp [mesh.edgeFlux_rt0Basis he₀ he₀]
    · intro e he hne; simp [mesh.edgeFlux_rt0Basis he he₀, hne]
    · intro hnot; exact absurd he₀ hnot
  rw [hvel, mixedGradDiv_rt0Basis_right] at heq
  exact sub_eq_zero.mp heq

end FullyDiscreteScheme

section MassConservationAndEnergyDissipation

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Discrete mass conservation (Theorem 3.1, Eq. (35a)): any step of
Eq. (30) with `0 < Δt` conserves total discrete mass:
`mesh.mixedMass ρNext mesh.oneP0 = mesh.mixedMass ρPrev mesh.oneP0`. -/
theorem mass_conservation_of_isMixedRT0Step (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hdt : 0 < Δt) {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext) :
    mesh.mixedMass ρNext mesh.oneP0 = mesh.mixedMass ρPrev mesh.oneP0 := by
  have heq := hstep.2.2.2.2.1 mesh.oneP0 mesh.oneP0_mem_p0Space
  rw [mesh.mixedAdvStiff_oneP0_right hstep.2.2.2.1, add_zero] at heq
  have hfun : (fun x ↦ (ρNext x - ρPrev x) / Δt) = Δt⁻¹ • (ρNext + (-1 : ℝ) • ρPrev) := by
    ext x; simp [div_eq_inv_mul, sub_eq_add_neg]
  rw [hfun, mesh.mixedMass_smul_left, mesh.mixedMass_add_left, mesh.mixedMass_smul_left,
    neg_one_mul, mul_eq_zero] at heq
  have hdiff := heq.resolve_left (inv_ne_zero hdt.ne')
  linarith

/-- Pointwise Taylor expansion (Eq. (38)) for the physical energy density
$U(\rho) = \rho^m / (m - 1)$ with `1 < m` and `0 ≤ a, b`:
`U'(a) * (a - b) = U(a) - U(b) + (1 / 2) * (m * ξ ^ (m - 2)) * (a - b)^2`
for some intermediate point `ξ ∈ Set.uIcc a b` (`0 ≤ ξ`, and `0 < ξ` whenever `a ≠ b`). -/
theorem exists_mixedEnergyDensity_taylor {m : ℝ} (hm : 1 < m) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ ξ ∈ Set.uIcc a b, 0 ≤ ξ ∧ (a ≠ b → 0 < ξ) ∧
      PorousMedium.pmePressure m a * (a - b) =
        mixedEnergyDensity m a - mixedEnergyDensity m b +
          (1 / 2) * (m * ξ ^ (m - 2)) * (a - b) ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦
    mixedEnergyDensity m t - mixedEnergyDensity m b -
      PorousMedium.pmePressure m t * (t - b)
  let ψ : ℝ → ℝ := fun t ↦ (t - b) ^ 2
  have hm0 : 0 ≤ m := (zero_lt_one.trans hm).le
  have hm1 : 0 ≤ m - 1 := (sub_pos.mpr hm).le
  have hφ_cont : Continuous φ := by
    have hU : Continuous (mixedEnergyDensity m) := by
      simp only [funext (mixedEnergyDensity_def m)]
      exact (continuous_id.rpow_const fun _ ↦ Or.inr hm0).div_const (m - 1)
    have hUp : Continuous (PorousMedium.pmePressure m) :=
      continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hm1)
    exact (hU.sub continuous_const).sub (hUp.mul (continuous_id.sub continuous_const))
  have hψ_cont : Continuous ψ := (continuous_id.sub continuous_const).pow 2
  have hφ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt φ ((b - t) * (m * t ^ (m - 2))) t :=
    fun t ht ↦ by
      have h1 := hasDerivAt_mixedEnergyDensity hm t
      have h2 := (PorousMedium.hasDerivAt_pmePressure hm ht).mul
        ((hasDerivAt_id' t).sub_const b)
      exact ((h1.sub_const _).sub h2).congr_deriv (by ring)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (-2 * (b - t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s - b) 1 t := by
      simpa using (hasDerivAt_id' t).sub_const b
    have hmul := (hlin.fun_mul hlin).congr_deriv
      (by ring : 1 * (t - b) + (t - b) * 1 = -2 * (b - t))
    simpa only [ψ, sq] using hmul
  have hφ_b : φ b = 0 := by simp [φ]
  have hψ_b : ψ b = 0 := by simp [ψ]
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      φ (fun t ↦ (b - t) * (m * t ^ (m - 2))) hab hφ_cont.continuousOn
      (fun t ht ↦ hφ_deriv t (lt_of_le_of_lt ha ht.1))
      ψ (fun t ↦ -2 * (b - t)) hψ_cont.continuousOn (fun t _ ↦ hψ_deriv t)
    rw [hφ_b, hψ_b, zero_sub, zero_sub] at hratio
    have hξpos : 0 < ξ := lt_of_le_of_lt ha hξ.1
    have hne : b - ξ ≠ 0 := sub_ne_zero.mpr hξ.2.ne'
    have hmul : (b - ξ) * (2 * φ a) = (b - ξ) * (-((a - b) ^ 2 * (m * ξ ^ (m - 2)))) := by
      calc (b - ξ) * (2 * φ a)
          = (-φ a) * (-2 * (b - ξ)) := by ring
        _ = (-ψ a) * ((b - ξ) * (m * ξ ^ (m - 2))) := hratio.symm
        _ = (b - ξ) * (-((a - b) ^ 2 * (m * ξ ^ (m - 2)))) := by simp only [ψ]; ring
    have hmid := mul_left_cancel₀ hne hmul
    refine ⟨ξ, Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hξ), hξpos.le, fun _ ↦ hξpos, ?_⟩
    dsimp only [φ] at hmid
    linarith
  · refine ⟨a, Set.left_mem_uIcc, ha, fun h ↦ absurd rfl h, by ring⟩
  · obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      φ (fun t ↦ (b - t) * (m * t ^ (m - 2))) hba hφ_cont.continuousOn
      (fun t ht ↦ hφ_deriv t (lt_of_le_of_lt hb ht.1))
      ψ (fun t ↦ -2 * (b - t)) hψ_cont.continuousOn (fun t _ ↦ hψ_deriv t)
    rw [hφ_b, hψ_b, sub_zero, sub_zero] at hratio
    have hξpos : 0 < ξ := lt_of_le_of_lt hb hξ.1
    have hne : b - ξ ≠ 0 := sub_ne_zero.mpr hξ.1.ne
    have hmul : (b - ξ) * (-2 * φ a) = (b - ξ) * ((a - b) ^ 2 * (m * ξ ^ (m - 2))) := by
      calc (b - ξ) * (-2 * φ a)
          = φ a * (-2 * (b - ξ)) := by ring
        _ = ψ a * ((b - ξ) * (m * ξ ^ (m - 2))) := hratio.symm
        _ = (b - ξ) * ((a - b) ^ 2 * (m * ξ ^ (m - 2))) := by simp only [ψ]; ring
    have hmid := mul_left_cancel₀ hne hmul
    refine ⟨ξ, Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hξ), hξpos.le, fun _ ↦ hξpos, ?_⟩
    dsimp only [φ] at hmid
    linarith

/-- Convexity inequality for $U(\rho) = \rho^m / (m - 1)$ (`1 < m`, `0 ≤ a, b`):
`U(a) - U(b) ≤ pmePressure m a * (a - b)`. -/
theorem mixedEnergyDensity_sub_le {m : ℝ} (hm : 1 < m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mixedEnergyDensity m a - mixedEnergyDensity m b ≤
      PorousMedium.pmePressure m a * (a - b) := by
  obtain ⟨ξ, -, hξ0, -, hξ⟩ := exists_mixedEnergyDensity_taylor hm ha hb
  have hm0 : 0 ≤ m := (zero_lt_one.trans hm).le
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * (m * ξ ^ (m - 2)) * (a - b) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hm0 (Real.rpow_nonneg hξ0 _))) (sq_nonneg _)
  linarith

/-- Variational flux-dissipation identity combining Eq. (30a) (`q = μNext`), Eq. (30b)
(`v = rt0FluxEquiv.symm (edgeUpwindDensity * edgeFlux)`), Eq. (36), and Eq. (37):
`mesh.mixedMass (fun x ↦ ρNext x - ρPrev x) μNext =
-Δt * ∑ e ∈ mesh.interiorEdges,
  mesh.totalEdgeWeight e * mesh.edgeUpwindDensity velNext ρPrev e * mesh.edgeFlux e velNext ^ 2`. -/
theorem mixedMass_sub_mu_eq_of_isMixedRT0Step (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hdt : 0 < Δt) {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext) :
    mesh.mixedMass (fun x ↦ ρNext x - ρPrev x) μNext =
      -Δt * ∑ e ∈ mesh.interiorEdges,
        mesh.totalEdgeWeight e * mesh.edgeUpwindDensity velNext ρPrev e *
          mesh.edgeFlux e velNext ^ 2 := by
  let vTest : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    (mesh.rt0FluxEquiv.symm fun e ↦
      mesh.edgeUpwindDensity velNext ρPrev e.1 * mesh.edgeFlux e.1 velNext :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
  have hv_mem : vTest ∈ mesh.rt0Space := Submodule.coe_mem _
  have hv_flux : ∀ e ∈ mesh.interiorEdges,
      mesh.edgeFlux e vTest =
        mesh.edgeUpwindDensity velNext ρPrev e * mesh.edgeFlux e velNext :=
    fun e he ↦ mesh.edgeFlux_rt0FluxEquiv_symm
      (fun e' ↦ mesh.edgeUpwindDensity velNext ρPrev e'.1 * mesh.edgeFlux e'.1 velNext) ⟨e, he⟩
  have hfd2 := hstep.2.2.2.2.1 μNext hstep.2.2.1
  have hfd3 := hstep.2.2.2.2.2.1 vTest hv_mem
  have hA := mesh.mixedGradDiv_rt0FluxEquiv_symm_eq_mixedAdvStiff hstep.2.2.2.1 ρPrev μNext
  have hM := mesh.velMass_flux_eq_sum hstep.2.2.2.1 hv_mem ρPrev hv_flux
  have hadv : mesh.mixedAdvStiff (mesh.upwindDensity velNext ρPrev) velNext μNext =
      ∑ e ∈ mesh.interiorEdges,
        mesh.totalEdgeWeight e * mesh.edgeUpwindDensity velNext ρPrev e *
          mesh.edgeFlux e velNext ^ 2 := by
    rw [hA, ← sub_eq_zero.mp hfd3, hM]
  rw [hadv] at hfd2
  have hscale : Δt * mesh.mixedMass (fun x ↦ (ρNext x - ρPrev x) / Δt) μNext =
      mesh.mixedMass (fun x ↦ ρNext x - ρPrev x) μNext := by
    rw [← mesh.mixedMass_smul_left Δt]
    congr 1; ext x; simp [mul_div_cancel₀ _ hdt.ne']
  have hmul := congrArg (Δt * ·) hfd2
  rw [mul_zero, mul_add, hscale] at hmul
  linarith

/-- Exact discrete energy difference identity (without sign assumptions on `ρPrev, ρNext`). -/
theorem energy_dissipation_eq_of_isMixedRT0Step (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hdt : 0 < Δt) {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext) :
    discreteMixedEnergy mesh m ρNext - discreteMixedEnergy mesh m ρPrev =
      -Δt * (∑ e ∈ mesh.interiorEdges,
        mesh.totalEdgeWeight e * mesh.edgeUpwindDensity velNext ρPrev e *
          mesh.edgeFlux e velNext ^ 2) -
      ∑ K ∈ mesh.elems, K.volume *
        (PorousMedium.pmePressure m (p0ElemVal K ρNext) *
            (p0ElemVal K ρNext - p0ElemVal K ρPrev) -
          (mixedEnergyDensity m (p0ElemVal K ρNext) -
            mixedEnergyDensity m (p0ElemVal K ρPrev))) := by
  have hmain := mixedMass_sub_mu_eq_of_isMixedRT0Step mesh hdt hstep
  have hsum_mu : mesh.mixedMass (fun x ↦ ρNext x - ρPrev x) μNext =
      ∑ K ∈ mesh.elems, K.volume * (PorousMedium.pmePressure m (p0ElemVal K ρNext) *
        (p0ElemVal K ρNext - p0ElemVal K ρPrev)) := by
    rw [mesh.mixedMass_def]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [p0ElemVal_mu_eq_pmePressure_of_isMixedRT0Step mesh hstep hK]
    simp only [p0ElemVal_def]
    ring
  rw [discreteMixedEnergy_eq_sum, discreteMixedEnergy_eq_sum, ← Finset.sum_sub_distrib,
    ← hmain, hsum_mu, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ by ring

/-- Exact intermediate-point Taylor energy dissipation identity (Eq. (38)):
assuming `1 < m`, `0 < Δt`, and nonnegative `ρPrev, ρNext`, there exist intermediate values
`ξ K ∈ Set.uIcc (p0ElemVal K ρNext) (p0ElemVal K ρPrev)` (`0 ≤ ξ K`) such that
`discreteMixedEnergy mesh m ρNext - discreteMixedEnergy mesh m ρPrev =
-Δt * ∑ e ∈ mesh.interiorEdges, ... - ∑ K ∈ mesh.elems, K.volume * ((1/2) (m ξ_K^{m-2}) (Δρ_K)^2)`.
-/
theorem energy_dissipation_taylor_eq_of_isMixedRT0Step (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 1 < m) (hdt : 0 < Δt) {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext)
    (hPrev : ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K ρPrev)
    (hNext : ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K ρNext) :
    ∃ ξ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ,
      (∀ K ∈ mesh.elems,
        ξ K ∈ Set.uIcc (p0ElemVal K ρNext) (p0ElemVal K ρPrev) ∧ 0 ≤ ξ K) ∧
      discreteMixedEnergy mesh m ρNext - discreteMixedEnergy mesh m ρPrev =
        -Δt * (∑ e ∈ mesh.interiorEdges,
          mesh.totalEdgeWeight e * mesh.edgeUpwindDensity velNext ρPrev e *
            mesh.edgeFlux e velNext ^ 2) -
        ∑ K ∈ mesh.elems, K.volume *
          ((1 / 2) * (m * ξ K ^ (m - 2)) * (p0ElemVal K ρNext - p0ElemVal K ρPrev) ^ 2) := by
  classical
  let ξ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ := fun K ↦
    if hK : K ∈ mesh.elems then
      Classical.choose (exists_mixedEnergyDensity_taylor hm (hNext K hK) (hPrev K hK))
    else 0
  refine ⟨ξ, fun K hK ↦ ?_, ?_⟩
  · have hspec := Classical.choose_spec
      (exists_mixedEnergyDensity_taylor hm (hNext K hK) (hPrev K hK))
    simp only [ξ, hK, ↓reduceDIte]
    exact ⟨hspec.1, hspec.2.1⟩
  · rw [energy_dissipation_eq_of_isMixedRT0Step mesh hdt hstep]
    congr 1
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hspec := Classical.choose_spec
      (exists_mixedEnergyDensity_taylor hm (hNext K hK) (hPrev K hK))
    have hξK : ξ K = Classical.choose
        (exists_mixedEnergyDensity_taylor hm (hNext K hK) (hPrev K hK)) := by
      simp only [ξ, hK, ↓reduceDIte]
    rw [hξK]
    congr 1
    linarith [hspec.2.2.2]

/-- Discrete energy dissipation inequality (Theorem 3.1, Eq. (35b)):
under `1 < m`, `0 < Δt`, and elementwise nonnegativity of `ρPrev, ρNext`,
`discreteMixedEnergy mesh m ρNext - discreteMixedEnergy mesh m ρPrev ≤
-Δt * ∑ e ∈ mesh.interiorEdges,
  mesh.totalEdgeWeight e * mesh.edgeUpwindDensity velNext ρPrev e * mesh.edgeFlux e velNext ^ 2`. -/
theorem energy_dissipation_of_isMixedRT0Step (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 1 < m) (hdt : 0 < Δt) {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext)
    (hPrev : ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K ρPrev)
    (hNext : ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K ρNext) :
    discreteMixedEnergy mesh m ρNext - discreteMixedEnergy mesh m ρPrev ≤
      -Δt * ∑ e ∈ mesh.interiorEdges,
        mesh.totalEdgeWeight e * mesh.edgeUpwindDensity velNext ρPrev e *
          mesh.edgeFlux e velNext ^ 2 := by
  rw [energy_dissipation_eq_of_isMixedRT0Step mesh hdt hstep]
  have hnonneg : 0 ≤ ∑ K ∈ mesh.elems, K.volume *
      (PorousMedium.pmePressure m (p0ElemVal K ρNext) *
          (p0ElemVal K ρNext - p0ElemVal K ρPrev) -
        (mixedEnergyDensity m (p0ElemVal K ρNext) -
          mixedEnergyDensity m (p0ElemVal K ρPrev))) :=
    Finset.sum_nonneg fun K hK ↦ mul_nonneg K.volume_pos.le
      (sub_nonneg.mpr (mixedEnergyDensity_sub_le hm (hNext K hK) (hPrev K hK)))
  linarith

/-- Full-edge-sum form of Eq. (35b) summing over `mesh.edges` (boundary edges vanish
because `edgeFlux e velNext = 0`). -/
theorem energy_dissipation_of_isMixedRT0Step_edges (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 1 < m) (hdt : 0 < Δt) {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext)
    (hPrev : ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K ρPrev)
    (hNext : ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K ρNext) :
    discreteMixedEnergy mesh m ρNext - discreteMixedEnergy mesh m ρPrev ≤
      -Δt * ∑ e ∈ mesh.edges,
        mesh.totalEdgeWeight e * mesh.edgeUpwindDensity velNext ρPrev e *
          mesh.edgeFlux e velNext ^ 2 := by
  have heq : (∑ e ∈ mesh.edges,
      mesh.totalEdgeWeight e * mesh.edgeUpwindDensity velNext ρPrev e *
        mesh.edgeFlux e velNext ^ 2) =
      ∑ e ∈ mesh.interiorEdges,
        mesh.totalEdgeWeight e * mesh.edgeUpwindDensity velNext ρPrev e *
          mesh.edgeFlux e velNext ^ 2 := by
    rw [mesh.edges_eq_interiorEdges_union_boundaryEdges,
      Finset.sum_union mesh.disjoint_interiorEdges_boundaryEdges]
    have hbdry : (∑ e ∈ mesh.boundaryEdges,
        mesh.totalEdgeWeight e * mesh.edgeUpwindDensity velNext ρPrev e *
          mesh.edgeFlux e velNext ^ 2) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        rw [mesh.edgeFlux_eq_zero_of_mem_boundaryEdges hstep.2.2.2.1 he]; ring
    rw [hbdry, add_zero]
  rw [heq]
  exact energy_dissipation_of_isMixedRT0Step mesh hm hdt hstep hPrev hNext

private lemma edgeNeighbor_mem_elems (mesh : SimplicialMesh Ω)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.elems)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : mesh.edgeNeighbor K e ∈ mesh.elems := by
  classical
  rw [mesh.edgeNeighbor_def]
  split_ifs with h
  · exact mesh.edgeElems_subset e h.choose_spec.1
  · exact hK

private lemma edgeUpwindDensity_nonneg (mesh : SimplicialMesh Ω)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K ρ)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ mesh.edges) :
    0 ≤ mesh.edgeUpwindDensity u ρ e := by
  have hKo := mesh.edgeOrientElem_mem_edgeElems he
  have hKm : mesh.edgeOrientElem e ∈ mesh.elems := (mesh.mem_edgeElems_iff e _).mp hKo |>.1
  rw [mesh.edgeUpwindDensity_def, mesh.upwindDensity_def]
  by_cases hfl : 0 ≤ mesh.edgeNormalFlux (mesh.edgeOrientElem e) e u
  · rw [FiniteElement.upwindTrace_of_nonneg hfl]; exact hρ _ hKm
  · rw [FiniteElement.upwindTrace_of_neg (not_le.mp hfl)]
    exact hρ _ (edgeNeighbor_mem_elems mesh hKm e)

/-- Energy monotonicity on 2D Delaunay triangulations (Theorem 3.1): under
`mesh.IsDelaunay`, `1 < m`, `0 < Δt`, and elementwise nonnegativity of `ρPrev, ρNext`, discrete
physical energy is nonincreasing:
`discreteMixedEnergy mesh m ρNext ≤ discreteMixedEnergy mesh m ρPrev`. -/
theorem energy_dissipation_nonpos_of_isMixedRT0Step (mesh : SimplicialMesh Ω)
    (hDel : mesh.IsDelaunay) {m Δt : ℝ} (hm : 1 < m) (hdt : 0 < Δt)
    {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext)
    (hPrev : ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K ρPrev)
    (hNext : ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K ρNext) :
    discreteMixedEnergy mesh m ρNext ≤ discreteMixedEnergy mesh m ρPrev := by
  have hle := energy_dissipation_of_isMixedRT0Step mesh hm hdt hstep hPrev hNext
  have hsum : 0 ≤ ∑ e ∈ mesh.interiorEdges,
      mesh.totalEdgeWeight e * mesh.edgeUpwindDensity velNext ρPrev e *
        mesh.edgeFlux e velNext ^ 2 :=
    Finset.sum_nonneg fun e he ↦ mul_nonneg
      (mul_nonneg (mesh.totalEdgeWeight_nonneg_of_mem_interiorEdges hDel he)
        (edgeUpwindDensity_nonneg mesh hPrev (mesh.interiorEdges_subset he)))
      (sq_nonneg _)
  nlinarith

end MassConservationAndEnergyDissipation

section CFLPositivity

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- CFL time-step condition (Theorem 3.2, Eq. (40)) for positivity preservation in the mixed
$RT_0$ scheme: for every element `K ∈ mesh.elems`,
`Δt * (∑_{E ∈ E_K, φ_{E,K}(vel) ≥ 0} |φ_{E,K}(vel)|) / |K| ≤ 1`. -/
def SatisfiesMixedCFL (mesh : SimplicialMesh Ω) (Δt : ℝ)
    (vel : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ K ∈ mesh.elems, Δt * (∑ e ∈ elemEdges K,
    if 0 ≤ mesh.edgeNormalFlux K e vel then |mesh.edgeNormalFlux K e vel| else 0) /
    K.volume ≤ 1

/-- Characterization of `SatisfiesMixedCFL`. -/
@[grind =]
theorem satisfiesMixedCFL_iff (mesh : SimplicialMesh Ω) (Δt : ℝ)
    (vel : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    SatisfiesMixedCFL mesh Δt vel ↔
      ∀ K ∈ mesh.elems, Δt * (∑ e ∈ elemEdges K,
        if 0 ≤ mesh.edgeNormalFlux K e vel then |mesh.edgeNormalFlux K e vel| else 0) /
        K.volume ≤ 1 := by rfl

/-- Elementwise CFL form stated directly over the filtered outflow edge set `E_K^-`. -/
theorem satisfiesMixedCFL_iff_filter (mesh : SimplicialMesh Ω) (Δt : ℝ)
    (vel : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    SatisfiesMixedCFL mesh Δt vel ↔
      ∀ K ∈ mesh.elems, Δt * (∑ e ∈ (elemEdges K).filter (fun e ↦
        0 ≤ mesh.edgeNormalFlux K e vel), |mesh.edgeNormalFlux K e vel|) / K.volume ≤ 1 := by
  classical
  simp only [satisfiesMixedCFL_iff mesh, Finset.sum_filter]

/-- Elementwise positivity preservation under CFL (Theorem 3.2, Eq. (40)): assuming `0 < Δt`,
`SatisfiesMixedCFL mesh Δt velNext`, and `∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K ρPrev`, every updated
element density `p0ElemVal K ρNext` is nonnegative. -/
theorem elemVal_nonneg_of_isMixedRT0Step_of_cfl (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hdt : 0 < Δt) {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext)
    (hcfl : SatisfiesMixedCFL mesh Δt velNext)
    (hPrev : ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K ρPrev) :
    ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K ρNext := by
  intro K hK
  rw [elemVal_eq_of_isMixedRT0Step mesh hdt.ne' hstep hK]
  have hsplit : ∀ e ∈ elemEdges K,
      mesh.upwindDensity velNext ρPrev K e * mesh.edgeNormalFlux K e velNext =
        p0ElemVal K ρPrev *
            (if 0 ≤ mesh.edgeNormalFlux K e velNext then |mesh.edgeNormalFlux K e velNext| else 0) -
          (if mesh.edgeNormalFlux K e velNext < 0 then
            p0ElemVal (mesh.edgeNeighbor K e) ρPrev * |mesh.edgeNormalFlux K e velNext| else 0) :=
    fun e _ ↦ by
      rw [mesh.upwindDensity_def]
      by_cases hfl : 0 ≤ mesh.edgeNormalFlux K e velNext
      · have hnot : ¬ (mesh.edgeNormalFlux K e velNext < 0) := not_lt.mpr hfl
        simp only [FiniteElement.upwindTrace_of_nonneg hfl, hfl, hnot, ↓reduceIte,
          abs_of_nonneg hfl, sub_zero]
      · have hlt : mesh.edgeNormalFlux K e velNext < 0 := not_le.mp hfl
        simp only [FiniteElement.upwindTrace_of_neg hlt, hfl, hlt, ↓reduceIte,
          abs_of_neg hlt]
        ring
  have hsum :
      (∑ e ∈ elemEdges K,
        mesh.upwindDensity velNext ρPrev K e * mesh.edgeNormalFlux K e velNext) =
      p0ElemVal K ρPrev * (∑ e ∈ elemEdges K,
        if 0 ≤ mesh.edgeNormalFlux K e velNext then |mesh.edgeNormalFlux K e velNext| else 0) -
        ∑ e ∈ elemEdges K,
          if mesh.edgeNormalFlux K e velNext < 0 then
            p0ElemVal (mesh.edgeNeighbor K e) ρPrev * |mesh.edgeNormalFlux K e velNext| else 0 := by
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hrew :
      p0ElemVal K ρPrev - (Δt / K.volume) * (∑ e ∈ elemEdges K,
        mesh.upwindDensity velNext ρPrev K e * mesh.edgeNormalFlux K e velNext) =
      p0ElemVal K ρPrev * (1 - Δt * (∑ e ∈ elemEdges K,
        if 0 ≤ mesh.edgeNormalFlux K e velNext then |mesh.edgeNormalFlux K e velNext| else 0) /
          K.volume) +
      (Δt / K.volume) * ∑ e ∈ elemEdges K,
        if mesh.edgeNormalFlux K e velNext < 0 then
          p0ElemVal (mesh.edgeNeighbor K e) ρPrev * |mesh.edgeNormalFlux K e velNext| else 0 := by
    rw [hsum]; ring
  rw [hrew]
  refine add_nonneg
    (mul_nonneg (hPrev K hK) (sub_nonneg.mpr (hcfl K hK)))
    (mul_nonneg (div_nonneg hdt.le K.volume_pos.le) (Finset.sum_nonneg fun e _ ↦ ?_))
  split_ifs
  · exact mul_nonneg (hPrev _ (edgeNeighbor_mem_elems mesh hK e)) (abs_nonneg _)
  · exact le_rfl

/-- Characterization of everywhere nonnegativity on `mesh.p0Space` via element values. -/
theorem nonneg_of_mem_p0Space_iff (mesh : SimplicialMesh Ω)
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : q ∈ mesh.p0Space) :
    (∀ x, 0 ≤ q x) ↔ ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K q := by
  constructor
  · intro hx K _; rw [p0ElemVal_def]; exact hx K.centroid
  · intro hK x
    by_cases hex : ∃ K ∈ mesh.elems, x ∈ interior K.closedSimplex
    · obtain ⟨K, hKm, hxK⟩ := hex
      rw [mesh.eq_p0ElemVal_of_mem_p0Space hq hKm hxK]
      exact hK K hKm
    · push Not at hex
      rw [((mesh.mem_p0Space_iff _).mp hq).1 x hex]

/-- Pointwise positivity preservation under CFL (Theorem 3.2, Eq. (40)): assuming `0 < Δt`,
`SatisfiesMixedCFL mesh Δt velNext`, and `∀ x, 0 ≤ ρPrev x`, the updated piecewise constant
density satisfies `∀ x, 0 ≤ ρNext x`. -/
theorem nonneg_of_isMixedRT0Step_of_cfl (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hdt : 0 < Δt) {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext)
    (hcfl : SatisfiesMixedCFL mesh Δt velNext)
    (hPrev : ∀ x, 0 ≤ ρPrev x) :
    ∀ x, 0 ≤ ρNext x :=
  (nonneg_of_mem_p0Space_iff mesh hstep.2.1).mpr
    (elemVal_nonneg_of_isMixedRT0Step_of_cfl mesh hdt hstep hcfl fun K _ ↦ by
      rw [p0ElemVal_def]; exact hPrev K.centroid)

/-- Combined Delaunay energy monotonicity corollary under `SatisfiesMixedCFL` (removing the
separate `0 ≤ ρNext` assumption). -/
theorem energy_dissipation_nonpos_of_isMixedRT0Step_of_cfl (mesh : SimplicialMesh Ω)
    (hDel : mesh.IsDelaunay) {m Δt : ℝ} (hm : 1 < m) (hdt : 0 < Δt)
    {ρPrev ρNext μNext : EuclideanSpace ℝ (Fin 2) → ℝ}
    {velNext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstep : IsMixedRT0Step mesh m Δt ρPrev ρNext μNext velNext)
    (hcfl : SatisfiesMixedCFL mesh Δt velNext)
    (hPrev : ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K ρPrev) :
    discreteMixedEnergy mesh m ρNext ≤ discreteMixedEnergy mesh m ρPrev :=
  energy_dissipation_nonpos_of_isMixedRT0Step mesh hDel hm hdt hstep hPrev
    (elemVal_nonneg_of_isMixedRT0Step_of_cfl mesh hdt hstep hcfl hPrev)

end CFLPositivity

/-! ### 4. Discrete Time-Step Sequence Properties (Theorems 3.1 and 3.2) -/

section MixedDiscreteSequences

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Mass conservation across all time levels `n : ℕ` for the fully discrete mixed $P_0 \times RT_0$
sequence: `mesh.mixedMass (ρ n) mesh.oneP0 = mesh.mixedMass (ρ 0) mesh.oneP0`. -/
theorem mass_conservation_seq_of_isMixedRT0Seq (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hdt : 0 < Δt) {ρ μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {vel : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hseq : IsMixedRT0Seq mesh m Δt ρ μ vel) :
    ∀ n : ℕ, mesh.mixedMass (ρ n) mesh.oneP0 = mesh.mixedMass (ρ 0) mesh.oneP0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact (mass_conservation_of_isMixedRT0Step mesh hdt (hseq.2 n)).trans ih

/-- Stepwise energy dissipation inequality along a discrete mixed $P_0 \times RT_0$ sequence
(`1 < m`, `0 < Δt`, elementwise nonnegativity). -/
theorem energy_dissipation_seq_of_isMixedRT0Seq (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 1 < m) (hdt : 0 < Δt) {ρ μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {vel : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hseq : IsMixedRT0Seq mesh m Δt ρ μ vel)
    (hnonneg : ∀ n : ℕ, ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K (ρ n)) (n : ℕ) :
    discreteMixedEnergy mesh m (ρ (n + 1)) - discreteMixedEnergy mesh m (ρ n) ≤
      -Δt * ∑ e ∈ mesh.interiorEdges,
        mesh.totalEdgeWeight e * mesh.edgeUpwindDensity (vel (n + 1)) (ρ n) e *
          mesh.edgeFlux e (vel (n + 1)) ^ 2 :=
  energy_dissipation_of_isMixedRT0Step mesh hm hdt (hseq.2 n) (hnonneg n) (hnonneg (n + 1))

/-- Full-edge-sum trajectory energy dissipation inequality summing over `mesh.edges`
(boundary edges vanish by `edgeFlux_eq_zero_of_mem_boundaryEdges`). -/
theorem energy_dissipation_seq_of_isMixedRT0Seq_edges (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 1 < m) (hdt : 0 < Δt) {ρ μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {vel : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hseq : IsMixedRT0Seq mesh m Δt ρ μ vel)
    (hnonneg : ∀ n : ℕ, ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K (ρ n)) (n : ℕ) :
    discreteMixedEnergy mesh m (ρ (n + 1)) - discreteMixedEnergy mesh m (ρ n) ≤
      -Δt * ∑ e ∈ mesh.edges,
        mesh.totalEdgeWeight e * mesh.edgeUpwindDensity (vel (n + 1)) (ρ n) e *
          mesh.edgeFlux e (vel (n + 1)) ^ 2 :=
  energy_dissipation_of_isMixedRT0Step_edges mesh hm hdt (hseq.2 n) (hnonneg n) (hnonneg (n + 1))

/-- Global energy monotonicity across all time levels `n : ℕ` on 2D Delaunay triangulations
(Theorem 3.1). -/
theorem energy_antitone_seq_of_isMixedRT0Seq (mesh : SimplicialMesh Ω)
    (hDel : mesh.IsDelaunay) {m Δt : ℝ} (hm : 1 < m) (hdt : 0 < Δt)
    {ρ μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {vel : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hseq : IsMixedRT0Seq mesh m Δt ρ μ vel)
    (hnonneg : ∀ n : ℕ, ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K (ρ n)) :
    Antitone (fun n : ℕ ↦ discreteMixedEnergy mesh m (ρ n)) :=
  antitone_nat_of_succ_le fun n ↦
    energy_dissipation_nonpos_of_isMixedRT0Step mesh hDel hm hdt (hseq.2 n)
      (hnonneg n) (hnonneg (n + 1))

/-- Elementwise CFL positivity preservation across all time levels `n : ℕ` (Theorem 3.2, (40)). -/
theorem elemVal_nonneg_seq_of_isMixedRT0Seq_of_cfl (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hdt : 0 < Δt) {ρ μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {vel : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hseq : IsMixedRT0Seq mesh m Δt ρ μ vel)
    (hcfl : ∀ n : ℕ, SatisfiesMixedCFL mesh Δt (vel (n + 1)))
    (hinit : ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K (ρ 0)) :
    ∀ n : ℕ, ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K (ρ n) := by
  intro n
  induction n with
  | zero => exact hinit
  | succ n ih => exact elemVal_nonneg_of_isMixedRT0Step_of_cfl mesh hdt (hseq.2 n) (hcfl n) ih

/-- Pointwise CFL positivity preservation across all time levels `n : ℕ` (Theorem 3.2, (40)). -/
theorem nonneg_seq_of_isMixedRT0Seq_of_cfl (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hdt : 0 < Δt) {ρ μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {vel : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hseq : IsMixedRT0Seq mesh m Δt ρ μ vel)
    (hcfl : ∀ n : ℕ, SatisfiesMixedCFL mesh Δt (vel (n + 1)))
    (hinit : ∀ x, 0 ≤ ρ 0 x) (n : ℕ) :
    ∀ x, 0 ≤ ρ n x :=
  (nonneg_of_mem_p0Space_iff mesh (isMixedRT0Seq_mem_p0Space hseq n)).mpr
    (elemVal_nonneg_seq_of_isMixedRT0Seq_of_cfl mesh hdt hseq hcfl
      (fun K _ ↦ by rw [p0ElemVal_def]; exact hinit K.centroid) n)

/-- Combined Delaunay energy monotonicity across all time levels `n : ℕ` under `SatisfiesMixedCFL`
from initial nonnegativity `0 ≤ p0ElemVal K (ρ 0)` (Theorems 3.1 and 3.2). -/
theorem energy_antitone_seq_of_isMixedRT0Seq_of_cfl (mesh : SimplicialMesh Ω)
    (hDel : mesh.IsDelaunay) {m Δt : ℝ} (hm : 1 < m) (hdt : 0 < Δt)
    {ρ μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {vel : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hseq : IsMixedRT0Seq mesh m Δt ρ μ vel)
    (hcfl : ∀ n : ℕ, SatisfiesMixedCFL mesh Δt (vel (n + 1)))
    (hinit : ∀ K ∈ mesh.elems, 0 ≤ p0ElemVal K (ρ 0)) :
    Antitone (fun n : ℕ ↦ discreteMixedEnergy mesh m (ρ n)) :=
  energy_antitone_seq_of_isMixedRT0Seq mesh hDel hm hdt hseq
    (elemVal_nonneg_seq_of_isMixedRT0Seq_of_cfl mesh hdt hseq hcfl hinit)

end MixedDiscreteSequences

end Papers.arxiv_2303_14216
