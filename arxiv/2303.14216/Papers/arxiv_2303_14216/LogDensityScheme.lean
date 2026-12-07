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
public import Papers.arxiv_2303_14216.ConformingP1Mesh

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous Galerkin Log-Density FEM Scheme: Formulations, Conservation, Dissipation & Bounds

Semi-discrete and fully discrete continuous Galerkin $P_1$ log-density finite element schemes for
the porous medium equation, together with mass conservation, positivity preservation, energy
dissipation, and repaired uniform bound preservation from Arjun Vijaywargiya and Guosheng Fu,
*Two Finite Element Approaches for the Porous Medium Equation that are Positivity Preserving and
Energy Stable* (`arXiv:2303.14216v1`, `main.tex`, Section 2, lines
202–445):

1. **Schemes & vertex-quadrature stiffness**:
   `SimplicialMesh.lumpedStiffness` (vertex quadrature (8) for stiffness),
   `IsSemiDiscreteLogDensity` ((5)) with mass conservation
   `mass_deriv_zero_of_isSemiDiscreteLogDensity` and
   `mass_eq_of_isSemiDiscreteLogDensity`,
   `IsLogDensityInitial` ((6)) with vertex-to-domain exponential bound
   propagation `mem_Icc_exp_of_mem_p1Space_of_vertices`,
   `IsLogDensityStep` and `IsLogDensitySeq` ((7)), `discreteLogEnergy`,
   and diagonal lumped mass entries `SimplicialMesh.lumpedMassDiag`.
2. **Positivity, mass conservation & energy dissipation (Theorem 2.1)**:
   Pointwise Taylor identity `exists_exp_mul_sub_eq_taylor` ((15)),
   positivity `exp_pos_of_isLogDensityStep` / `exp_pos_of_isLogDensitySeq`,
   general and concrete mass conservation `mass_conservation_of_isLogDensityStep` /
   `mass_conservation_of_isLogDensitySeq` ((14)), and exact and inequality forms
   of energy dissipation ((16)) for `mass` and `lumpedMass`.
3. **Repaired uniform bound preservation (Theorem 2.3)**:
   Nodal and domain-wide lower, upper, and two-sided uniform bounds (both single-step and
   `ℕ`-indexed sequence forms) for the mass-lumped, edge-stiffness scheme under nonnegative
   assembled edge weights `∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e`.

## Main declarations

- `SimplicialMesh.lumpedStiffness`, `IsSemiDiscreteLogDensity`,
  `mass_deriv_zero_of_isSemiDiscreteLogDensity`,
  `mass_eq_of_isSemiDiscreteLogDensity`,
  `IsLogDensityInitial`, `mem_Icc_exp_of_mem_p1Space_of_vertices`,
  `IsLogDensityStep`, `IsLogDensitySeq`, `isLogDensitySeq_mem_p1Space`,
  `discreteLogEnergy`, `SimplicialMesh.lumpedMassDiag`, `lumpedMass_hatBasis_eq`.
- `exists_exp_mul_sub_eq_taylor`, `exp_mul_sub_ge_sub`,
  `exp_pos_of_isLogDensityStep`, `exp_pos_of_isLogDensitySeq`,
  `mass_conservation_of_isLogDensityStep`, `mass_conservation_of_isLogDensitySeq`,
  `mass_conservation_mass_stiffness`, `mass_conservation_seq_mass_stiffness`,
  `mass_conservation_lumpedMass_stiffness`, `mass_conservation_seq_lumpedMass_stiffness`,
  `mass_conservation_lumpedMass_edgeStiffness`, `mass_conservation_seq_lumpedMass_edgeStiffness`,
  `mass_conservation_lumpedMass_lumpedStiffness`,
  `mass_conservation_seq_lumpedMass_lumpedStiffness`,
  `energy_dissipation_eq_mass_stiffness`,
  `energy_dissipation_taylor_eq_mass_stiffness`,
  `energy_dissipation_mass_stiffness`,
  `energy_dissipation_mass_stiffness_nonpos`,
  `energy_antitone_seq_mass_stiffness`,
  `energy_dissipation_eq_lumpedMass`,
  `energy_dissipation_lumpedMass`,
  `energy_dissipation_lumpedMass_nonpos`,
  `edgeHarmonicAvg_nonneg_of_mem_p1Space`,
  `energy_dissipation_lumpedMass_stiffness`, `energy_antitone_seq_lumpedMass_stiffness`,
  `energy_dissipation_lumpedMass_edgeStiffness`, `energy_antitone_seq_lumpedMass_edgeStiffness`,
  `energy_dissipation_lumpedMass_lumpedStiffness`,
  `energy_antitone_seq_lumpedMass_lumpedStiffness`.
- `uniform_lower_bound_nodal_logDensityStep_edgeStiffness`,
  `uniform_lower_bound_logDensityStep_edgeStiffness`,
  `uniform_upper_bound_nodal_logDensityStep_edgeStiffness`,
  `uniform_upper_bound_logDensityStep_edgeStiffness`,
  `uniform_bounds_nodal_logDensityStep_edgeStiffness`,
  `uniform_bounds_logDensityStep_edgeStiffness`,
  `uniform_lower_bound_nodal_logDensitySeq_edgeStiffness`,
  `uniform_lower_bound_logDensitySeq_edgeStiffness`,
  `uniform_upper_bound_nodal_logDensitySeq_edgeStiffness`,
  `uniform_upper_bound_logDensitySeq_edgeStiffness`,
  `uniform_bounds_nodal_logDensitySeq_edgeStiffness`,
  `uniform_bounds_logDensitySeq_edgeStiffness`,
  `uniform_bounds_logDensitySeq_edgeStiffness_of_initial`.

## Source correspondence

- `main.tex`, Section 2 (Section 2.1, (5), (6), (7), (8), lines 202–296; Section 2.2,
  Theorem 2.1, (14), (15), (16), Theorem 2.3, (20), (21), practical remarks, lines 299–445).

## Formalization notes

- **Uniform boundedness hypothesis (Theorem 2.3, lines 385–425)**: the source claims
  $\omega_{E_{ij}} > 0$ for all $E_{ij} \in \mathcal{E}_h$ is equivalent to the triangulation being
  Delaunay (`mesh.IsDelaunay`). That fails both for boundary edges of a single obtuse triangle in
  $d = 2$ (which is trivially Delaunay while having $\omega_E < 0$) and for general Delaunay
  triangulations in $d \ge 3$ where interior edge weights can be negative. We state and prove the
  sharp repaired theorem under `∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e`.
-/

public section

namespace Papers.arxiv_2303_14216

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace

section LumpedStiffnessAndDiag

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private lemma localGrad_add [NeZero d] (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    localGrad K (α + β) = localGrad K α + localGrad K β := by
  simp only [localGrad_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma localGrad_smul [NeZero d] (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (c : ℝ) (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    localGrad K (c • α) = c • localGrad K α := by
  simp only [localGrad_def, Pi.smul_apply, smul_eq_mul, ← smul_assoc, Finset.smul_sum]

namespace SimplicialMesh

/-- Vertex-quadrature lumped stiffness operator applying vertex mass-lumping quadrature to the
diffusivity weight:
$\sum_{K \in \Omega_h} \left(\sum_{i=0}^d \frac{|K|}{d+1} \gamma(v_i^K)\right)
\langle \nabla_K \alpha, \nabla_K \beta \rangle$. -/
noncomputable def lumpedStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ K ∈ mesh.elems,
    (∑ i : Fin (d + 1), (K.volume / ((d : ℝ) + 1)) * γ (K.points i)) *
      ⟪localGrad K α, localGrad K β⟫

/-- Definitional unfolding of `SimplicialMesh.lumpedStiffness`. -/
theorem lumpedStiffness_def [NeZero d] (mesh : SimplicialMesh Ω)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedStiffness γ α β =
      ∑ K ∈ mesh.elems,
        (∑ i : Fin (d + 1), (K.volume / ((d : ℝ) + 1)) * γ (K.points i)) *
          ⟪localGrad K α, localGrad K β⟫ := by rfl

/-- Symmetry of `mesh.lumpedStiffness` in its trial and test arguments. -/
theorem lumpedStiffness_comm [NeZero d] (mesh : SimplicialMesh Ω)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedStiffness γ α β = mesh.lumpedStiffness γ β α := by
  simp_rw [mesh.lumpedStiffness_def, real_inner_comm]

/-- Positive semidefiniteness of `mesh.lumpedStiffness` when `γ ≥ 0` on `mesh.vertices`. -/
theorem lumpedStiffness_self_nonneg [NeZero d] (mesh : SimplicialMesh Ω)
    {γ : EuclideanSpace ℝ (Fin d) → ℝ} (hγ : ∀ v ∈ mesh.vertices, 0 ≤ γ v)
    (α : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ mesh.lumpedStiffness γ α α := by
  rw [lumpedStiffness_def]
  refine Finset.sum_nonneg fun K hK ↦ mul_nonneg ?_ real_inner_self_nonneg
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg K.volume_pos.le (by positivity)) ?_
  exact hγ (K.points i) ((mesh.mem_vertices_iff _).mpr ⟨K, hK, i, rfl⟩)

/-- Additivity of `mesh.lumpedStiffness` in its first function argument. -/
theorem lumpedStiffness_add_left [NeZero d] (mesh : SimplicialMesh Ω)
    (γ α₁ α₂ β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedStiffness γ (α₁ + α₂) β =
      mesh.lumpedStiffness γ α₁ β + mesh.lumpedStiffness γ α₂ β := by
  simp_rw [mesh.lumpedStiffness_def, localGrad_add, inner_add_left, mul_add,
    Finset.sum_add_distrib]

/-- Additivity of `mesh.lumpedStiffness` in its second function argument. -/
theorem lumpedStiffness_add_right [NeZero d] (mesh : SimplicialMesh Ω)
    (γ α β₁ β₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedStiffness γ α (β₁ + β₂) =
      mesh.lumpedStiffness γ α β₁ + mesh.lumpedStiffness γ α β₂ := by
  rw [mesh.lumpedStiffness_comm, mesh.lumpedStiffness_add_left,
    mesh.lumpedStiffness_comm, mesh.lumpedStiffness_comm γ β₂ α]

/-- Homogeneity of `mesh.lumpedStiffness` in its first function argument. -/
theorem lumpedStiffness_smul_left [NeZero d] (mesh : SimplicialMesh Ω) (c : ℝ)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedStiffness γ (c • α) β = c * mesh.lumpedStiffness γ α β := by
  simp_rw [mesh.lumpedStiffness_def, localGrad_smul, real_inner_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ by ring

/-- Homogeneity of `mesh.lumpedStiffness` in its second function argument. -/
theorem lumpedStiffness_smul_right [NeZero d] (mesh : SimplicialMesh Ω) (c : ℝ)
    (γ α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedStiffness γ α (c • β) = c * mesh.lumpedStiffness γ α β := by
  rw [mesh.lumpedStiffness_comm, mesh.lumpedStiffness_smul_left, mesh.lumpedStiffness_comm]

/-- Vanishing of `mesh.lumpedStiffness` when the first function argument is `mesh.oneP1`. -/
theorem lumpedStiffness_oneP1_left [NeZero d] (mesh : SimplicialMesh Ω)
    (γ β : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedStiffness γ mesh.oneP1 β = 0 := by
  rw [lumpedStiffness_def]
  refine Finset.sum_eq_zero fun K hK ↦ ?_
  have hloc : localGrad K mesh.oneP1 = 0 := by
    rw [localGrad_def]
    have hpt : ∀ i : Fin (d + 1), mesh.oneP1 (K.points i) = 1 := fun i ↦
      mesh.oneP1_apply_of_mem (mesh.closedSimplex_subset_closure hK (K.point_mem_closedSimplex i))
    simp_rw [hpt, one_smul, K.sum_barycentricGrad]
  rw [hloc, inner_zero_left, mul_zero]

/-- Vanishing of `mesh.lumpedStiffness` when the second function argument is `mesh.oneP1`. -/
theorem lumpedStiffness_oneP1_right [NeZero d] (mesh : SimplicialMesh Ω)
    (γ α : EuclideanSpace ℝ (Fin d) → ℝ) :
    mesh.lumpedStiffness γ α mesh.oneP1 = 0 := by
  rw [mesh.lumpedStiffness_comm, mesh.lumpedStiffness_oneP1_left]

/-- Diagonal entry of the lumped mass matrix $M_{vv} = |S_v| / (d + 1)$ at vertex `v`. -/
noncomputable def lumpedMassDiag (mesh : SimplicialMesh Ω)
    (v : mesh.vertices) : ℝ :=
  mesh.vertexPatchVolume v.1 / ((d : ℝ) + 1)

/-- Definitional unfolding of `SimplicialMesh.lumpedMassDiag`. -/
theorem lumpedMassDiag_def (mesh : SimplicialMesh Ω) (v : mesh.vertices) :
    mesh.lumpedMassDiag v = mesh.vertexPatchVolume v.1 / ((d : ℝ) + 1) := by rfl

/-- Strict positivity of each diagonal lumped mass entry `mesh.lumpedMassDiag v`. -/
theorem lumpedMassDiag_pos (mesh : SimplicialMesh Ω) (v : mesh.vertices) :
    0 < mesh.lumpedMassDiag v :=
  div_pos (mesh.vertexPatchVolume_pos v.2) (by positivity)

end SimplicialMesh

/-- Evaluating `mesh.lumpedMass` against the nodal hat basis function `mesh.hatBasis v.1` picks
out `mesh.lumpedMassDiag v * f v.1`. -/
theorem lumpedMass_hatBasis_eq [NeZero d] (mesh : SimplicialMesh Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (v : mesh.vertices) :
    mesh.lumpedMass f (mesh.hatBasis v.1) = mesh.lumpedMassDiag v * f v.1 := by
  classical
  rw [mesh.lumpedMass_eq_sum_vertexPatch, mesh.lumpedMassDiag_def]
  rw [Finset.sum_eq_single v.1]
  · simp [mul_comm (f v.1)]
  · intro w hw hne
    simp [mesh.hatBasis_apply_vertex _ hw, hne]
  · intro hv; exact absurd v.2 hv

end LumpedStiffnessAndDiag

section SemiDiscreteAndInitial

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private lemma continuousOn_exp_of_mem_p1Space (mesh : SimplicialMesh Ω)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : w ∈ mesh.p1Space) :
    ContinuousOn (fun x ↦ Real.exp (w x)) (closure Ω) :=
  Real.continuous_exp.comp_continuousOn (mesh.continuousOn_of_mem_p1Space hw)

private lemma integrableOn_closure_of_continuousOn (mesh : SimplicialMesh Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (closure Ω)) :
    IntegrableOn f (closure Ω) :=
  hf.integrableOn_compact mesh.compact_closure

private lemma abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ max (Real.exp a) (Real.exp b) * |a - b| := by
  have hle : ∀ x y : ℝ, y ≤ x → Real.exp x - Real.exp y ≤ Real.exp x * (x - y) := fun x y _ ↦ by
    have h1 := Real.add_one_le_exp (-(x - y))
    have h2 : Real.exp x * (1 - Real.exp (-(x - y))) ≤ Real.exp x * (x - y) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
    rw [mul_sub, mul_one, ← Real.exp_add] at h2
    simpa [sub_eq_add_neg, add_assoc] using h2
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), neg_sub,
      max_eq_right (Real.exp_le_exp.mpr hab), abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hle b a hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      max_eq_left (Real.exp_le_exp.mpr hba), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle a b hba

/-- Semi-discrete continuous Galerkin log-density scheme:
$u_h(t) \in V_h$ for $t \ge 0$, $t \mapsto u_h(t, x)$ is differentiable on $(0, \infty)$ for
each $x \in \overline{\Omega}$, and for all $t > 0$ and $v_h \in V_h$,
$\mathcal{M}(\partial_t \exp(u_h), v_h) + \mathcal{A}(m \exp(m u_h); u_h, v_h) = 0$. -/
def IsSemiDiscreteLogDensity (mesh : SimplicialMesh Ω) (m : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t, 0 ≤ t → u t ∈ mesh.p1Space) ∧
  (∀ x ∈ closure Ω, ∀ t, 0 < t → DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
  ∀ t, 0 < t → ∀ v ∈ mesh.p1Space,
    mesh.mass (fun x ↦ deriv (fun s ↦ Real.exp (u s x)) t) v +
      mesh.stiffness (fun x ↦ m * Real.exp (m * u t x)) (u t) v = 0

/-- Characterization of `IsSemiDiscreteLogDensity`. -/
@[grind =]
theorem isSemiDiscreteLogDensity_iff (mesh : SimplicialMesh Ω) (m : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSemiDiscreteLogDensity mesh m u ↔
      (∀ t, 0 ≤ t → u t ∈ mesh.p1Space) ∧
      (∀ x ∈ closure Ω, ∀ t, 0 < t → DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      ∀ t, 0 < t → ∀ v ∈ mesh.p1Space,
        mesh.mass (fun x ↦ deriv (fun s ↦ Real.exp (u s x)) t) v +
          mesh.stiffness (fun x ↦ m * Real.exp (m * u t x)) (u t) v = 0 := by rfl

/-- Testing the semi-discrete log-density equation with `mesh.oneP1` shows that the mass pairing
of `∂_t exp(u_h)` against `mesh.oneP1` vanishes for every `t > 0`. -/
theorem mass_timeDeriv_oneP1_eq_zero_of_isSemiDiscreteLogDensity
    (mesh : SimplicialMesh Ω) {m : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSemiDiscreteLogDensity mesh m u) {t : ℝ} (ht : 0 < t) :
    mesh.mass (fun x ↦ deriv (fun s ↦ Real.exp (u s x)) t) mesh.oneP1 = 0 := by
  have heq := hu.2.2 t ht mesh.oneP1 mesh.oneP1_mem_p1Space
  rwa [mesh.stiffness_oneP1_right, add_zero] at heq

/-- Differentiability under the integral sign for the total discrete mass of a semi-discrete
log-density solution `u` at `t > 0`:
`HasDerivAt (fun s ↦ mesh.mass (fun x ↦ Real.exp (u s x)) mesh.oneP1) 0 t`. -/
theorem hasDerivAt_mass_oneP1_zero_of_isSemiDiscreteLogDensity [NeZero d]
    (mesh : SimplicialMesh Ω) {m : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSemiDiscreteLogDensity mesh m u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ mesh.mass (fun x ↦ Real.exp (u s x)) mesh.oneP1) 0 t := by
  classical
  have hslope_v : ∀ v : mesh.vertices, ∀ᶠ s in 𝓝 t,
      |u s v.1 - u t v.1| ≤ (|deriv (fun τ ↦ u τ v.1) t| + 1) * |s - t| := by
    intro v
    have hdiff := (hu.2.1 v.1 (mesh.mem_closure_of_mem_vertices v.2) t ht).hasDerivAt
    have htend := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hdiff) 1 zero_lt_one
    rw [eventually_nhdsWithin_iff] at htend
    refine htend.mono fun s hs ↦ ?_
    by_cases hst : s = t
    · subst hst; simp
    · have hlt := hs hst
      rw [Real.dist_eq, slope_def_field] at hlt
      have habs : |(u s v.1 - u t v.1) / (s - t)| ≤ |deriv (fun τ ↦ u τ v.1) t| + 1 := by
        have htri := abs_sub_abs_le_abs_sub ((u s v.1 - u t v.1) / (s - t))
          (deriv (fun τ ↦ u τ v.1) t)
        linarith
      rw [abs_div] at habs
      exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hst))).mp habs
  have hall : ∀ᶠ s in 𝓝 t, s ∈ Set.Ioi 0 ∧ ∀ v ∈ mesh.vertices,
      |u s v - u t v| ≤ (|deriv (fun τ ↦ u τ v) t| + 1) * |s - t| :=
    Filter.Eventually.and (Ioi_mem_nhds ht)
      (by simpa [Finset.mem_coe] using Filter.eventually_all.mpr hslope_v)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall
  let C₀ : ℝ := ∑ v ∈ mesh.vertices, (|deriv (fun τ ↦ u τ v) t| + 1)
  let M₀ : ℝ := (∑ v ∈ mesh.vertices, |u t v|) + C₀ * δ
  have hC₀_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun v _ ↦ by positivity
  have hbound_x : ∀ s ∈ Metric.ball t δ, ∀ x ∈ closure Ω,
      |u s x| ≤ M₀ ∧ |u s x - u t x| ≤ C₀ * |s - t| := by
    intro s hs x hx
    obtain ⟨hs0, hs_v⟩ := hball hs
    have hus_p1 : u s ∈ mesh.p1Space := hu.1 s hs0.le
    have hut_p1 : u t ∈ mesh.p1Space := hu.1 t ht.le
    have hhat_sum : ∑ v ∈ mesh.vertices, mesh.hatBasis v x = 1 := mesh.sum_hatBasis_eq_one hx
    have hhat_nonneg : ∀ v, 0 ≤ mesh.hatBasis v x := fun v ↦ mesh.hatBasis_nonneg v x
    have hdiff_x : |u s x - u t x| ≤ C₀ * |s - t| := by
      have hexp_s := congr_fun (mesh.eq_sum_hatBasis_of_mem_p1Space hus_p1) x
      have hexp_t := congr_fun (mesh.eq_sum_hatBasis_of_mem_p1Space hut_p1) x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hexp_s hexp_t
      rw [hexp_s, hexp_t, ← Finset.sum_sub_distrib]
      calc |∑ v ∈ mesh.vertices, (u s v * mesh.hatBasis v x - u t v * mesh.hatBasis v x)|
          ≤ ∑ v ∈ mesh.vertices, |u s v * mesh.hatBasis v x - u t v * mesh.hatBasis v x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ v ∈ mesh.vertices, |u s v - u t v| * mesh.hatBasis v x :=
            Finset.sum_congr rfl fun v _ ↦ by
              rw [← sub_mul, abs_mul, abs_of_nonneg (hhat_nonneg v)]
        _ ≤ ∑ v ∈ mesh.vertices, (C₀ * |s - t|) * mesh.hatBasis v x := by
            refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right ?_ (hhat_nonneg v)
            have hsingle : |deriv (fun τ ↦ u τ v) t| + 1 ≤ C₀ :=
              Finset.single_le_sum (f := fun w ↦ |deriv (fun τ ↦ u τ w) t| + 1)
                (fun w _ ↦ by positivity) hv
            exact (hs_v v hv).trans (mul_le_mul_of_nonneg_right hsingle (abs_nonneg _))
        _ = C₀ * |s - t| := by rw [← Finset.mul_sum, hhat_sum, mul_one]
    have hval_x : |u s x| ≤ M₀ := by
      have hexp_s := congr_fun (mesh.eq_sum_hatBasis_of_mem_p1Space hus_p1) x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hexp_s
      rw [hexp_s]
      calc |∑ v ∈ mesh.vertices, u s v * mesh.hatBasis v x|
          ≤ ∑ v ∈ mesh.vertices, |u s v * mesh.hatBasis v x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ v ∈ mesh.vertices, |u s v| * mesh.hatBasis v x :=
            Finset.sum_congr rfl fun v _ ↦ by rw [abs_mul, abs_of_nonneg (hhat_nonneg v)]
        _ ≤ ∑ v ∈ mesh.vertices, M₀ * mesh.hatBasis v x := by
            refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right ?_ (hhat_nonneg v)
            have hvt : |u t v| ≤ ∑ w ∈ mesh.vertices, |u t w| :=
              Finset.single_le_sum (f := fun w ↦ |u t w|) (fun w _ ↦ abs_nonneg _) hv
            have hvd : |u s v - u t v| ≤ C₀ * δ := by
              have hsingle : |deriv (fun τ ↦ u τ v) t| + 1 ≤ C₀ :=
                Finset.single_le_sum (f := fun w ↦ |deriv (fun τ ↦ u τ w) t| + 1)
                  (fun w _ ↦ by positivity) hv
              have hst_lt : |s - t| < δ := by simpa [Real.dist_eq] using hs
              exact (hs_v v hv).trans
                ((mul_le_mul_of_nonneg_right hsingle (abs_nonneg _)).trans
                  (mul_le_mul_of_nonneg_left hst_lt.le hC₀_nonneg))
            have htri := abs_sub_abs_le_abs_sub (u s v) (u t v)
            linarith
        _ = M₀ := by rw [← Finset.mul_sum, hhat_sum, mul_one]
    exact ⟨hval_x, hdiff_x⟩
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (closure Ω)
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s x ↦ (s - t)⁻¹ * (Real.exp (u s x) - Real.exp (u t x))
  let F' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ deriv (fun τ ↦ Real.exp (u τ x)) t
  have hF_meas : ∀ᶠ s in 𝓝[≠] t, AEStronglyMeasurable (F s) μ := by
    refine nhdsWithin_le_nhds (Filter.Eventually.mono (Metric.ball_mem_nhds t hδ) fun s hs ↦ ?_)
    have hs0 := (hball hs).1
    have hcont : ContinuousOn (F s) (closure Ω) :=
      continuousOn_const.mul
        ((continuousOn_exp_of_mem_p1Space mesh (hu.1 s hs0.le)).sub
          (continuousOn_exp_of_mem_p1Space mesh (hu.1 t ht.le)))
    exact hcont.aestronglyMeasurable isClosed_closure.measurableSet
  have hF_bound : ∀ᶠ s in 𝓝[≠] t, ∀ᵐ x ∂μ, ‖F s x‖ ≤ Real.exp M₀ * C₀ := by
    refine nhdsWithin_le_nhds (Filter.Eventually.mono (Metric.ball_mem_nhds t hδ) fun s hs ↦ ?_)
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with x hx
    obtain ⟨hsx, hsd⟩ := hbound_x s hs x hx
    have htx : |u t x| ≤ M₀ := (hbound_x t (Metric.mem_ball_self hδ) x hx).1
    have hexp_max : max (Real.exp (u s x)) (Real.exp (u t x)) ≤ Real.exp M₀ :=
      max_le (Real.exp_le_exp.mpr (le_trans (le_abs_self _) hsx))
        (Real.exp_le_exp.mpr (le_trans (le_abs_self _) htx))
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    by_cases hst : s = t
    · subst hst; simp [mul_nonneg (Real.exp_pos M₀).le hC₀_nonneg]
    · calc |s - t|⁻¹ * |Real.exp (u s x) - Real.exp (u t x)|
          ≤ |s - t|⁻¹ * (Real.exp M₀ * (C₀ * |s - t|)) :=
            mul_le_mul_of_nonneg_left
              ((abs_exp_sub_exp_le (u s x) (u t x)).trans
                (mul_le_mul hexp_max hsd (abs_nonneg _) (Real.exp_pos M₀).le))
              (inv_nonneg.mpr (abs_nonneg (s - t)))
        _ = (|s - t|⁻¹ * |s - t|) * (Real.exp M₀ * C₀) := by ring
        _ = Real.exp M₀ * C₀ := by
            rw [inv_mul_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr hst)), one_mul]
  have hbound_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ Real.exp M₀ * C₀) μ :=
    integrableOn_const (hs := mesh.volume_closure_lt_top.ne)
  have h_lim : ∀ᵐ x ∂μ, Tendsto (fun s ↦ F s x) (𝓝[≠] t) (𝓝 (F' x)) := by
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with x hx
    have hdiff_exp : HasDerivAt (fun τ ↦ Real.exp (u τ x)) (F' x) t :=
      (Real.differentiableAt_exp.comp t (hu.2.1 x hx t ht)).hasDerivAt
    have hlim := hasDerivAt_iff_tendsto_slope.mp hdiff_exp
    refine hlim.congr fun s ↦ ?_
    rw [slope_def_field, div_eq_inv_mul]
  have htend_int := tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ Real.exp M₀ * C₀) hF_meas hF_bound hbound_int h_lim
  have hev_slope : (fun s ↦ ∫ x in closure Ω, F s x) =ᶠ[𝓝[≠] t]
      slope (fun s ↦ mesh.mass (fun x ↦ Real.exp (u s x)) mesh.oneP1) t := by
    refine nhdsWithin_le_nhds (Filter.Eventually.mono (Metric.ball_mem_nhds t hδ) fun s hs ↦ ?_)
    have hs0 := (hball hs).1
    have hints : IntegrableOn (fun x ↦ Real.exp (u s x)) (closure Ω) :=
      integrableOn_closure_of_continuousOn mesh
        (continuousOn_exp_of_mem_p1Space mesh (hu.1 s hs0.le))
    have hintt : IntegrableOn (fun x ↦ Real.exp (u t x)) (closure Ω) :=
      integrableOn_closure_of_continuousOn mesh
        (continuousOn_exp_of_mem_p1Space mesh (hu.1 t ht.le))
    have hms : mesh.mass (fun x ↦ Real.exp (u s x)) mesh.oneP1 =
        ∫ x in closure Ω, Real.exp (u s x) := by
      rw [mesh.mass_def]
      exact setIntegral_congr_fun isClosed_closure.measurableSet fun x hx ↦ by
        rw [mesh.oneP1_apply_of_mem hx, mul_one]
    have hmt : mesh.mass (fun x ↦ Real.exp (u t x)) mesh.oneP1 =
        ∫ x in closure Ω, Real.exp (u t x) := by
      rw [mesh.mass_def]
      exact setIntegral_congr_fun isClosed_closure.measurableSet fun x hx ↦ by
        rw [mesh.oneP1_apply_of_mem hx, mul_one]
    rw [slope_def_field, div_eq_inv_mul, hms, hmt, ← integral_sub hints hintt,
      ← smul_eq_mul, ← integral_smul]
    rfl
  have hint_zero : ∫ x in closure Ω, F' x = 0 := by
    have hcong : ∫ x in closure Ω, F' x =
        mesh.mass (fun x ↦ deriv (fun s ↦ Real.exp (u s x)) t) mesh.oneP1 := by
      rw [mesh.mass_def]
      exact setIntegral_congr_fun isClosed_closure.measurableSet fun x hx ↦ by
        rw [mesh.oneP1_apply_of_mem hx, mul_one]
    rw [hcong, mass_timeDeriv_oneP1_eq_zero_of_isSemiDiscreteLogDensity mesh hu ht]
  rw [hasDerivAt_iff_tendsto_slope]
  exact (htend_int.congr' hev_slope).trans (by rw [hint_zero])

/-- Time derivative of total discrete mass vanishes at every `t > 0` for any semi-discrete
log-density solution `u`. -/
theorem mass_deriv_zero_of_isSemiDiscreteLogDensity [NeZero d]
    (mesh : SimplicialMesh Ω) {m : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSemiDiscreteLogDensity mesh m u) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ mesh.mass (fun x ↦ Real.exp (u s x)) mesh.oneP1) t = 0 :=
  (hasDerivAt_mass_oneP1_zero_of_isSemiDiscreteLogDensity mesh hu ht).deriv

/-- Semi-discrete mass conservation between any two positive times `0 < t₁, t₂`:
`mesh.mass (fun x ↦ Real.exp (u t₁ x)) mesh.oneP1 =
mesh.mass (fun x ↦ Real.exp (u t₂ x)) mesh.oneP1`. -/
theorem mass_eq_of_isSemiDiscreteLogDensity [NeZero d]
    (mesh : SimplicialMesh Ω) {m : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSemiDiscreteLogDensity mesh m u) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    mesh.mass (fun x ↦ Real.exp (u t₁ x)) mesh.oneP1 =
      mesh.mass (fun x ↦ Real.exp (u t₂ x)) mesh.oneP1 := by
  let M : ℝ → ℝ := fun s ↦ mesh.mass (fun x ↦ Real.exp (u s x)) mesh.oneP1
  have hconst_le : ∀ {a b : ℝ}, 0 < a → a ≤ b → M b = M a := fun {a b} ha hab ↦
    constant_of_has_deriv_right_zero
      (fun s hs ↦ (hasDerivAt_mass_oneP1_zero_of_isSemiDiscreteLogDensity mesh hu
        (lt_of_lt_of_le ha hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hasDerivAt_mass_oneP1_zero_of_isSemiDiscreteLogDensity mesh hu
        (lt_of_lt_of_le ha hs.1)).hasDerivWithinAt)
      b (Set.right_mem_Icc.mpr hab)
  rcases le_total t₁ t₂ with h | h
  · exact (hconst_le ht₁ h).symm
  · exact hconst_le ht₂ h

/-- Discrete nodal initial condition: $u_0 \in V_h$ and for every vertex $v \in \mathcal{V}_h$,
$\rho_0(v) > 0$ and $u_0(v) = \log(\rho_0(v))$. -/
def IsLogDensityInitial (mesh : SimplicialMesh Ω)
    (ρ₀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  u₀ ∈ mesh.p1Space ∧ ∀ v ∈ mesh.vertices, 0 < ρ₀ v ∧ u₀ v = Real.log (ρ₀ v)

/-- Characterization of `IsLogDensityInitial`. -/
@[grind =]
theorem isLogDensityInitial_iff (mesh : SimplicialMesh Ω)
    (ρ₀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLogDensityInitial mesh ρ₀ u₀ ↔
      u₀ ∈ mesh.p1Space ∧ ∀ v ∈ mesh.vertices, 0 < ρ₀ v ∧ u₀ v = Real.log (ρ₀ v) := by rfl

/-- Lower bound propagation from mesh vertices to `closure Ω` for `u ∈ mesh.p1Space`
(`0 < ε₁`). -/
theorem le_exp_of_mem_p1Space_of_vertices [NeZero d] (mesh : SimplicialMesh Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ mesh.p1Space) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hv : ∀ v ∈ mesh.vertices, ε₁ ≤ Real.exp (u v))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    ε₁ ≤ Real.exp (u x) := by
  obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp (mesh.cover.symm ▸ hx)
  rw [mesh.eq_sum_barycentricAffine_of_mem_p1Space hu hK hxK]
  have hnonneg : ∀ i : Fin (d + 1), 0 ≤ K.barycentricAffine i x :=
    (mem_closedSimplex_iff_barycentricAffine_nonneg K x).mp hxK
  have hlog : Real.log ε₁ ≤ ∑ i : Fin (d + 1), u (K.points i) * K.barycentricAffine i x := by
    calc Real.log ε₁ = ∑ i : Fin (d + 1), Real.log ε₁ * K.barycentricAffine i x := by
          rw [← Finset.mul_sum, K.sum_barycentricAffine x, mul_one]
      _ ≤ ∑ i : Fin (d + 1), u (K.points i) * K.barycentricAffine i x := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hnonneg i)
          exact (Real.log_le_iff_le_exp hε₁).mpr
            (hv (K.points i) ((mesh.mem_vertices_iff _).mpr ⟨K, hK, i, rfl⟩))
  simpa only [Real.exp_log hε₁] using Real.exp_le_exp.mpr hlog

/-- Upper bound propagation from mesh vertices to `closure Ω` for `u ∈ mesh.p1Space`. -/
theorem exp_le_of_mem_p1Space_of_vertices [NeZero d] (mesh : SimplicialMesh Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ mesh.p1Space) {ε₂ : ℝ}
    (hv : ∀ v ∈ mesh.vertices, Real.exp (u v) ≤ ε₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    Real.exp (u x) ≤ ε₂ := by
  obtain ⟨v₀, hv₀⟩ := mesh.vertices_nonempty
  have hε₂ : 0 < ε₂ := lt_of_lt_of_le (Real.exp_pos _) (hv v₀ hv₀)
  obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.mp (mesh.cover.symm ▸ hx)
  rw [mesh.eq_sum_barycentricAffine_of_mem_p1Space hu hK hxK]
  have hnonneg : ∀ i : Fin (d + 1), 0 ≤ K.barycentricAffine i x :=
    (mem_closedSimplex_iff_barycentricAffine_nonneg K x).mp hxK
  have hlog : ∑ i : Fin (d + 1), u (K.points i) * K.barycentricAffine i x ≤ Real.log ε₂ := by
    calc ∑ i : Fin (d + 1), u (K.points i) * K.barycentricAffine i x
        ≤ ∑ i : Fin (d + 1), Real.log ε₂ * K.barycentricAffine i x := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hnonneg i)
          exact (Real.le_log_iff_exp_le hε₂).mpr
            (hv (K.points i) ((mesh.mem_vertices_iff _).mpr ⟨K, hK, i, rfl⟩))
      _ = Real.log ε₂ := by rw [← Finset.mul_sum, K.sum_barycentricAffine x, mul_one]
  simpa only [Real.exp_log hε₂] using Real.exp_le_exp.mpr hlog

/-- Propagation of two-sided density bounds `[ε₁, ε₂]` (`0 < ε₁`) from mesh vertices to all
`x ∈ closure Ω` via barycentric convex combination for `u ∈ mesh.p1Space`. -/
theorem mem_Icc_exp_of_mem_p1Space_of_vertices [NeZero d] (mesh : SimplicialMesh Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ mesh.p1Space) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hv : ∀ v ∈ mesh.vertices, Real.exp (u v) ∈ Set.Icc ε₁ ε₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    Real.exp (u x) ∈ Set.Icc ε₁ ε₂ :=
  ⟨le_exp_of_mem_p1Space_of_vertices mesh hu hε₁ (fun v hvm ↦ (hv v hvm).1) hx,
   exp_le_of_mem_p1Space_of_vertices mesh hu (fun v hvm ↦ (hv v hvm).2) hx⟩

/-- Initial vertex density bounds `[ε₁, ε₂]` (`0 < ε₁`) under `IsLogDensityInitial` propagate
to all `x ∈ closure Ω`. -/
theorem mem_Icc_exp_of_isLogDensityInitial [NeZero d] (mesh : SimplicialMesh Ω)
    {ρ₀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hic : IsLogDensityInitial mesh ρ₀ u₀)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hv : ∀ v ∈ mesh.vertices, ρ₀ v ∈ Set.Icc ε₁ ε₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    Real.exp (u₀ x) ∈ Set.Icc ε₁ ε₂ :=
  mem_Icc_exp_of_mem_p1Space_of_vertices mesh hic.1 hε₁
    (fun v hvm ↦ by
      obtain ⟨hpos, heq⟩ := hic.2 v hvm
      rw [heq, Real.exp_log hpos]
      exact hv v hvm) hx

/-- One step of the fully discrete semi-implicit log-density FEM scheme:
$u^{n-1}, u^n \in V_h$ and for all $v_h \in V_h$,
$\mathcal{M}\left(\frac{\exp(u^n) - \exp(u^{n-1})}{\Delta t}, v_h\right)
+ \mathcal{A}(m \exp(m u^{n-1}); u^n, v_h) = 0$. -/
def IsLogDensityStep (mesh : SimplicialMesh Ω)
    (M : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  uPrev ∈ mesh.p1Space ∧ uNext ∈ mesh.p1Space ∧ ∀ v ∈ mesh.p1Space,
    M (fun x ↦ (Real.exp (uNext x) - Real.exp (uPrev x)) / Δt) v +
      A (fun x ↦ m * Real.exp (m * uPrev x)) uNext v = 0

/-- Characterization of `IsLogDensityStep`. -/
@[grind =]
theorem isLogDensityStep_iff (mesh : SimplicialMesh Ω)
    (M : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLogDensityStep mesh M A m Δt uPrev uNext ↔
      uPrev ∈ mesh.p1Space ∧ uNext ∈ mesh.p1Space ∧ ∀ v ∈ mesh.p1Space,
        M (fun x ↦ (Real.exp (uNext x) - Real.exp (uPrev x)) / Δt) v +
          A (fun x ↦ m * Real.exp (m * uPrev x)) uNext v = 0 := by rfl

/-- `ℕ`-indexed sequence of iterates `(u n)_{n : ℕ}` of the fully discrete semi-implicit
log-density FEM scheme starting from `u 0 ∈ mesh.p1Space`. -/
def IsLogDensitySeq (mesh : SimplicialMesh Ω)
    (M : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  u 0 ∈ mesh.p1Space ∧ ∀ n : ℕ, IsLogDensityStep mesh M A m Δt (u n) (u (n + 1))

/-- Characterization of `IsLogDensitySeq`. -/
@[grind =]
theorem isLogDensitySeq_iff (mesh : SimplicialMesh Ω)
    (M : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (m Δt : ℝ) (u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLogDensitySeq mesh M A m Δt u ↔
      u 0 ∈ mesh.p1Space ∧ ∀ n : ℕ, IsLogDensityStep mesh M A m Δt (u n) (u (n + 1)) := by rfl

/-- Every iterate `u n` of a discrete log-density sequence lies in `mesh.p1Space`. -/
theorem isLogDensitySeq_mem_p1Space {mesh : SimplicialMesh Ω}
    {M : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh M A m Δt u) : ∀ n : ℕ, u n ∈ mesh.p1Space
  | 0 => hseq.1
  | n + 1 => (hseq.2 n).2.1

/-- Discrete log-density energy $E_h^n = \mathcal{M}(\exp(u_h^n), u_h^n - 1)$. -/
noncomputable def discreteLogEnergy
    (M : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  M (fun x ↦ Real.exp (u x)) (fun x ↦ u x - 1)

/-- Definitional unfolding of `discreteLogEnergy`. -/
theorem discreteLogEnergy_def
    (M : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteLogEnergy M u = M (fun x ↦ Real.exp (u x)) (fun x ↦ u x - 1) := by rfl

end SemiDiscreteAndInitial

section PositivityMassEnergy

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Pointwise Taylor identity:
$(\exp(a) - \exp(b)) a = \exp(a)(a - 1) - \exp(b)(b - 1) + \frac{1}{2} \exp(\xi)(a - b)^2$
for some $\xi$ between $a$ and $b$. -/
theorem exists_exp_mul_sub_eq_taylor (a b : ℝ) :
    ∃ ξ ∈ Set.uIcc a b,
      (Real.exp a - Real.exp b) * a =
        Real.exp a * (a - 1) - Real.exp b * (b - 1) + (1 / 2) * Real.exp ξ * (a - b) ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp a - Real.exp t - (a - t) * Real.exp t
  let ψ : ℝ → ℝ := fun t ↦ (a - t) ^ 2
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-(a - t) * Real.exp t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.exp a - Real.exp s) (-Real.exp t) t := by
      simpa using (hasDerivAt_const t (Real.exp a)).fun_sub (Real.hasDerivAt_exp t)
    have h2 : HasDerivAt (fun s ↦ (a - s) * Real.exp s)
        ((-1) * Real.exp t + (a - t) * Real.exp t) t := by
      simpa using ((hasDerivAt_const t a).fun_sub (hasDerivAt_id t)).fun_mul
        (Real.hasDerivAt_exp t)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (-2 * (a - t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a - s) (-1) t := by
      simpa using (hasDerivAt_const t a).fun_sub (hasDerivAt_id t)
    have hpow := (hasDerivAt_pow 2 (a - t)).comp t hlin
    exact hpow.congr_deriv (by ring)
  have hφ_cont : Continuous φ :=
    continuous_const.sub Real.continuous_exp |>.sub
      ((continuous_const.sub continuous_id).mul Real.continuous_exp)
  have hψ_cont : Continuous ψ := (continuous_const.sub continuous_id).pow 2
  have hφ_a : φ a = 0 := by simp [φ]
  have hψ_a : ψ a = 0 := by simp [ψ]
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      φ (fun t ↦ -(a - t) * Real.exp t) hab hφ_cont.continuousOn (fun t _ ↦ hφ_deriv t)
      ψ (fun t ↦ -2 * (a - t)) hψ_cont.continuousOn (fun t _ ↦ hψ_deriv t)
    rw [hφ_a, hψ_a, sub_zero, sub_zero] at hratio
    have hne : a - ξ ≠ 0 := sub_ne_zero.mpr hξ.1.ne
    have hmid : (a - b) ^ 2 * Real.exp ξ = 2 * φ b := by
      have hmul : -(a - ξ) * ((a - b) ^ 2 * Real.exp ξ) = -(a - ξ) * (2 * φ b) := by
        calc -(a - ξ) * ((a - b) ^ 2 * Real.exp ξ)
            = ψ b * (-(a - ξ) * Real.exp ξ) := by simp only [ψ]; ring
          _ = φ b * (-2 * (a - ξ)) := hratio
          _ = -(a - ξ) * (2 * φ b) := by ring
      exact mul_left_cancel₀ (neg_ne_zero.mpr hne) hmul
    refine ⟨ξ, Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hξ), ?_⟩
    dsimp only [φ] at hmid
    linarith
  · refine ⟨a, Set.left_mem_uIcc, by ring⟩
  · obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      φ (fun t ↦ -(a - t) * Real.exp t) hba hφ_cont.continuousOn (fun t _ ↦ hφ_deriv t)
      ψ (fun t ↦ -2 * (a - t)) hψ_cont.continuousOn (fun t _ ↦ hψ_deriv t)
    rw [hφ_a, hψ_a, zero_sub, zero_sub] at hratio
    have hne : a - ξ ≠ 0 := sub_ne_zero.mpr hξ.2.ne'
    have hmid : (a - b) ^ 2 * Real.exp ξ = 2 * φ b := by
      have hmul : (a - ξ) * ((a - b) ^ 2 * Real.exp ξ) = (a - ξ) * (2 * φ b) := by
        calc (a - ξ) * ((a - b) ^ 2 * Real.exp ξ)
            = -ψ b * (-(a - ξ) * Real.exp ξ) := by simp only [ψ]; ring
          _ = -φ b * (-2 * (a - ξ)) := hratio
          _ = (a - ξ) * (2 * φ b) := by ring
      exact mul_left_cancel₀ hne hmul
    refine ⟨ξ, Set.Icc_subset_uIcc' (Set.Ioo_subset_Icc_self hξ), ?_⟩
    dsimp only [φ] at hmid
    linarith

/-- Convexity inequality accompanying `exists_exp_mul_sub_eq_taylor`:
$\exp(a)(a - 1) - \exp(b)(b - 1) \le (\exp(a) - \exp(b)) a$. -/
theorem exp_mul_sub_ge_sub (a b : ℝ) :
    Real.exp a * (a - 1) - Real.exp b * (b - 1) ≤ (Real.exp a - Real.exp b) * a := by
  obtain ⟨ξ, -, hξ⟩ := exists_exp_mul_sub_eq_taylor a b
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * Real.exp ξ * (a - b) ^ 2 := by positivity
  linarith

private lemma exp_mass_pos_of_mem_p1Space {mesh : SimplicialMesh Ω}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ mesh.p1Space) :
    (∀ x, 0 < Real.exp (u x)) ∧ 0 < mesh.mass (fun x ↦ Real.exp (u x)) mesh.oneP1 := by
  refine ⟨fun x ↦ Real.exp_pos (u x), ?_⟩
  obtain ⟨x₀, hx₀⟩ := mesh.vertices_nonempty
  have hx₀_cl : x₀ ∈ closure Ω := mesh.mem_closure_of_mem_vertices hx₀
  have hcont : ContinuousOn (fun x ↦ Real.exp (u x)) (closure Ω) :=
    continuousOn_exp_of_mem_p1Space mesh hu
  obtain ⟨xm, -, hmin⟩ := mesh.compact_closure.exists_isMinOn ⟨x₀, hx₀_cl⟩ hcont
  have hcm : 0 < Real.exp (u xm) := Real.exp_pos _
  have hvol : 0 < volume.real (closure Ω) := mesh.volume_closure_pos
  have hint : IntegrableOn (fun x ↦ Real.exp (u x)) (closure Ω) :=
    integrableOn_closure_of_continuousOn mesh hcont
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (u xm))
      (closure Ω) :=
    integrableOn_const (hs := mesh.volume_closure_lt_top.ne)
  have hmono : Real.exp (u xm) * volume.real (closure Ω) ≤
      ∫ x in closure Ω, Real.exp (u x) := by
    calc Real.exp (u xm) * volume.real (closure Ω)
        = ∫ _x in closure Ω, Real.exp (u xm) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in closure Ω, Real.exp (u x) :=
          setIntegral_mono_on hconst hint isClosed_closure.measurableSet fun x hx ↦ hmin hx
  have hmass_eq : mesh.mass (fun x ↦ Real.exp (u x)) mesh.oneP1 =
      ∫ x in closure Ω, Real.exp (u x) := by
    rw [mesh.mass_def]
    exact setIntegral_congr_fun isClosed_closure.measurableSet fun x hx ↦ by
      rw [mesh.oneP1_apply_of_mem hx, mul_one]
  rw [hmass_eq]
  exact lt_of_lt_of_le (mul_pos hcm hvol) hmono

/-- Positivity of reconstructed density: any discrete step `uNext` satisfies $0 < \exp(u^n(x))$
everywhere and has strictly positive total `mesh.mass`. -/
theorem exp_pos_of_isLogDensityStep {mesh : SimplicialMesh Ω}
    {M : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh M A m Δt uPrev uNext) :
    (∀ x, 0 < Real.exp (uNext x)) ∧ 0 < mesh.mass (fun x ↦ Real.exp (uNext x)) mesh.oneP1 :=
  exp_mass_pos_of_mem_p1Space hstep.2.1

/-- General discrete mass conservation for any linear mass operator `M` and stiffness operator
`A` vanishing against `mesh.oneP1` on the right (`0 < Δt`). -/
theorem mass_conservation_of_isLogDensityStep (mesh : SimplicialMesh Ω)
    {M : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh M A m Δt uPrev uNext) (hdt : 0 < Δt)
    (hM_add : ∀ α β, ContinuousOn α (closure Ω) → ContinuousOn β (closure Ω) →
      M (α + β) mesh.oneP1 = M α mesh.oneP1 + M β mesh.oneP1)
    (hM_smul : ∀ c α, M (c • α) mesh.oneP1 = c * M α mesh.oneP1)
    (hA : A (fun x ↦ m * Real.exp (m * uPrev x)) uNext mesh.oneP1 = 0) :
    M (fun x ↦ Real.exp (uNext x)) mesh.oneP1 =
      M (fun x ↦ Real.exp (uPrev x)) mesh.oneP1 := by
  have heq := hstep.2.2 mesh.oneP1 mesh.oneP1_mem_p1Space
  rw [hA, add_zero] at heq
  have hfun : (fun x ↦ (Real.exp (uNext x) - Real.exp (uPrev x)) / Δt) =
      Δt⁻¹ • ((fun x ↦ Real.exp (uNext x)) + (-1 : ℝ) • (fun x ↦ Real.exp (uPrev x))) := by
    ext x; simp [div_eq_inv_mul, sub_eq_add_neg]
  have h1 : ContinuousOn (fun x ↦ Real.exp (uNext x)) (closure Ω) :=
    continuousOn_exp_of_mem_p1Space mesh hstep.2.1
  have h2 : ContinuousOn ((-1 : ℝ) • fun x ↦ Real.exp (uPrev x)) (closure Ω) :=
    (continuousOn_exp_of_mem_p1Space mesh hstep.1).const_smul (-1)
  rw [hfun, hM_smul, hM_add _ _ h1 h2, hM_smul, neg_one_mul, mul_eq_zero] at heq
  have hdiff : M (fun x ↦ Real.exp (uNext x)) mesh.oneP1 +
      -M (fun x ↦ Real.exp (uPrev x)) mesh.oneP1 = 0 :=
    heq.resolve_left (inv_ne_zero hdt.ne')
  linarith

private lemma mass_add_oneP1_of_continuousOn (mesh : SimplicialMesh Ω)
    (α β : EuclideanSpace ℝ (Fin d) → ℝ)
    (hα : ContinuousOn α (closure Ω)) (hβ : ContinuousOn β (closure Ω)) :
    mesh.mass (α + β) mesh.oneP1 = mesh.mass α mesh.oneP1 + mesh.mass β mesh.oneP1 :=
  mesh.mass_add_left
    (integrableOn_closure_of_continuousOn mesh (hα.mul (mesh.continuousOn_of_mem_p1Space
      mesh.oneP1_mem_p1Space)))
    (integrableOn_closure_of_continuousOn mesh (hβ.mul (mesh.continuousOn_of_mem_p1Space
      mesh.oneP1_mem_p1Space)))

/-- Mass conservation for the exact `(mesh.mass, mesh.stiffness)` scheme (`0 < Δt`). -/
theorem mass_conservation_mass_stiffness (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.mass mesh.stiffness m Δt uPrev uNext) (hdt : 0 < Δt) :
    mesh.mass (fun x ↦ Real.exp (uNext x)) mesh.oneP1 =
      mesh.mass (fun x ↦ Real.exp (uPrev x)) mesh.oneP1 :=
  mass_conservation_of_isLogDensityStep mesh hstep hdt
    (mass_add_oneP1_of_continuousOn mesh)
    (fun c α ↦ mesh.mass_smul_left c α mesh.oneP1)
    (mesh.stiffness_oneP1_right _ _)

/-- Mass conservation for `(mesh.lumpedMass, mesh.stiffness)` (`0 < Δt`). -/
theorem mass_conservation_lumpedMass_stiffness (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass mesh.stiffness m Δt uPrev uNext)
    (hdt : 0 < Δt) :
    mesh.lumpedMass (fun x ↦ Real.exp (uNext x)) mesh.oneP1 =
      mesh.lumpedMass (fun x ↦ Real.exp (uPrev x)) mesh.oneP1 :=
  mass_conservation_of_isLogDensityStep mesh hstep hdt
    (fun α β _ _ ↦ mesh.lumpedMass_add_left α β mesh.oneP1)
    (fun c α ↦ mesh.lumpedMass_smul_left c α mesh.oneP1)
    (mesh.stiffness_oneP1_right _ _)

/-- Mass conservation for `(mesh.lumpedMass, mesh.edgeStiffness)` (`0 < Δt`). -/
theorem mass_conservation_lumpedMass_edgeStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass mesh.edgeStiffness m Δt uPrev uNext)
    (hdt : 0 < Δt) :
    mesh.lumpedMass (fun x ↦ Real.exp (uNext x)) mesh.oneP1 =
      mesh.lumpedMass (fun x ↦ Real.exp (uPrev x)) mesh.oneP1 :=
  mass_conservation_of_isLogDensityStep mesh hstep hdt
    (fun α β _ _ ↦ mesh.lumpedMass_add_left α β mesh.oneP1)
    (fun c α ↦ mesh.lumpedMass_smul_left c α mesh.oneP1)
    (mesh.edgeStiffness_oneP1_right _ _)

/-- Mass conservation for `(mesh.lumpedMass, mesh.lumpedStiffness)` (`0 < Δt`). -/
theorem mass_conservation_lumpedMass_lumpedStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass mesh.lumpedStiffness m Δt uPrev uNext)
    (hdt : 0 < Δt) :
    mesh.lumpedMass (fun x ↦ Real.exp (uNext x)) mesh.oneP1 =
      mesh.lumpedMass (fun x ↦ Real.exp (uPrev x)) mesh.oneP1 :=
  mass_conservation_of_isLogDensityStep mesh hstep hdt
    (fun α β _ _ ↦ mesh.lumpedMass_add_left α β mesh.oneP1)
    (fun c α ↦ mesh.lumpedMass_smul_left c α mesh.oneP1)
    (mesh.lumpedStiffness_oneP1_right _ _)

/-- Exact energy dissipation identity for `(mesh.mass, mesh.stiffness)`:
$E_h^n - E_h^{n-1} = -\Delta t \mathcal{A}(m \exp(m u^{n-1}); u^n, u^n)
- \int_{\overline{\Omega}} R(u^n, u^{n-1})\,dx$, where
$R(a, b) = (\exp a - \exp b) a - (\exp a (a - 1) - \exp b (b - 1)) \ge 0$. -/
theorem energy_dissipation_eq_mass_stiffness (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.mass mesh.stiffness m Δt uPrev uNext) (hdt : 0 < Δt) :
    discreteLogEnergy mesh.mass uNext - discreteLogEnergy mesh.mass uPrev =
      -Δt * mesh.stiffness (fun x ↦ m * Real.exp (m * uPrev x)) uNext uNext -
        ∫ x in closure Ω,
          ((Real.exp (uNext x) - Real.exp (uPrev x)) * uNext x -
            (Real.exp (uNext x) * (uNext x - 1) - Real.exp (uPrev x) * (uPrev x - 1))) := by
  have huPrev_c : ContinuousOn uPrev (closure Ω) := mesh.continuousOn_of_mem_p1Space hstep.1
  have huNext_c : ContinuousOn uNext (closure Ω) := mesh.continuousOn_of_mem_p1Space hstep.2.1
  have hc1 : ContinuousOn (fun x ↦ (Real.exp (uNext x) - Real.exp (uPrev x)) * uNext x)
      (closure Ω) :=
    ((Real.continuous_exp.comp_continuousOn huNext_c).sub
      (Real.continuous_exp.comp_continuousOn huPrev_c)).mul huNext_c
  have hc2 : ContinuousOn (fun x ↦ Real.exp (uNext x) * (uNext x - 1)) (closure Ω) :=
    (Real.continuous_exp.comp_continuousOn huNext_c).mul (huNext_c.sub continuousOn_const)
  have hc3 : ContinuousOn (fun x ↦ Real.exp (uPrev x) * (uPrev x - 1)) (closure Ω) :=
    (Real.continuous_exp.comp_continuousOn huPrev_c).mul (huPrev_c.sub continuousOn_const)
  have h1 := integrableOn_closure_of_continuousOn mesh hc1
  have h2 := integrableOn_closure_of_continuousOn mesh hc2
  have h3 := integrableOn_closure_of_continuousOn mesh hc3
  have h23 : IntegrableOn
      (fun x ↦ Real.exp (uNext x) * (uNext x - 1) - Real.exp (uPrev x) * (uPrev x - 1))
      (closure Ω) :=
    integrableOn_closure_of_continuousOn mesh (hc2.sub hc3)
  have heq := hstep.2.2 uNext hstep.2.1
  have hmass_eq : mesh.mass (fun x ↦ (Real.exp (uNext x) - Real.exp (uPrev x)) / Δt) uNext =
      Δt⁻¹ * ∫ x in closure Ω, (Real.exp (uNext x) - Real.exp (uPrev x)) * uNext x := by
    rw [mesh.mass_def, ← smul_eq_mul, ← integral_smul]
    exact setIntegral_congr_fun isClosed_closure.measurableSet fun x _ ↦ by
      simp [smul_eq_mul, div_eq_inv_mul]; ring
  rw [hmass_eq] at heq
  have hint_eq : ∫ x in closure Ω, (Real.exp (uNext x) - Real.exp (uPrev x)) * uNext x =
      -Δt * mesh.stiffness (fun x ↦ m * Real.exp (m * uPrev x)) uNext uNext := by
    have hmul := congrArg (Δt * ·) heq
    rw [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul] at hmul
    linarith
  have hsub23 :
      (∫ x in closure Ω, Real.exp (uNext x) * (uNext x - 1)) -
          (∫ x in closure Ω, Real.exp (uPrev x) * (uPrev x - 1)) =
        ∫ x in closure Ω,
          (Real.exp (uNext x) * (uNext x - 1) - Real.exp (uPrev x) * (uPrev x - 1)) :=
    (integral_sub h2 h3).symm
  have hrem := integral_sub h1 h23
  change (∫ x in closure Ω,
      ((Real.exp (uNext x) - Real.exp (uPrev x)) * uNext x -
        (Real.exp (uNext x) * (uNext x - 1) - Real.exp (uPrev x) * (uPrev x - 1)))) =
    (∫ x in closure Ω, (Real.exp (uNext x) - Real.exp (uPrev x)) * uNext x) -
      (∫ x in closure Ω,
        (Real.exp (uNext x) * (uNext x - 1) - Real.exp (uPrev x) * (uPrev x - 1))) at hrem
  rw [discreteLogEnergy_def, discreteLogEnergy_def, mesh.mass_def, mesh.mass_def]
  linarith [hsub23, hrem, hint_eq]

/-- Exact intermediate-point Taylor energy identity for `(mesh.mass, mesh.stiffness)`. -/
theorem energy_dissipation_taylor_eq_mass_stiffness (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.mass mesh.stiffness m Δt uPrev uNext) (hdt : 0 < Δt) :
    ∃ ξ : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x, ξ x ∈ Set.uIcc (uNext x) (uPrev x)) ∧
      discreteLogEnergy mesh.mass uNext - discreteLogEnergy mesh.mass uPrev =
        -Δt * mesh.stiffness (fun x ↦ m * Real.exp (m * uPrev x)) uNext uNext -
          mesh.mass (fun x ↦ Real.exp (ξ x)) (fun x ↦ (uNext x - uPrev x) ^ 2 / 2) := by
  let ξ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ Classical.choose (exists_exp_mul_sub_eq_taylor (uNext x) (uPrev x))
  refine ⟨ξ, fun x ↦ ?_, ?_⟩
  · exact (Classical.choose_spec (exists_exp_mul_sub_eq_taylor (uNext x) (uPrev x))).1
  · rw [energy_dissipation_eq_mass_stiffness mesh hstep hdt, mesh.mass_def]
    congr 1
    refine setIntegral_congr_fun isClosed_closure.measurableSet fun x _ ↦ ?_
    have hspec := (Classical.choose_spec (exists_exp_mul_sub_eq_taylor (uNext x) (uPrev x))).2
    dsimp only [ξ]
    linarith

/-- Discrete energy dissipation inequality for `(mesh.mass, mesh.stiffness)` (`0 < Δt`):
$E_h^n - E_h^{n-1} \le -\Delta t \mathcal{A}(m \exp(m u^{n-1}); u^n, u^n)$. -/
theorem energy_dissipation_mass_stiffness (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.mass mesh.stiffness m Δt uPrev uNext) (hdt : 0 < Δt) :
    discreteLogEnergy mesh.mass uNext - discreteLogEnergy mesh.mass uPrev ≤
      -Δt * mesh.stiffness (fun x ↦ m * Real.exp (m * uPrev x)) uNext uNext := by
  rw [energy_dissipation_eq_mass_stiffness mesh hstep hdt]
  have hnonneg : 0 ≤ ∫ x in closure Ω,
      ((Real.exp (uNext x) - Real.exp (uPrev x)) * uNext x -
        (Real.exp (uNext x) * (uNext x - 1) - Real.exp (uPrev x) * (uPrev x - 1))) :=
    setIntegral_nonneg isClosed_closure.measurableSet fun x _ ↦
      sub_nonneg.mpr (exp_mul_sub_ge_sub (uNext x) (uPrev x))
  linarith

/-- Energy monotonicity $E_h^n \le E_h^{n-1}$ for `(mesh.mass, mesh.stiffness)` when `0 ≤ m`
and `0 < Δt`. -/
theorem energy_dissipation_mass_stiffness_nonpos (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.mass mesh.stiffness m Δt uPrev uNext) (hdt : 0 < Δt) :
    discreteLogEnergy mesh.mass uNext ≤ discreteLogEnergy mesh.mass uPrev := by
  have h1 := energy_dissipation_mass_stiffness mesh hstep hdt
  have h2 : 0 ≤ mesh.stiffness (fun x ↦ m * Real.exp (m * uPrev x)) uNext uNext :=
    mesh.stiffness_self_nonneg (fun x _ ↦ mul_nonneg hm (Real.exp_pos _).le) uNext
  nlinarith

/-- Exact intermediate-point Taylor energy identity for `(mesh.lumpedMass, A)`. -/
theorem energy_dissipation_eq_lumpedMass (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass A m Δt uPrev uNext) (hdt : 0 < Δt) :
    ∃ ξ : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x, ξ x ∈ Set.uIcc (uNext x) (uPrev x)) ∧
      discreteLogEnergy mesh.lumpedMass uNext - discreteLogEnergy mesh.lumpedMass uPrev =
        -Δt * A (fun x ↦ m * Real.exp (m * uPrev x)) uNext uNext -
          mesh.lumpedMass (fun x ↦ Real.exp (ξ x)) (fun x ↦ (uNext x - uPrev x) ^ 2 / 2) := by
  let ξ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ Classical.choose (exists_exp_mul_sub_eq_taylor (uNext x) (uPrev x))
  refine ⟨ξ, fun x ↦ ?_, ?_⟩
  · exact (Classical.choose_spec (exists_exp_mul_sub_eq_taylor (uNext x) (uPrev x))).1
  · have heq := hstep.2.2 uNext hstep.2.1
    have hmass_eq : mesh.lumpedMass (fun x ↦ (Real.exp (uNext x) - Real.exp (uPrev x)) / Δt) uNext =
        Δt⁻¹ * mesh.lumpedMass (fun x ↦ Real.exp (uNext x) - Real.exp (uPrev x)) uNext := by
      rw [← mesh.lumpedMass_smul_left Δt⁻¹]
      congr 1; ext x; simp [div_eq_inv_mul]
    rw [hmass_eq] at heq
    have hmul : mesh.lumpedMass (fun x ↦ Real.exp (uNext x) - Real.exp (uPrev x)) uNext =
        -Δt * A (fun x ↦ m * Real.exp (m * uPrev x)) uNext uNext := by
      have h := congrArg (Δt * ·) heq
      rw [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul] at h
      linarith
    rw [discreteLogEnergy_def, discreteLogEnergy_def, ← hmul,
      mesh.lumpedMass_def, mesh.lumpedMass_def, mesh.lumpedMass_def, mesh.lumpedMass_def]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hspec := (Classical.choose_spec
      (exists_exp_mul_sub_eq_taylor (uNext (K.points i)) (uPrev (K.points i)))).2
    dsimp only [ξ]
    have hlhs : Real.exp (uNext (K.points i)) * (uNext (K.points i) - 1) -
        Real.exp (uPrev (K.points i)) * (uPrev (K.points i) - 1) =
        (Real.exp (uNext (K.points i)) - Real.exp (uPrev (K.points i))) * uNext (K.points i) -
          Real.exp (ξ (K.points i)) * ((uNext (K.points i) - uPrev (K.points i)) ^ 2 / 2) := by
      dsimp only [ξ]; linarith
    simp only [← mul_sub]
    exact congrArg (K.volume / ((d : ℝ) + 1) * ·) hlhs

/-- Energy dissipation inequality for `(mesh.lumpedMass, A)` (`0 < Δt`):
$E_{h,\mathrm{lump}}^n - E_{h,\mathrm{lump}}^{n-1} \le
-\Delta t \mathcal{A}(m \exp(m u^{n-1}); u^n, u^n)$. -/
theorem energy_dissipation_lumpedMass (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass A m Δt uPrev uNext) (hdt : 0 < Δt) :
    discreteLogEnergy mesh.lumpedMass uNext - discreteLogEnergy mesh.lumpedMass uPrev ≤
      -Δt * A (fun x ↦ m * Real.exp (m * uPrev x)) uNext uNext := by
  obtain ⟨ξ, -, hξ⟩ := energy_dissipation_eq_lumpedMass mesh hstep hdt
  have hnonneg : 0 ≤ mesh.lumpedMass (fun x ↦ Real.exp (ξ x))
      (fun x ↦ (uNext x - uPrev x) ^ 2 / 2) := by
    rw [mesh.lumpedMass_def]
    exact Finset.sum_nonneg fun K _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (div_nonneg K.volume_pos.le (by positivity))
        (mul_nonneg (Real.exp_pos _).le (by positivity))
  linarith

/-- Energy monotonicity for `(mesh.lumpedMass, A)` when `0 ≤ A ... uNext uNext` and `0 < Δt`. -/
theorem energy_dissipation_lumpedMass_nonpos (mesh : SimplicialMesh Ω)
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass A m Δt uPrev uNext) (hdt : 0 < Δt)
    (hA : 0 ≤ A (fun x ↦ m * Real.exp (m * uPrev x)) uNext uNext) :
    discreteLogEnergy mesh.lumpedMass uNext ≤ discreteLogEnergy mesh.lumpedMass uPrev := by
  have h := energy_dissipation_lumpedMass mesh hstep hdt
  nlinarith

/-- Nonnegativity of the edge harmonic average `edgeHarmonicAvg (fun x ↦ m * Real.exp (m * u x))`
on every mesh edge `e ∈ mesh.edges` whenever `0 ≤ m` and `u ∈ mesh.p1Space`. -/
theorem edgeHarmonicAvg_nonneg_of_mem_p1Space (mesh : SimplicialMesh Ω)
    {m : ℝ} (hm : 0 ≤ m) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ mesh.p1Space)
    {e : Sym2 (EuclideanSpace ℝ (Fin d))} (he : e ∈ mesh.edges) :
    0 ≤ edgeHarmonicAvg (fun x ↦ m * Real.exp (m * u x)) e := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · induction e using Sym2.ind with | _ a b => simp
  · obtain ⟨K, hK, i, j, -, rfl⟩ := (mesh.mem_edges_iff e).mp he
    rw [edgeHarmonicAvg_mk]
    have hseg : segment ℝ (K.points i) (K.points j) ⊆ closure Ω :=
      (K.convex_closedSimplex.segment_subset (K.point_mem_closedSimplex i)
        (K.point_mem_closedSimplex j)).trans (mesh.closedSimplex_subset_closure hK)
    have hcont : ContinuousOn (fun x ↦ m * Real.exp (m * u x))
        (segment ℝ (K.points i) (K.points j)) :=
      continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.mul (mesh.continuousOn_of_mem_p1Space hu)).mono hseg))
    exact (harmonicAvg_pos hcont fun _ _ ↦ mul_pos hm_pos (Real.exp_pos _)).le

/-- Energy dissipation for `(mesh.lumpedMass, mesh.stiffness)` (`0 ≤ m`, `0 < Δt`). -/
theorem energy_dissipation_lumpedMass_stiffness (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass mesh.stiffness m Δt uPrev uNext)
    (hdt : 0 < Δt) :
    discreteLogEnergy mesh.lumpedMass uNext ≤ discreteLogEnergy mesh.lumpedMass uPrev :=
  energy_dissipation_lumpedMass_nonpos mesh hstep hdt
    (mesh.stiffness_self_nonneg (fun _ _ ↦ mul_nonneg hm (Real.exp_pos _).le) uNext)

/-- Energy dissipation for `(mesh.lumpedMass, mesh.edgeStiffness)` (`0 ≤ m`, `0 < Δt`,
nonnegative edge weights). -/
theorem energy_dissipation_lumpedMass_edgeStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass mesh.edgeStiffness m Δt uPrev uNext)
    (hdt : 0 < Δt) :
    discreteLogEnergy mesh.lumpedMass uNext ≤ discreteLogEnergy mesh.lumpedMass uPrev :=
  energy_dissipation_lumpedMass_nonpos mesh hstep hdt
    (mesh.edgeStiffness_self_nonneg_of_nonneg_weights hw
      (fun _ he ↦ edgeHarmonicAvg_nonneg_of_mem_p1Space mesh hm hstep.1 he) uNext)

/-- Energy dissipation for `(mesh.lumpedMass, mesh.lumpedStiffness)` (`0 ≤ m`, `0 < Δt`). -/
theorem energy_dissipation_lumpedMass_lumpedStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass mesh.lumpedStiffness m Δt uPrev uNext)
    (hdt : 0 < Δt) :
    discreteLogEnergy mesh.lumpedMass uNext ≤ discreteLogEnergy mesh.lumpedMass uPrev :=
  energy_dissipation_lumpedMass_nonpos mesh hstep hdt
    (mesh.lumpedStiffness_self_nonneg (fun _ _ ↦ mul_nonneg hm (Real.exp_pos _).le) uNext)

end PositivityMassEnergy

section UniformBounds

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private lemma edgeDiffProd_sgn_of_cmp [NeZero d] (mesh : SimplicialMesh Ω)
    {uNext : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ}
    (sgn : ℝ) (hc_cmp : ∀ a b : ℝ, 0 ≤ sgn * ((a - b) * (g a - g b)))
    {e : Sym2 (EuclideanSpace ℝ (Fin d))} (he : e ∈ mesh.edges) :
    0 ≤ sgn * edgeDiffProd uNext
      (mesh.p1NodalEquiv.symm (fun v : mesh.vertices ↦ g (uNext v.1)) :
        EuclideanSpace ℝ (Fin d) → ℝ) e := by
  induction e using Sym2.ind with | _ a b =>
  have ha : a ∈ mesh.vertices := mesh.endpoints_mem_vertices_of_mem_edges he (Sym2.mem_mk_left a b)
  have hb : b ∈ mesh.vertices := mesh.endpoints_mem_vertices_of_mem_edges he (Sym2.mem_mk_right a b)
  let c : mesh.vertices → ℝ := fun v ↦ g (uNext v.1)
  rw [edgeDiffProd_mk]
  change 0 ≤ sgn * ((uNext a - uNext b) *
    ((mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ) (⟨a, ha⟩ : mesh.vertices).1 -
     (mesh.p1NodalEquiv.symm c : EuclideanSpace ℝ (Fin d) → ℝ) (⟨b, hb⟩ : mesh.vertices).1))
  rw [mesh.p1NodalEquiv_symm_apply_vertex, mesh.p1NodalEquiv_symm_apply_vertex]
  exact hc_cmp (uNext a) (uNext b)

private lemma nodal_bound_aux [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass mesh.edgeStiffness m Δt uPrev uNext)
    (g : ℝ → ℝ) (sgn : ℝ)
    (hc_cmp : ∀ a b : ℝ, 0 ≤ sgn * ((a - b) * (g a - g b)))
    (hterm_ge : ∀ v ∈ mesh.vertices,
      (g (uNext v)) ^ 2 ≤ sgn * ((Real.exp (uNext v) - Real.exp (uPrev v)) * g (uNext v))) :
    ∀ v ∈ mesh.vertices, g (uNext v) = 0 := by
  let c : mesh.vertices → ℝ := fun v ↦ g (uNext v.1)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := mesh.p1NodalEquiv.symm c
  have hstiff : 0 ≤ sgn * mesh.edgeStiffness (fun x ↦ m * Real.exp (m * uPrev x)) uNext φ := by
    rw [mesh.edgeStiffness_eq_sum_edges, Finset.mul_sum]
    refine Finset.sum_nonneg fun e he ↦ ?_
    have hw_nonneg : 0 ≤ mesh.totalEdgeWeight e *
        edgeHarmonicAvg (fun x ↦ m * Real.exp (m * uPrev x)) e :=
      mul_nonneg (hw e he) (edgeHarmonicAvg_nonneg_of_mem_p1Space mesh hm hstep.1 he)
    have hedge := edgeDiffProd_sgn_of_cmp (uNext := uNext) mesh sgn hc_cmp he
    rw [show sgn * (mesh.totalEdgeWeight e *
        edgeHarmonicAvg (fun x ↦ m * Real.exp (m * uPrev x)) e * edgeDiffProd uNext φ e) =
        (mesh.totalEdgeWeight e * edgeHarmonicAvg (fun x ↦ m * Real.exp (m * uPrev x)) e) *
          (sgn * edgeDiffProd uNext φ e) by ring]
    exact mul_nonneg hw_nonneg hedge
  have heq := hstep.2.2 φ (mesh.p1NodalEquiv.symm c).2
  have hmass_nonpos :
      sgn * mesh.lumpedMass (fun x ↦ Real.exp (uNext x) - Real.exp (uPrev x)) φ ≤ 0 := by
    have hmul := congrArg (fun z ↦ sgn * (Δt * z)) heq
    rw [mul_zero, mul_zero, mul_add] at hmul
    have hscale : Δt * mesh.lumpedMass (fun x ↦ (Real.exp (uNext x) - Real.exp (uPrev x)) / Δt) φ =
        mesh.lumpedMass (fun x ↦ Real.exp (uNext x) - Real.exp (uPrev x)) φ := by
      rw [← mesh.lumpedMass_smul_left Δt]
      congr 1; ext x; simp [mul_div_cancel₀ _ hdt.ne']
    rw [mul_add, hscale] at hmul
    have h2 : 0 ≤ Δt * (sgn * mesh.edgeStiffness (fun x ↦ m * Real.exp (m * uPrev x)) uNext φ) :=
      mul_nonneg hdt.le hstiff
    linarith
  rw [mesh.lumpedMass_eq_sum_vertexPatch, Finset.mul_sum] at hmass_nonpos
  have hφ_vert : ∀ v : mesh.vertices, φ v.1 = g (uNext v.1) := fun v ↦
    mesh.p1NodalEquiv_symm_apply_vertex c v
  have hterm_nonneg : ∀ v ∈ mesh.vertices,
      0 ≤ sgn * ((mesh.vertexPatchVolume v / ((d : ℝ) + 1)) *
        ((Real.exp (uNext v) - Real.exp (uPrev v)) * φ v)) := fun v hv ↦ by
    have hcoeff : 0 ≤ mesh.vertexPatchVolume v / ((d : ℝ) + 1) :=
      (mesh.lumpedMassDiag_pos ⟨v, hv⟩).le
    rw [show sgn * ((mesh.vertexPatchVolume v / ((d : ℝ) + 1)) *
        ((Real.exp (uNext v) - Real.exp (uPrev v)) * φ v)) =
        (mesh.vertexPatchVolume v / ((d : ℝ) + 1)) *
          (sgn * ((Real.exp (uNext v) - Real.exp (uPrev v)) * φ v)) by ring]
    refine mul_nonneg hcoeff ?_
    rw [hφ_vert ⟨v, hv⟩]
    exact (sq_nonneg (g (uNext v))).trans (hterm_ge v hv)
  have hsum_zero : ∑ v ∈ mesh.vertices,
      sgn * ((mesh.vertexPatchVolume v / ((d : ℝ) + 1)) *
        ((Real.exp (uNext v) - Real.exp (uPrev v)) * φ v)) = 0 :=
    le_antisymm hmass_nonpos (Finset.sum_nonneg hterm_nonneg)
  intro v hv
  have hv_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero v hv
  have hv_pos := mesh.lumpedMassDiag_pos ⟨v, hv⟩
  rw [mesh.lumpedMassDiag_def] at hv_pos
  have hprod : sgn * ((Real.exp (uNext v) - Real.exp (uPrev v)) * φ v) = 0 := by
    have h1 : (mesh.vertexPatchVolume v / ((d : ℝ) + 1)) *
        (sgn * ((Real.exp (uNext v) - Real.exp (uPrev v)) * φ v)) = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_left hv_pos.ne'
  rw [hφ_vert ⟨v, hv⟩] at hprod
  have hsq_le : (g (uNext v)) ^ 2 ≤ 0 := (hterm_ge v hv).trans_eq hprod
  exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))

/-- Nodal lower bound preservation for the mass-lumped, edge-stiffness log-density step under
nonnegative assembled edge weights `∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e`. -/
theorem uniform_lower_bound_nodal_logDensityStep_edgeStiffness [NeZero d]
    (mesh : SimplicialMesh Ω) {m Δt ε₁ : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass mesh.edgeStiffness m Δt uPrev uNext)
    (hprev : ∀ v ∈ mesh.vertices, ε₁ ≤ Real.exp (uPrev v)) :
    ∀ v ∈ mesh.vertices, ε₁ ≤ Real.exp (uNext v) := by
  let g : ℝ → ℝ := fun t ↦ max (ε₁ - Real.exp t) 0
  have hg_anti : Antitone g := fun a b hab ↦
    max_le_max_right 0 (sub_le_sub_left (Real.exp_le_exp.mpr hab) ε₁)
  have hzero := nodal_bound_aux mesh hm hdt hw hstep g (-1)
    (fun a b ↦ by
      rcases le_total a b with hab | hba
      · have h1 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) (sub_nonneg.mpr (hg_anti hab))
        linarith
      · have h1 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hba) (sub_nonpos.mpr (hg_anti hba))
        linarith)
    (fun v hv ↦ by
      have hg_nonneg : 0 ≤ g (uNext v) := le_max_right _ _
      have hprev_v : 0 ≤ (Real.exp (uPrev v) - ε₁) * g (uNext v) :=
        mul_nonneg (sub_nonneg.mpr (hprev v hv)) hg_nonneg
      have hsq_eq : (g (uNext v)) ^ 2 = (ε₁ - Real.exp (uNext v)) * g (uNext v) := by
        dsimp only [g]
        rcases le_or_gt ε₁ (Real.exp (uNext v)) with hle | hlt
        · simp [sub_nonpos.mpr hle]
        · rw [max_eq_left (sub_nonneg.mpr hlt.le), sq]
      linarith)
  intro v hv
  have hv0 : max (ε₁ - Real.exp (uNext v)) 0 = 0 := hzero v hv
  linarith [le_max_left (ε₁ - Real.exp (uNext v)) 0 |>.trans_eq hv0]

/-- Domain-wide lower bound preservation on `closure Ω` for the mass-lumped, edge-stiffness
log-density step (`0 ≤ m`, `0 < Δt`, `0 < ε₁`, and `∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e`).
-/
theorem uniform_lower_bound_logDensityStep_edgeStiffness [NeZero d]
    (mesh : SimplicialMesh Ω) {m Δt ε₁ : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt) (hε₁ : 0 < ε₁)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass mesh.edgeStiffness m Δt uPrev uNext)
    (hprev : ∀ x ∈ closure Ω, ε₁ ≤ Real.exp (uPrev x)) :
    ∀ x ∈ closure Ω, ε₁ ≤ Real.exp (uNext x) :=
  fun _ hx ↦ le_exp_of_mem_p1Space_of_vertices mesh hstep.2.1 hε₁
    (uniform_lower_bound_nodal_logDensityStep_edgeStiffness mesh hm hdt hw hstep
      (fun v hv ↦ hprev v (mesh.mem_closure_of_mem_vertices hv))) hx

/-- Nodal upper bound preservation for the mass-lumped, edge-stiffness log-density step under
nonnegative assembled edge weights `∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e`. -/
theorem uniform_upper_bound_nodal_logDensityStep_edgeStiffness [NeZero d]
    (mesh : SimplicialMesh Ω) {m Δt ε₂ : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass mesh.edgeStiffness m Δt uPrev uNext)
    (hprev : ∀ v ∈ mesh.vertices, Real.exp (uPrev v) ≤ ε₂) :
    ∀ v ∈ mesh.vertices, Real.exp (uNext v) ≤ ε₂ := by
  let g : ℝ → ℝ := fun t ↦ max (Real.exp t - ε₂) 0
  have hg_mono : Monotone g := fun a b hab ↦
    max_le_max_right 0 (sub_le_sub_right (Real.exp_le_exp.mpr hab) ε₂)
  have hzero := nodal_bound_aux mesh hm hdt hw hstep g 1
    (fun a b ↦ by
      rw [one_mul]
      rcases le_total a b with hab | hba
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) (sub_nonpos.mpr (hg_mono hab))
      · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (hg_mono hba)))
    (fun v hv ↦ by
      rw [one_mul]
      have hg_nonneg : 0 ≤ g (uNext v) := le_max_right _ _
      have hprev_v : 0 ≤ (ε₂ - Real.exp (uPrev v)) * g (uNext v) :=
        mul_nonneg (sub_nonneg.mpr (hprev v hv)) hg_nonneg
      have hsq_eq : (g (uNext v)) ^ 2 = (Real.exp (uNext v) - ε₂) * g (uNext v) := by
        dsimp only [g]
        rcases le_or_gt (Real.exp (uNext v)) ε₂ with hle | hlt
        · simp [sub_nonpos.mpr hle]
        · rw [max_eq_left (sub_nonneg.mpr hlt.le), sq]
      linarith)
  intro v hv
  have hv0 : max (Real.exp (uNext v) - ε₂) 0 = 0 := hzero v hv
  linarith [le_max_left (Real.exp (uNext v) - ε₂) 0 |>.trans_eq hv0]

/-- Domain-wide upper bound preservation on `closure Ω` for the mass-lumped, edge-stiffness
log-density step (`0 ≤ m`, `0 < Δt`, and `∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e`). -/
theorem uniform_upper_bound_logDensityStep_edgeStiffness [NeZero d]
    (mesh : SimplicialMesh Ω) {m Δt ε₂ : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass mesh.edgeStiffness m Δt uPrev uNext)
    (hprev : ∀ x ∈ closure Ω, Real.exp (uPrev x) ≤ ε₂) :
    ∀ x ∈ closure Ω, Real.exp (uNext x) ≤ ε₂ :=
  fun _ hx ↦ exp_le_of_mem_p1Space_of_vertices mesh hstep.2.1
    (uniform_upper_bound_nodal_logDensityStep_edgeStiffness mesh hm hdt hw hstep
      (fun v hv ↦ hprev v (mesh.mem_closure_of_mem_vertices hv))) hx

/-- Two-sided nodal uniform bound preservation for the mass-lumped, edge-stiffness log-density step
under nonnegative assembled edge weights `∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e`. -/
theorem uniform_bounds_nodal_logDensityStep_edgeStiffness [NeZero d]
    (mesh : SimplicialMesh Ω) {m Δt ε₁ ε₂ : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass mesh.edgeStiffness m Δt uPrev uNext)
    (hprev : ∀ v ∈ mesh.vertices, Real.exp (uPrev v) ∈ Set.Icc ε₁ ε₂) :
    ∀ v ∈ mesh.vertices, Real.exp (uNext v) ∈ Set.Icc ε₁ ε₂ :=
  fun v hv ↦
    ⟨uniform_lower_bound_nodal_logDensityStep_edgeStiffness mesh hm hdt hw hstep
      (fun w hwv ↦ (hprev w hwv).1) v hv,
     uniform_upper_bound_nodal_logDensityStep_edgeStiffness mesh hm hdt hw hstep
      (fun w hwv ↦ (hprev w hwv).2) v hv⟩

/-- Two-sided domain-wide uniform bound preservation on `closure Ω` for the mass-lumped,
edge-stiffness log-density step (`0 ≤ m`, `0 < Δt`, `0 < ε₁`, and
`∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e`). -/
theorem uniform_bounds_logDensityStep_edgeStiffness [NeZero d]
    (mesh : SimplicialMesh Ω) {m Δt ε₁ ε₂ : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt) (hε₁ : 0 < ε₁)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {uPrev uNext : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : IsLogDensityStep mesh mesh.lumpedMass mesh.edgeStiffness m Δt uPrev uNext)
    (hprev : ∀ x ∈ closure Ω, ε₁ ≤ Real.exp (uPrev x) ∧ Real.exp (uPrev x) ≤ ε₂) :
    ∀ x ∈ closure Ω, ε₁ ≤ Real.exp (uNext x) ∧ Real.exp (uNext x) ≤ ε₂ :=
  fun _ hx ↦ mem_Icc_exp_of_mem_p1Space_of_vertices mesh hstep.2.1 hε₁
    (uniform_bounds_nodal_logDensityStep_edgeStiffness mesh hm hdt hw hstep
      (fun v hv ↦ hprev v (mesh.mem_closure_of_mem_vertices hv))) hx

end UniformBounds

/-! ### 4. Discrete Time-Step Sequence Properties (Theorems 2.1 and 2.3) -/

section DiscreteSequences

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Positivity of reconstructed densities along every time level `n : ℕ` of a discrete
log-density sequence. -/
theorem exp_pos_of_isLogDensitySeq {mesh : SimplicialMesh Ω}
    {M : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh M A m Δt u) (n : ℕ) :
    (∀ x, 0 < Real.exp (u n x)) ∧ 0 < mesh.mass (fun x ↦ Real.exp (u n x)) mesh.oneP1 :=
  exp_mass_pos_of_mem_p1Space (isLogDensitySeq_mem_p1Space hseq n)

/-- General discrete mass conservation across all time levels `n : ℕ`. -/
theorem mass_conservation_of_isLogDensitySeq (mesh : SimplicialMesh Ω)
    {M : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {A : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {m Δt : ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh M A m Δt u) (hdt : 0 < Δt)
    (hM_add : ∀ α β, ContinuousOn α (closure Ω) → ContinuousOn β (closure Ω) →
      M (α + β) mesh.oneP1 = M α mesh.oneP1 + M β mesh.oneP1)
    (hM_smul : ∀ c α, M (c • α) mesh.oneP1 = c * M α mesh.oneP1)
    (hA : ∀ n : ℕ, A (fun x ↦ m * Real.exp (m * u n x)) (u (n + 1)) mesh.oneP1 = 0) :
    ∀ n : ℕ, M (fun x ↦ Real.exp (u n x)) mesh.oneP1 =
      M (fun x ↦ Real.exp (u 0 x)) mesh.oneP1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (mass_conservation_of_isLogDensityStep mesh (hseq.2 n) hdt hM_add hM_smul (hA n)).trans
      ih

/-- Sequence mass conservation for `(mesh.mass, mesh.stiffness)` (`0 < Δt`). -/
theorem mass_conservation_seq_mass_stiffness (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.mass mesh.stiffness m Δt u) (hdt : 0 < Δt) (n : ℕ) :
    mesh.mass (fun x ↦ Real.exp (u n x)) mesh.oneP1 =
      mesh.mass (fun x ↦ Real.exp (u 0 x)) mesh.oneP1 :=
  mass_conservation_of_isLogDensitySeq mesh hseq hdt (mass_add_oneP1_of_continuousOn mesh)
    (fun c α ↦ mesh.mass_smul_left c α mesh.oneP1) (fun _ ↦ mesh.stiffness_oneP1_right _ _) n

/-- Sequence mass conservation for `(mesh.lumpedMass, mesh.stiffness)` (`0 < Δt`). -/
theorem mass_conservation_seq_lumpedMass_stiffness (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.lumpedMass mesh.stiffness m Δt u) (hdt : 0 < Δt) (n : ℕ) :
    mesh.lumpedMass (fun x ↦ Real.exp (u n x)) mesh.oneP1 =
      mesh.lumpedMass (fun x ↦ Real.exp (u 0 x)) mesh.oneP1 :=
  mass_conservation_of_isLogDensitySeq mesh hseq hdt
    (fun α β _ _ ↦ mesh.lumpedMass_add_left α β mesh.oneP1)
    (fun c α ↦ mesh.lumpedMass_smul_left c α mesh.oneP1)
    (fun _ ↦ mesh.stiffness_oneP1_right _ _) n

/-- Sequence mass conservation for `(mesh.lumpedMass, mesh.edgeStiffness)` (`0 < Δt`). -/
theorem mass_conservation_seq_lumpedMass_edgeStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.lumpedMass mesh.edgeStiffness m Δt u) (hdt : 0 < Δt)
    (n : ℕ) :
    mesh.lumpedMass (fun x ↦ Real.exp (u n x)) mesh.oneP1 =
      mesh.lumpedMass (fun x ↦ Real.exp (u 0 x)) mesh.oneP1 :=
  mass_conservation_of_isLogDensitySeq mesh hseq hdt
    (fun α β _ _ ↦ mesh.lumpedMass_add_left α β mesh.oneP1)
    (fun c α ↦ mesh.lumpedMass_smul_left c α mesh.oneP1)
    (fun _ ↦ mesh.edgeStiffness_oneP1_right _ _) n

/-- Sequence mass conservation for `(mesh.lumpedMass, mesh.lumpedStiffness)` (`0 < Δt`). -/
theorem mass_conservation_seq_lumpedMass_lumpedStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.lumpedMass mesh.lumpedStiffness m Δt u) (hdt : 0 < Δt)
    (n : ℕ) :
    mesh.lumpedMass (fun x ↦ Real.exp (u n x)) mesh.oneP1 =
      mesh.lumpedMass (fun x ↦ Real.exp (u 0 x)) mesh.oneP1 :=
  mass_conservation_of_isLogDensitySeq mesh hseq hdt
    (fun α β _ _ ↦ mesh.lumpedMass_add_left α β mesh.oneP1)
    (fun c α ↦ mesh.lumpedMass_smul_left c α mesh.oneP1)
    (fun _ ↦ mesh.lumpedStiffness_oneP1_right _ _) n

/-- Energy monotonicity across all time levels `n : ℕ` for `(mesh.mass, mesh.stiffness)`. -/
theorem energy_antitone_seq_mass_stiffness (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.mass mesh.stiffness m Δt u) (hdt : 0 < Δt) :
    Antitone (fun n : ℕ ↦ discreteLogEnergy mesh.mass (u n)) :=
  antitone_nat_of_succ_le fun n ↦
    energy_dissipation_mass_stiffness_nonpos mesh hm (hseq.2 n) hdt

/-- Energy monotonicity across all time levels `n : ℕ` for `(mesh.lumpedMass, mesh.stiffness)`. -/
theorem energy_antitone_seq_lumpedMass_stiffness (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.lumpedMass mesh.stiffness m Δt u) (hdt : 0 < Δt) :
    Antitone (fun n : ℕ ↦ discreteLogEnergy mesh.lumpedMass (u n)) :=
  antitone_nat_of_succ_le fun n ↦
    energy_dissipation_lumpedMass_stiffness mesh hm (hseq.2 n) hdt

/-- Energy monotonicity across all time levels `n : ℕ` for
`(mesh.lumpedMass, mesh.edgeStiffness)`. -/
theorem energy_antitone_seq_lumpedMass_edgeStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.lumpedMass mesh.edgeStiffness m Δt u) (hdt : 0 < Δt) :
    Antitone (fun n : ℕ ↦ discreteLogEnergy mesh.lumpedMass (u n)) :=
  antitone_nat_of_succ_le fun n ↦
    energy_dissipation_lumpedMass_edgeStiffness mesh hm hw (hseq.2 n) hdt

/-- Energy monotonicity across all time levels `n : ℕ` for
`(mesh.lumpedMass, mesh.lumpedStiffness)`. -/
theorem energy_antitone_seq_lumpedMass_lumpedStiffness [NeZero d] (mesh : SimplicialMesh Ω)
    {m Δt : ℝ} (hm : 0 ≤ m) {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.lumpedMass mesh.lumpedStiffness m Δt u) (hdt : 0 < Δt) :
    Antitone (fun n : ℕ ↦ discreteLogEnergy mesh.lumpedMass (u n)) :=
  antitone_nat_of_succ_le fun n ↦
    energy_dissipation_lumpedMass_lumpedStiffness mesh hm (hseq.2 n) hdt

/-- Nodal lower bound preservation across all `n : ℕ` for `(lumpedMass, edgeStiffness)`. -/
theorem uniform_lower_bound_nodal_logDensitySeq_edgeStiffness [NeZero d]
    (mesh : SimplicialMesh Ω) {m Δt ε₁ : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.lumpedMass mesh.edgeStiffness m Δt u)
    (hinit : ∀ v ∈ mesh.vertices, ε₁ ≤ Real.exp (u 0 v)) :
    ∀ n : ℕ, ∀ v ∈ mesh.vertices, ε₁ ≤ Real.exp (u n v) := by
  intro n
  induction n with
  | zero => exact hinit
  | succ n ih =>
    exact uniform_lower_bound_nodal_logDensityStep_edgeStiffness mesh hm hdt hw (hseq.2 n) ih

/-- Domain-wide lower bound preservation across all `n : ℕ` on `closure Ω`. -/
theorem uniform_lower_bound_logDensitySeq_edgeStiffness [NeZero d]
    (mesh : SimplicialMesh Ω) {m Δt ε₁ : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt) (hε₁ : 0 < ε₁)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.lumpedMass mesh.edgeStiffness m Δt u)
    (hinit : ∀ x ∈ closure Ω, ε₁ ≤ Real.exp (u 0 x)) (n : ℕ) :
    ∀ x ∈ closure Ω, ε₁ ≤ Real.exp (u n x) :=
  fun _ hx ↦ le_exp_of_mem_p1Space_of_vertices mesh (isLogDensitySeq_mem_p1Space hseq n) hε₁
    (uniform_lower_bound_nodal_logDensitySeq_edgeStiffness mesh hm hdt hw hseq
      (fun v hv ↦ hinit v (mesh.mem_closure_of_mem_vertices hv)) n) hx

/-- Nodal upper bound preservation across all `n : ℕ` for `(lumpedMass, edgeStiffness)`. -/
theorem uniform_upper_bound_nodal_logDensitySeq_edgeStiffness [NeZero d]
    (mesh : SimplicialMesh Ω) {m Δt ε₂ : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.lumpedMass mesh.edgeStiffness m Δt u)
    (hinit : ∀ v ∈ mesh.vertices, Real.exp (u 0 v) ≤ ε₂) :
    ∀ n : ℕ, ∀ v ∈ mesh.vertices, Real.exp (u n v) ≤ ε₂ := by
  intro n
  induction n with
  | zero => exact hinit
  | succ n ih =>
    exact uniform_upper_bound_nodal_logDensityStep_edgeStiffness mesh hm hdt hw (hseq.2 n) ih

/-- Domain-wide upper bound preservation across all `n : ℕ` on `closure Ω`. -/
theorem uniform_upper_bound_logDensitySeq_edgeStiffness [NeZero d]
    (mesh : SimplicialMesh Ω) {m Δt ε₂ : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.lumpedMass mesh.edgeStiffness m Δt u)
    (hinit : ∀ x ∈ closure Ω, Real.exp (u 0 x) ≤ ε₂) (n : ℕ) :
    ∀ x ∈ closure Ω, Real.exp (u n x) ≤ ε₂ :=
  fun _ hx ↦ exp_le_of_mem_p1Space_of_vertices mesh (isLogDensitySeq_mem_p1Space hseq n)
    (uniform_upper_bound_nodal_logDensitySeq_edgeStiffness mesh hm hdt hw hseq
      (fun v hv ↦ hinit v (mesh.mem_closure_of_mem_vertices hv)) n) hx

/-- Two-sided nodal uniform bound preservation across all `n : ℕ`. -/
theorem uniform_bounds_nodal_logDensitySeq_edgeStiffness [NeZero d]
    (mesh : SimplicialMesh Ω) {m Δt ε₁ ε₂ : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.lumpedMass mesh.edgeStiffness m Δt u)
    (hinit : ∀ v ∈ mesh.vertices, Real.exp (u 0 v) ∈ Set.Icc ε₁ ε₂) (n : ℕ) :
    ∀ v ∈ mesh.vertices, Real.exp (u n v) ∈ Set.Icc ε₁ ε₂ :=
  fun v hv ↦
    ⟨uniform_lower_bound_nodal_logDensitySeq_edgeStiffness mesh hm hdt hw hseq
      (fun w hwv ↦ (hinit w hwv).1) n v hv,
     uniform_upper_bound_nodal_logDensitySeq_edgeStiffness mesh hm hdt hw hseq
      (fun w hwv ↦ (hinit w hwv).2) n v hv⟩

/-- Two-sided domain-wide uniform bound preservation across all `n : ℕ` on `closure Ω`. -/
theorem uniform_bounds_logDensitySeq_edgeStiffness [NeZero d]
    (mesh : SimplicialMesh Ω) {m Δt ε₁ ε₂ : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt) (hε₁ : 0 < ε₁)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq : IsLogDensitySeq mesh mesh.lumpedMass mesh.edgeStiffness m Δt u)
    (hinit : ∀ x ∈ closure Ω, ε₁ ≤ Real.exp (u 0 x) ∧ Real.exp (u 0 x) ≤ ε₂) (n : ℕ) :
    ∀ x ∈ closure Ω, ε₁ ≤ Real.exp (u n x) ∧ Real.exp (u n x) ≤ ε₂ :=
  fun _ hx ↦ mem_Icc_exp_of_mem_p1Space_of_vertices mesh (isLogDensitySeq_mem_p1Space hseq n) hε₁
    (uniform_bounds_nodal_logDensitySeq_edgeStiffness mesh hm hdt hw hseq
      (fun v hv ↦ hinit v (mesh.mem_closure_of_mem_vertices hv)) n) hx

/-- Two-sided domain-wide uniform bound preservation across all `n : ℕ` starting from
`IsLogDensityInitial mesh ρ₀ (u 0)` with nodal initial bounds `ρ₀ v ∈ [ε₁, ε₂]`. -/
theorem uniform_bounds_logDensitySeq_edgeStiffness_of_initial [NeZero d]
    (mesh : SimplicialMesh Ω) {m Δt ε₁ ε₂ : ℝ} (hm : 0 ≤ m) (hdt : 0 < Δt) (hε₁ : 0 < ε₁)
    (hw : ∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e)
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hic : IsLogDensityInitial mesh ρ₀ (u 0))
    (hseq : IsLogDensitySeq mesh mesh.lumpedMass mesh.edgeStiffness m Δt u)
    (hinit : ∀ v ∈ mesh.vertices, ρ₀ v ∈ Set.Icc ε₁ ε₂) (n : ℕ) :
    ∀ x ∈ closure Ω, ε₁ ≤ Real.exp (u n x) ∧ Real.exp (u n x) ≤ ε₂ :=
  uniform_bounds_logDensitySeq_edgeStiffness mesh hm hdt hε₁ hw hseq
    (fun _ hx ↦ mem_Icc_exp_of_isLogDensityInitial mesh hic hε₁ hinit hx) n

end DiscreteSequences

end Papers.arxiv_2303_14216
