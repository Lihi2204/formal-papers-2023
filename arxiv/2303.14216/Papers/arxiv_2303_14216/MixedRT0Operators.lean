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
public import Papers.arxiv_2303_14216.MixedRT0Space

import Mathlib.Geometry.Euclidean.Volume.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Mixed Method Discrete Operators and Exact Structural Identities

Section 3 discrete mixed operators $\mathcal{M}_h$, $\bar{\mathcal{M}}_h$, $\mathcal{A}_h$, and
$\bar{\mathcal{A}}_h$, upwind density flux traces, Delaunay velocity mass positivity, exactness on
constant vector fields, and variational identities for Arjun Vijaywargiya and Guosheng Fu, *Two
Finite Element Approaches for the Porous Medium Equation that are Positivity Preserving and Energy
Stable* (`arXiv:2303.14216v1`, `main.tex`).

## Main declarations

- **Discrete scalar and velocity mass pairings**: `velMass_const_exact`,
  `SimplicialMesh.velMass_elem_const_exact`,
  `SimplicialMesh.mixedMass`,
  `SimplicialMesh.mixedMass_eq_mass_of_mem_p0Space`,
  `SimplicialMesh.velMass`, `SimplicialMesh.velMass_eq_sum_edges`,
  `SimplicialMesh.velMass_self_nonneg_of_isDelaunay`.
- **Upwind flux traces & mixed stiffness operators**:
  `SimplicialMesh.edgeNeighbor`, `SimplicialMesh.upwindDensity`,
  `SimplicialMesh.edgeUpwindDensity`,
  `SimplicialMesh.upwindDensity_boundary`,
  `SimplicialMesh.upwindDensity_eq_edgeUpwindDensity_of_ne_zero`,
  `SimplicialMesh.upwindDensity_mul_edgeNormalFlux_add_eq_zero`,
  `SimplicialMesh.mixedAdvStiff`, `SimplicialMesh.mixedGradDiv`.
- **Discrete structural identities**:
  `SimplicialMesh.mixedAdvStiff_oneP0_right`,
  `SimplicialMesh.mixedGradDiv_eq_mixedAdvStiff_of_flux`,
  `SimplicialMesh.mixedGradDiv_rt0FluxEquiv_symm_eq_mixedAdvStiff`,
  `SimplicialMesh.velMass_flux_eq_sum`,
  `SimplicialMesh.mixedAdvStiff_basis_eq`.

## Source correspondence

- `main.tex`, Section 3 (lines 520–681, (28), (30), (32), (33), (36), (37), (41)):
  discrete upwind numerical flux, discrete operators $\mathcal{M}_h$, $\bar{\mathcal{M}}_h$,
  $\mathcal{A}_h$, $\bar{\mathcal{A}}_h$, Delaunay velocity mass positivity, and exact
  variational identities.

## Formalization notes

- **`main.tex:572` (dropped edge length factor in $\varphi_E$)**: the source defines
  $\varphi_E(\boldsymbol{\alpha}) := \boldsymbol{\alpha} \cdot \mathbf{n}_E$ without $|E|$;
  using the length-weighted normal flux `edgeNormalFlux` ($|E| (\boldsymbol{\alpha}|_K \cdot
  \mathbf{n}_K)|_E$), `velMass_const_exact` establishes exactness on constant vector fields.
- **`main.tex:551–552` (surface measure symbol)**: the boundary integrals in $\mathcal{A}_h$ and
  $\bar{\mathcal{A}}_h$ write `dx` instead of the 1D boundary measure `ds`.
-/

public section

namespace Papers.arxiv_2303_14216

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace

section MixedOperators

private def rotR2Mix (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 1, v 0]

private lemma inner_r2Mix (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_rotR2Mix (v : EuclideanSpace ℝ (Fin 2)) : ‖rotR2Mix v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_r2Mix, inner_r2Mix]
  simp [rotR2Mix]; ring

private lemma inner_rotR2Mix_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotR2Mix u, v⟫ = -⟪u, rotR2Mix v⟫ := by
  rw [inner_r2Mix, inner_r2Mix]; simp [rotR2Mix]

private lemma sq_inner_orth_eq_sq_inner_rotR2Mix {v w c : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) (hnorm : ‖w‖ = ‖v‖) (hperp : ⟪w, v⟫ = 0) :
    ⟪c, w⟫ ^ 2 = ⟪rotR2Mix c, v⟫ ^ 2 := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v; let n := ‖v‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hn : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), hnorm,
      inv_mul_cancel₀ hv_pos.ne']
  have ho : ⟪n, u⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hperp, mul_zero, mul_zero]
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [← real_inner_self_eq_norm_sq, inner_r2Mix, one_pow] at h
    linarith [sq (u 0), sq (u 1)]
  have hdec : n = ⟪n, rotR2Mix u⟫ • rotR2Mix u := by
    have h1 : n 0 * u 0 + n 1 * u 1 = 0 := (inner_r2Mix n u).symm.trans ho
    have h2 : ⟪n, rotR2Mix u⟫ = -(n 0 * u 1) + n 1 * u 0 := by rw [inner_r2Mix]; simp [rotR2Mix]
    ext i; fin_cases i
    · change n 0 = ⟪n, rotR2Mix u⟫ * (-u 1)
      rw [h2]; linear_combination -n 0 * hu_sq + u 0 * h1
    · change n 1 = ⟪n, rotR2Mix u⟫ * u 0
      rw [h2]; linear_combination -n 1 * hu_sq + u 1 * h1
  let c₀ : ℝ := ⟪n, rotR2Mix u⟫
  have hsq : c₀ ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (congrArg norm hdec)
    rw [hn, norm_smul, norm_rotR2Mix, hu, mul_one, Real.norm_eq_abs, sq_abs, one_pow] at h
    exact h.symm
  have hwn : w = (‖v‖ * c₀) • rotR2Mix u := by
    have hw : w = ‖v‖ • n := by simp [n, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    conv_lhs => rw [hw, hdec, smul_smul]
  have hrot_smul : rotR2Mix u = ‖v‖⁻¹ • rotR2Mix v := by
    ext i; fin_cases i <;> simp [rotR2Mix, u, smul_eq_mul]
  rw [hwn, hrot_smul, smul_smul, real_inner_smul_right, mul_pow,
    show (‖v‖ * c₀ * ‖v‖⁻¹) ^ 2 = c₀ ^ 2 by field_simp [hv_pos.ne'],
    hsq, one_mul, inner_rotR2Mix_left, neg_sq]

private lemma localGrad_inner_eq (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a : EuclideanSpace ℝ (Fin 2)) : localGrad K (fun x ↦ ⟪a, x⟫) = a := by
  have hpt : ∀ m : Fin 3, ⟪localGrad K (fun x ↦ ⟪a, x⟫) - a, K.points m - K.points 0⟫ = 0 := by
    intro m
    rw [inner_sub_left, localGrad_def, sum_inner]
    have hterm : ∀ i : Fin 3,
        ⟪⟪a, K.points i⟫ • K.barycentricGrad i, K.points m - K.points 0⟫ =
          ⟪a, K.points i⟫ * (if m = i then 1 else 0) -
            ⟪a, K.points i⟫ * (if 0 = i then 1 else 0) := fun i ↦ by
      rw [real_inner_smul_left, ← vsub_eq_sub, K.inner_barycentricGrad_vsub_points, mul_sub]
    have hsum : ∑ i : Fin 3, ⟪⟪a, K.points i⟫ • K.barycentricGrad i, K.points m - K.points 0⟫ =
        ⟪a, K.points m - K.points 0⟫ := by
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp [inner_sub_right]
    rw [hsum, sub_self]
  have horth : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪localGrad K (fun x ↦ ⟪a, x⟫) - a, y⟫ = 0 := by
    intro y
    have hy : y = ∑ m : Fin 3,
        K.barycentricAffine m (K.points 0 + y) • (K.points m - K.points 0) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, K.sum_barycentricAffine,
        one_smul, eq_sum_barycentricAffine_smul, add_sub_cancel_left]
    rw [hy, inner_sum]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [real_inner_smul_right, hpt m, mul_zero]
  have hnorm := horth (localGrad K (fun x ↦ ⟪a, x⟫) - a)
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hnorm
  exact sub_eq_zero.mp hnorm

/-- **Exactness of Baranger–Maitre–Oudin mass lumping on constant vector fields:** on every
triangle `K` and constant vector `c : ℝ²`,
`∑ i, localEdgeWeight K (oppEdge K i) * (edgeLength (oppEdge K i) * ⟪c, outwardNormal K i⟫)^2 =
K.volume * ‖c‖^2`. -/
theorem velMass_const_exact (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, localEdgeWeight K (oppEdge K i) *
      (edgeLength (oppEdge K i) * ⟪c, outwardNormal K i⟫) ^ 2 = K.volume * ‖c‖ ^ 2 := by
  have hterm : ∀ i : Fin 3,
      (edgeLength (oppEdge K i) * ⟪c, outwardNormal K i⟫) ^ 2 =
        (⟪rotR2Mix c, K.points (i + 1)⟫ - ⟪rotR2Mix c, K.points (i + 2)⟫) ^ 2 := by
    intro i
    let v := K.points (i + 2) - K.points (i + 1)
    let w := edgeLength (oppEdge K i) • outwardNormal K i
    have hv : v ≠ 0 :=
      sub_ne_zero.mpr (K.independent.injective.ne (by fin_cases i <;> decide))
    have hnorm : ‖w‖ = ‖v‖ := by
      dsimp only [w, v]
      rw [norm_smul, Real.norm_of_nonneg
          (edgeLength_pos_of_mem_elemEdges (oppEdge_mem_elemEdges K i)).le,
        norm_outwardNormal, mul_one, oppEdge_def, edgeLength_mk, dist_comm, dist_eq_norm]
    have hperp : ⟪w, v⟫ = 0 := by
      dsimp only [w, v]; rw [real_inner_smul_left, inner_outwardNormal_edgeVec_eq_zero, mul_zero]
    rw [show edgeLength (oppEdge K i) * ⟪c, outwardNormal K i⟫ = ⟪c, w⟫ by
        rw [real_inner_smul_right],
      sq_inner_orth_eq_sq_inner_rotR2Mix hv hnorm hperp,
      show ⟪rotR2Mix c, v⟫ = -(⟪rotR2Mix c, K.points (i + 1)⟫ - ⟪rotR2Mix c, K.points (i + 2)⟫)
        by dsimp only [v]; rw [inner_sub_right]; ring, neg_sq]
  simp_rw [hterm]
  have hgrad := volume_mul_inner_localGrad_eq_sum_pairs K (fun x ↦ ⟪rotR2Mix c, x⟫)
    (fun x ↦ ⟪rotR2Mix c, x⟫)
  rw [localGrad_inner_eq, real_inner_self_eq_norm_sq, norm_rotR2Mix] at hgrad
  rw [hgrad]
  have hw01 : K.volume * ⟪K.barycentricGrad 0, K.barycentricGrad 1⟫ =
      -localEdgeWeight K (oppEdge K 2) := by
    rw [← neg_eq_iff_eq_neg, ← neg_mul, ← localEdgeWeight_pair K (by decide : (0 : Fin 3) ≠ 1),
      oppEdge_def]
    rfl
  have hw02 : K.volume * ⟪K.barycentricGrad 0, K.barycentricGrad 2⟫ =
      -localEdgeWeight K (oppEdge K 1) := by
    rw [← neg_eq_iff_eq_neg, ← neg_mul, ← localEdgeWeight_pair K (by decide : (0 : Fin 3) ≠ 2),
      oppEdge_def]
    simp [Sym2.eq_swap]
  have hw12 : K.volume * ⟪K.barycentricGrad 1, K.barycentricGrad 2⟫ =
      -localEdgeWeight K (oppEdge K 0) := by
    rw [← neg_eq_iff_eq_neg, ← neg_mul, ← localEdgeWeight_pair K (by decide : (1 : Fin 3) ≠ 2),
      oppEdge_def]
    rfl
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [Fin.lt_def, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  rw [hw01, hw02, hw12]
  ring

namespace SimplicialMesh

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Element-wise exact constant-vector mass-lumping identity written over `elemEdges K`. -/
theorem velMass_elem_const_exact (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (c : EuclideanSpace ℝ (Fin 2)) :
    ∑ e ∈ elemEdges K, localEdgeWeight K e * (mesh.edgeNormalFlux K e (fun _ ↦ c)) ^ 2 =
      K.volume * ‖c‖ ^ 2 := by
  refine (Finset.sum_bij (fun i _ ↦ oppEdge K i)
    (fun i _ ↦ oppEdge_mem_elemEdges K i)
    (fun i _ j _ h ↦ oppEdge_injective K h)
    (fun e he ↦ by
      obtain ⟨i, hi⟩ := (mem_elemEdges_iff K e).mp he
      exact ⟨i, Finset.mem_univ i, hi⟩)
    (fun _ _ ↦ rfl)).symm.trans ?_
  simp_rw [mesh.edgeNormalFlux_const, mesh.edgeOutwardNormal_oppEdge]
  exact velMass_const_exact K c

/-- Discrete scalar mass operator $\mathcal{M}_h(\alpha, \beta)$ for piecewise constant fields. -/
noncomputable def mixedMass (mesh : SimplicialMesh Ω)
    (α β : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∑ K ∈ mesh.elems, K.volume * (p0ElemVal K α * p0ElemVal K β)

/-- Definitional unfolding of `SimplicialMesh.mixedMass`. -/
theorem mixedMass_def (mesh : SimplicialMesh Ω) (α β : EuclideanSpace ℝ (Fin 2) → ℝ) :
    mesh.mixedMass α β = ∑ K ∈ mesh.elems, K.volume * (p0ElemVal K α * p0ElemVal K β) := by rfl

/-- `mesh.mixedMass` is symmetric in `α` and `β`. -/
theorem mixedMass_comm (mesh : SimplicialMesh Ω) (α β : EuclideanSpace ℝ (Fin 2) → ℝ) :
    mesh.mixedMass α β = mesh.mixedMass β α := by simp_rw [mesh.mixedMass_def, mul_comm]

/-- `mesh.mixedMass α α` is always nonnegative. -/
theorem mixedMass_self_nonneg (mesh : SimplicialMesh Ω) (α : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ mesh.mixedMass α α := by
  rw [mesh.mixedMass_def]
  exact Finset.sum_nonneg fun K _ ↦ mul_nonneg K.volume_pos.le (mul_self_nonneg _)

/-- `mesh.mixedMass` is additive in its first argument. -/
theorem mixedMass_add_left (mesh : SimplicialMesh Ω) (α₁ α₂ β : EuclideanSpace ℝ (Fin 2) → ℝ) :
    mesh.mixedMass (α₁ + α₂) β = mesh.mixedMass α₁ β + mesh.mixedMass α₂ β := by
  simp only [mesh.mixedMass_def, p0ElemVal_add, add_mul, mul_add, Finset.sum_add_distrib]

/-- `mesh.mixedMass` is additive in its second argument. -/
theorem mixedMass_add_right (mesh : SimplicialMesh Ω) (α β₁ β₂ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    mesh.mixedMass α (β₁ + β₂) = mesh.mixedMass α β₁ + mesh.mixedMass α β₂ := by
  simp only [mesh.mixedMass_def, p0ElemVal_add, mul_add, Finset.sum_add_distrib]

/-- `mesh.mixedMass` is homogeneous in its first argument. -/
theorem mixedMass_smul_left (mesh : SimplicialMesh Ω) (c : ℝ)
    (α β : EuclideanSpace ℝ (Fin 2) → ℝ) :
    mesh.mixedMass (c • α) β = c * mesh.mixedMass α β := by
  simp only [mesh.mixedMass_def, p0ElemVal_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ ↦ by ring

/-- `mesh.mixedMass` is homogeneous in its second argument. -/
theorem mixedMass_smul_right (mesh : SimplicialMesh Ω) (c : ℝ)
    (α β : EuclideanSpace ℝ (Fin 2) → ℝ) :
    mesh.mixedMass α (c • β) = c * mesh.mixedMass α β := by
  rw [mesh.mixedMass_comm, mesh.mixedMass_smul_left, mesh.mixedMass_comm]

/-- Testing `mesh.mixedMass` against `mesh.p0Basis K₀` extracts `K₀.volume * p0ElemVal K₀ α`. -/
@[simp]
theorem mixedMass_p0Basis_right (mesh : SimplicialMesh Ω) (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    {K₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK₀ : K₀ ∈ mesh.elems) :
    mesh.mixedMass α (mesh.p0Basis K₀) = K₀.volume * p0ElemVal K₀ α := by
  classical
  rw [mixedMass_def, Finset.sum_eq_single K₀]
  · simp [mesh.p0ElemVal_p0Basis_self hK₀]
  · intro K hK hne; simp [mesh.p0ElemVal_p0Basis_of_ne hK hK₀ hne]
  · intro h; exact absurd hK₀ h

/-- On `mesh.p0Space`, the discrete mass `mesh.mixedMass` agrees identically with the continuous
$L^2(\overline{\Omega})$ mass `mesh.mass`. -/
theorem mixedMass_eq_mass_of_mem_p0Space (mesh : SimplicialMesh Ω)
    {α β : EuclideanSpace ℝ (Fin 2) → ℝ} (hα : α ∈ mesh.p0Space) (hβ : β ∈ mesh.p0Space) :
    mesh.mixedMass α β = mesh.mass α β := by
  have hint_elem : ∀ K ∈ mesh.elems,
      IntegrableOn (fun x ↦ α x * β x) K.closedSimplex := fun K hK ↦ by
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        p0ElemVal K α * p0ElemVal K β) (interior K.closedSimplex) :=
      integrableOn_const (hs := (lt_of_le_of_lt
        (measure_mono interior_subset) K.isCompact_closedSimplex.measure_lt_top).ne)
    refine (hconst.congr_fun (fun x hx ↦ ?_) isOpen_interior.measurableSet).congr_set_ae
      (interior_ae_eq_closedSimplex K).symm
    rw [mesh.eq_p0ElemVal_of_mem_p0Space hα hK hx, mesh.eq_p0ElemVal_of_mem_p0Space hβ hK hx]
  have hint : IntegrableOn (fun x ↦ α x * β x) (closure Ω) := by
    rw [← mesh.cover]; exact integrableOn_finset_iUnion.mpr hint_elem
  rw [mesh.mass_def, mesh.setIntegral_closure_eq_sum_elems hint, mixedMass_def]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [setIntegral_congr_set (interior_ae_eq_closedSimplex K).symm,
    setIntegral_congr_fun isOpen_interior.measurableSet (fun x hx ↦ by
      rw [mesh.eq_p0ElemVal_of_mem_p0Space hα hK hx, mesh.eq_p0ElemVal_of_mem_p0Space hβ hK hx]),
    setIntegral_const, smul_eq_mul,
    measureReal_congr (interior_ae_eq_closedSimplex K), volume_real_closedSimplex, mul_comm]

/-- Mass-lumped velocity pairing $\bar{\mathcal{M}}_h(\boldsymbol{\alpha}, \boldsymbol{\beta})$
using Baranger–Maitre–Oudin quadrature with local edge weights `localEdgeWeight` and normalized
fluxes `edgeNormalFlux`. -/
noncomputable def velMass (mesh : SimplicialMesh Ω)
    (α β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ K ∈ mesh.elems, ∑ e ∈ elemEdges K,
    localEdgeWeight K e * (mesh.edgeNormalFlux K e α * mesh.edgeNormalFlux K e β)

/-- Definitional unfolding of `SimplicialMesh.velMass`. -/
theorem velMass_def (mesh : SimplicialMesh Ω)
    (α β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.velMass α β = ∑ K ∈ mesh.elems, ∑ e ∈ elemEdges K,
      localEdgeWeight K e * (mesh.edgeNormalFlux K e α * mesh.edgeNormalFlux K e β) := by rfl

/-- `mesh.velMass` is symmetric in `α` and `β`. -/
theorem velMass_comm (mesh : SimplicialMesh Ω)
    (α β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.velMass α β = mesh.velMass β α := by
  simp_rw [velMass_def, mul_comm (mesh.edgeNormalFlux _ _ α)]

/-- `mesh.velMass` is additive in its first argument. -/
theorem velMass_add_left (mesh : SimplicialMesh Ω)
    (α₁ α₂ β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.velMass (α₁ + α₂) β = mesh.velMass α₁ β + mesh.velMass α₂ β := by
  simp only [mesh.velMass_def, edgeNormalFlux_add, add_mul, mul_add, Finset.sum_add_distrib]

/-- `mesh.velMass` is additive in its second argument. -/
theorem velMass_add_right (mesh : SimplicialMesh Ω)
    (α β₁ β₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.velMass α (β₁ + β₂) = mesh.velMass α β₁ + mesh.velMass α β₂ := by
  rw [mesh.velMass_comm, mesh.velMass_add_left, mesh.velMass_comm, mesh.velMass_comm β₂]

/-- `mesh.velMass` is homogeneous in its first argument. -/
theorem velMass_smul_left (mesh : SimplicialMesh Ω) (c : ℝ)
    (α β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.velMass (c • α) β = c * mesh.velMass α β := by
  simp only [mesh.velMass_def, edgeNormalFlux_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring

/-- `mesh.velMass` is homogeneous in its second argument. -/
theorem velMass_smul_right (mesh : SimplicialMesh Ω) (c : ℝ)
    (α β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.velMass α (c • β) = c * mesh.velMass α β := by
  rw [mesh.velMass_comm, mesh.velMass_smul_left, mesh.velMass_comm]

/-- On `mesh.rt0Space`, the mass-lumped velocity pairing diagonalizes over interior edges as
`∑ e ∈ mesh.interiorEdges, mesh.totalEdgeWeight e * mesh.edgeFlux e α * mesh.edgeFlux e β`. -/
theorem velMass_eq_sum_edges (mesh : SimplicialMesh Ω)
    {α β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hα : α ∈ mesh.rt0Space) (hβ : β ∈ mesh.rt0Space) :
    mesh.velMass α β =
      ∑ e ∈ mesh.interiorEdges,
        mesh.totalEdgeWeight e * mesh.edgeFlux e α * mesh.edgeFlux e β := by
  classical
  rw [velMass_def]
  have hswap :
      (∑ K ∈ mesh.elems, ∑ e ∈ elemEdges K,
        localEdgeWeight K e * (mesh.edgeNormalFlux K e α * mesh.edgeNormalFlux K e β)) =
      ∑ e ∈ mesh.edges, ∑ K ∈ mesh.edgeElems e,
        localEdgeWeight K e * (mesh.edgeNormalFlux K e α * mesh.edgeNormalFlux K e β) := by
    have hK_eq : ∀ K ∈ mesh.elems,
        (∑ e ∈ elemEdges K,
          localEdgeWeight K e * (mesh.edgeNormalFlux K e α * mesh.edgeNormalFlux K e β)) =
        ∑ e ∈ mesh.edges, if e ∈ elemEdges K then
          localEdgeWeight K e * (mesh.edgeNormalFlux K e α * mesh.edgeNormalFlux K e β) else 0 :=
      fun K hK ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by
          ext e
          exact ⟨fun he ↦ Finset.mem_filter.mpr ⟨mesh.elemEdges_subset_edges hK he, he⟩,
            fun h ↦ (Finset.mem_filter.mp h).2⟩)
          (fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl hK_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [edgeElems_def, Finset.sum_filter]
  rw [hswap, mesh.edges_eq_interiorEdges_union_boundaryEdges,
    Finset.sum_union mesh.disjoint_interiorEdges_boundaryEdges]
  have hbdry :
      (∑ e ∈ mesh.boundaryEdges, ∑ K ∈ mesh.edgeElems e,
        localEdgeWeight K e * (mesh.edgeNormalFlux K e α * mesh.edgeNormalFlux K e β)) = 0 :=
    Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun K hK ↦ by
      rw [((mesh.mem_rt0Space_iff _).mp hα).2.2.2 e he K hK, zero_mul, mul_zero]
  rw [hbdry, add_zero]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hed := mesh.interiorEdges_subset he
  have hterm : ∀ K ∈ mesh.edgeElems e,
      localEdgeWeight K e * (mesh.edgeNormalFlux K e α * mesh.edgeNormalFlux K e β) =
        localEdgeWeight K e * (mesh.edgeFlux e α * mesh.edgeFlux e β) := fun K hK ↦ by
    rw [mesh.edgeNormalFlux_eq_edgeRelSign_mul_edgeFlux hα hed hK,
      mesh.edgeNormalFlux_eq_edgeRelSign_mul_edgeFlux hβ hed hK]
    have hs : mesh.edgeRelSign K e * mesh.edgeRelSign K e = 1 := by
      simpa [sq] using mesh.edgeRelSign_sq K e
    calc localEdgeWeight K e *
          ((mesh.edgeRelSign K e * mesh.edgeFlux e α) *
            (mesh.edgeRelSign K e * mesh.edgeFlux e β))
        = localEdgeWeight K e * ((mesh.edgeRelSign K e * mesh.edgeRelSign K e) *
            (mesh.edgeFlux e α * mesh.edgeFlux e β)) := by ring
      _ = localEdgeWeight K e * (mesh.edgeFlux e α * mesh.edgeFlux e β) := by rw [hs, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← mesh.totalEdgeWeight_eq_sum_edgeElems,
    mul_assoc]

/-- On a 2D Delaunay mesh, `mesh.velMass α α ≥ 0` for every `α ∈ mesh.rt0Space`. -/
theorem velMass_self_nonneg_of_isDelaunay (mesh : SimplicialMesh Ω) (hDel : mesh.IsDelaunay)
    {α : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hα : α ∈ mesh.rt0Space) :
    0 ≤ mesh.velMass α α := by
  rw [mesh.velMass_eq_sum_edges hα hα]
  refine Finset.sum_nonneg fun e he ↦ ?_
  rw [mul_assoc]
  exact mul_nonneg (mesh.totalEdgeWeight_nonneg_of_mem_interiorEdges hDel he) (mul_self_nonneg _)

/-- Neighboring triangle of `K` across edge `e` (returning `K` itself on boundary edges). -/
noncomputable def edgeNeighbor (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact if h : ∃ K' ∈ mesh.edgeElems e, K' ≠ K then h.choose else K

/-- Definitional unfolding of `SimplicialMesh.edgeNeighbor`. -/
theorem edgeNeighbor_def (mesh : SimplicialMesh Ω)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeNeighbor K e = by
      classical
      exact if h : ∃ K' ∈ mesh.edgeElems e, K' ≠ K then h.choose else K := by rfl

private lemma edgeNeighbor_eq_other (mesh : SimplicialMesh Ω)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    {K₁ K₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hK₁ : K₁ ∈ mesh.edgeElems e) (hK₂ : K₂ ∈ mesh.edgeElems e) (hne : K₁ ≠ K₂) :
    mesh.edgeNeighbor K₁ e = K₂ := by
  classical
  have hex : ∃ K' ∈ mesh.edgeElems e, K' ≠ K₁ := ⟨K₂, hK₂, hne.symm⟩
  rw [edgeNeighbor_def]; simp only [hex, ↓reduceDIte]
  obtain ⟨hK'_mem, hK'_ne⟩ := hex.choose_spec
  by_contra hne2
  have h3 : 3 ≤ (mesh.edgeElems e).card := by
    have hsub : {K₁, K₂, hex.choose} ⊆ mesh.edgeElems e := by
      intro K hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl | rfl <;> assumption
    have hcard : ({K₁, K₂, hex.choose} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact Ne.symm hne2
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne, hK'_ne.symm⟩
    exact hcard ▸ Finset.card_le_card hsub
  linarith [mesh.card_edgeElems_le_two e]

private lemma edgeNeighbor_eq_self_of_boundary (mesh : SimplicialMesh Ω)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ mesh.boundaryEdges)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.edgeElems e) :
    mesh.edgeNeighbor K e = K := by
  classical
  rw [mem_boundaryEdges_iff] at he
  obtain ⟨K₀, hK₀⟩ := Finset.card_eq_one.mp he.2
  have hnot : ¬∃ K' ∈ mesh.edgeElems e, K' ≠ K := by
    rintro ⟨K', hK', hne⟩
    have h1 : K = K₀ := by rw [hK₀, Finset.mem_singleton] at hK; exact hK
    have h2 : K' = K₀ := by rw [hK₀, Finset.mem_singleton] at hK'; exact hK'
    exact hne (h2.trans h1.symm)
  rw [edgeNeighbor_def]; simp only [hnot, ↓reduceDIte]

/-- Upwind density numerical flux `ρ̂_K|_E` using `FiniteElement.upwindTrace` with outward normal
flux `edgeNormalFlux K e u` on interior edges and `p0ElemVal K ρ` on boundary edges. -/
noncomputable def upwindDensity (mesh : SimplicialMesh Ω)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  FiniteElement.upwindTrace (mesh.edgeNormalFlux K e u)
    (p0ElemVal K ρ) (p0ElemVal (mesh.edgeNeighbor K e) ρ)

/-- Definitional unfolding of `SimplicialMesh.upwindDensity`. -/
theorem upwindDensity_def (mesh : SimplicialMesh Ω)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.upwindDensity u ρ K e =
      FiniteElement.upwindTrace (mesh.edgeNormalFlux K e u)
        (p0ElemVal K ρ) (p0ElemVal (mesh.edgeNeighbor K e) ρ) := by rfl

/-- Canonical edge-wise upwind density value `ρ̂_E` evaluated from `mesh.edgeOrientElem e`. -/
noncomputable def edgeUpwindDensity (mesh : SimplicialMesh Ω)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  mesh.upwindDensity u ρ (mesh.edgeOrientElem e) e

/-- Definitional unfolding of `SimplicialMesh.edgeUpwindDensity`. -/
theorem edgeUpwindDensity_def (mesh : SimplicialMesh Ω)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    mesh.edgeUpwindDensity u ρ e = mesh.upwindDensity u ρ (mesh.edgeOrientElem e) e := by rfl

/-- On a boundary edge, `upwindDensity` reduces to the element value `p0ElemVal K ρ`. -/
theorem upwindDensity_boundary (mesh : SimplicialMesh Ω)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ mesh.boundaryEdges)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.edgeElems e) :
    mesh.upwindDensity u ρ K e = p0ElemVal K ρ := by
  rw [upwindDensity_def, mesh.edgeNeighbor_eq_self_of_boundary he hK,
    FiniteElement.upwindTrace_self]

/-- On an interior edge with nonzero flux, `upwindDensity` is single-valued and equals
`edgeUpwindDensity`. -/
theorem upwindDensity_eq_edgeUpwindDensity_of_ne_zero (mesh : SimplicialMesh Ω)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : u ∈ mesh.rt0Space)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ mesh.interiorEdges)
    {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK : K ∈ mesh.edgeElems e)
    (hflux : mesh.edgeFlux e u ≠ 0) :
    mesh.upwindDensity u ρ K e = mesh.edgeUpwindDensity u ρ e := by
  classical
  have hed := mesh.interiorEdges_subset he
  have hKo := mesh.edgeOrientElem_mem_edgeElems hed
  by_cases hsame : K = mesh.edgeOrientElem e
  · rw [hsame, edgeUpwindDensity_def]
  · have hnb1 := mesh.edgeNeighbor_eq_other hK hKo hsame
    have hnb2 := mesh.edgeNeighbor_eq_other hKo hK (Ne.symm hsame)
    have hfl_eq := eq_neg_of_add_eq_zero_left
      (((mesh.mem_rt0Space_iff _).mp hu).2.2.1 e he K hK (mesh.edgeOrientElem e) hKo hsame)
    have hne0 : mesh.edgeNormalFlux (mesh.edgeOrientElem e) e u ≠ 0 := by
      rw [edgeFlux_def] at hflux; simpa [hed] using hflux
    rw [upwindDensity_def, edgeUpwindDensity_def, upwindDensity_def, hnb1, hnb2, hfl_eq]
    exact FiniteElement.upwindTrace_neg_swap hne0 _ _

/-- Conservative flux cancellation across an interior edge:
`ρ̂_{K₁} φ_{E,K₁}(u) + ρ̂_{K₂} φ_{E,K₂}(u) = 0`. -/
theorem upwindDensity_mul_edgeNormalFlux_add_eq_zero (mesh : SimplicialMesh Ω)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : u ∈ mesh.rt0Space)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ mesh.interiorEdges)
    {K₁ K₂ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hK₁ : K₁ ∈ mesh.edgeElems e) (hK₂ : K₂ ∈ mesh.edgeElems e) (hne : K₁ ≠ K₂) :
    mesh.upwindDensity u ρ K₁ e * mesh.edgeNormalFlux K₁ e u +
      mesh.upwindDensity u ρ K₂ e * mesh.edgeNormalFlux K₂ e u = 0 := by
  have hnb1 := mesh.edgeNeighbor_eq_other hK₁ hK₂ hne
  have hnb2 := mesh.edgeNeighbor_eq_other hK₂ hK₁ hne.symm
  have hfl2 := eq_neg_of_add_eq_zero_right
    (((mesh.mem_rt0Space_iff _).mp hu).2.2.1 e he K₁ hK₁ K₂ hK₂ hne)
  rw [upwindDensity_def, upwindDensity_def, hnb1, hnb2, hfl2]
  have hswap := FiniteElement.smul_upwindTrace_neg_swap
    (mesh.edgeNormalFlux K₁ e u) (p0ElemVal K₁ ρ) (p0ElemVal K₂ ρ)
  rw [smul_eq_mul, smul_eq_mul] at hswap
  linarith

/-- Discrete advection operator $\mathcal{A}_h(\gamma; \mathbf{u}, q) =
\sum_K \sum_{E \in \mathcal{E}_K} \gamma_{K,E} \varphi_{E,K}(\mathbf{u}) q_K$. -/
noncomputable def mixedAdvStiff (mesh : SimplicialMesh Ω)
    (γ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Sym2 (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∑ K ∈ mesh.elems, ∑ e ∈ elemEdges K, γ K e * mesh.edgeNormalFlux K e u * p0ElemVal K q

/-- Definitional unfolding of `SimplicialMesh.mixedAdvStiff`. -/
theorem mixedAdvStiff_def (mesh : SimplicialMesh Ω)
    (γ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Sym2 (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2) → ℝ) :
    mesh.mixedAdvStiff γ u q =
      ∑ K ∈ mesh.elems, ∑ e ∈ elemEdges K,
        γ K e * mesh.edgeNormalFlux K e u * p0ElemVal K q := by rfl

/-- `mesh.mixedAdvStiff` is additive in its scalar test argument `q`. -/
theorem mixedAdvStiff_add_right (mesh : SimplicialMesh Ω)
    (γ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Sym2 (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (q₁ q₂ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    mesh.mixedAdvStiff γ u (q₁ + q₂) =
      mesh.mixedAdvStiff γ u q₁ + mesh.mixedAdvStiff γ u q₂ := by
  simp only [mesh.mixedAdvStiff_def, p0ElemVal_add, mul_add, Finset.sum_add_distrib]

/-- `mesh.mixedAdvStiff` is homogeneous in its scalar test argument `q`. -/
theorem mixedAdvStiff_smul_right (mesh : SimplicialMesh Ω)
    (γ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Sym2 (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (q : EuclideanSpace ℝ (Fin 2) → ℝ) :
    mesh.mixedAdvStiff γ u (c • q) = c * mesh.mixedAdvStiff γ u q := by
  simp only [mesh.mixedAdvStiff_def, p0ElemVal_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring

/-- Discrete mixed gradient-divergence operator $\bar{\mathcal{A}}_h(\alpha, \mathbf{v}) =
\sum_K \sum_{E \in \mathcal{E}_K} \alpha_K \varphi_{E,K}(\mathbf{v})$. -/
noncomputable def mixedGradDiv (mesh : SimplicialMesh Ω)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ K ∈ mesh.elems, ∑ e ∈ elemEdges K, p0ElemVal K α * mesh.edgeNormalFlux K e v

/-- Definitional unfolding of `SimplicialMesh.mixedGradDiv`. -/
theorem mixedGradDiv_def (mesh : SimplicialMesh Ω)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.mixedGradDiv α v =
      ∑ K ∈ mesh.elems, ∑ e ∈ elemEdges K, p0ElemVal K α * mesh.edgeNormalFlux K e v := by rfl

/-- `mesh.mixedGradDiv` is additive in its vector test argument `v`. -/
theorem mixedGradDiv_add_right (mesh : SimplicialMesh Ω)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.mixedGradDiv α (v₁ + v₂) = mesh.mixedGradDiv α v₁ + mesh.mixedGradDiv α v₂ := by
  simp only [mesh.mixedGradDiv_def, edgeNormalFlux_add, mul_add, Finset.sum_add_distrib]

/-- `mesh.mixedGradDiv` is homogeneous in its vector test argument `v`. -/
theorem mixedGradDiv_smul_right (mesh : SimplicialMesh Ω)
    (α : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    mesh.mixedGradDiv α (c • v) = c * mesh.mixedGradDiv α v := by
  simp only [mesh.mixedGradDiv_def, edgeNormalFlux_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring

/-- **Global mass conservation identity:** testing `mixedAdvStiff` against `mesh.oneP0` vanishes
for every `u ∈ mesh.rt0Space`. -/
theorem mixedAdvStiff_oneP0_right (mesh : SimplicialMesh Ω)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : u ∈ mesh.rt0Space)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    mesh.mixedAdvStiff (mesh.upwindDensity u ρ) u mesh.oneP0 = 0 := by
  classical
  rw [mixedAdvStiff_def]
  have h1 : ∀ K ∈ mesh.elems,
      (∑ e ∈ elemEdges K,
        mesh.upwindDensity u ρ K e * mesh.edgeNormalFlux K e u * p0ElemVal K mesh.oneP0) =
      ∑ e ∈ mesh.edges, if e ∈ elemEdges K then
        mesh.upwindDensity u ρ K e * mesh.edgeNormalFlux K e u else 0 := fun K hK ↦ by
    simp_rw [mesh.p0ElemVal_oneP0 hK, mul_one]; rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext e
      exact ⟨fun he ↦ Finset.mem_filter.mpr ⟨mesh.elemEdges_subset_edges hK he, he⟩,
        fun h ↦ (Finset.mem_filter.mp h).2⟩)
      (fun _ _ ↦ rfl)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hswap : ∀ e ∈ mesh.edges,
      (∑ K ∈ mesh.elems, if e ∈ elemEdges K then
        mesh.upwindDensity u ρ K e * mesh.edgeNormalFlux K e u else 0) =
      ∑ K ∈ mesh.edgeElems e, mesh.upwindDensity u ρ K e * mesh.edgeNormalFlux K e u :=
    fun e _ ↦ by rw [edgeElems_def, Finset.sum_filter]
  rw [Finset.sum_congr rfl hswap, mesh.edges_eq_interiorEdges_union_boundaryEdges,
    Finset.sum_union mesh.disjoint_interiorEdges_boundaryEdges]
  have hint :
      (∑ e ∈ mesh.interiorEdges,
        ∑ K ∈ mesh.edgeElems e, mesh.upwindDensity u ρ K e * mesh.edgeNormalFlux K e u) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by
      obtain ⟨K₁, K₂, h12, hpair⟩ := Finset.card_eq_two.mp (mem_interiorEdges_iff _ _ |>.mp he).2
      rw [hpair, Finset.sum_pair h12]
      exact mesh.upwindDensity_mul_edgeNormalFlux_add_eq_zero hu ρ he
        (by rw [hpair]; simp) (by rw [hpair]; simp) h12
  have hbdry :
      (∑ e ∈ mesh.boundaryEdges,
        ∑ K ∈ mesh.edgeElems e, mesh.upwindDensity u ρ K e * mesh.edgeNormalFlux K e u) = 0 :=
    Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun K hK ↦ by
      rw [((mesh.mem_rt0Space_iff _).mp hu).2.2.2 e he K hK, mul_zero]
  rw [hint, hbdry, add_zero]

/-- **Flux-matching variational identity:** if `v ∈ mesh.rt0Space` has interior-edge fluxes
`edgeFlux e v = edgeUpwindDensity u ρ e * edgeFlux e u`, then
`mesh.mixedAdvStiff (mesh.upwindDensity u ρ) u α = mesh.mixedGradDiv α v`. -/
theorem mixedGradDiv_eq_mixedAdvStiff_of_flux (mesh : SimplicialMesh Ω)
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ mesh.rt0Space) (hv : v ∈ mesh.rt0Space)
    (ρ α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hflux : ∀ e ∈ mesh.interiorEdges,
      mesh.edgeFlux e v = mesh.edgeUpwindDensity u ρ e * mesh.edgeFlux e u) :
    mesh.mixedAdvStiff (mesh.upwindDensity u ρ) u α = mesh.mixedGradDiv α v := by
  rw [mixedAdvStiff_def, mixedGradDiv_def]
  refine Finset.sum_congr rfl fun K hK ↦ Finset.sum_congr rfl fun e he ↦ ?_
  have hed := mesh.elemEdges_subset_edges hK he
  have hKe : K ∈ mesh.edgeElems e := (mesh.mem_edgeElems_iff e K).mpr ⟨hK, he⟩
  rw [mesh.edges_eq_interiorEdges_union_boundaryEdges, Finset.mem_union] at hed
  rcases hed with hint | hbdry
  · have hve : mesh.edgeNormalFlux K e v =
        mesh.edgeUpwindDensity u ρ e * mesh.edgeNormalFlux K e u := by
      rw [mesh.edgeNormalFlux_eq_edgeRelSign_mul_edgeFlux hv (mesh.interiorEdges_subset hint) hKe,
        hflux e hint,
        mesh.edgeNormalFlux_eq_edgeRelSign_mul_edgeFlux hu (mesh.interiorEdges_subset hint) hKe]
      ring
    by_cases h0 : mesh.edgeFlux e u = 0
    · have hu0 : mesh.edgeNormalFlux K e u = 0 := by
        rw [mesh.edgeNormalFlux_eq_edgeRelSign_mul_edgeFlux hu (mesh.interiorEdges_subset hint) hKe,
          h0, mul_zero]
      rw [hu0, hve, hu0, mul_zero, zero_mul, mul_zero, mul_zero]
    · rw [mesh.upwindDensity_eq_edgeUpwindDensity_of_ne_zero hu ρ hint hKe h0, hve, mul_comm]
  · rw [((mesh.mem_rt0Space_iff _).mp hu).2.2.2 e hbdry K hKe,
      ((mesh.mem_rt0Space_iff _).mp hv).2.2.2 e hbdry K hKe, mul_zero, zero_mul, mul_zero]

/-- Specialization of `mixedGradDiv_eq_mixedAdvStiff_of_flux` to the lifted test function
`mesh.rt0FluxEquiv.symm (fun e ↦ mesh.edgeUpwindDensity u ρ e.1 * mesh.edgeFlux e.1 u)`. -/
theorem mixedGradDiv_rt0FluxEquiv_symm_eq_mixedAdvStiff (mesh : SimplicialMesh Ω)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : u ∈ mesh.rt0Space)
    (ρ α : EuclideanSpace ℝ (Fin 2) → ℝ) :
    mesh.mixedAdvStiff (mesh.upwindDensity u ρ) u α =
      mesh.mixedGradDiv α
        (mesh.rt0FluxEquiv.symm (fun e ↦ mesh.edgeUpwindDensity u ρ e.1 * mesh.edgeFlux e.1 u) :
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
  mesh.mixedGradDiv_eq_mixedAdvStiff_of_flux hu (Submodule.coe_mem _) ρ α
    fun e he ↦ mesh.edgeFlux_rt0FluxEquiv_symm
      (fun e' ↦ mesh.edgeUpwindDensity u ρ e'.1 * mesh.edgeFlux e'.1 u) ⟨e, he⟩

/-- **Velocity mass-lumping energy identity:** if `v ∈ mesh.rt0Space` has interior-edge fluxes
`edgeFlux e v = edgeUpwindDensity u ρ e * edgeFlux e u`, then `mesh.velMass u v =
∑ e ∈ mesh.interiorEdges,
  mesh.totalEdgeWeight e * mesh.edgeUpwindDensity u ρ e * (mesh.edgeFlux e u)^2`. -/
theorem velMass_flux_eq_sum (mesh : SimplicialMesh Ω)
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ mesh.rt0Space) (hv : v ∈ mesh.rt0Space)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hflux : ∀ e ∈ mesh.interiorEdges,
      mesh.edgeFlux e v = mesh.edgeUpwindDensity u ρ e * mesh.edgeFlux e u) :
    mesh.velMass u v =
      ∑ e ∈ mesh.interiorEdges,
        mesh.totalEdgeWeight e * mesh.edgeUpwindDensity u ρ e * mesh.edgeFlux e u ^ 2 := by
  rw [mesh.velMass_eq_sum_edges hu hv]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [hflux e he]; ring

/-- Single-element test identity: testing `mesh.mixedAdvStiff` against `mesh.p0Basis K₀` yields
the element boundary flux sum over `elemEdges K₀`. -/
theorem mixedAdvStiff_basis_eq (mesh : SimplicialMesh Ω)
    (γ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) → Sym2 (EuclideanSpace ℝ (Fin 2)) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {K₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hK₀ : K₀ ∈ mesh.elems) :
    mesh.mixedAdvStiff γ u (mesh.p0Basis K₀) =
      ∑ e ∈ elemEdges K₀, γ K₀ e * mesh.edgeNormalFlux K₀ e u := by
  classical
  rw [mixedAdvStiff_def, Finset.sum_eq_single K₀]
  · simp [mesh.p0ElemVal_p0Basis_self hK₀]
  · intro K hK hne
    exact Finset.sum_eq_zero fun e _ ↦ by simp [mesh.p0ElemVal_p0Basis_of_ne hK hK₀ hne]
  · intro h; exact absurd hK₀ h

end SimplicialMesh

end MixedOperators

end Papers.arxiv_2303_14216
