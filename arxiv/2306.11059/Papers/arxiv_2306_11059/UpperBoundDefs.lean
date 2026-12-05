module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, "Geodesic complexity of a
   tetrahedron", arXiv:2306.11059, https://arxiv.org/abs/2306.11059. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11059.Symmetry

import all Papers.arxiv_2306_11059.ExpandedCutLocus

/-!
# Repaired Five-Piece Partition Definitions and Local Compactness of $E'_1, E'_3, E'_4, E'_5$

Defines the vertex set `Vset`, the centroid `ptCentroidBCD`, the repaired pieces `E1'`, `E4'`,
`E5'`, and `E3'` of the 5-piece locally compact decomposition of `TetraOrbifold × TetraOrbifold`
for Section 3 of `arXiv:2306.11059v1`, proves Voronoi uniqueness on `ptA`, proves
local compactness of `E1'`, `E3'`, `E4'`, `E5'`, establishes geodesic motion-planning rules on
`E1'` and `E4'`, and provides the `TetraA4` permutation and injectivity infrastructure used by
`UpperBound.lean`.

## Main declarations

- `Papers.arxiv_2306_11059.Vset`, `Papers.arxiv_2306_11059.ptCentroidBCD`,
  `Papers.arxiv_2306_11059.applyA4_prod`, `Papers.arxiv_2306_11059.applyV4_prod`.
- `Papers.arxiv_2306_11059.dist_ptA_eq_of_voronoiA`,
  `Papers.arxiv_2306_11059.unique_geodesic_ptA_of_voronoiA_strict`,
  `Papers.arxiv_2306_11059.ptA_ptD_unique_geodesic`,
  `Papers.arxiv_2306_11059.dist_pointP_eq_of_inClosedHexagon_acm`.
- `Papers.arxiv_2306_11059.E1'`, `Papers.arxiv_2306_11059.isOpen_E1'`,
  `Papers.arxiv_2306_11059.locallyCompactSpace_E1'`,
  `Papers.arxiv_2306_11059.exists_geodesicRule_E1'`.
- `Papers.arxiv_2306_11059.E4'`, `Papers.arxiv_2306_11059.isClosed_E4'`,
  `Papers.arxiv_2306_11059.locallyCompactSpace_E4'`,
  `Papers.arxiv_2306_11059.exists_geodesicRule_E4'`.
- `Papers.arxiv_2306_11059.ClosedE5Star0`, `Papers.arxiv_2306_11059.edgeCoset`,
  `Papers.arxiv_2306_11059.ClosedE5Star`, `Papers.arxiv_2306_11059.E5Star`,
  `Papers.arxiv_2306_11059.oppYTreeA`, `Papers.arxiv_2306_11059.oppYTree`,
  `Papers.arxiv_2306_11059.E5'`, `Papers.arxiv_2306_11059.locallyCompactSpace_E5'`.
- `Papers.arxiv_2306_11059.ClosedULParam`, `Papers.arxiv_2306_11059.ulEval`,
  `Papers.arxiv_2306_11059.ulPath`, `Papers.arxiv_2306_11059.ClosedPiece0`,
  `Papers.arxiv_2306_11059.E3'`, `Papers.arxiv_2306_11059.locallyCompactSpace_E3'`.

## Source correspondence

- `arXiv:2306.11059v1`, Section 3 (`\label{upsec}`, Theorem `\label{upthm}`),
  `main.tex`.

## Formalization Notes

See `Papers.arxiv_2306_11059.UpperBound` and `README.md#formalization-notes`.
-/

public section

open Filter Metric MulAction PaperLib Set Topology
open scoped unitInterval

namespace Papers.arxiv_2306_11059

/-! ### Shared Helpers, `Vset`, `ptCentroidBCD`, and `Voronoi(ptA)` -/

private theorem vec2_ext {z w : EuclideanSpace ℝ (Fin 2)} (h0 : z 0 = w 0) (h1 : z 1 = w 1) :
    z = w := by ext i; fin_cases i <;> assumption
private theorem sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private theorem sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
private theorem sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem dist_sq_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (vec2 x₁ y₁) (vec2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
private theorem forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i := by
  rintro ⟨_ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · omega
private theorem forall_fin_four {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  rintro ⟨_ | _ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega
private theorem iso_refl_apply {X : Type*} [PseudoMetricSpace X] (x : X) :
    IsometryEquiv.refl X x = x := rfl

/-- The 4-element vertex set of `TetraOrbifold`. -/
noncomputable def Vset : Set TetraOrbifold := tetraOrbifoldVertices
theorem Vset_def : Vset = tetraOrbifoldVertices := by rw [Vset]
@[simp] theorem mem_Vset_iff (q : TetraOrbifold) : q ∈ Vset ↔ q ∈ tetraOrbifoldVertices := by
  rw [Vset_def]

/-- Centroid $C_{bcd} = (0, -\sqrt{3}/3)$ of face $bcd$. -/
noncomputable def ptCentroidBCD : EuclideanSpace ℝ (Fin 2) := vec2 0 (-Real.sqrt 3 / 3)
theorem ptCentroidBCD_def : ptCentroidBCD = vec2 0 (-Real.sqrt 3 / 3) := by rw [ptCentroidBCD]
@[simp] theorem ptCentroidBCD_zero : ptCentroidBCD 0 = 0 := by rw [ptCentroidBCD_def, vec2_zero]
@[simp] theorem ptCentroidBCD_one : ptCentroidBCD 1 = -Real.sqrt 3 / 3 := by
  rw [ptCentroidBCD_def, vec2_one]

theorem ptCentroidBCD_notMem_vertexLattice : ptCentroidBCD ∉ vertexLattice := by
  intro hv; rcases (mem_vertexLattice_iff _).mp hv with ⟨m, n, h⟩
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
  simp only [ptCentroidBCD_one, vec2_one] at h1
  have hn : (n : ℝ) * 3 = -1 := by
    have := mul_right_cancel₀ sqrt3_ne_zero (show (n : ℝ) * Real.sqrt 3 =
      (-1 / 3 : ℝ) * Real.sqrt 3 by linarith)
    linarith
  have hzi : n * 3 = -1 := by exact_mod_cast hn
  omega

theorem ptCentroid_notMem_vertexLattice : ptCentroid ∉ vertexLattice := by
  intro hv; rcases (mem_vertexLattice_iff _).mp hv with ⟨m, n, h⟩
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
  simp only [ptCentroid_def, vec2_one] at h1
  have hn : (n : ℝ) * 3 = 1 := by
    have := mul_right_cancel₀ sqrt3_ne_zero (show (n : ℝ) * Real.sqrt 3 =
      (1 / 3 : ℝ) * Real.sqrt 3 by linarith)
    linarith
  have hzi : n * 3 = 1 := by exact_mod_cast hn
  omega

/-- Product action of `applyV4 v` on `TetraOrbifold × TetraOrbifold`. -/
noncomputable def applyV4_prod (v : Fin 4) :
    (TetraOrbifold × TetraOrbifold) ≃ₜ (TetraOrbifold × TetraOrbifold) :=
  (applyV4 v).toHomeomorph.prodCongr (applyV4 v).toHomeomorph
@[simp] theorem applyV4_prod_apply (v : Fin 4) (q : TetraOrbifold × TetraOrbifold) :
    applyV4_prod v q = (applyV4 v q.1, applyV4 v q.2) := by rw [applyV4_prod]; rfl

/-- Product action of `applyA4 a` on `TetraOrbifold × TetraOrbifold`. -/
noncomputable def applyA4_prod (a : TetraA4) :
    (TetraOrbifold × TetraOrbifold) ≃ₜ (TetraOrbifold × TetraOrbifold) :=
  (applyA4 a).toHomeomorph.prodCongr (applyA4 a).toHomeomorph
@[simp] theorem applyA4_prod_apply (a : TetraA4) (q : TetraOrbifold × TetraOrbifold) :
    applyA4_prod a q = (applyA4 a q.1, applyA4 a q.2) := by rw [applyA4_prod]; rfl

theorem isometryEquiv_mem_Vset_iff (e : TetraOrbifold ≃ᵢ TetraOrbifold)
    (he : ∀ z, ∃ f : EuclideanSpace ℝ (Fin 2), e ⟦z⟧ = ⟦f⟧ ∧
      (f ∈ vertexLattice ↔ z ∈ vertexLattice)) (q : TetraOrbifold) :
    e q ∈ Vset ↔ q ∈ Vset := by
  induction q using Quotient.inductionOn with
  | h z => obtain ⟨f, hf_eq, hf_iff⟩ := he z; simp [Vset_def, hf_eq, hf_iff]

theorem applyV4_mem_Vset_iff (v : Fin 4) (q : TetraOrbifold) :
    applyV4 v q ∈ Vset ↔ q ∈ Vset :=
  isometryEquiv_mem_Vset_iff (applyV4 v) (fun z ↦ ⟨applyV4Planar v z,
    applyV4_apply v z, applyV4Planar_mem_vertexLattice_iff v z⟩) q

theorem applyA4_mem_Vset_iff (a : TetraA4) (q : TetraOrbifold) :
    applyA4 a q ∈ Vset ↔ q ∈ Vset :=
  isometryEquiv_mem_Vset_iff (applyA4 a) (fun z ↦ ⟨applyA4Planar a z,
    applyA4_apply a z, applyA4Planar_mem_vertexLattice_iff a z⟩) q

theorem orbReflY_mem_Vset_iff (q : TetraOrbifold) : orbReflY q ∈ Vset ↔ q ∈ Vset :=
  isometryEquiv_mem_Vset_iff orbReflY (fun z ↦ ⟨symReflY z,
    orbReflY_apply z, symReflY_mem_vertexLattice_iff z⟩) q

theorem mem_Vset_iff_exists_applyV4 (q : TetraOrbifold) :
    q ∈ Vset ↔ ∃ v : Fin 4, q = applyV4 v ⟦ptA⟧ := by
  constructor
  · rw [Vset_def, mem_tetraOrbifoldVertices_iff]
    rintro ⟨w, hw, rfl⟩; rcases (mem_vertexLattice_iff _).mp hw with ⟨m, n, rfl⟩
    have hm_mod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hn_mod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    obtain ⟨k₁, hk₁_eq⟩ : ∃ k₁ : ℤ, m = 2 * k₁ + m % 2 := ⟨m / 2, (Int.mul_ediv_add_emod m 2).symm⟩
    obtain ⟨k₂, hk₂_eq⟩ : ∃ k₂ : ℤ, n = 2 * k₂ + n % 2 := ⟨n / 2, (Int.mul_ediv_add_emod n 2).symm⟩
    rcases hm_mod with hm0 | hm1 <;> rcases hn_mod with hn0 | hn1
    · have hk₁ : m = 2 * k₁ := by omega
      have hk₂ : n = 2 * k₂ := by omega
      refine ⟨3, ?_⟩
      have heq : vec2 (2 * (m : ℝ) + n - 1) ((n : ℝ) * Real.sqrt 3) = trans k₁ k₂ • ptB := by
        apply vec2_ext <;>
          simp only [ptB_def, trans_smul, PiLp.add_apply, vec2_zero, vec2_one,
            tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one, hk₁, hk₂] <;>
          push_cast <;> ring
      rw [heq, MulAction.orbitRel.Quotient.quotient_smul_eq, applyV4_apply,
        applyV4Planar_three, symRot180AB_ptA]
    · have hk₁ : m = 2 * k₁ := by omega
      have hk₂ : n = 2 * k₂ + 1 := by omega
      refine ⟨0, ?_⟩
      have heq : vec2 (2 * (m : ℝ) + n - 1) ((n : ℝ) * Real.sqrt 3) = trans k₁ k₂ • ptA := by
        apply vec2_ext <;>
          simp only [ptA_def, trans_smul, PiLp.add_apply, vec2_zero, vec2_one,
            tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one, hk₁, hk₂] <;>
          push_cast <;> ring
      rw [heq, MulAction.orbitRel.Quotient.quotient_smul_eq, applyV4_apply, applyV4Planar_zero]; rfl
    · have hk₁ : m = 2 * k₁ + 1 := by omega
      have hk₂ : n = 2 * k₂ := by omega
      refine ⟨2, ?_⟩
      have heq : vec2 (2 * (m : ℝ) + n - 1) ((n : ℝ) * Real.sqrt 3) = trans k₁ k₂ • ptC := by
        apply vec2_ext <;>
          simp only [ptC_def, trans_smul, PiLp.add_apply, vec2_zero, vec2_one,
            tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one, hk₁, hk₂] <;>
          push_cast <;> ring
      rw [heq, MulAction.orbitRel.Quotient.quotient_smul_eq, applyV4_apply,
        applyV4Planar_two, symRot180M_ptA]
    · have hk₁ : m = 2 * k₁ + 1 := by omega
      have hk₂ : n = 2 * k₂ + 1 := by omega
      refine ⟨1, ?_⟩
      have heq : vec2 (2 * (m : ℝ) + n - 1) ((n : ℝ) * Real.sqrt 3) =
          trans k₁ (k₂ + 1) • ptD := by
        apply vec2_ext <;>
          simp only [ptD_def, trans_smul, PiLp.add_apply, vec2_zero, vec2_one,
            tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one, hk₁, hk₂] <;>
          push_cast <;> ring
      rw [heq, MulAction.orbitRel.Quotient.quotient_smul_eq, applyV4_apply,
        applyV4Planar_one, symRot180BC_ptA]
  · rintro ⟨v, rfl⟩; rw [applyV4_mem_Vset_iff, mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff]
    exact ptA_mem_vertexLattice

private noncomputable def v4Pt : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => ptA | 1 => ptD | 2 => ptC | 3 => ptB

theorem applyV4_ptA_injective : Function.Injective (fun v : Fin 4 ↦ applyV4 v ⟦ptA⟧) := by
  have helper : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, (⟦x⟧ : TetraOrbifold) = ⟦y⟧ →
      (x = ptA ∨ x = ptB ∨ x = ptC ∨ x = ptD) →
      (y = ptA ∨ y = ptB ∨ y = ptC ∨ y = ptD) → x = y := by
    intro x y hxy hx hy; obtain ⟨g, hg⟩ := Quotient.exact hxy.symm
    have get_y : ∀ z : EuclideanSpace ℝ (Fin 2), (z = ptA ∨ z = ptB ∨ z = ptC ∨ z = ptD) →
        ∃ m n : ℤ, z = vec2 (2 * m + n - 1) ((n : ℝ) * Real.sqrt 3) ∧
          ((n = 1 ∧ m = 0) ∨ (n = 0 ∧ m = 0) ∨ (n = 0 ∧ m = 1) ∨ (n = -1 ∧ m = 1)) := by
      rintro z (rfl | rfl | rfl | rfl)
      · exact ⟨0, 1, by apply vec2_ext <;> simp [ptA_def], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨0, 0, by apply vec2_ext <;> simp [ptB_def], Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨1, 0, by apply vec2_ext <;> simp [ptC_def]; norm_num,
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨1, -1, by apply vec2_ext <;> simp [ptD_def]; ring,
          Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    obtain ⟨m₁, n₁, rfl, h1⟩ := get_y x hx; obtain ⟨m₂, n₂, rfl, h2⟩ := get_y y hy
    have hy0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hg
    have hy1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hg
    cases hrot : g.rot
    · simp only [smul_def, hrot, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, vec2_zero,
        vec2_one, tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one] at hy0 hy1
      have hq : n₁ + 2 * g.q = n₂ := by
        exact_mod_cast mul_right_cancel₀ sqrt3_ne_zero (by push_cast; linarith :
          ((n₁ + 2 * g.q : ℤ) : ℝ) * Real.sqrt 3 = (n₂ : ℝ) * Real.sqrt 3)
      have hp : 2 * m₁ + n₁ + 4 * g.p + 2 * g.q = 2 * m₂ + n₂ := by
        exact_mod_cast (by linarith :
          (2 * (m₁ : ℝ) + n₁ + 4 * g.p + 2 * g.q) = 2 * (m₂ : ℝ) + n₂)
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | omega
    · simp only [smul_def, hrot, ↓reduceIte, PiLp.sub_apply, PiLp.add_apply, vec2_zero,
        vec2_one, tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one] at hy0 hy1
      have hq : 2 * g.q - n₁ = n₂ := by
        exact_mod_cast mul_right_cancel₀ sqrt3_ne_zero (by push_cast; linarith :
          ((2 * g.q - n₁ : ℤ) : ℝ) * Real.sqrt 3 = (n₂ : ℝ) * Real.sqrt 3)
      have hp : 2 + 4 * g.p + 2 * g.q - (2 * m₁ + n₁ - 1) = 2 * m₂ + n₂ - 1 := by
        exact_mod_cast (by linarith :
          (2 + 4 * (g.p : ℝ) + 2 * g.q - (2 * m₁ + n₁ - 1)) = 2 * (m₂ : ℝ) + n₂ - 1)
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | omega
  have hpt : ∀ v : Fin 4, applyV4 v ⟦ptA⟧ = ⟦v4Pt v⟧ := forall_fin_four
    (by rw [applyV4_apply, applyV4Planar_zero]; rfl)
    (by rw [applyV4_apply, applyV4Planar_one, symRot180BC_ptA]; rfl)
    (by rw [applyV4_apply, applyV4Planar_two, symRot180M_ptA]; rfl)
    (by rw [applyV4_apply, applyV4Planar_three, symRot180AB_ptA]; rfl)
  have hmem : ∀ v : Fin 4, v4Pt v = ptA ∨ v4Pt v = ptB ∨ v4Pt v = ptC ∨ v4Pt v = ptD :=
    forall_fin_four (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))
  intro v₁ v₂ h
  have hw := helper ((hpt v₁).symm.trans (h.trans (hpt v₂))) (hmem v₁) (hmem v₂)
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hw
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hw
  fin_cases v₁ <;> fin_cases v₂ <;> first
    | rfl
    | (exfalso; simp only [v4Pt, ptA_def, ptB_def, ptC_def, ptD_def, vec2_zero, vec2_one] at h0 h1
       linarith [sqrt3_pos])

theorem isClosed_Vset : IsClosed Vset := by
  have heq : Vset = Set.range (fun v : Fin 4 ↦ applyV4 v ⟦ptA⟧) := by
    ext q; simp only [mem_Vset_iff_exists_applyV4, Set.mem_range, eq_comm]
  rw [heq]; exact (Set.finite_range _).isClosed

private theorem voronoiA_quad_bound {z₀ δ : ℝ} (hz0 : |z₀| ≤ 2) (hδ : |z₀| + |δ| ≤ 4)
    {k r : ℤ} (hmod : 2 ∣ k - r) :
    (k = 0 ∧ r = 0) ∨
      (r = 0 ∧ (k = -2 ∨ k = 2) ∧
        8 * (2 - |z₀|) ≤ 4 * ((k : ℝ) * (k - z₀) + r * (3 * r - δ))) ∨
      ((r = 1 ∨ r = -1) ∧ (k = 1 ∨ k = -1) ∧
        4 * (4 - (|z₀| + |δ|)) ≤ 4 * ((k : ℝ) * (k - z₀) + r * (3 * r - δ))) ∨
      12 ≤ 4 * ((k : ℝ) * (k - z₀) + r * (3 * r - δ)) := by
  have hz0_lo : -|z₀| ≤ z₀ := neg_abs_le _
  have hz0_hi : z₀ ≤ |z₀| := le_abs_self _
  have hδ_lo : -|δ| ≤ δ := neg_abs_le _
  have hδ_hi : δ ≤ |δ| := le_abs_self _
  have hδ_abs : |δ| ≤ 4 := by linarith [abs_nonneg z₀]
  have hquad : ∀ m : ℤ, -1 ≤ (m : ℝ) * ((m : ℝ) - z₀) := fun m ↦ by
    have hz0_bd := abs_le.mp hz0
    rcases le_or_gt (0 : ℝ) m with hm | hm
    · have : (m : ℝ) * ((m : ℝ) - 2) ≤ (m : ℝ) * ((m : ℝ) - z₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hm
      nlinarith [sq_nonneg ((m : ℝ) - 1)]
    · have : (m : ℝ) * ((m : ℝ) + 2) ≤ (m : ℝ) * ((m : ℝ) - z₀) :=
        mul_le_mul_of_nonpos_left (by linarith) hm.le
      nlinarith [sq_nonneg ((m : ℝ) + 1)]
  rcases eq_or_ne r 0 with rfl | hr0
  · obtain ⟨m, hm⟩ := hmod
    have hk : k = 2 * m := by omega
    subst hk
    rcases show m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ 2 ≤ m by omega with
      hm2 | rfl | rfl | rfl | hm2
    · right; right; right
      have hm' : (m : ℝ) ≤ -2 := by exact_mod_cast hm2
      have h1 : (2 * (m : ℝ)) - z₀ ≤ -2 := by linarith [abs_le.mp hz0]
      have h2 : (2 * (m : ℝ)) ≤ -4 := by linarith
      push_cast; nlinarith
    · right; left; refine ⟨rfl, Or.inl rfl, ?_⟩; push_cast; linarith
    · left; exact ⟨rfl, rfl⟩
    · right; left; refine ⟨rfl, Or.inr rfl, ?_⟩; push_cast; linarith
    · right; right; right
      have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have h1 : 2 ≤ (2 * (m : ℝ)) - z₀ := by linarith [abs_le.mp hz0]
      have h2 : 4 ≤ (2 * (m : ℝ)) := by linarith
      push_cast; nlinarith
  · rcases show (r = 1 ∨ r = -1) ∨ (r ≤ -2 ∨ 2 ≤ r) by omega with hr1 | hr2
    · have hr_bd : 3 - |δ| ≤ (r : ℝ) * (3 * r - δ) := by
        rcases hr1 with rfl | rfl <;> push_cast <;> linarith
      have hk_bd : ∀ {m : ℤ}, m = 1 ∨ m = -1 → 1 - |z₀| ≤ (m : ℝ) * (m - z₀) := by
        rintro m (rfl | rfl) <;> push_cast <;> linarith
      rcases show k = 1 ∨ k = -1 ∨ k ≤ -3 ∨ 3 ≤ k by omega with rfl | rfl | hk3 | hk3
      · right; right; left; exact ⟨hr1, Or.inl rfl, by linarith [hk_bd (Or.inl rfl)]⟩
      · right; right; left; exact ⟨hr1, Or.inr rfl, by linarith [hk_bd (Or.inr rfl)]⟩
      · right; right; right
        have hk' : (k : ℝ) ≤ -3 := by exact_mod_cast hk3
        have h1 : (k : ℝ) - z₀ ≤ -3 + |z₀| := by linarith
        have h2 : (-3 : ℝ) * (-3 + |z₀|) ≤ (k : ℝ) * (k - z₀) := by nlinarith
        linarith
      · right; right; right
        have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
        have h1 : 3 - |z₀| ≤ (k : ℝ) - z₀ := by linarith
        have h2 : (3 : ℝ) * (3 - |z₀|) ≤ (k : ℝ) * (k - z₀) := by nlinarith
        linarith
    · right; right; right
      have h1 : (4 : ℝ) ≤ (r : ℝ) * (3 * r - δ) := by
        rcases hr2 with hr2 | hr2
        · have hr' : (r : ℝ) ≤ -2 := by exact_mod_cast hr2
          have hδ1 : 3 * (r : ℝ) - δ ≤ -2 := by linarith [abs_le.mp hδ_abs]
          nlinarith
        · have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
          have hδ1 : 2 ≤ 3 * (r : ℝ) - δ := by linarith [abs_le.mp hδ_abs]
          nlinarith
      linarith [hquad k]

/-- Fundamental Voronoi hexagon of vertex $a = (0, \sqrt{3})$ under `TetraGroup`. -/
theorem voronoiA_sq_core {z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : |z 0| ≤ 2) (hz1 : |z 0| + |z 1 * Real.sqrt 3 - 3| ≤ 4) (g : TetraGroup) :
    dist z ptA ^ 2 ≤ dist z (g • ptA) ^ 2 ∧
      ((|z 0| < 2 ∧ |z 0| + |z 1 * Real.sqrt 3 - 3| < 4) →
        dist z (g • ptA) ^ 2 ≤ dist z ptA ^ 2 → g = 1 ∨ g = halfTurn (-1) 1) ∧
      (z = ptDPlus → dist z (g • ptA) ^ 2 ≤ dist z ptA ^ 2 →
        g = 1 ∨ g = halfTurn (-1) 1 ∨ g = trans 1 0 ∨ g = halfTurn 0 1) := by
  let δ := z 1 * Real.sqrt 3 - 3
  have hz1_eq : z 1 * Real.sqrt 3 = 3 + δ := by dsimp [δ]; ring
  have hδ_abs : |z 0| + |δ| ≤ 4 := hz1
  let k : ℤ := if g.rot then 2 * g.p + g.q + 1 else 2 * g.p + g.q
  let r : ℤ := if g.rot then g.q - 1 else g.q
  have hmod : 2 ∣ k - r := by
    cases hrot : g.rot <;> simp only [k, r, hrot, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨g.p, by ring⟩
    · exact ⟨g.p + 1, by ring⟩
  have hg_eq : dist z (g • ptA) ^ 2 - dist z ptA ^ 2 =
      4 * ((k : ℝ) * (k - z 0) + r * (3 * r - δ)) := by
    rw [dist_sq_vec2_eucl, dist_sq_vec2_eucl]
    cases hrot : g.rot
    · simp only [k, r, hrot, Bool.false_eq_true, ↓reduceIte, ptA_def, smul_def, PiLp.add_apply,
        vec2_zero, vec2_one, tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one]
      have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
      push_cast
      calc (z 0 - (0 + (4 * (g.p : ℝ) + 2 * (g.q : ℝ)))) ^ 2 +
            (z 1 - (Real.sqrt 3 + 2 * (g.q : ℝ) * Real.sqrt 3)) ^ 2 -
            ((z 0 - 0) ^ 2 + (z 1 - Real.sqrt 3) ^ 2)
          = 4 * (2 * (g.p : ℝ) + g.q) * (2 * g.p + g.q - z 0) +
            4 * (g.q : ℝ) ^ 2 * Real.sqrt 3 ^ 2 -
            4 * (g.q : ℝ) * (z 1 * Real.sqrt 3 - Real.sqrt 3 ^ 2) := by ring
        _ = 4 * ((2 * (g.p : ℝ) + g.q) * (2 * g.p + g.q - z 0) + g.q * (3 * g.q - δ)) := by
            rw [hsq, hz1_eq]; ring
    · simp only [k, r, hrot, ↓reduceIte, ptA_def, smul_def, PiLp.sub_apply, PiLp.add_apply,
        vec2_zero, vec2_one, tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one]
      have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
      push_cast
      calc (z 0 - (2 + (4 * (g.p : ℝ) + 2 * (g.q : ℝ)) - 0)) ^ 2 +
            (z 1 - (0 + 2 * (g.q : ℝ) * Real.sqrt 3 - Real.sqrt 3)) ^ 2 -
            ((z 0 - 0) ^ 2 + (z 1 - Real.sqrt 3) ^ 2)
          = 4 * (2 * (g.p : ℝ) + g.q + 1) * (2 * g.p + g.q + 1 - z 0) +
            4 * ((g.q : ℝ) - 1) ^ 2 * Real.sqrt 3 ^ 2 -
            4 * ((g.q : ℝ) - 1) * (z 1 * Real.sqrt 3 - Real.sqrt 3 ^ 2) := by ring
        _ = 4 * ((2 * (g.p : ℝ) + g.q + 1) * (2 * g.p + g.q + 1 - z 0) +
              (g.q - 1) * (3 * (g.q - 1) - δ)) := by rw [hsq, hz1_eq]; ring
  have hkr0 : k = 0 ∧ r = 0 → g = 1 ∨ g = halfTurn (-1) 1 := by
    rintro ⟨hk, hr⟩
    cases hrot : g.rot <;> simp only [k, r, hrot, ↓reduceIte, Bool.false_eq_true] at hk hr
    · left; ext <;> simp [hrot]; all_goals omega
    · right; ext <;> simp [hrot]; all_goals omega
  have hq := voronoiA_quad_bound hz0 hδ_abs hmod
  rw [← hg_eq] at hq
  have hge : dist z ptA ^ 2 ≤ dist z (g • ptA) ^ 2 := by
    rcases hq with h0 | ⟨-, -, h⟩ | ⟨-, -, h⟩ | h
    · rcases hkr0 h0 with rfl | rfl
      · simp
      · apply le_of_eq; simp only [dist_sq_vec2_eucl, halfTurn_smul, ptA_def,
          PiLp.sub_apply, PiLp.add_apply, vec2_zero, vec2_one,
          tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one]
        push_cast; ring
    all_goals linarith
  refine ⟨hge, fun ⟨hs0, hs1⟩ hle ↦ ?_, fun hD hle ↦ ?_⟩
  · rcases hq with h0 | ⟨-, -, h⟩ | ⟨-, -, h⟩ | h
    · exact hkr0 h0
    all_goals exfalso; linarith
  · subst hD
    have hδD : δ = 0 := by dsimp [δ]; rw [ptDPlus_def, vec2_one, ← sq, sq_sqrt3]; ring
    have hz0D : ptDPlus 0 = 2 := by rw [ptDPlus_def, vec2_zero]
    rcases hq with h0 | ⟨hr0, hk2, _⟩ | ⟨_, _, h⟩ | h
    · rcases hkr0 h0 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases hk2 with hk | hk
      · exfalso
        have hdiff : dist ptDPlus (g • ptA) ^ 2 - dist ptDPlus ptA ^ 2 ≤ 0 := sub_nonpos.mpr hle
        rw [hg_eq, hr0, hk, hz0D, hδD] at hdiff; norm_num at hdiff
      · cases hrot : g.rot <;> simp only [k, r, hrot, ↓reduceIte, Bool.false_eq_true] at hr0 hk
        · right; right; left; ext <;> simp [hrot]; all_goals omega
        · right; right; right; ext <;> simp [hrot]; all_goals omega
    · exfalso; rw [hz0D, hδD] at h; norm_num at h; linarith
    · exfalso; linarith
where
  dist_sq_vec2_eucl (x y : EuclideanSpace ℝ (Fin 2)) :
      dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem dist_ptA_eq_of_voronoiA {z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : |z 0| ≤ 2) (hz1 : |z 0| + |z 1 * Real.sqrt 3 - 3| ≤ 4) :
    dist z ptA = dist (⟦z⟧ : TetraOrbifold) ⟦ptA⟧ := by
  rw [tetraOrbifold_dist_eq_orbitDist]
  refine le_antisymm ?_ (MulAction.orbitDist_mk_le_dist z ptA)
  obtain ⟨g, hg⟩ := exists_smul_dist_eq_orbitDist ptA z
  rw [MulAction.orbitDist_comm, ← hg, dist_comm (g • ptA) z]
  nlinarith [(voronoiA_sq_core hz0 hz1 g).1, dist_nonneg (x := z) (y := ptA),
    dist_nonneg (x := z) (y := g • ptA)]

private theorem lineMapPath_halfTurn_ptA (z : EuclideanSpace ℝ (Fin 2)) :
    lineMapPath ptA (halfTurn (-1) 1 • z) = lineMapPath ptA z := by
  have hfix : halfTurn (-1) 1 • ptA = ptA := by
    apply vec2_ext <;> simp [halfTurn_smul, ptA_def] <;> ring
  ext t; simp only [lineMapPath_apply]
  nth_rw 1 [← hfix]
  rw [← smul_lineMap]
  exact MulAction.orbitRel.Quotient.quotient_smul_eq

theorem unique_geodesic_ptA_of_voronoiA_strict {z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : |z 0| < 2) (hz1 : |z 0| + |z 1 * Real.sqrt 3 - 3| < 4) :
    ∃! γ ∈ TauCeti.geodesicPaths TetraOrbifold,
      γ 0 = (⟦ptA⟧ : TetraOrbifold) ∧ γ 1 = ⟦z⟧ := by
  have hdist := dist_ptA_eq_of_voronoiA hz0.le hz1.le
  refine ⟨lineMapPath ptA z, ⟨lineMap_mem_geodesicPaths_of_dist_eq (by rw [dist_comm, hdist,
    dist_comm]), lineMapPath_zero _ _, lineMapPath_one _ _⟩, fun γ ⟨hγ, hγ0, hγ1⟩ ↦ ?_⟩
  obtain ⟨g, hgd, hgp⟩ := classify_geodesicPaths_from_nonVertex hγ hγ0 hγ1
  have hsq : dist z (g⁻¹ • ptA) ^ 2 ≤ dist z ptA ^ 2 := by
    rw [show dist z (g⁻¹ • ptA) = dist (g • z) ptA by
      rw [← dist_smul g z (g⁻¹ • ptA), smul_inv_smul], dist_comm, hgd, dist_comm ⟦ptA⟧, ← hdist]
  rcases (voronoiA_sq_core hz0.le hz1.le g⁻¹).2.1 ⟨hz0, hz1⟩ hsq with hg1 | hg2
  · simpa [inv_eq_one.mp hg1] using hgp
  · have hg' : g = halfTurn (-1) 1 := by rw [← inv_inv g, hg2, inv_halfTurn]
    rw [hgp, hg', lineMapPath_halfTurn_ptA]

theorem ptA_ptD_unique_geodesic :
    ∃! γ ∈ TauCeti.geodesicPaths TetraOrbifold,
      γ 0 = (⟦ptA⟧ : TetraOrbifold) ∧ γ 1 = ⟦ptD⟧ := by
  have hD_eq : (⟦ptDPlus⟧ : TetraOrbifold) = ⟦ptD⟧ := by
    rw [show ptDPlus = trans 0 1 • ptD from by
      apply vec2_ext <;> simp [ptDPlus_def, ptD_def, trans_smul]; ring]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq
  have hz0 : |ptDPlus 0| ≤ 2 := by simp [ptDPlus_def]
  have hz1 : |ptDPlus 0| + |ptDPlus 1 * Real.sqrt 3 - 3| ≤ 4 := by
    simp [ptDPlus_def, ← sq]; norm_num
  have hdist := dist_ptA_eq_of_voronoiA hz0 hz1
  refine ⟨lineMapPath ptA ptDPlus, ⟨lineMap_mem_geodesicPaths_of_dist_eq (by
    rw [dist_comm, hdist, dist_comm]), lineMapPath_zero _ _, by simpa using hD_eq⟩,
    fun γ ⟨hγ, hγ0, hγ1⟩ ↦ ?_⟩
  obtain ⟨g, hgd, hgp⟩ := classify_geodesicPaths_from_nonVertex hγ hγ0 (hγ1.trans hD_eq.symm)
  have hsq : dist ptDPlus (g⁻¹ • ptA) ^ 2 ≤ dist ptDPlus ptA ^ 2 := by
    rw [show dist ptDPlus (g⁻¹ • ptA) = dist (g • ptDPlus) ptA by
      rw [← dist_smul g ptDPlus (g⁻¹ • ptA), smul_inv_smul], dist_comm, hgd,
      dist_comm ⟦ptA⟧, ← hdist]
  rcases (voronoiA_sq_core hz0 hz1 g⁻¹).2.2 rfl hsq with hg1 | hg2 | hg3 | hg4
  · simpa [inv_eq_one.mp hg1] using hgp
  · have hg' : g = halfTurn (-1) 1 := by rw [← inv_inv g, hg2, inv_halfTurn]
    rw [hgp, hg', lineMapPath_halfTurn_ptA]
  · have hg' : g = trans (-1) 0 := by rw [← inv_inv g, hg3, inv_trans]; rfl
    have heq : g • ptDPlus = ptDMinus := by
      rw [hg']; apply vec2_ext <;> simp [ptDPlus_def, ptDMinus_def, trans_smul]; norm_num
    have hD_smul : halfTurn (-1) 1 • ptDPlus = ptDMinus := by
      apply vec2_ext <;> simp [ptDPlus_def, ptDMinus_def, halfTurn_smul] <;> ring
    rw [hgp, heq, ← hD_smul, lineMapPath_halfTurn_ptA]
  · have hg' : g = halfTurn 0 1 := by rw [← inv_inv g, hg4, inv_halfTurn]
    have heq : g • ptDPlus = ptDPlus := by
      rw [hg']; apply vec2_ext <;> simp [ptDPlus_def, halfTurn_smul]; ring
    rw [hgp, heq]

/-- Computes squared orbital distance from `⟦z⟧` to vertex `applyV4 v ⟦ptA⟧` via Voronoi lift. -/
theorem dist_sq_applyV4_ptA_eq {z w : EuclideanSpace ℝ (Fin 2)} {v : Fin 4}
    {g : TetraGroup} (hw : g • applyV4Planar v z = w)
    (hw0 : |w 0| ≤ 2) (hw1 : |w 0| + |w 1 * Real.sqrt 3 - 3| ≤ 4) :
    dist (⟦z⟧ : TetraOrbifold) (applyV4 v ⟦ptA⟧) ^ 2 = w 0 ^ 2 + (w 1 - Real.sqrt 3) ^ 2 := by
  have h : dist (⟦z⟧ : TetraOrbifold) (applyV4 v ⟦ptA⟧) = dist w ptA := by
    rw [← (applyV4 v).dist_eq, show (applyV4 v) (applyV4 v ⟦ptA⟧) = ⟦ptA⟧ by
      simpa using (applyV4 v).apply_symm_apply ⟦ptA⟧, applyV4_apply,
      ← show (⟦w⟧ : TetraOrbifold) = ⟦applyV4Planar v z⟧ from by
        rw [← hw]; exact MulAction.orbitRel.Quotient.quotient_smul_eq,
      ← dist_ptA_eq_of_voronoiA hw0 hw1, dist_comm]
  rw [h, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, ptA_def, vec2_zero, vec2_one,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]; ring

/-- Extension of `dist_pointP_eq_of_inClosedHexagon` to the closed fundamental triangle
$aCM \setminus \{a\}$ by continuity from `InInteriorACM`. -/
theorem dist_pointP_eq_of_inClosedHexagon_acm {x α : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (hα_lo : (1 + x) / 3 ≤ α) (hα_hi : α ≤ 1 - x)
    (hα_lt : α < 1) {z : EuclideanSpace ℝ (Fin 2)} (hz : inClosedHexagon x α z) :
    dist (⟦pointP x α⟧ : TetraOrbifold) ⟦z⟧ = dist (pointP x α) z := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
  have hα_pos : 0 < α := by linarith
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact sq_sqrt3
  have hP_open : inOpenHexagon x α (pointP x α) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [pointP_zero, pointP_one]
    · linarith
    · linarith
    · rw [show α * Real.sqrt 3 * Real.sqrt 3 = α * (Real.sqrt 3 * Real.sqrt 3) by ring, hsq]
      nlinarith [sq_nonneg (1 - α), show 0 < x ^ 2 + 3 * (1 - α) ^ 2 by positivity]
    · rw [show α * Real.sqrt 3 * Real.sqrt 3 = α * (Real.sqrt 3 * Real.sqrt 3) by ring, hsq]
      nlinarith [show 0 < (2 - x) ^ 2 + 3 * (1 - α) ^ 2 by positivity]
    · rw [show α * Real.sqrt 3 * Real.sqrt 3 * α = α * (Real.sqrt 3 * Real.sqrt 3) * α by ring,
        hsq]
      nlinarith [show 0 < (1 + x) ^ 2 + 3 * α ^ 2 by positivity]
    · rw [show α * Real.sqrt 3 * Real.sqrt 3 * α = α * (Real.sqrt 3 * Real.sqrt 3) * α by ring,
        hsq]
      nlinarith [show 0 < (1 - x) ^ 2 + 3 * α ^ 2 by positivity]
  have hz_eps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      dist (⟦pointP x α⟧ : TetraOrbifold) ⟦(1 - ε) • z + ε • pointP x α⟧ =
        dist (pointP x α) ((1 - ε) • z + ε • pointP x α) := by
    intro ε hε0 hε1
    let w : EuclideanSpace ℝ (Fin 2) := (1 - ε) • z + ε • pointP x α
    have hw_open : inOpenHexagon x α w := by
      rcases hz with ⟨c1, c2, c3, c4, c5, c6⟩
      rcases hP_open with ⟨o1, o2, o3, o4, o5, o6⟩
      have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> nlinarith
    let tSeq : ℕ → ℝ := fun k ↦ 1 / (k + 2 : ℝ)
    let xk : ℕ → ℝ := fun k ↦ (1 - tSeq k) * x + tSeq k * (1 / 4)
    let αk : ℕ → ℝ := fun k ↦ (1 - tSeq k) * α + tSeq k * (5 / 8)
    have ht0 : Tendsto tSeq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have ht1 : Tendsto (fun k ↦ 1 - tSeq k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ht0
    have hxk_lim : Tendsto xk atTop (𝓝 x) := by
      simpa only [one_mul, zero_mul, add_zero] using (ht1.mul_const x).add (ht0.mul_const (1 / 4))
    have hαk_lim : Tendsto αk atTop (𝓝 α) := by
      simpa [αk] using (ht1.mul_const α).add (ht0.mul_const (5 / 8))
    have hev_open : ∀ᶠ k in atTop, inClosedHexagon (xk k) (αk k) w := by
      have c1 := (hxk_lim.sub tendsto_const_nhds).eventually (Iio_mem_nhds hw_open.1)
      have c2 := (hxk_lim.add tendsto_const_nhds).eventually (Ioi_mem_nhds hw_open.2.1)
      have c3 := ((tendsto_const_nhds.mul hxk_lim).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hαk_lim))).eventually
        (Ioi_mem_nhds hw_open.2.2.1)
      have c4 := ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hxk_lim)).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hαk_lim))).eventually
        (Ioi_mem_nhds hw_open.2.2.2.1)
      have c5 := ((tendsto_const_nhds.mul (tendsto_const_nhds.add hxk_lim)).add
        (tendsto_const_nhds.mul hαk_lim)).eventually (Ioi_mem_nhds hw_open.2.2.2.2.1)
      have c6 := ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hxk_lim)).add
        (tendsto_const_nhds.mul hαk_lim)).eventually (Ioi_mem_nhds hw_open.2.2.2.2.2)
      filter_upwards [c1, c2, c3, c4, c5, c6] with k h1 h2 h3 h4 h5 h6
      exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le⟩
    have heq_k : ∀ᶠ k in atTop,
        dist (⟦pointP (xk k) (αk k)⟧ : TetraOrbifold) ⟦w⟧ - dist (pointP (xk k) (αk k)) w = 0 := by
      filter_upwards [hev_open] with k hwk
      have h0 : 0 < tSeq k := by dsimp [tSeq]; positivity
      have h1 : tSeq k < 1 := by dsimp [tSeq]; rw [div_lt_one (by positivity)]; linarith
      have h1m : 0 < 1 - tSeq k := sub_pos.mpr h1
      have hint : InInteriorACM (xk k) (αk k) := by
        dsimp [xk, αk]; refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      exact sub_eq_zero.mpr (dist_pointP_eq_of_inClosedHexagon hint hwk)
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        dist (⟦pointP p.1 p.2⟧ : TetraOrbifold) ⟦w⟧ - dist (pointP p.1 p.2) w) := by
      have hp : Continuous (fun p : ℝ × ℝ ↦ pointP p.1 p.2) := by
        change Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 (p.2 * Real.sqrt 3))
        simp only [vec2_def]; fun_prop
      exact ((continuous_quotient_mk'.comp hp).dist continuous_const).sub (hp.dist continuous_const)
    have hlim := (hcont.continuousAt (x := (x, α))).tendsto.comp (hxk_lim.prodMk_nhds hαk_lim)
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (by
      filter_upwards [heq_k] with k hk; exact hk.symm)))
  have hlim_eps : Tendsto (fun n : ℕ ↦ (1 - 1 / (n + 2 : ℝ)) • z +
      (1 / (n + 2 : ℝ)) • pointP x α) atTop (𝓝 z) := by
    have ht0 : Tendsto (fun n : ℕ ↦ (1 / (n + 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have ht1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n + 2 : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ht0
    simpa using (ht1.smul_const z).add (ht0.smul_const (pointP x α))
  have hcont_z : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
      dist (⟦pointP x α⟧ : TetraOrbifold) ⟦u⟧ - dist (pointP x α) u) :=
    (continuous_const.dist continuous_quotient_mk').sub (continuous_const.dist continuous_id)
  have heq_n : ∀ n : ℕ,
      dist (⟦pointP x α⟧ : TetraOrbifold) ⟦(1 - 1 / (n + 2 : ℝ)) • z +
        (1 / (n + 2 : ℝ)) • pointP x α⟧ -
      dist (pointP x α) ((1 - 1 / (n + 2 : ℝ)) • z + (1 / (n + 2 : ℝ)) • pointP x α) = 0 := by
    intro n
    have h1 : 1 / (n + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact sub_eq_zero.mpr (hz_eps _ (by positivity) h1)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hcont_z.continuousAt (x := z)).tendsto.comp hlim_eps)
    (tendsto_const_nhds.congr fun n ↦ (heq_n n).symm))

/-! ### Piece $E'_1$: Non-vertex Unique-Geodesic Open Set -/

/-- Repaired piece $E'_1$: non-vertex pairs joined by a unique minimal geodesic. -/
def E1' : Set (TetraOrbifold × TetraOrbifold) :=
  {q | q.1 ∉ Vset ∧ q.2 ∉ Vset ∧
    ∃! γ ∈ TauCeti.geodesicPaths TetraOrbifold, γ 0 = q.1 ∧ γ 1 = q.2}

theorem E1'_def : E1' = {q | q.1 ∉ Vset ∧ q.2 ∉ Vset ∧
    ∃! γ ∈ TauCeti.geodesicPaths TetraOrbifold, γ 0 = q.1 ∧ γ 1 = q.2} := by rw [E1']

theorem mem_E1'_iff (q : TetraOrbifold × TetraOrbifold) :
    q ∈ E1' ↔ q.1 ∉ Vset ∧ q.2 ∉ Vset ∧
      ∃! γ ∈ TauCeti.geodesicPaths TetraOrbifold, γ 0 = q.1 ∧ γ 1 = q.2 := by
  rw [E1'_def]; rfl

theorem isOpen_E1' : IsOpen E1' := by
  rw [Metric.isOpen_iff]
  rintro ⟨P₀, Q₀⟩ hPQ
  by_contra hnot; push Not at hnot
  have hseq : ∀ n : ℕ, ∃ q : TetraOrbifold × TetraOrbifold,
      dist q (P₀, Q₀) < 1 / (n + 1 : ℝ) ∧ q ∉ E1' := fun n ↦ by
    by_contra h; push Not at h; exact hnot (1 / (n + 1 : ℝ)) (by positivity) h
  choose qn hqn_dist hqn_not using hseq
  have hqn_lim : Tendsto qn atTop (𝓝 (P₀, Q₀)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
      (fun _ ↦ dist_nonneg) (fun n ↦ (hqn_dist n).le)
  have hPn_lim : Tendsto (fun n ↦ (qn n).1) atTop (𝓝 P₀) :=
    continuous_fst.continuousAt.tendsto.comp hqn_lim
  have hQn_lim : Tendsto (fun n ↦ (qn n).2) atTop (𝓝 Q₀) :=
    continuous_snd.continuousAt.tendsto.comp hqn_lim
  have hPn_notV : ∀ᶠ n in atTop, (qn n).1 ∉ Vset :=
    hPn_lim.eventually (isClosed_Vset.isOpen_compl.mem_nhds hPQ.1)
  have hQn_notV : ∀ᶠ n in atTop, (qn n).2 ∉ Vset :=
    hQn_lim.eventually (isClosed_Vset.isOpen_compl.mem_nhds hPQ.2.1)
  obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep P₀
  have hp₀_notV : p₀ ∉ vertexLattice := by
    intro hm; exact hPQ.1 (by rw [mem_Vset_iff, ← hp₀, mk_mem_tetraOrbifoldVertices_iff]; exact hm)
  have hp_lift : ∀ n : ℕ, ∃ p : EuclideanSpace ℝ (Fin 2),
      (⟦p⟧ : TetraOrbifold) = (qn n).1 ∧ dist p p₀ = dist (qn n).1 P₀ := fun n ↦ by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (qn n).1
    obtain ⟨g, hg⟩ := exists_smul_dist_eq_orbitDist x p₀
    exact ⟨g • x, MulAction.orbitRel.Quotient.quotient_smul_eq.trans hx, by
      rw [hg, ← tetraOrbifold_dist_eq_orbitDist, hx, hp₀]⟩
  choose pn hpn_mk hpn_dist using hp_lift
  have hpn_lim : Tendsto pn atTop (𝓝 p₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [hpn_dist] using tendsto_iff_dist_tendsto_zero.mp hPn_lim
  have hpn_notV : ∀ᶠ n in atTop, pn n ∉ vertexLattice := by
    filter_upwards [hPn_notV] with n hn hm
    exact hn (by rw [mem_Vset_iff, ← hpn_mk n, mk_mem_tetraOrbifoldVertices_iff]; exact hm)
  have htwo : ∀ᶠ n in atTop, ∃ z₁ z₂ : EuclideanSpace ℝ (Fin 2),
      (⟦z₁⟧ : TetraOrbifold) = (qn n).2 ∧ (⟦z₂⟧ : TetraOrbifold) = (qn n).2 ∧
      dist (pn n) z₁ = dist (qn n).1 (qn n).2 ∧ dist (pn n) z₂ = dist (qn n).1 (qn n).2 ∧
      z₁ ≠ z₂ := by
    filter_upwards [hPn_notV, hQn_notV] with n hP hQ
    obtain ⟨γ₁, hγ₁, hγ₁_0, hγ₁_1⟩ := TauCeti.IsGeodesicSpace.exists_mem_geodesicPaths
      (qn n).1 (qn n).2
    have hnotU : ¬ ∀ γ ∈ TauCeti.geodesicPaths TetraOrbifold,
        γ 0 = (qn n).1 ∧ γ 1 = (qn n).2 → γ = γ₁ := by
      intro hall
      exact hqn_not n ⟨hP, hQ, γ₁, ⟨hγ₁, hγ₁_0, hγ₁_1⟩,
        fun y ⟨hyS, hy0, hy1⟩ ↦ hall y hyS ⟨hy0, hy1⟩⟩
    push Not at hnotU
    obtain ⟨γ₂, hγ₂, ⟨hγ₂_0, hγ₂_1⟩, hne⟩ := hnotU
    obtain ⟨g₁, hg₁_d, hg₁_p⟩ := classify_geodesicPaths_from_nonVertex hγ₁
      (hγ₁_0.trans (hpn_mk n).symm) (by rw [hγ₁_1]; exact (Quotient.out_eq (qn n).2).symm)
    obtain ⟨g₂, hg₂_d, hg₂_p⟩ := classify_geodesicPaths_from_nonVertex hγ₂
      (hγ₂_0.trans (hpn_mk n).symm) (by rw [hγ₂_1]; exact (Quotient.out_eq (qn n).2).symm)
    refine ⟨g₁ • Quotient.out (qn n).2, g₂ • Quotient.out (qn n).2, ?_, ?_, ?_, ?_, ?_⟩
    · exact MulAction.orbitRel.Quotient.quotient_smul_eq.trans (Quotient.out_eq _)
    · exact MulAction.orbitRel.Quotient.quotient_smul_eq.trans (Quotient.out_eq _)
    · simpa [hpn_mk n, Quotient.out_eq] using hg₁_d
    · simpa [hpn_mk n, Quotient.out_eq] using hg₂_d
    · intro heq; exact hne (hg₂_p.trans (by rw [← heq, ← hg₁_p]))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpn_notV.and htwo)
  let z₁ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ Classical.choose (hN (N + k) (by omega)).2
  let z₂ : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ Classical.choose (Classical.choose_spec (hN (N + k) (by omega)).2)
  have hz_spec : ∀ k : ℕ, (⟦z₁ k⟧ : TetraOrbifold) = (qn (N + k)).2 ∧
      (⟦z₂ k⟧ : TetraOrbifold) = (qn (N + k)).2 ∧
      dist (pn (N + k)) (z₁ k) = dist (qn (N + k)).1 (qn (N + k)).2 ∧
      dist (pn (N + k)) (z₂ k) = dist (qn (N + k)).1 (qn (N + k)).2 ∧ z₁ k ≠ z₂ k :=
    fun k ↦ Classical.choose_spec (Classical.choose_spec (hN (N + k) (by omega)).2)
  obtain ⟨D, hD⟩ := isBounded_iff.mp (isCompact_univ (X := TetraOrbifold)).isBounded
  have hpn_bd : ∃ R : ℝ, ∀ k, dist (pn (N + k)) p₀ ≤ R := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (tendsto_iff_dist_tendsto_zero.mp hpn_lim (Iio_mem_nhds zero_lt_one))
    refine ⟨max 1 (Finset.sup' (Finset.range (N + M + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
      fun j ↦ dist (pn j) p₀), fun k ↦ ?_⟩
    by_cases hk : N + k ≤ N + M
    · exact (Finset.le_sup' (fun j ↦ dist (pn j) p₀)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    · exact (hM (N + k) (by omega)).le.trans (le_max_left _ _)
  obtain ⟨R, hR⟩ := hpn_bd
  have hcomp : IsCompact (Metric.closedBall p₀ (R + max D 0) ×ˢ
      Metric.closedBall p₀ (R + max D 0)) :=
    (isCompact_closedBall p₀ _).prod (isCompact_closedBall p₀ _)
  have hmem : ∀ k : ℕ, (z₁ k, z₂ k) ∈ Metric.closedBall p₀ (R + max D 0) ×ˢ
      Metric.closedBall p₀ (R + max D 0) := fun k ↦ by
    have h1 := (hz_spec k).2.2.1
    have h2 := (hz_spec k).2.2.2.1
    have hd : dist (qn (N + k)).1 (qn (N + k)).2 ≤ max D 0 :=
      (hD (mem_univ _) (mem_univ _)).trans (le_max_left _ _)
    exact ⟨Metric.mem_closedBall.mpr (by
        calc dist (z₁ k) p₀ ≤ dist (z₁ k) (pn (N + k)) + dist (pn (N + k)) p₀ := dist_triangle _ _ _
          _ = dist (pn (N + k)) (z₁ k) + dist (pn (N + k)) p₀ := by rw [dist_comm]
          _ ≤ max D 0 + R := add_le_add (h1 ▸ hd) (hR k)
          _ = R + max D 0 := add_comm _ _),
      Metric.mem_closedBall.mpr (by
        calc dist (z₂ k) p₀ ≤ dist (z₂ k) (pn (N + k)) + dist (pn (N + k)) p₀ := dist_triangle _ _ _
          _ = dist (pn (N + k)) (z₂ k) + dist (pn (N + k)) p₀ := by rw [dist_comm]
          _ ≤ max D 0 + R := add_le_add (h2 ▸ hd) (hR k)
          _ = R + max D 0 := add_comm _ _ )⟩
  obtain ⟨⟨w₁, w₂⟩, -, θ, hθ_mono, hθ_lim⟩ := hcomp.isSeqCompact hmem
  have hw₁_lim : Tendsto (fun k ↦ z₁ (θ k)) atTop (𝓝 w₁) :=
    continuous_fst.continuousAt.tendsto.comp hθ_lim
  have hw₂_lim : Tendsto (fun k ↦ z₂ (θ k)) atTop (𝓝 w₂) :=
    continuous_snd.continuousAt.tendsto.comp hθ_lim
  have hAddN : Tendsto (fun k ↦ N + θ k) atTop atTop := by
    simp only [add_comm N]; exact (tendsto_add_atTop_nat N).comp hθ_mono.tendsto_atTop
  have hQθ : Tendsto (fun k ↦ (qn (N + θ k)).2) atTop (𝓝 Q₀) := hQn_lim.comp hAddN
  have hPθ : Tendsto (fun k ↦ (qn (N + θ k)).1) atTop (𝓝 P₀) := hPn_lim.comp hAddN
  have hpθ : Tendsto (fun k ↦ pn (N + θ k)) atTop (𝓝 p₀) := hpn_lim.comp hAddN
  have hw₁_mk : (⟦w₁⟧ : TetraOrbifold) = Q₀ := tendsto_nhds_unique
    (continuous_quotient_mk'.continuousAt.tendsto.comp hw₁_lim)
    (hQθ.congr' (Eventually.of_forall fun k ↦ ((hz_spec (θ k)).1).symm))
  have hw₂_mk : (⟦w₂⟧ : TetraOrbifold) = Q₀ := tendsto_nhds_unique
    (continuous_quotient_mk'.continuousAt.tendsto.comp hw₂_lim)
    (hQθ.congr' (Eventually.of_forall fun k ↦ ((hz_spec (θ k)).2.1).symm))
  have hw₁_dist : dist p₀ w₁ = dist P₀ Q₀ := tendsto_nhds_unique
    ((hpθ.dist hw₁_lim).congr' (Eventually.of_forall fun k ↦ (hz_spec (θ k)).2.2.1))
    (hPθ.dist hQθ)
  have hw₂_dist : dist p₀ w₂ = dist P₀ Q₀ := tendsto_nhds_unique
    ((hpθ.dist hw₂_lim).congr' (Eventually.of_forall fun k ↦ (hz_spec (θ k)).2.2.2.1))
    (hPθ.dist hQθ)
  have hw_eq : w₁ = w₂ := by
    by_cases hPQ0 : P₀ = Q₀
    · have h1 : dist p₀ w₁ = 0 := by rw [hw₁_dist, hPQ0, dist_self]
      have h2 : dist p₀ w₂ = 0 := by rw [hw₂_dist, hPQ0, dist_self]
      rw [← dist_eq_zero.mp h1, ← dist_eq_zero.mp h2]
    · obtain ⟨γ₀, _, hγ₀_uniq⟩ := hPQ.2.2
      have h1 := hγ₀_uniq (lineMapPath p₀ w₁) ⟨lineMap_mem_geodesicPaths_of_dist_eq (by
        rw [hp₀, hw₁_mk, hw₁_dist]), by simp [hp₀], by simp [hw₁_mk]⟩
      have h2 := hγ₀_uniq (lineMapPath p₀ w₂) ⟨lineMap_mem_geodesicPaths_of_dist_eq (by
        rw [hp₀, hw₂_mk, hw₂_dist]), by simp [hp₀], by simp [hw₂_mk]⟩
      refine eq_of_geodesicPath_eq_of_notMem_vertexLattice hp₀_notV
        (by rw [hp₀, hw₁_mk]; exact dist_pos.mpr hPQ0) fun t ↦ ?_
      have heq := DFunLike.congr_fun (h1.trans h2.symm) t
      simpa only [lineMapPath_apply] using heq
  subst hw_eq
  have hw₁_notV : w₁ ∉ vertexLattice := by
    intro hm; exact hPQ.2.1 (by
      rw [mem_Vset_iff, ← hw₁_mk, mk_mem_tetraOrbifoldVertices_iff]; exact hm)
  have hgk_ex : ∀ k : ℕ, ∃ g : TetraGroup, g • z₁ (θ k) = z₂ (θ k) ∧ g ≠ 1 := fun k ↦ by
    obtain ⟨g, hg⟩ := Quotient.exact ((hz_spec (θ k)).1.trans (hz_spec (θ k)).2.1.symm).symm
    refine ⟨g, hg, fun hg1 ↦ (hz_spec (θ k)).2.2.2.2 ?_⟩
    simpa [hg1] using hg
  choose gk hgk_eq hgk_ne using hgk_ex
  have hgk_bd : ∀ᶠ k in atTop, gk k ∈ { g : TetraGroup | dist (g • w₁) w₁ ≤ 1 } := by
    have h1 := (tendsto_iff_dist_tendsto_zero.mp hw₁_lim)
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have h2 := (tendsto_iff_dist_tendsto_zero.mp hw₂_lim)
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h1, h2] with k hk1 hk2
    calc dist (gk k • w₁) w₁ ≤ dist (gk k • w₁) (gk k • z₁ (θ k)) +
          dist (gk k • z₁ (θ k)) w₁ := dist_triangle _ _ _
      _ = dist w₁ (z₁ (θ k)) + dist (z₂ (θ k)) w₁ := by rw [dist_smul, hgk_eq]
      _ = dist (z₁ (θ k)) w₁ + dist (z₂ (θ k)) w₁ := by rw [dist_comm w₁]
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hk1.le hk2.le
      _ = 1 := by norm_num
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hgk_bd
  let S : Set TetraGroup := { g : TetraGroup | dist (g • w₁) w₁ ≤ 1 }
  have hS : S.Finite := finite_smul_dist_le w₁ w₁ 1
  have hinf : ∃ g ∈ S, ∀ n : ℕ, ∃ k ≥ n, gk k = g := by
    by_contra hnot; push Not at hnot
    choose M hM using hnot
    let M' : TetraGroup → ℕ := fun g ↦ if hg : g ∈ S then M g hg else 0
    let M₀ := hS.toFinset.sup M' + N₁ + 1
    have hm : gk M₀ ∈ hS.toFinset := hS.mem_toFinset.mpr (hN₁ M₀ (by omega))
    have hle : M' (gk M₀) ≤ hS.toFinset.sup M' := Finset.le_sup (f := M') hm
    have hgm : gk M₀ ∈ S := hS.mem_toFinset.mp hm
    have hM' : M' (gk M₀) = M (gk M₀) hgm := dite_eq_left hgm
    exact hM (gk M₀) hgm M₀ (by omega) rfl
  obtain ⟨g, -, hg_freq⟩ := hinf
  have hg_ne1 : g ≠ 1 := by obtain ⟨k, -, rfl⟩ := hg_freq 0; exact hgk_ne k
  have hfix : g • w₁ = w₁ := by
    have heq : ∀ n : ℕ, ∃ k ≥ n,
        dist (g • w₁) w₁ ≤ dist w₁ (z₁ (θ k)) + dist (z₂ (θ k)) w₁ := by
      intro n; obtain ⟨k, hk, rfl⟩ := hg_freq n
      refine ⟨k, hk, ?_⟩
      calc dist (gk k • w₁) w₁ ≤ dist (gk k • w₁) (gk k • z₁ (θ k)) +
            dist (gk k • z₁ (θ k)) w₁ := dist_triangle _ _ _
        _ = dist w₁ (z₁ (θ k)) + dist (z₂ (θ k)) w₁ := by rw [dist_smul, hgk_eq]
    rw [← dist_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
    have h1 := eventually_atTop.mp ((tendsto_iff_dist_tendsto_zero.mp hw₁_lim)
      (Iio_mem_nhds (by positivity : 0 < ε / 2)))
    have h2 := eventually_atTop.mp ((tendsto_iff_dist_tendsto_zero.mp hw₂_lim)
      (Iio_mem_nhds (by positivity : 0 < ε / 2)))
    obtain ⟨n₁, hn₁⟩ := h1; obtain ⟨n₂, hn₂⟩ := h2
    obtain ⟨k, hk, hle⟩ := heq (max n₁ n₂)
    have ha : dist (z₁ (θ k)) w₁ < ε / 2 := hn₁ k (le_trans (le_max_left _ _) hk)
    have hb : dist (z₂ (θ k)) w₁ < ε / 2 := hn₂ k (le_trans (le_max_right _ _) hk)
    rw [dist_comm w₁ (z₁ (θ k))] at hle; linarith
  exact hg_ne1 (smul_eq_self_of_notMem_vertexLattice hw₁_notV hfix)

theorem locallyCompactSpace_E1' : LocallyCompactSpace E1' :=
  isOpen_E1'.locallyCompactSpace

theorem exists_geodesicRule_E1' : Topology.HasGeodesicMotionPlanningRule E1' := by
  have hex : ∀ q : E1', ∃ γ ∈ TauCeti.geodesicPaths TetraOrbifold,
      γ 0 = q.1.1 ∧ γ 1 = q.1.2 := fun q ↦ TauCeti.IsGeodesicSpace.exists_mem_geodesicPaths _ _
  let φ : E1' → C(I, TetraOrbifold) := fun q ↦ Classical.choose (hex q)
  have hφ_mem : ∀ q : E1', φ q ∈ TauCeti.geodesicPaths TetraOrbifold :=
    fun q ↦ (Classical.choose_spec (hex q)).1
  have hφ_end : ∀ q : E1', φ q 0 = q.1.1 ∧ φ q 1 = q.1.2 :=
    fun q ↦ (Classical.choose_spec (hex q)).2
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun q₀ ↦
    Topology.continuousAt_of_unique_geodesic hφ_end hφ_mem q₀.2.2.2
  exact ⟨⟨φ, hφ_cont⟩, hφ_end, hφ_mem⟩

/-! ### Piece $E'_4$: Discrete 8-Point Vertex–Opposite-Centroid Set -/

/-- Repaired piece $E'_4$: the 8 pairs of a vertex and the centroid of its opposite face. -/
noncomputable def E4' : Set (TetraOrbifold × TetraOrbifold) :=
  ((fun v : Fin 4 ↦ (applyV4 v ⟦ptA⟧, applyV4 v ⟦ptCentroidBCD⟧)) '' Set.univ) ∪
    ((fun v : Fin 4 ↦ (applyV4 v ⟦ptCentroidBCD⟧, applyV4 v ⟦ptA⟧)) '' Set.univ)

theorem E4'_def : E4' =
    ((fun v : Fin 4 ↦ (applyV4 v ⟦ptA⟧, applyV4 v ⟦ptCentroidBCD⟧)) '' Set.univ) ∪
      ((fun v : Fin 4 ↦ (applyV4 v ⟦ptCentroidBCD⟧, applyV4 v ⟦ptA⟧)) '' Set.univ) := by
  rw [E4']

theorem finite_E4' : E4'.Finite :=
  ((Set.finite_univ.image _).union (Set.finite_univ.image _))

theorem isClosed_E4' : IsClosed E4' := finite_E4'.isClosed

theorem locallyCompactSpace_E4' : LocallyCompactSpace E4' :=
  isClosed_E4'.locallyCompactSpace

theorem exists_geodesicRule_E4' : Topology.HasGeodesicMotionPlanningRule E4' := by
  have : Finite E4' := finite_E4'.to_subtype
  have hex : ∀ q : E4', ∃ γ ∈ TauCeti.geodesicPaths TetraOrbifold,
      γ 0 = q.1.1 ∧ γ 1 = q.1.2 := fun q ↦ TauCeti.IsGeodesicSpace.exists_mem_geodesicPaths _ _
  exact ⟨⟨fun q ↦ Classical.choose (hex q), continuous_of_discreteTopology⟩,
    fun q ↦ (Classical.choose_spec (hex q)).2, fun q ↦ (Classical.choose_spec (hex q)).1⟩

/-! ### $A_4$ / $V_4$ Permutation Helpers -/

/-- Multiplication table of the Klein four-subgroup $V_4$ indexed by `Fin 4`. -/
@[expose] def v4Mul : Fin 4 → Fin 4 → Fin 4
  | 0, v => v | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0

theorem applyV4_zero (q : TetraOrbifold) : applyV4 0 q = q := by
  induction q using Quotient.inductionOn with
  | h z => rw [applyV4_apply, applyV4Planar_zero, iso_refl_apply]

private theorem applyV4_self (u : Fin 4) (q : TetraOrbifold) : applyV4 u (applyV4 u q) = q := by
  nth_rw 2 [← applyV4_symm u]; exact (applyV4 u).apply_symm_apply q

theorem applyV4_applyV4 (u v : Fin 4) (q : TetraOrbifold) :
    applyV4 u (applyV4 v q) = applyV4 (v4Mul u v) q := by
  have hpair : ∀ (u' v' : Fin 4) (g : TetraGroup),
      (∀ z : EuclideanSpace ℝ (Fin 2),
        g • applyV4Planar (v4Mul u' v') z = applyV4Planar u' (applyV4Planar v' z)) →
      applyV4 u' (applyV4 v' q) = applyV4 (v4Mul u' v') q := fun u' v' g h ↦ by
    induction q using Quotient.inductionOn with
    | h z => rw [applyV4_apply, applyV4_apply, applyV4_apply]; exact Quotient.sound ⟨g, h z⟩
  have h12 : ∀ z, halfTurn (-1) 0 • applyV4Planar (v4Mul 1 2) z =
      applyV4Planar 1 (applyV4Planar 2 z) := fun z ↦ by
    apply vec2_ext <;> simp [halfTurn_smul, applyV4Planar_one, applyV4Planar_two,
      applyV4Planar_three, symRot180BC_apply, symRot180M_apply, symRot180AB_apply, v4Mul]; ring
  have h13 : ∀ z, halfTurn 0 0 • applyV4Planar (v4Mul 1 3) z =
      applyV4Planar 1 (applyV4Planar 3 z) := fun z ↦ by
    apply vec2_ext <;> simp [halfTurn_smul, applyV4Planar_one, applyV4Planar_two,
      applyV4Planar_three, symRot180BC_apply, symRot180M_apply, symRot180AB_apply, v4Mul]; ring
  have h21 : ∀ z, halfTurn (-1) 1 • applyV4Planar (v4Mul 2 1) z =
      applyV4Planar 2 (applyV4Planar 1 z) := fun z ↦ by
    apply vec2_ext <;> simp [halfTurn_smul, applyV4Planar_one, applyV4Planar_two,
      applyV4Planar_three, symRot180BC_apply, symRot180M_apply, symRot180AB_apply, v4Mul] <;> ring
  have h23 : ∀ z, halfTurn 0 0 • applyV4Planar (v4Mul 2 3) z =
      applyV4Planar 2 (applyV4Planar 3 z) := fun z ↦ by
    apply vec2_ext <;> simp [halfTurn_smul, applyV4Planar_one, applyV4Planar_two,
      applyV4Planar_three, symRot180BC_apply, symRot180M_apply, symRot180AB_apply, v4Mul]; ring
  have h31 : ∀ z, halfTurn (-1) 1 • applyV4Planar (v4Mul 3 1) z =
      applyV4Planar 3 (applyV4Planar 1 z) := fun z ↦ by
    apply vec2_ext <;> simp [halfTurn_smul, applyV4Planar_one, applyV4Planar_two,
      applyV4Planar_three, symRot180BC_apply, symRot180M_apply, symRot180AB_apply, v4Mul] <;> ring
  have h32 : ∀ z, halfTurn (-1) 0 • applyV4Planar (v4Mul 3 2) z =
      applyV4Planar 3 (applyV4Planar 2 z) := fun z ↦ by
    apply vec2_ext <;> simp [halfTurn_smul, applyV4Planar_one, applyV4Planar_two,
      applyV4Planar_three, symRot180BC_apply, symRot180M_apply, symRot180AB_apply, v4Mul]; ring
  revert u v
  refine forall_fin_four (fun _ ↦ by rw [applyV4_zero]; rfl) ?_ ?_ ?_
  · exact forall_fin_four (by rw [applyV4_zero]; rfl)
      (by rw [applyV4_self]; dsimp [v4Mul]; rw [applyV4_zero])
      (hpair 1 2 _ h12) (hpair 1 3 _ h13)
  · exact forall_fin_four (by rw [applyV4_zero]; rfl) (hpair 2 1 _ h21)
      (by rw [applyV4_self]; dsimp [v4Mul]; rw [applyV4_zero]) (hpair 2 3 _ h23)
  · exact forall_fin_four (by rw [applyV4_zero]; rfl) (hpair 3 1 _ h31) (hpair 3 2 _ h32)
      (by rw [applyV4_self]; dsimp [v4Mul]; rw [applyV4_zero])

theorem applyC3_zero (q : TetraOrbifold) : applyC3 0 q = q := by
  induction q using Quotient.inductionOn with
  | h z => rw [applyC3_apply, applyC3Planar_zero, iso_refl_apply]

private theorem applyC3_two (q : TetraOrbifold) : applyC3 2 q = applyC3 1 (applyC3 1 q) := by
  induction q using Quotient.inductionOn with
  | h z =>
    rw [applyC3_apply, applyC3Planar_two, IsometryEquiv.trans_apply,
      ← applyC3Planar_one, ← applyC3_apply 1, ← applyC3_apply 1]

theorem applyA4_zero (q : TetraOrbifold) : applyA4 ⟨0, 0⟩ q = q := by
  rw [applyA4_def, IsometryEquiv.trans_apply, applyC3_zero, applyV4_zero]

/-- Action of `applyC3` on vertex indices `Fin 4`. -/
@[expose] def c3V4Vert : Fin 3 → Fin 4 → Fin 4
  | 0, v => v | 1, 0 => 3 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 3 | 2, 3 => 0

theorem applyC3_applyV4_ptA (c : Fin 3) (v : Fin 4) :
    applyC3 c (applyV4 v ⟦ptA⟧) = applyV4 (c3V4Vert c v) ⟦ptA⟧ := by
  have h1 : ∀ u : Fin 4, applyC3 1 (applyV4 u ⟦ptA⟧) = applyV4 (c3V4Vert 1 u) ⟦ptA⟧ := by
    refine forall_fin_four ?_ ?_ ?_ ?_
    · rw [applyV4_zero, applyC3_apply, applyC3Planar_one, symRot120C_ptA]
      dsimp only [c3V4Vert]; rw [applyV4_apply, applyV4Planar_three, symRot180AB_ptA]
    · rw [applyV4_apply, applyV4Planar_one, symRot180BC_ptA]
      dsimp only [c3V4Vert]; rw [applyV4_apply, applyV4Planar_one, symRot180BC_ptA,
        applyC3_apply, applyC3Planar_one, ← orbRot120C_apply]
      exact orbRot120C_ptD
    · rw [applyV4_apply, applyV4Planar_two, symRot180M_ptA, applyC3_apply, applyC3Planar_one,
        symRot120C_ptC]; dsimp only [c3V4Vert]; rw [applyV4_zero]
    · rw [applyV4_apply, applyV4Planar_three, symRot180AB_ptA, applyC3_apply, applyC3Planar_one,
        symRot120C_ptB]; dsimp only [c3V4Vert]
      rw [applyV4_apply, applyV4Planar_two, symRot180M_ptA]
  revert c; refine forall_fin_three (by rw [applyC3_zero]; rfl) (h1 v) ?_
  calc applyC3 2 (applyV4 v ⟦ptA⟧) = applyC3 1 (applyC3 1 (applyV4 v ⟦ptA⟧)) := applyC3_two _
    _ = applyV4 (c3V4Vert 1 (c3V4Vert 1 v)) ⟦ptA⟧ := by rw [h1 v, h1]
    _ = applyV4 (c3V4Vert 2 v) ⟦ptA⟧ := by rw [show c3V4Vert 1 (c3V4Vert 1 v) = c3V4Vert 2 v by
        fin_cases v <;> rfl]

theorem applyC3_applyV4_ptCentroidBCD (c : Fin 3) (v : Fin 4) :
    applyC3 c (applyV4 v ⟦ptCentroidBCD⟧) = applyV4 (c3V4Vert c v) ⟦ptCentroidBCD⟧ := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  have h1 : ∀ u : Fin 4, applyC3 1 (applyV4 u ⟦ptCentroidBCD⟧) =
      applyV4 (c3V4Vert 1 u) ⟦ptCentroidBCD⟧ := by
    refine forall_fin_four ?_ ?_ ?_ ?_
    · rw [applyV4_zero, applyC3_apply, applyC3Planar_one]
      dsimp only [c3V4Vert]; rw [applyV4_apply, applyV4Planar_three]
      exact Quotient.sound ⟨halfTurn (-1) 1, by
        apply vec2_ext <;> simp only [halfTurn_smul, PiLp.sub_apply, PiLp.add_apply,
          symRot180AB_apply, symRot120C_apply, ptCentroidBCD_def, vec2_zero, vec2_one,
          tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one] <;> ring_nf
        simp only [hsq]; ring⟩
    · rw [applyV4_apply, applyV4Planar_one, applyC3_apply, applyC3Planar_one]
      dsimp only [c3V4Vert]; rw [applyV4_apply, applyV4Planar_one]
      exact Quotient.sound ⟨1, by
        apply vec2_ext <;> simp only [one_smul, symRot180BC_apply, symRot120C_apply,
          ptCentroidBCD_def, vec2_zero, vec2_one] <;> ring_nf
        simp only [hsq]; ring⟩
    · rw [applyV4_apply, applyV4Planar_two, applyC3_apply, applyC3Planar_one]
      dsimp only [c3V4Vert]; rw [applyV4_zero]
      exact Quotient.sound ⟨halfTurn (-1) 0, by
        apply vec2_ext <;> simp only [halfTurn_smul, PiLp.sub_apply, PiLp.add_apply,
          symRot180M_apply, symRot120C_apply, ptCentroidBCD_def, vec2_zero, vec2_one,
          tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one] <;> ring_nf
        simp only [hsq]; ring⟩
    · rw [applyV4_apply, applyV4Planar_three, applyC3_apply, applyC3Planar_one]
      dsimp only [c3V4Vert]; rw [applyV4_apply, applyV4Planar_two]
      exact Quotient.sound ⟨trans 0 (-1), by
        apply vec2_ext <;> simp only [trans_smul, PiLp.add_apply, symRot180M_apply,
          symRot180AB_apply, symRot120C_apply, ptCentroidBCD_def, vec2_zero, vec2_one,
          tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one] <;> ring_nf
        simp only [hsq]; ring⟩
  revert c; refine forall_fin_three (by rw [applyC3_zero]; rfl) (h1 v) ?_
  calc applyC3 2 (applyV4 v ⟦ptCentroidBCD⟧) =
        applyC3 1 (applyC3 1 (applyV4 v ⟦ptCentroidBCD⟧)) := applyC3_two _
    _ = applyV4 (c3V4Vert 1 (c3V4Vert 1 v)) ⟦ptCentroidBCD⟧ := by rw [h1 v, h1]
    _ = applyV4 (c3V4Vert 2 v) ⟦ptCentroidBCD⟧ := by rw [show c3V4Vert 1 (c3V4Vert 1 v) =
        c3V4Vert 2 v by fin_cases v <;> rfl]

theorem applyA4_applyV4_ptA (a : TetraA4) (v : Fin 4) :
    applyA4 a (applyV4 v ⟦ptA⟧) = applyV4 (v4Mul a.v4 (c3V4Vert a.c3 v)) ⟦ptA⟧ := by
  rw [applyA4_def, IsometryEquiv.trans_apply, applyC3_applyV4_ptA, applyV4_applyV4]

theorem applyA4_applyV4_ptCentroidBCD (a : TetraA4) (v : Fin 4) :
    applyA4 a (applyV4 v ⟦ptCentroidBCD⟧) =
      applyV4 (v4Mul a.v4 (c3V4Vert a.c3 v)) ⟦ptCentroidBCD⟧ := by
  rw [applyA4_def, IsometryEquiv.trans_apply, applyC3_applyV4_ptCentroidBCD, applyV4_applyV4]

private def c3Conj : Fin 3 → Fin 4 → Fin 4
  | 0, v => v | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 1
  | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 1 | 2, 3 => 2

private theorem applyC3_applyV4 (c : Fin 3) (v : Fin 4) (q : TetraOrbifold) :
    applyC3 c (applyV4 v q) = applyV4 (c3Conj c v) (applyC3 c q) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  have h1 : ∀ (u : Fin 4) (x : TetraOrbifold),
      applyC3 1 (applyV4 u x) = applyV4 (c3Conj 1 u) (applyC3 1 x) := fun u x ↦ by
    induction x using Quotient.inductionOn with
    | h z =>
      revert u; refine forall_fin_four ?_ ?_ ?_ ?_
      · dsimp only [c3Conj]; rw [applyV4_zero, applyV4_zero]
      · simp only [applyC3_apply, applyC3Planar_one, applyV4_apply, applyV4Planar_one,
          applyV4Planar_two, c3Conj]
        congr 1; apply vec2_ext <;>
          simp only [symRot120C_apply, symRot180BC_apply, symRot180M_apply, vec2_zero, vec2_one] <;>
          ring
      · simp only [applyC3_apply, applyC3Planar_one, applyV4_apply, applyV4Planar_two,
          applyV4Planar_three, c3Conj]
        congr 1; apply vec2_ext <;> simp only [symRot120C_apply, symRot180M_apply,
          symRot180AB_apply, vec2_zero, vec2_one] <;> ring_nf
        simp only [hsq]; ring
      · simp only [applyC3_apply, applyC3Planar_one, applyV4_apply, applyV4Planar_three,
          applyV4Planar_one, c3Conj]
        congr 1; apply vec2_ext <;> simp only [symRot120C_apply, symRot180AB_apply,
          symRot180BC_apply, vec2_zero, vec2_one] <;> ring_nf
        simp only [hsq]; ring
  revert c; refine forall_fin_three (by rw [applyC3_zero, applyC3_zero]; rfl) (h1 v q) ?_
  calc applyC3 2 (applyV4 v q) = applyC3 1 (applyC3 1 (applyV4 v q)) := applyC3_two _
    _ = applyV4 (c3Conj 1 (c3Conj 1 v)) (applyC3 1 (applyC3 1 q)) := by rw [h1 v, h1]
    _ = applyV4 (c3Conj 2 v) (applyC3 2 q) := by
      rw [← applyC3_two, show c3Conj 1 (c3Conj 1 v) = c3Conj 2 v by fin_cases v <;> rfl]

/-- Group inverse in `TetraA4` matching `(applyA4 a).symm`. -/
def a4Inv (a : TetraA4) : TetraA4 := ⟨-a.c3, c3Conj (-a.c3) a.v4⟩

theorem applyA4_a4Inv (a : TetraA4) (q : TetraOrbifold) :
    applyA4 (a4Inv a) (applyA4 a q) = q := by
  have hv2 : ∀ u : Fin 4, v4Mul u u = 0 := by decide
  rw [applyA4_def, applyA4_def, a4Inv, IsometryEquiv.trans_apply, IsometryEquiv.trans_apply,
    ← applyC3_applyV4 (-a.c3), applyV4_applyV4, hv2, applyV4_zero, applyC3_neg_apply]

theorem applyA4_symm (a : TetraA4) : (applyA4 a).symm = applyA4 (a4Inv a) := by
  ext q
  calc (applyA4 a).symm q = applyA4 (a4Inv a) (applyA4 a ((applyA4 a).symm q)) :=
        (applyA4_a4Inv a _).symm
    _ = applyA4 (a4Inv a) q := by rw [(applyA4 a).apply_symm_apply]

theorem applyA4_prod_mem_E4'_iff (a : TetraA4) (q : TetraOrbifold × TetraOrbifold) :
    applyA4_prod a q ∈ E4' ↔ q ∈ E4' := by
  have fwd : ∀ (b : TetraA4) {p : TetraOrbifold × TetraOrbifold},
      p ∈ E4' → applyA4_prod b p ∈ E4' := by
    rintro b p (⟨v, -, rfl⟩ | ⟨v, -, rfl⟩)
    · left; exact ⟨v4Mul b.v4 (c3V4Vert b.c3 v), Set.mem_univ _, by
        simp only [applyA4_prod_apply, applyA4_applyV4_ptA, applyA4_applyV4_ptCentroidBCD]⟩
    · right; exact ⟨v4Mul b.v4 (c3V4Vert b.c3 v), Set.mem_univ _, by
        simp only [applyA4_prod_apply, applyA4_applyV4_ptA, applyA4_applyV4_ptCentroidBCD]⟩
  refine ⟨fun h ↦ ?_, fwd a⟩
  have heq : q = applyA4_prod (a4Inv a) (applyA4_prod a q) :=
    Prod.ext (applyA4_a4Inv a q.1).symm (applyA4_a4Inv a q.2).symm
  rw [heq]; exact fwd (a4Inv a) h

theorem applyA4_ptA_ptD_injective {a₁ a₂ : TetraA4}
    (hA : applyA4 a₁ ⟦ptA⟧ = applyA4 a₂ ⟦ptA⟧) (hD : applyA4 a₁ ⟦ptD⟧ = applyA4 a₂ ⟦ptD⟧) :
    a₁ = a₂ := by
  have hA_eq : (⟦ptA⟧ : TetraOrbifold) = applyV4 0 ⟦ptA⟧ := (applyV4_zero ⟦ptA⟧).symm
  have hD_eq : (⟦ptD⟧ : TetraOrbifold) = applyV4 1 ⟦ptA⟧ := by
    rw [applyV4_apply, applyV4Planar_one, symRot180BC_ptA]
  rw [hA_eq, applyA4_applyV4_ptA, applyA4_applyV4_ptA] at hA
  rw [hD_eq, applyA4_applyV4_ptA, applyA4_applyV4_ptA] at hD
  have h1 := applyV4_ptA_injective hA; have h2 := applyV4_ptA_injective hD
  have hfin : ∀ (c₁ c₂ : Fin 3) (v₁ v₂ : Fin 4),
      v4Mul v₁ (c3V4Vert c₁ 0) = v4Mul v₂ (c3V4Vert c₂ 0) →
      v4Mul v₁ (c3V4Vert c₁ 1) = v4Mul v₂ (c3V4Vert c₂ 1) → c₁ = c₂ ∧ v₁ = v₂ := by decide
  rcases a₁ with ⟨c₁, v₁⟩; rcases a₂ with ⟨c₂, v₂⟩
  obtain ⟨rfl, rfl⟩ := hfin c₁ c₂ v₁ v₂ h1 h2; rfl

/-! ### Piece $E'_5$: The Six Edge Stars and Vertex Fibers Outside Opposite $Y$-Trees -/

/-- Base planar source ray along `AB` / `MC` for the fundamental edge star of $E'_5$. -/
noncomputable def e5P0 (b₂ : Bool) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if b₂ then vec2 ((1 - t) / 2) ((3 - t) / 6 * Real.sqrt 3)
  else vec2 ((1 - t) / 2) ((1 + t) / 2 * Real.sqrt 3)

/-- Base planar target ray along `ND` / `CD` for the fundamental edge star of $E'_5$. -/
noncomputable def e5Q0 (b₂ : Bool) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if b₂ then vec2 (-(1 - t) / 2) (Real.sqrt 3 * (-(t + 1) / 2))
  else vec2 (-(1 - t) / 2) (Real.sqrt 3 * ((t - 3) / 6))

/-- Four-branch planar source point of the fundamental edge star on `(AB, CD)`. -/
noncomputable def e5P (b₁ b₂ : Bool) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if b₁ then symRot180M (e5P0 b₂ t) else e5P0 b₂ t

/-- Four-branch planar target point of the fundamental edge star on `(AB, CD)`. -/
noncomputable def e5Q (b₁ b₂ : Bool) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if b₁ then trans 0 (-1) • symRot180M (e5Q0 b₂ t) else e5Q0 b₂ t

/-- Endpoint evaluation map of the fundamental edge star of $E'_5$. -/
noncomputable def e5Eval (p : I × Bool × Bool) : TetraOrbifold × TetraOrbifold :=
  (⟦e5P p.2.1 p.2.2 p.1⟧, ⟦e5Q p.2.1 p.2.2 p.1⟧)

/-- Minimal geodesic path on the fundamental edge star of $E'_5$. -/
noncomputable def e5Path (p : I × Bool × Bool) : C(I, TetraOrbifold) :=
  lineMapPath (e5P p.2.1 p.2.2 p.1) (e5Q p.2.1 p.2.2 p.1)

/-- Closed fundamental edge star `Set.range e5Eval` associated to `(AB, CD)`. -/
noncomputable def ClosedE5Star0 : Set (TetraOrbifold × TetraOrbifold) := Set.range e5Eval

/-- Six `TetraA4` coset representatives indexing the six opposite-edge stars of $E'_5$. -/
@[expose] def edgeCoset : Fin 6 → TetraA4 := ![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 2⟩]

/-- Union of the six closed edge stars in `TetraOrbifold × TetraOrbifold`. -/
noncomputable def ClosedE5Star : Set (TetraOrbifold × TetraOrbifold) :=
  ⋃ i : Fin 6, applyA4_prod (edgeCoset i) '' ClosedE5Star0

/-- Six edge stars punctured at the vertex-centroid set `E4'`. -/
noncomputable def E5Star : Set (TetraOrbifold × TetraOrbifold) := ClosedE5Star \ E4'

/-- Opposite-face `Y`-tree `Y_A` formed by segments from `ptCentroidBCD` to `B, C, D`. -/
noncomputable def oppYTreeA : Set TetraOrbifold :=
  ((fun t : I ↦ (⟦AffineMap.lineMap ptCentroidBCD ptB (t : ℝ)⟧ : TetraOrbifold)) '' Set.univ) ∪
    ((fun t : I ↦ (⟦AffineMap.lineMap ptCentroidBCD ptC (t : ℝ)⟧ : TetraOrbifold)) '' Set.univ) ∪
    ((fun t : I ↦ (⟦AffineMap.lineMap ptCentroidBCD ptD (t : ℝ)⟧ : TetraOrbifold)) '' Set.univ)

/-- Opposite-face `Y`-tree associated to vertex `v : Fin 4`. -/
noncomputable def oppYTree (v : Fin 4) : Set TetraOrbifold := applyV4 v '' oppYTreeA

/-- Piece $E'_5$: punctured edge stars together with vertex fibers outside opposite `Y`-trees. -/
noncomputable def E5' : Set (TetraOrbifold × TetraOrbifold) :=
  E5Star ∪ ⋃ v : Fin 4, ({applyV4 v ⟦ptA⟧} ×ˢ (Set.univ \ oppYTree v))

/-- Definitional unfolding of `e5P0`. -/
theorem e5P0_def (b₂ : Bool) (t : ℝ) : e5P0 b₂ t = if b₂ then
    vec2 ((1 - t) / 2) ((3 - t) / 6 * Real.sqrt 3)
    else vec2 ((1 - t) / 2) ((1 + t) / 2 * Real.sqrt 3) := by rw [e5P0]
/-- Definitional unfolding of `e5Q0`. -/
theorem e5Q0_def (b₂ : Bool) (t : ℝ) : e5Q0 b₂ t = if b₂ then
    vec2 (-(1 - t) / 2) (Real.sqrt 3 * (-(t + 1) / 2))
    else vec2 (-(1 - t) / 2) (Real.sqrt 3 * ((t - 3) / 6)) := by rw [e5Q0]
/-- Definitional unfolding of `e5P`. -/
theorem e5P_def (b₁ b₂ : Bool) (t : ℝ) :
    e5P b₁ b₂ t = if b₁ then symRot180M (e5P0 b₂ t) else e5P0 b₂ t := by rw [e5P]
/-- Definitional unfolding of `e5Q`. -/
theorem e5Q_def (b₁ b₂ : Bool) (t : ℝ) :
    e5Q b₁ b₂ t = if b₁ then trans 0 (-1) • symRot180M (e5Q0 b₂ t) else e5Q0 b₂ t := by rw [e5Q]
/-- Definitional unfolding of `e5Eval`. -/
theorem e5Eval_def (p : I × Bool × Bool) :
    e5Eval p = (⟦e5P p.2.1 p.2.2 p.1⟧, ⟦e5Q p.2.1 p.2.2 p.1⟧) := by rw [e5Eval]
/-- Definitional unfolding of `e5Path`. -/
theorem e5Path_def (p : I × Bool × Bool) :
    e5Path p = lineMapPath (e5P p.2.1 p.2.2 p.1) (e5Q p.2.1 p.2.2 p.1) := by rw [e5Path]
/-- Definitional unfolding of `ClosedE5Star0`. -/
theorem ClosedE5Star0_def : ClosedE5Star0 = Set.range e5Eval := by rw [ClosedE5Star0]
/-- Definitional unfolding of `ClosedE5Star`. -/
theorem ClosedE5Star_def :
    ClosedE5Star = ⋃ i : Fin 6, applyA4_prod (edgeCoset i) '' ClosedE5Star0 := by rw [ClosedE5Star]
/-- Definitional unfolding of `E5Star`. -/
theorem E5Star_def : E5Star = ClosedE5Star \ E4' := by rw [E5Star]
/-- Definitional unfolding of `oppYTreeA`. -/
theorem oppYTreeA_def : oppYTreeA =
    ((fun t : I ↦ (⟦AffineMap.lineMap ptCentroidBCD ptB (t : ℝ)⟧ : TetraOrbifold)) '' Set.univ) ∪
    ((fun t : I ↦ (⟦AffineMap.lineMap ptCentroidBCD ptC (t : ℝ)⟧ : TetraOrbifold)) '' Set.univ) ∪
    ((fun t : I ↦ (⟦AffineMap.lineMap ptCentroidBCD ptD (t : ℝ)⟧ : TetraOrbifold)) ''
      Set.univ) := by rw [oppYTreeA]
/-- Definitional unfolding of `oppYTree`. -/
theorem oppYTree_def (v : Fin 4) : oppYTree v = applyV4 v '' oppYTreeA := by rw [oppYTree]
/-- Definitional unfolding of `E5'`. -/
theorem E5'_def :
    E5' = E5Star ∪ ⋃ v : Fin 4, ({applyV4 v ⟦ptA⟧} ×ˢ (Set.univ \ oppYTree v)) := by rw [E5']

private theorem continuous_prod_bool_bool {X : Type*} [TopologicalSpace X]
    {f : I × Bool × Bool → X} (hf : ∀ b₁ b₂ : Bool, Continuous fun t : I ↦ f (t, b₁, b₂)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, b₁, b₂⟩
  have hmem : (Set.univ : Set I) ×ˢ ({(b₁, b₂)} : Set (Bool × Bool)) ∈ 𝓝 (t₀, (b₁, b₂)) :=
    (isOpen_univ.prod (isOpen_discrete _)).mem_nhds ⟨trivial, rfl⟩
  exact ((hf b₁ b₂).comp continuous_fst).continuousAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem hmem fun ⟨t, c₁, c₂⟩ ⟨_, hc⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hc; rfl)

private theorem continuous_e5P_coord (b₁ b₂ : Bool) : Continuous fun t : ℝ ↦ e5P b₁ b₂ t := by
  cases b₁ <;> cases b₂ <;>
    simp only [e5P, e5P0, symRot180M_apply, vec2_def, Bool.false_eq_true, ↓reduceIte] <;>
    fun_prop

private theorem continuous_e5Q_coord (b₁ b₂ : Bool) : Continuous fun t : ℝ ↦ e5Q b₁ b₂ t := by
  cases b₁ <;> cases b₂ <;>
    simp only [e5Q, e5Q0, trans_smul, symRot180M_apply, vec2_def, Bool.false_eq_true,
      ↓reduceIte] <;>
    fun_prop

theorem continuous_e5Eval : Continuous e5Eval := by
  refine continuous_prod_bool_bool fun b₁ b₂ ↦ ?_
  exact (continuous_quotient_mk'.comp ((continuous_e5P_coord b₁ b₂).comp
    continuous_subtype_val)).prodMk
    (continuous_quotient_mk'.comp ((continuous_e5Q_coord b₁ b₂).comp continuous_subtype_val))

theorem isClosed_ClosedE5Star0 : IsClosed ClosedE5Star0 := by
  rw [ClosedE5Star0_def, ← Set.image_univ]
  exact (isCompact_univ.image continuous_e5Eval).isClosed

theorem isClosed_ClosedE5Star : IsClosed ClosedE5Star :=
  isClosed_iUnion_of_finite fun i ↦ (applyA4_prod (edgeCoset i)).isClosed_image.mpr
    isClosed_ClosedE5Star0

theorem isClosed_oppYTreeA : IsClosed oppYTreeA := by
  have hc : ∀ w : EuclideanSpace ℝ (Fin 2),
      IsClosed ((fun t : I ↦ (⟦AffineMap.lineMap ptCentroidBCD w (t : ℝ)⟧ : TetraOrbifold)) ''
        Set.univ) := fun w ↦ (isCompact_univ.image (continuous_quotient_mk'.comp (by
      simp only [AffineMap.lineMap_apply_module]; fun_prop))).isClosed
  exact ((hc ptB).union (hc ptC)).union (hc ptD)

theorem isClosed_oppYTree (v : Fin 4) : IsClosed (oppYTree v) :=
  (applyV4 v).toHomeomorph.isClosed_image.mpr isClosed_oppYTreeA

theorem e5Eval_one (b₁ b₂ : Bool) :
    e5Eval (1, b₁, b₂) = match b₁, b₂ with
      | false, false => applyV4_prod 0 (⟦ptA⟧, ⟦ptCentroidBCD⟧)
      | false, true => applyV4_prod 1 (⟦ptCentroidBCD⟧, ⟦ptA⟧)
      | true, false => applyV4_prod 2 (⟦ptA⟧, ⟦ptCentroidBCD⟧)
      | true, true => applyV4_prod 3 (⟦ptCentroidBCD⟧, ⟦ptA⟧) := by
  have mkCongr : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x = y → (⟦x⟧ : TetraOrbifold) = ⟦y⟧ :=
    fun h ↦ congrArg (fun z ↦ (⟦z⟧ : TetraOrbifold)) h
  cases b₁ <;> cases b₂ <;>
    simp only [e5Eval, e5P, e5Q, e5P0, e5Q0, Bool.false_eq_true, ↓reduceIte,
      show ((1 : I) : ℝ) = 1 from rfl, applyV4_prod_apply, applyV4_apply, applyV4Planar_zero,
      applyV4Planar_one, applyV4Planar_two, applyV4Planar_three, iso_refl_apply]
  · refine Prod.ext (mkCongr ?_) (mkCongr ?_)
    · apply vec2_ext <;> simp [ptA_def]
    · apply vec2_ext <;> simp [ptCentroidBCD_def]; ring
  · refine Prod.ext (mkCongr ?_) (mkCongr ?_)
    · apply vec2_ext <;> simp [symRot180BC_apply, ptCentroidBCD_def]; ring
    · apply vec2_ext <;> simp [symRot180BC_apply, ptA_def]
  · refine Prod.ext (mkCongr ?_) (Quotient.sound ?_)
    · apply vec2_ext <;> simp [symRot180M_apply, ptA_def]
    · exact ⟨trans 0 (-1), by
        apply vec2_ext <;>
          simp only [trans_smul, symRot180M_apply, ptCentroidBCD_def, PiLp.add_apply, vec2_zero,
            vec2_one, tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one] <;>
          ring⟩
  · refine Prod.ext (Quotient.sound ?_) (mkCongr ?_)
    · exact ⟨halfTurn (-1) 1, by
        apply vec2_ext <;>
          simp only [halfTurn_smul, symRot180AB_apply, symRot180M_apply, ptCentroidBCD_def,
            PiLp.sub_apply, PiLp.add_apply, vec2_zero, vec2_one, tetraLatticeVec_apply_zero,
            tetraLatticeVec_apply_one] <;>
          ring⟩
    · apply vec2_ext <;>
        simp only [trans_smul, symRot180M_apply, symRot180AB_apply, ptA_def, PiLp.add_apply,
          vec2_zero, vec2_one, tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one] <;>
        ring

theorem e5P_notMem_vertexLattice {b₁ b₂ : Bool} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    e5P b₁ b₂ t ∉ vertexLattice ∧ e5Q b₁ b₂ t ∉ vertexLattice := by
  have nint : ∀ z : EuclideanSpace ℝ (Fin 2), (0 < z 0 ∧ z 0 < 1 ∨ -1 < z 0 ∧ z 0 < 0) →
      z ∉ vertexLattice := fun z hz hv ↦ by
    rcases (mem_vertexLattice_iff _).mp hv with ⟨m, n, rfl⟩
    simp only [vec2_zero] at hz
    have : (0 : ℤ) < 2 * m + n - 1 ∧ 2 * m + n - 1 < 1 ∨
        (-1 : ℤ) < 2 * m + n - 1 ∧ 2 * m + n - 1 < 0 := by
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      · right; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    omega
  cases b₁ <;> cases b₂ <;> constructor <;> apply nint <;>
    simp only [e5P, e5Q, e5P0, e5Q0, symRot180M_apply, trans_smul, PiLp.add_apply,
      tetraLatticeVec_apply_zero, vec2_zero, Bool.false_eq_true, ↓reduceIte] <;>
    first | (left; constructor <;> linarith) | (right; constructor <;> linarith)

theorem e5Eval_mem_E4'_iff (p : I × Bool × Bool) : e5Eval p ∈ E4' ↔ (p.1 : ℝ) = 1 := by
  constructor
  · intro hp; by_contra hne
    have ht1 : (p.1 : ℝ) < 1 := lt_of_le_of_ne p.1.2.2 hne
    have hPQ := e5P_notMem_vertexLattice (b₁ := p.2.1) (b₂ := p.2.2) p.1.2.1 ht1
    rcases hp with ⟨v, -, hv⟩ | ⟨v, -, hv⟩
    · have hmem : (e5Eval p).1 ∈ Vset := by
        rw [← hv]; exact (applyV4_mem_Vset_iff v _).mpr
          (by rw [mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff]; exact ptA_mem_vertexLattice)
      exact hPQ.1 (by
        simpa only [e5Eval, mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff] using hmem)
    · have hmem : (e5Eval p).2 ∈ Vset := by
        rw [← hv]; exact (applyV4_mem_Vset_iff v _).mpr
          (by rw [mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff]; exact ptA_mem_vertexLattice)
      exact hPQ.2 (by
        simpa only [e5Eval, mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff] using hmem)
  · intro h1; obtain ⟨t, b₁, b₂⟩ := p
    have ht : t = 1 := Subtype.ext h1; subst ht; rw [e5Eval_one]
    cases b₁ <;> cases b₂
    · left; exact ⟨0, Set.mem_univ _, rfl⟩
    · right; exact ⟨1, Set.mem_univ _, rfl⟩
    · left; exact ⟨2, Set.mem_univ _, rfl⟩
    · right; exact ⟨3, Set.mem_univ _, rfl⟩

theorem ClosedE5Star_inter_Vset_subset_E4' :
    ClosedE5Star ∩ (Vset ×ˢ Set.univ) ⊆ E4' := by
  rintro q ⟨hqS, hqV, -⟩
  rw [ClosedE5Star_def, mem_iUnion] at hqS
  obtain ⟨i, x, hx, rfl⟩ := hqS
  rw [ClosedE5Star0_def, Set.mem_range] at hx
  obtain ⟨p, rfl⟩ := hx
  rw [applyA4_prod_apply, applyA4_mem_Vset_iff] at hqV
  have h1 : (p.1 : ℝ) = 1 := by
    by_contra hne
    have ht1 : (p.1 : ℝ) < 1 := lt_of_le_of_ne p.1.2.2 hne
    exact (e5P_notMem_vertexLattice p.1.2.1 ht1).1
      (by simpa only [e5Eval, mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff] using hqV)
  rw [applyA4_prod_mem_E4'_iff]
  exact (e5Eval_mem_E4'_iff p).mpr h1

theorem ptCentroidBCD_mem_oppYTreeA : (⟦ptCentroidBCD⟧ : TetraOrbifold) ∈ oppYTreeA :=
  Or.inl (Or.inl ⟨0, Set.mem_univ _, by simp⟩)

theorem vertex_fiber_disjoint_E4' (v : Fin 4) :
    Disjoint ({applyV4 v ⟦ptA⟧} ×ˢ (Set.univ \ oppYTree v)) E4' := by
  refine Set.disjoint_left.mpr fun q ⟨hq1, hq2⟩ hqE4 ↦ ?_
  rw [Set.mem_singleton_iff] at hq1
  rcases hqE4 with ⟨u, -, hu⟩ | ⟨u, -, hu⟩
  · have huv : u = v := applyV4_ptA_injective ((congrArg Prod.fst hu).trans hq1)
    subst huv; apply hq2.2
    rw [← (congrArg Prod.snd hu)]
    exact ⟨⟦ptCentroidBCD⟧, ptCentroidBCD_mem_oppYTreeA, rfl⟩
  · have hfst : applyV4 u ⟦ptCentroidBCD⟧ = applyV4 v ⟦ptA⟧ := (congrArg Prod.fst hu).trans hq1
    have hV : applyV4 u ⟦ptCentroidBCD⟧ ∈ Vset := by
      rw [hfst, applyV4_mem_Vset_iff, mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff]
      exact ptA_mem_vertexLattice
    rw [applyV4_mem_Vset_iff, mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff] at hV
    exact ptCentroidBCD_notMem_vertexLattice hV

theorem E5'_eq_sdiff :
    E5' = (ClosedE5Star ∪ ⋃ v : Fin 4, {applyV4 v ⟦ptA⟧} ×ˢ Set.univ) \
      (E4' ∪ ⋃ v : Fin 4, {applyV4 v ⟦ptA⟧} ×ˢ oppYTree v) := by
  ext q; constructor
  · rintro (hq | hq)
    · refine ⟨Or.inl hq.1, ?_⟩
      rintro (h4 | hT)
      · exact hq.2 h4
      · rw [mem_iUnion] at hT; obtain ⟨v, hv1, -⟩ := hT
        have hV : q.1 ∈ Vset := by
          rw [Set.mem_singleton_iff.mp hv1, applyV4_mem_Vset_iff, mem_Vset_iff,
            mk_mem_tetraOrbifoldVertices_iff]
          exact ptA_mem_vertexLattice
        exact hq.2 (ClosedE5Star_inter_Vset_subset_E4' ⟨hq.1, hV, trivial⟩)
    · rw [mem_iUnion] at hq; obtain ⟨v, hv1, -, hv2⟩ := hq
      refine ⟨Or.inr (mem_iUnion.mpr ⟨v, hv1, trivial⟩), ?_⟩
      rintro (h4 | hT)
      · exact Set.disjoint_left.mp (vertex_fiber_disjoint_E4' v) ⟨hv1, trivial, hv2⟩ h4
      · rw [mem_iUnion] at hT; obtain ⟨u, hu1, hu2⟩ := hT
        have huv : u = v := applyV4_ptA_injective
          ((Set.mem_singleton_iff.mp hu1).symm.trans (Set.mem_singleton_iff.mp hv1))
        subst huv; exact hv2 hu2
  · rintro ⟨hK, hB⟩
    rcases hK with hS | hV
    · exact Or.inl ⟨hS, fun h4 ↦ hB (Or.inl h4)⟩
    · rw [mem_iUnion] at hV; obtain ⟨v, hv1, -⟩ := hV
      refine Or.inr (mem_iUnion.mpr ⟨v, hv1, trivial, fun hT ↦ ?_⟩)
      exact hB (Or.inr (mem_iUnion.mpr ⟨v, hv1, hT⟩))

theorem locallyCompactSpace_E5' : LocallyCompactSpace E5' := by
  rw [E5'_eq_sdiff]
  have hK : IsClosed (ClosedE5Star ∪ ⋃ v : Fin 4, {applyV4 v ⟦ptA⟧} ×ˢ Set.univ) :=
    isClosed_ClosedE5Star.union (isClosed_iUnion_of_finite fun _ ↦
      isClosed_singleton.prod isClosed_univ)
  have hB : IsClosed (E4' ∪ ⋃ v : Fin 4, {applyV4 v ⟦ptA⟧} ×ˢ oppYTree v) :=
    isClosed_E4'.union (isClosed_iUnion_of_finite fun v ↦
      isClosed_singleton.prod (isClosed_oppYTree v))
  exact (hK.isLocallyClosed.inter hB.isOpen_compl.isLocallyClosed).locallyCompactSpace

/-! ### Piece $E'_3$: Closed $UL$-Segments in the $A_4$-Orbit -/

/-- Compact 3D parameter set `(x, α, y)` for the fundamental $UL$-segment piece of $E'_3$. -/
def ClosedULParam : Set (ℝ × ℝ × ℝ) :=
  { p | |p.1| ≤ 1 / 2 ∧ (1 + |p.1|) / 3 ≤ p.2.1 ∧ p.2.1 ≤ 1 - |p.1| ∧
    1 - p.1 ^ 2 ≤ 3 * p.2.1 * p.2.2 ∧
    |p.1| * (2 - |p.1|) ≤ 3 * (1 - p.2.1) * (1 - p.2.2) ∧ p.2.2 ≤ 1 }

/-- Definitional unfolding of `ClosedULParam`. -/
theorem ClosedULParam_def : ClosedULParam =
    { p : ℝ × ℝ × ℝ | |p.1| ≤ 1 / 2 ∧ (1 + |p.1|) / 3 ≤ p.2.1 ∧ p.2.1 ≤ 1 - |p.1| ∧
      1 - p.1 ^ 2 ≤ 3 * p.2.1 * p.2.2 ∧
      |p.1| * (2 - |p.1|) ≤ 3 * (1 - p.2.1) * (1 - p.2.2) ∧ p.2.2 ≤ 1 } := by
  rw [ClosedULParam]

/-- Evaluation map from `(x, α, y)` to `TetraOrbifold × TetraOrbifold` for $E'_3$. -/
noncomputable def ulEval (p : ℝ × ℝ × ℝ) : TetraOrbifold × TetraOrbifold :=
  (⟦pointP p.1 p.2.1⟧, ⟦vec2 (2 + p.1) (p.2.2 * Real.sqrt 3)⟧)

/-- Definitional unfolding of `ulEval`. -/
theorem ulEval_def (p : ℝ × ℝ × ℝ) :
    ulEval p = (⟦pointP p.1 p.2.1⟧, ⟦vec2 (2 + p.1) (p.2.2 * Real.sqrt 3)⟧) := by rw [ulEval]

/-- Straight-line path from `pointP x α` to `(2 + x, y * √3)` for $E'_3$. -/
noncomputable def ulPath (p : ℝ × ℝ × ℝ) : C(I, TetraOrbifold) :=
  lineMapPath (pointP p.1 p.2.1) (vec2 (2 + p.1) (p.2.2 * Real.sqrt 3))

/-- Definitional unfolding of `ulPath`. -/
theorem ulPath_def (p : ℝ × ℝ × ℝ) :
    ulPath p = lineMapPath (pointP p.1 p.2.1) (vec2 (2 + p.1) (p.2.2 * Real.sqrt 3)) := by
  rw [ulPath]

/-- Fundamental closed piece `ulEval '' ClosedULParam`. -/
noncomputable def ClosedPiece0 : Set (TetraOrbifold × TetraOrbifold) := ulEval '' ClosedULParam

/-- Definitional unfolding of `ClosedPiece0`. -/
theorem ClosedPiece0_def : ClosedPiece0 = ulEval '' ClosedULParam := by rw [ClosedPiece0]

/-- Repaired piece $E'_3$: the $A_4$-orbit of `ClosedPiece0` minus $E'_4 \cup \overline{E'_5}$. -/
noncomputable def E3' : Set (TetraOrbifold × TetraOrbifold) :=
  (⋃ (a : TetraA4), applyA4_prod a '' ClosedPiece0) \ (E4' ∪ ClosedE5Star)

/-- Definitional unfolding of `E3'`. -/
theorem E3'_def :
    E3' = (⋃ (a : TetraA4), applyA4_prod a '' ClosedPiece0) \ (E4' ∪ ClosedE5Star) := by rw [E3']

theorem closedULParam_bounds {p : ℝ × ℝ × ℝ} (hp : p ∈ ClosedULParam) :
    p.1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ p.2.1 ∈ Set.Icc (1 / 3 : ℝ) 1 ∧
      p.2.2 ∈ Set.Icc (1 / 4 : ℝ) 1 := by
  rcases hp with ⟨h1, h2, h3, h4, _, h6⟩
  have h1a := abs_le.mp h1
  have hα_lo : 1 / 3 ≤ p.2.1 := by linarith [abs_nonneg p.1]
  have hα_hi : p.2.1 ≤ 1 := by linarith [abs_nonneg p.1]
  have hx2 : p.1 ^ 2 ≤ 1 / 4 := by nlinarith
  have hy_lo : 1 / 4 ≤ p.2.2 := by
    have hy0 : 0 ≤ p.2.2 := by nlinarith
    nlinarith
  exact ⟨⟨by linarith [h1a.1], by linarith [h1a.2]⟩, ⟨hα_lo, hα_hi⟩, ⟨hy_lo, h6⟩⟩

theorem isCompact_ClosedULParam : IsCompact ClosedULParam := by
  have hbox : IsCompact (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ
      (Set.Icc (1 / 3 : ℝ) 1 ×ˢ Set.Icc (1 / 4 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcl : IsClosed ClosedULParam := by
    rw [show ClosedULParam = { p : ℝ × ℝ × ℝ | |p.1| ≤ 1 / 2 } ∩
        { p : ℝ × ℝ × ℝ | (1 + |p.1|) / 3 ≤ p.2.1 } ∩
        { p : ℝ × ℝ × ℝ | p.2.1 ≤ 1 - |p.1| } ∩
        { p : ℝ × ℝ × ℝ | 1 - p.1 ^ 2 ≤ 3 * p.2.1 * p.2.2 } ∩
        { p : ℝ × ℝ × ℝ | |p.1| * (2 - |p.1|) ≤ 3 * (1 - p.2.1) * (1 - p.2.2) } ∩
        { p : ℝ × ℝ × ℝ | p.2.2 ≤ 1 } from by
      ext p; simp only [ClosedULParam_def, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]]
    exact (((((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter
      (isClosed_le (by fun_prop) continuous_const)
  refine hbox.of_isClosed_subset hcl fun p hp ↦ ?_
  obtain ⟨h1, h2, h3⟩ := closedULParam_bounds hp
  exact ⟨h1, h2, h3⟩

theorem continuous_ulEval : Continuous ulEval := by
  have hp : Continuous (fun p : ℝ × ℝ × ℝ ↦ pointP p.1 p.2.1) := by
    change Continuous (fun p : ℝ × ℝ × ℝ ↦ vec2 p.1 (p.2.1 * Real.sqrt 3))
    simp only [vec2_def]; fun_prop
  have hq : Continuous (fun p : ℝ × ℝ × ℝ ↦ vec2 (2 + p.1) (p.2.2 * Real.sqrt 3)) := by
    simp only [vec2_def]; fun_prop
  exact (continuous_quotient_mk'.comp hp).prodMk (continuous_quotient_mk'.comp hq)

theorem isClosed_ClosedPiece0 : IsClosed ClosedPiece0 :=
  (isCompact_ClosedULParam.image continuous_ulEval).isClosed

theorem isClosed_E3'_union : IsClosed (⋃ (a : TetraA4), applyA4_prod a '' ClosedPiece0) := by
  have : Finite TetraA4 := Finite.of_equiv (Fin 3 × Fin 4)
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun a ↦ (a.c3, a.v4), fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact isClosed_iUnion_of_finite fun a ↦ (applyA4_prod a).isClosed_image.mpr isClosed_ClosedPiece0

theorem locallyCompactSpace_E3' : LocallyCompactSpace E3' :=
  (isClosed_E3'_union.isLocallyClosed.inter
    (isClosed_E4'.union isClosed_ClosedE5Star).isOpen_compl.isLocallyClosed).locallyCompactSpace

end Papers.arxiv_2306_11059
