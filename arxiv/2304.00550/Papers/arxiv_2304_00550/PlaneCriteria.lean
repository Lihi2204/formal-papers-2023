module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil A. Ilyukhin,
   "The Fermat-Torricelli problem in normed spaces", arXiv:2304.00550 (v1),
   https://arxiv.org/abs/2304.00550. Original paper copyright (c) 2023 Daniil A. Ilyukhin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_00550.Faces

import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fermat--Torricelli Uniqueness Criteria in Normed Planes

Refined Fermat--Torricelli non-uniqueness constructions and uniqueness criteria for finite point
sets in a two-dimensional real normed space (`arXiv:2304.00550v1`, Section 3.2):

* **Planar face classification and Fermat cone geometry**: dichotomy of unit-sphere faces into
  point faces and segment faces, ray containment for point-face Fermat cones, and closed
  supporting half-space decomposition with interior origin for segment-face Fermat cones.
* **Non-uniqueness constructions (Propositions 3.5--3.7)**:
  - `Papers.arxiv_2304_00550.exists_isNondegeneratePolygon_of_consistent_segmentFaces` and
    `Papers.arxiv_2304_00550.exists_finset_isNondegeneratePolygon_of_consistent_segmentFaces`,
  - `Papers.arxiv_2304_00550.exists_isNondegenerateSegment_of_consistent_one_pointFace` and
    `Papers.arxiv_2304_00550.exists_finset_isNondegenerateSegment_of_consistent_one_pointFace`,
  - `Papers.arxiv_2304_00550.exists_isNondegenerateSegment_of_consistent_collinear_pointFaces`,
  - `Papers.arxiv_2304_00550.
      exists_finset_isNondegenerateSegment_of_consistent_collinear_pointFaces`,
  - `Papers.arxiv_2304_00550.exists_isNondegenerateSegment_of_consistent_k_pointFaces`,
  - `Papers.arxiv_2304_00550.exists_finset_isNondegenerateSegment_of_consistent_k_pointFaces`.
* **Planar uniqueness criteria (Theorem 3.8)**:
  - `Papers.arxiv_2304_00550.forall_tuple_subsingleton_fermatTorricelli_plane_odd_iff`,
  - `Papers.arxiv_2304_00550.forall_finset_subsingleton_fermatTorricelli_plane_odd_iff`,
  - `Papers.arxiv_2304_00550.forall_tuple_subsingleton_fermatTorricelli_plane_even_iff`,
  - `Papers.arxiv_2304_00550.forall_finset_subsingleton_fermatTorricelli_plane_even_iff`.

## Source correspondence

Source paper: `main.tex` (`arXiv:2304.00550v1`, Section 3.2).

* `\label{thm:1cond}` (Proposition 3.5):
  `Papers.arxiv_2304_00550.exists_isNondegeneratePolygon_of_consistent_segmentFaces`,
  `Papers.arxiv_2304_00550.exists_finset_isNondegeneratePolygon_of_consistent_segmentFaces`.
* `\label{thm:2cond}` (Proposition 3.6):
  `Papers.arxiv_2304_00550.exists_isNondegenerateSegment_of_consistent_one_pointFace`,
  `Papers.arxiv_2304_00550.exists_finset_isNondegenerateSegment_of_consistent_one_pointFace`.
* `\label{thm:3cond}` (Proposition 3.7):
  `Papers.arxiv_2304_00550.exists_isNondegenerateSegment_of_consistent_collinear_pointFaces`,
  `Papers.arxiv_2304_00550.
    exists_finset_isNondegenerateSegment_of_consistent_collinear_pointFaces`,
  `Papers.arxiv_2304_00550.exists_isNondegenerateSegment_of_consistent_k_pointFaces`,
  `Papers.arxiv_2304_00550.exists_finset_isNondegenerateSegment_of_consistent_k_pointFaces`.
* `\label{thm:criterianx2}` (Theorem 3.8):
  `Papers.arxiv_2304_00550.forall_tuple_subsingleton_fermatTorricelli_plane_odd_iff`,
  `Papers.arxiv_2304_00550.forall_finset_subsingleton_fermatTorricelli_plane_odd_iff`,
  `Papers.arxiv_2304_00550.forall_tuple_subsingleton_fermatTorricelli_plane_even_iff`,
  `Papers.arxiv_2304_00550.forall_finset_subsingleton_fermatTorricelli_plane_even_iff`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2304_00550

open NormedSpace

/-! ### 1. Planar Unit-Sphere Face Dichotomy and Fermat Cone Geometry -/

section PlanarFaceGeometry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private lemma isPointFace_or_isSegmentFace_of_isUnitSphereFace (hdim : Module.finrank ℝ X = 2)
    {F : Set X} (hF : IsUnitSphereFace X F) : IsPointFace F ∨ IsSegmentFace F := by
  have h1 : 1 ≤ Module.finrank ℝ (Submodule.span ℝ F) := hF.one_le_finrank_span
  have h2 : Module.finrank ℝ (Submodule.span ℝ F) ≤ 2 :=
    (Submodule.finrank_le _).trans_eq hdim
  have hcases : Module.finrank ℝ (Submodule.span ℝ F) = 1 ∨
      Module.finrank ℝ (Submodule.span ℝ F) = 2 := by omega
  rcases hcases with h | h
  · exact Or.inl (isPointFace_iff.mpr ⟨hF, h⟩)
  · exact Or.inr (isSegmentFace_iff.mpr ⟨hF, h⟩)

omit [FiniteDimensional ℝ X] in
private lemma not_isPointFace_of_isSegmentFace {F : Set X} (hF : IsSegmentFace F) :
    ¬ IsPointFace F := by
  intro hpt
  have h1 := (isPointFace_iff.mp hpt).2
  have h2 := (isSegmentFace_iff.mp hF).2
  omega

private lemma span_eq_top_of_isSegmentFace (hdim : Module.finrank ℝ X = 2) {F : Set X}
    (hF : IsSegmentFace F) : Submodule.span ℝ F = ⊤ :=
  Submodule.eq_top_iff_finrank_eq.mpr ((isSegmentFace_iff.mp hF).2.trans hdim.symm)

omit [FiniteDimensional ℝ X] in
private lemma fermatCone_pointFace_subset_span {F : Set X} {φ : StrongDual ℝ X} {u : X} {r : ℝ}
    (hpt : IsPointFace F) (hF_eq : F = Metric.sphere (0 : X) 1 ∩ {x | φ x = 1})
    (hu : u ∈ F) :
    fermatCone (r • u) φ ⊆ Submodule.span ℝ F := by
  obtain ⟨-, w, -, hFw⟩ := isPointFace_iff_exists_singleton.mp hpt
  have huw : u = w := Set.mem_singleton_iff.mp (hFw ▸ hu)
  have hFu : F = {u} := huw ▸ hFw
  intro y hy
  rw [mem_fermatCone_iff] at hy
  rw [hFu, SetLike.mem_coe, Submodule.mem_span_singleton]
  by_cases hz : r • u - y = 0
  · exact ⟨r, sub_eq_zero.mp hz⟩
  · have hpos : 0 < ‖r • u - y‖ := norm_pos_iff.mpr hz
    have hunit : ‖r • u - y‖⁻¹ • (r • u - y) ∈ F := by
      rw [hF_eq]
      refine ⟨?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      · change φ (‖r • u - y‖⁻¹ • (r • u - y)) = 1
        rw [map_smul, smul_eq_mul, hy, inv_mul_cancel₀ hpos.ne']
    rw [hFu, Set.mem_singleton_iff] at hunit
    have hsub : r • u - y = ‖r • u - y‖ • u := by
      calc r • u - y = ‖r • u - y‖ • (‖r • u - y‖⁻¹ • (r • u - y)) :=
            (smul_inv_smul₀ hpos.ne' _).symm
        _ = ‖r • u - y‖ • u := by rw [hunit]
    refine ⟨r - ‖r • u - y‖, ?_⟩
    rw [sub_smul]
    exact sub_eq_of_eq_add ((sub_eq_iff_eq_add.mp hsub).trans (add_comm _ _))

private lemma exists_halfspaces_fermatCone_segmentFace (hdim : Module.finrank ℝ X = 2)
    {F : Set X} {φ : StrongDual ℝ X} (hseg : IsSegmentFace F) (hφ : ‖φ‖ = 1)
    (hF_eq : F = Metric.sphere (0 : X) 1 ∩ {x | φ x = 1}) :
    ∃ (u : X) (ψ₀ ψ₁ : StrongDual ℝ X),
      u ∈ F ∧
      ∀ {r : ℝ}, 0 < r →
        fermatCone (r • u) φ =
          ψ₀.supportingHalfspace (ψ₀ (r • u)) ∩ ψ₁.supportingHalfspace (ψ₁ (r • u)) ∧
        (0 : X) ∈ interior (fermatCone (r • u) φ) := by
  obtain ⟨hface, hnd⟩ := isSegmentFace_iff_isNondegenerateSegment.mp hseg
  rw [isNondegenerateSegment_iff] at hnd
  obtain ⟨a, b, hab, hF_seg⟩ := hnd
  have haF : a ∈ F := hF_seg ▸ left_mem_segment ℝ a b
  have hbF : b ∈ F := hF_seg ▸ right_mem_segment ℝ a b
  have ha_norm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (hface.subset_sphere haF)
  have hb_norm : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp (hface.subset_sphere hbF)
  have ha_φ : φ a = 1 := by rw [hF_eq] at haF; exact haF.2
  have hb_φ : φ b = 1 := by rw [hF_eq] at hbF; exact hbF.2
  let v : Fin 2 → X := ![a, b]
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, v] at hg
    have hgφ : g 0 + g 1 = 0 := by
      have h := congrArg φ hg
      simp only [map_add, map_smul, smul_eq_mul, ha_φ, hb_φ, mul_one, map_zero] at h
      exact h
    have hg0_smul : g 0 • (a - b) = 0 := by
      have hg1 : g 1 = -g 0 := eq_neg_of_add_eq_zero_right hgφ
      rw [hg1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hg
      exact hg
    have hg0 : g 0 = 0 :=
      (smul_eq_zero.mp hg0_smul).resolve_right (sub_ne_zero.mpr hab)
    have hg1 : g 1 = 0 := by linarith
    intro i
    fin_cases i <;> assumption
  let B : Module.Basis (Fin 2) ℝ X :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by simp [hdim])
  have hB0 : B 0 = a := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank, v]
  have hB1 : B 1 = b := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank, v]
  let ψ₀ : StrongDual ℝ X := (B.coord 0).toContinuousLinearMap
  let ψ₁ : StrongDual ℝ X := (B.coord 1).toContinuousLinearMap
  have hψ₀a : ψ₀ a = 1 := by
    change B.coord 0 a = 1
    simp [← hB0]
  have hψ₀b : ψ₀ b = 0 := by
    change B.coord 0 b = 0
    simp [← hB1]
  have hψ₁a : ψ₁ a = 0 := by
    change B.coord 1 a = 0
    simp [← hB0]
  have hψ₁b : ψ₁ b = 1 := by
    change B.coord 1 b = 1
    simp [← hB1]
  have hrepr : ∀ z : X, z = ψ₀ z • a + ψ₁ z • b := by
    intro z
    have h := (B.sum_repr z).symm
    rw [Fin.sum_univ_two, hB0, hB1] at h
    exact h
  have hφ_eq : ∀ z : X, φ z = ψ₀ z + ψ₁ z := by
    intro z
    conv_lhs => rw [hrepr z]
    simp [map_add, map_smul, ha_φ, hb_φ]
  have hcone_iff : ∀ z : X, φ z = ‖z‖ ↔ 0 ≤ ψ₀ z ∧ 0 ≤ ψ₁ z := by
    intro z
    refine ⟨fun hz ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · by_cases hz0 : z = 0
      · simp [hz0]
      · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hw : ‖z‖⁻¹ • z ∈ F := by
          rw [hF_eq]
          refine ⟨?_, ?_⟩
          · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
              inv_mul_cancel₀ hpos.ne']
          · change φ (‖z‖⁻¹ • z) = 1
            rw [map_smul, smul_eq_mul, hz, inv_mul_cancel₀ hpos.ne']
        rw [hF_seg] at hw
        obtain ⟨s, t, hs, ht, -, hst_eq⟩ := hw
        have hs_eq : s = ‖z‖⁻¹ * ψ₀ z := by
          have h := congrArg ψ₀ hst_eq
          simp only [map_add, map_smul, smul_eq_mul, hψ₀a, hψ₀b, mul_one, mul_zero, add_zero] at h
          exact h
        have ht_eq : t = ‖z‖⁻¹ * ψ₁ z := by
          have h := congrArg ψ₁ hst_eq
          simp only [map_add, map_smul, smul_eq_mul, hψ₁a, hψ₁b, mul_zero, mul_one, zero_add] at h
          exact h
        refine ⟨?_, ?_⟩
        · have : 0 ≤ ‖z‖ * (‖z‖⁻¹ * ψ₀ z) := mul_nonneg hpos.le (hs_eq ▸ hs)
          rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
        · have : 0 ≤ ‖z‖ * (‖z‖⁻¹ * ψ₁ z) := mul_nonneg hpos.le (ht_eq ▸ ht)
          rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
    · refine le_antisymm ?_ ?_
      · exact (le_abs_self _).trans ((φ.le_opNorm z).trans_eq (by rw [hφ, one_mul]))
      · conv_lhs => rw [hrepr z]
        calc ‖ψ₀ z • a + ψ₁ z • b‖ ≤ ‖ψ₀ z • a‖ + ‖ψ₁ z • b‖ := norm_add_le _ _
          _ = ψ₀ z * ‖a‖ + ψ₁ z * ‖b‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
          _ = φ z := by rw [ha_norm, hb_norm, mul_one, mul_one, hφ_eq]
  let u : X := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have huF : u ∈ F :=
    hface.convex haF hbF (by norm_num) (by norm_num) (by norm_num)
  have hψ₀u : ψ₀ u = 1 / 2 := by
    simp [u, map_add, map_smul, hψ₀a, hψ₀b]
  have hψ₁u : ψ₁ u = 1 / 2 := by
    simp [u, map_add, map_smul, hψ₁a, hψ₁b]
  have hψ₀_ne : ψ₀ ≠ 0 := fun h ↦ by
    have := DFunLike.congr_fun h a
    simp [hψ₀a] at this
  have hψ₁_ne : ψ₁ ≠ 0 := fun h ↦ by
    have := DFunLike.congr_fun h b
    simp [hψ₁b] at this
  refine ⟨u, ψ₀, ψ₁, huF, fun {r} hr ↦ ?_⟩
  have hcone_eq : fermatCone (r • u) φ =
      ψ₀.supportingHalfspace (ψ₀ (r • u)) ∩ ψ₁.supportingHalfspace (ψ₁ (r • u)) := by
    ext y
    rw [mem_fermatCone_iff, hcone_iff]
    simp only [Set.mem_inter_iff, ContinuousLinearMap.mem_supportingHalfspace_iff,
      map_sub, sub_nonneg]
  refine ⟨hcone_eq, ?_⟩
  rw [hcone_eq, interior_inter, ContinuousLinearMap.interior_supportingHalfspace hψ₀_ne,
    ContinuousLinearMap.interior_supportingHalfspace hψ₁_ne]
  refine ⟨?_, ?_⟩
  · change ψ₀ 0 < ψ₀ (r • u)
    rw [map_zero, map_smul, smul_eq_mul, hψ₀u]
    linarith
  · change ψ₁ 0 < ψ₁ (r • u)
    rw [map_zero, map_smul, smul_eq_mul, hψ₁u]
    linarith

end PlanarFaceGeometry

/-! ### 2. Consistent Segment-Face Families Yield Non-Degenerate Polygons (Proposition 3.5) -/

section Proposition35

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Proposition 3.5**: if `1 ≤ n` and `F : Fin n → Set X` is a consistent
family consisting entirely of segment faces of the unit circle in a normed plane `X`, then there
exists an injective `n`-tuple `p : Fin n → X` whose Fermat--Torricelli locus is a non-degenerate
polygon. -/
theorem exists_isNondegeneratePolygon_of_consistent_segmentFaces
    (hdim : Module.finrank ℝ X = 2) {n : ℕ} (hn : 1 ≤ n)
    {F : Fin n → Set X} (hF : IsConsistentFaceFamily F) (hseg : ∀ i, IsSegmentFace (F i)) :
    ∃ p : Fin n → X, Function.Injective p ∧ IsNondegeneratePolygon (fermatTorricelliSet p) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨hfaces, φ, hφ, hsum⟩ := isConsistentFaceFamily_iff.mp hF
  choose u ψ₀ ψ₁ huF hcone_prop using fun i : Fin n ↦
    exists_halfspaces_fermatCone_segmentFace hdim (hseg i) (hφ i).1 (hφ i).2
  let r : Fin n → ℝ := fun i ↦ (i.1 : ℝ) + 1
  have hr_pos : ∀ i, 0 < r i := fun i ↦ by dsimp [r]; positivity
  let p : Fin n → X := fun i ↦ r i • u i
  have hp_inj : Function.Injective p := fun i j hij ↦ by
    have hnorm := congrArg norm hij
    simp only [p, norm_smul, Real.norm_of_nonneg (hr_pos _).le,
      mem_sphere_zero_iff_norm.mp ((hfaces _).subset_sphere (huF _)), mul_one, r] at hnorm
    exact Fin.ext (Nat.cast_injective (add_right_cancel hnorm))
  have h0_mem : (0 : X) ∈ fermatTorricelliSet p :=
    zero_mem_fermatTorricelliSet_smul_of_isConsistentFaceFamily hF huF hr_pos
  have hφ_norm : ∀ i, IsNormingFunctional (φ i) (p i - 0) := fun i ↦ by
    rw [isNormingFunctional_iff]
    refine ⟨(hφ i).1, ?_⟩
    have hui := huF i
    rw [(hφ i).2] at hui
    rw [sub_zero, map_smul, smul_eq_mul, hui.2, mul_one, norm_smul,
      Real.norm_of_nonneg (hr_pos i).le, mem_sphere_zero_iff_norm.mp hui.1, mul_one]
  have hcone := fermatTorricelliSet_eq_iInter_fermatCone h0_mem hφ_norm hsum
  have hint : (interior (fermatTorricelliSet p)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [hcone, interior_iInter_of_finite, Set.mem_iInter]
    exact fun i ↦ (hcone_prop i (hr_pos i)).2
  let e : Fin (n + n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  let l : Fin (n + n) → StrongDual ℝ X := Sum.elim ψ₀ ψ₁ ∘ e
  let c : Fin (n + n) → ℝ := Sum.elim (fun i ↦ ψ₀ i (p i)) (fun i ↦ ψ₁ i (p i)) ∘ e
  have hhalf : fermatTorricelliSet p = ⋂ k : Fin (n + n), (l k).supportingHalfspace (c k) := by
    rw [hcone]
    ext y
    simp only [Set.mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff]
    rw [e.forall_congr_left]
    simp only [l, c, Function.comp_apply, Equiv.apply_symm_apply, Sum.forall,
      Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun hy ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hy₀, hy₁⟩ i ↦ ?_⟩
    · have h := hy i
      rw [(hcone_prop i (hr_pos i)).1] at h
      exact h.1
    · have h := hy i
      rw [(hcone_prop i (hr_pos i)).1] at h
      exact h.2
    · rw [(hcone_prop i (hr_pos i)).1]
      exact ⟨hy₀ i, hy₁ i⟩
  have hcp : Convex.IsCompactPolyhedron (fermatTorricelliSet p) :=
    Convex.isCompactPolyhedron_iff_exists_halfspace.mpr
      ⟨⟨0, h0_mem⟩, isCompact_fermatTorricelliSet p, n + n, l, c, hhalf⟩
  have hpoly : Convex.IsPolytope (fermatTorricelliSet p) :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hcp).2
  exact ⟨p, hp_inj, isNondegeneratePolygon_iff.mpr ⟨hpoly, hint⟩⟩

/-- `Finset` form of Proposition 3.5. -/
theorem exists_finset_isNondegeneratePolygon_of_consistent_segmentFaces
    (hdim : Module.finrank ℝ X = 2) {n : ℕ} (hn : 1 ≤ n)
    {F : Fin n → Set X} (hF : IsConsistentFaceFamily F) (hseg : ∀ i, IsSegmentFace (F i)) :
    ∃ A : Finset X, A.card = n ∧ IsNondegeneratePolygon (fermatTorricelliFinset A) := by
  obtain ⟨p, hp_inj, hpoly⟩ :=
    exists_isNondegeneratePolygon_of_consistent_segmentFaces hdim hn hF hseg
  let emb : Fin n ↪ X := ⟨p, hp_inj⟩
  exact ⟨Finset.univ.map emb, by simp, (fermatTorricelliFinset_map_eq emb).symm ▸ hpoly⟩

end Proposition35

/-! ### 3. Consistent Families with Point Faces Yield Non-Degenerate Segments
(Propositions 3.6 and 3.7) -/

section Propositions36And37

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private lemma exists_injective_isNondegenerateSegment_of_consistent_pointFace_span_eq_one
    (hdim : Module.finrank ℝ X = 2) {n : ℕ} (hn : 1 ≤ n)
    {F : Fin n → Set X} (hF : IsConsistentFaceFamily F)
    (hpt : ∃ i₀, IsPointFace (F i₀))
    (hspan : Module.finrank ℝ (Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i)) = 1) :
    ∃ p : Fin n → X, Function.Injective p ∧ IsNondegenerateSegment (fermatTorricelliSet p) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨hfaces, φ, hφ, hsum⟩ := isConsistentFaceFamily_iff.mp hF
  obtain ⟨i₀, hpt₀⟩ := hpt
  let L : Submodule ℝ X := Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i)
  have hL_le : ∀ i : Fin n, L ≤ Submodule.span ℝ (F i) := by
    intro i
    rcases isPointFace_or_isSegmentFace_of_isUnitSphereFace hdim (hfaces i) with hpti | hsegi
    · have hsub : Submodule.span ℝ (F i) ≤ L :=
        Submodule.span_mono (Set.subset_iUnion₂_of_subset i hpti Set.Subset.rfl)
      have heq : Submodule.span ℝ (F i) = L :=
        Submodule.eq_of_le_of_finrank_eq hsub ((isPointFace_iff.mp hpti).2.trans hspan.symm)
      exact heq.ge
    · rw [span_eq_top_of_isSegmentFace hdim hsegi]
      exact le_top
  have hint : ∀ i, (intrinsicInterior ℝ (F i)).Nonempty :=
    fun i ↦ (hfaces i).nonempty.intrinsicInterior (hfaces i).convex
  let u : Fin n → X := fun i ↦ (hint i).some
  have hu_int : ∀ i, u i ∈ intrinsicInterior ℝ (F i) := fun i ↦ (hint i).some_mem
  have hu_F : ∀ i, u i ∈ F i := fun i ↦ intrinsicInterior_subset (hu_int i)
  let r : Fin n → ℝ := fun i ↦ (i.1 : ℝ) + 1
  have hr_pos : ∀ i, 0 < r i := fun i ↦ by dsimp [r]; positivity
  let p : Fin n → X := fun i ↦ r i • u i
  have hp_inj : Function.Injective p := fun i j hij ↦ by
    have hnorm := congrArg norm hij
    simp only [p, norm_smul, Real.norm_of_nonneg (hr_pos _).le,
      mem_sphere_zero_iff_norm.mp ((hfaces _).subset_sphere (hu_F _)), mul_one, r] at hnorm
    exact Fin.ext (Nat.cast_injective (add_right_cancel hnorm))
  have h0_mem : (0 : X) ∈ fermatTorricelliSet p :=
    zero_mem_fermatTorricelliSet_smul_of_isConsistentFaceFamily hF hu_F hr_pos
  have hφ_norm : ∀ i, IsNormingFunctional (φ i) (p i - 0) := fun i ↦ by
    rw [isNormingFunctional_iff]
    refine ⟨(hφ i).1, ?_⟩
    have hui := hu_F i
    rw [(hφ i).2] at hui
    rw [sub_zero, map_smul, smul_eq_mul, hui.2, mul_one, norm_smul,
      Real.norm_of_nonneg (hr_pos i).le, mem_sphere_zero_iff_norm.mp hui.1, mul_one]
  have hcone := fermatTorricelliSet_eq_iInter_fermatCone h0_mem hφ_norm hsum
  obtain ⟨v, hv_ne, -⟩ := finrank_eq_one_iff'.mp hspan
  have hv_val_ne : (v : X) ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
  have hev_i : ∀ i : Fin n, ∀ᶠ t : ℝ in nhds 0, t • (v : X) ∈ fermatCone (p i) (φ i) :=
    fun i ↦ eventually_smul_mem_fermatCone_of_mem_intrinsicInterior
      (hφ i).1 (hφ i).2 (hu_int i) (hr_pos i) (hL_le i v.2)
  obtain ⟨t, ht_cones, ht_pos⟩ :=
    ((((Filter.eventually_all.mpr hev_i).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi 0)))).exists
  have ht_mem : t • (v : X) ∈ fermatTorricelliSet p := by
    rw [hcone, Set.mem_iInter]
    exact ht_cones
  have hlower : 1 ≤ Module.finrank ℝ (vectorSpan ℝ (fermatTorricelliSet p)) := by
    have hdiff : t • (v : X) - 0 ∈ vectorSpan ℝ (fermatTorricelliSet p) :=
      vsub_mem_vectorSpan ℝ ht_mem h0_mem
    exact (finrank_span_singleton (by simpa using smul_ne_zero ht_pos.ne' hv_val_ne)).symm.trans_le
      (Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hdiff))
  have hsub_span : fermatTorricelliSet p ⊆ (Submodule.span ℝ (F i₀) : Set X) := by
    intro y hy
    have hyi₀ : y ∈ fermatCone (p i₀) (φ i₀) := Set.mem_iInter.mp (hcone ▸ hy) i₀
    exact fermatCone_pointFace_subset_span hpt₀ (hφ i₀).2 (hu_F i₀) hyi₀
  have hvec_le : vectorSpan ℝ (fermatTorricelliSet p) ≤ Submodule.span ℝ (F i₀) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨y, hy, z, hz, rfl⟩
    exact Submodule.sub_mem _ (hsub_span hy) (hsub_span hz)
  have hupper : Module.finrank ℝ (vectorSpan ℝ (fermatTorricelliSet p)) ≤ 1 :=
    (Submodule.finrank_mono hvec_le).trans_eq (isPointFace_iff.mp hpt₀).2
  refine ⟨p, hp_inj, isNondegenerateSegment_of_isCompact_convex_finrank_eq_one
    (isCompact_fermatTorricelliSet p) (convex_fermatTorricelliSet p) (le_antisymm hupper hlower)⟩

/-- **Proposition 3.6**: if `1 ≤ n` and `F : Fin n → Set X` is a consistent
family in a normed plane `X` consisting of `n - 1` segment faces and one point face, then there
exists an injective `n`-tuple `p : Fin n → X` whose Fermat--Torricelli locus is a non-degenerate
segment. -/
theorem exists_isNondegenerateSegment_of_consistent_one_pointFace
    (hdim : Module.finrank ℝ X = 2) {n : ℕ} (hn : 1 ≤ n)
    {F : Fin n → Set X} (hF : IsConsistentFaceFamily F)
    (hpt : ∃ i₀, IsPointFace (F i₀) ∧ ∀ i ≠ i₀, IsSegmentFace (F i)) :
    ∃ p : Fin n → X, Function.Injective p ∧ IsNondegenerateSegment (fermatTorricelliSet p) := by
  obtain ⟨i₀, hpt₀, hseg⟩ := hpt
  have hunion : (⋃ (i) (_ : IsPointFace (F i)), F i) = F i₀ := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨?_, fun hx ↦ ⟨i₀, hpt₀, hx⟩⟩
    rintro ⟨i, hpti, hx⟩
    by_cases hi : i = i₀
    · exact hi ▸ hx
    · exact absurd hpti (not_isPointFace_of_isSegmentFace (hseg i hi))
  have hspan : Module.finrank ℝ (Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i)) = 1 := by
    rw [hunion]
    exact (isPointFace_iff.mp hpt₀).2
  exact exists_injective_isNondegenerateSegment_of_consistent_pointFace_span_eq_one
    hdim hn hF ⟨i₀, hpt₀⟩ hspan

/-- `Finset` form of Proposition 3.6. -/
theorem exists_finset_isNondegenerateSegment_of_consistent_one_pointFace
    (hdim : Module.finrank ℝ X = 2) {n : ℕ} (hn : 1 ≤ n)
    {F : Fin n → Set X} (hF : IsConsistentFaceFamily F)
    (hpt : ∃ i₀, IsPointFace (F i₀) ∧ ∀ i ≠ i₀, IsSegmentFace (F i)) :
    ∃ A : Finset X, A.card = n ∧ IsNondegenerateSegment (fermatTorricelliFinset A) := by
  obtain ⟨p, hp_inj, hseg⟩ :=
    exists_isNondegenerateSegment_of_consistent_one_pointFace hdim hn hF hpt
  let emb : Fin n ↪ X := ⟨p, hp_inj⟩
  exact ⟨Finset.univ.map emb, by simp, (fermatTorricelliFinset_map_eq emb).symm ▸ hseg⟩

/-- If `2 ≤ k ≤ n - 1` and `F : Fin n → Set X` is a consistent family in a normed plane `X` with
`k` segment faces and `n - k` point faces whose union has one-dimensional linear span, then there
exists an injective `n`-tuple `p : Fin n → X` whose Fermat--Torricelli locus is a non-degenerate
segment. -/
theorem exists_isNondegenerateSegment_of_consistent_collinear_pointFaces
    (hdim : Module.finrank ℝ X = 2) {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    {F : Fin n → Set X} (hF : IsConsistentFaceFamily F)
    (hcard :
      (@Finset.filter _ (fun i ↦ IsSegmentFace (F i)) (Classical.decPred _) Finset.univ).card = k)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i)) = 1) :
    ∃ p : Fin n → X, Function.Injective p ∧ IsNondegenerateSegment (fermatTorricelliSet p) := by
  classical
  have hn : 1 ≤ n := by omega
  let S : Finset (Fin n) :=
    @Finset.filter _ (fun i ↦ IsSegmentFace (F i)) (Classical.decPred _) Finset.univ
  have hS_ne_univ : S ≠ Finset.univ := fun huniv ↦ by
    have hkn_eq : k = n := by
      calc k = S.card := hcard.symm
        _ = (Finset.univ : Finset (Fin n)).card := by rw [huniv]
        _ = n := by simp
    omega
  obtain ⟨i₀, hi₀_notMem⟩ : ∃ i₀ : Fin n, i₀ ∉ S := by
    by_contra hall
    push Not at hall
    exact hS_ne_univ (Finset.eq_univ_iff_forall.mpr hall)
  have hnot_seg : ¬ IsSegmentFace (F i₀) := fun hseg ↦ by
    have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i ↦ IsSegmentFace (F i)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hseg⟩
    exact hi₀_notMem (by convert hi₀_mem)
  have hpt₀ : IsPointFace (F i₀) :=
    (isPointFace_or_isSegmentFace_of_isUnitSphereFace hdim
      ((isConsistentFaceFamily_iff.mp hF).1 i₀)).resolve_right hnot_seg
  exact exists_injective_isNondegenerateSegment_of_consistent_pointFace_span_eq_one
    hdim hn hF ⟨i₀, hpt₀⟩ hspan

/-- `Finset` form of `exists_isNondegenerateSegment_of_consistent_collinear_pointFaces`. -/
theorem exists_finset_isNondegenerateSegment_of_consistent_collinear_pointFaces
    (hdim : Module.finrank ℝ X = 2) {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    {F : Fin n → Set X} (hF : IsConsistentFaceFamily F)
    (hcard :
      (@Finset.filter _ (fun i ↦ IsSegmentFace (F i)) (Classical.decPred _) Finset.univ).card = k)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i)) = 1) :
    ∃ A : Finset X, A.card = n ∧ IsNondegenerateSegment (fermatTorricelliFinset A) := by
  obtain ⟨p, hp_inj, hseg⟩ := exists_isNondegenerateSegment_of_consistent_collinear_pointFaces
    hdim hk hkn hF hcard hspan
  let emb : Fin n ↪ X := ⟨p, hp_inj⟩
  exact ⟨Finset.univ.map emb, by simp, (fermatTorricelliFinset_map_eq emb).symm ▸ hseg⟩

/-- If `2 ≤ k ≤ n - 1` and `F : Fin n → Set X` is a consistent family in a normed plane `X` with
`k` point faces whose union has one-dimensional linear span (and `n - k` segment faces), then there
exists an injective `n`-tuple `p : Fin n → X` whose Fermat--Torricelli locus is a non-degenerate
segment. -/
theorem exists_isNondegenerateSegment_of_consistent_k_pointFaces
    (hdim : Module.finrank ℝ X = 2) {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    {F : Fin n → Set X} (hF : IsConsistentFaceFamily F)
    (hcard :
      (@Finset.filter _ (fun i ↦ IsPointFace (F i)) (Classical.decPred _) Finset.univ).card = k)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i)) = 1) :
    ∃ p : Fin n → X, Function.Injective p ∧ IsNondegenerateSegment (fermatTorricelliSet p) := by
  classical
  have hn : 1 ≤ n := by omega
  have hpos : 0 <
      (@Finset.filter _ (fun i ↦ IsPointFace (F i)) (Classical.decPred _) Finset.univ).card := by
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
  have hi₀' : i₀ ∈ Finset.univ.filter (fun i ↦ IsPointFace (F i)) := by convert hi₀
  have hpt₀ : IsPointFace (F i₀) := (Finset.mem_filter.mp hi₀').2
  exact exists_injective_isNondegenerateSegment_of_consistent_pointFace_span_eq_one
    hdim hn hF ⟨i₀, hpt₀⟩ hspan

/-- `Finset` form of `exists_isNondegenerateSegment_of_consistent_k_pointFaces`. -/
theorem exists_finset_isNondegenerateSegment_of_consistent_k_pointFaces
    (hdim : Module.finrank ℝ X = 2) {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1)
    {F : Fin n → Set X} (hF : IsConsistentFaceFamily F)
    (hcard :
      (@Finset.filter _ (fun i ↦ IsPointFace (F i)) (Classical.decPred _) Finset.univ).card = k)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i)) = 1) :
    ∃ A : Finset X, A.card = n ∧ IsNondegenerateSegment (fermatTorricelliFinset A) := by
  obtain ⟨p, hp_inj, hseg⟩ := exists_isNondegenerateSegment_of_consistent_k_pointFaces
    hdim hk hkn hF hcard hspan
  let emb : Fin n ↪ X := ⟨p, hp_inj⟩
  exact ⟨Finset.univ.map emb, by simp, (fermatTorricelliFinset_map_eq emb).symm ▸ hseg⟩

end Propositions36And37

/-! ### 4. Uniqueness Criteria for `n` Points in a Normed Plane (Theorem 3.8) -/

section Theorem38

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ X] in
private lemma not_subsingleton_of_isNondegeneratePolygon (hdim : Module.finrank ℝ X = 2)
    {P : Set X} (hP : IsNondegeneratePolygon P) : ¬ P.Subsingleton := by
  have hnt : Nontrivial X := Module.nontrivial_of_finrank_eq_succ hdim
  have hintP : (interior P).Nonempty := (isNondegeneratePolygon_iff.mp hP).2
  obtain ⟨x, hx_int⟩ := hintP
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Filter.Tendsto (fun t : ℝ ↦ x + t • v) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    simpa [zero_smul, add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioi 0 ∧ x + t • v ∈ interior P :=
    Filter.Eventually.and self_mem_nhdsWithin
      (htend.eventually (isOpen_interior.mem_nhds hx_int))
  obtain ⟨t, ht_pos, htx⟩ := hev.exists
  intro hsub
  have heq : x + t • v = x := hsub (interior_subset htx) (interior_subset hx_int)
  exact smul_ne_zero ht_pos.ne' hv (add_left_cancel (heq.trans (add_zero x).symm))

/-- **Theorem 3.8 (`\label{thm:criterianx2}`, odd `n ≥ 3`, tuple form)**: in a normed plane `X`,
every `n`-tuple (`n ≥ 3` odd) has a unique Fermat--Torricelli point if and only if every
consistent `n`-face family of the unit circle contains at most `n - 2` segment faces and the
linear span of its point faces has dimension `2`. -/
theorem forall_tuple_subsingleton_fermatTorricelli_plane_odd_iff
    (hdim : Module.finrank ℝ X = 2) {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (∀ p : Fin n → X, (fermatTorricelliSet p).Subsingleton) ↔
      ∀ F : Fin n → Set X, IsConsistentFaceFamily F →
        (@Finset.filter _ (fun i ↦ IsSegmentFace (F i)) (Classical.decPred _) Finset.univ).card ≤
            n - 2 ∧
          Module.finrank ℝ (Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i)) = 2 := by
  classical
  constructor
  · intro hall F hF
    obtain ⟨hfaces, -, -, -⟩ := isConsistentFaceFamily_iff.mp hF
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ IsSegmentFace (F i)
    have hS_le : S.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
    have hS_ne_n : S.card ≠ n := by
      intro hcard
      have hS_univ : S = Finset.univ :=
        Finset.eq_univ_of_card S (hcard.trans (Fintype.card_fin n).symm)
      have hall_seg : ∀ i, IsSegmentFace (F i) := fun i ↦ by
        have hiS : i ∈ S := hS_univ.symm ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hiS).2
      obtain ⟨p, -, hpoly⟩ :=
        exists_isNondegeneratePolygon_of_consistent_segmentFaces hdim (by omega) hF hall_seg
      exact not_subsingleton_of_isNondegeneratePolygon hdim hpoly (hall p)
    have hS_ne_pred : S.card ≠ n - 1 := by
      intro hcard
      have hcomp_card : (Finset.univ \ S).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcomp_card
      have hi₀_not_seg : ¬ IsSegmentFace (F i₀) := by
        have hmem : i₀ ∈ Finset.univ \ S := hi₀_eq ▸ Finset.mem_singleton_self i₀
        exact fun hseg ↦ (Finset.mem_sdiff.mp hmem).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hseg⟩)
      have hpt₀ : IsPointFace (F i₀) :=
        (isPointFace_or_isSegmentFace_of_isUnitSphereFace hdim (hfaces i₀)).resolve_right
          hi₀_not_seg
      have hother_seg : ∀ i ≠ i₀, IsSegmentFace (F i) := by
        intro i hi
        by_contra hnot_seg
        have hmem : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
          fun hmemS ↦ hnot_seg (Finset.mem_filter.mp hmemS).2⟩
        rw [hi₀_eq, Finset.mem_singleton] at hmem
        exact hi hmem
      obtain ⟨p, -, hseg⟩ := exists_isNondegenerateSegment_of_consistent_one_pointFace
        hdim (by omega) hF ⟨i₀, hpt₀, hother_seg⟩
      exact hseg.not_subsingleton (hall p)
    have hcard_le : S.card ≤ n - 2 := by omega
    refine ⟨?_, ?_⟩
    · convert hcard_le
    let P_span : Submodule ℝ X := Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i)
    have hfin_le : Module.finrank ℝ P_span ≤ 2 := (Submodule.finrank_le _).trans_eq hdim
    have hfin_ne_zero : Module.finrank ℝ P_span ≠ 0 := by
      intro h0
      have hbot : P_span = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hno_pt : ∀ i, ¬ IsPointFace (F i) := by
        intro i hpti
        obtain ⟨u, hu⟩ := (hfaces i).nonempty
        have hu_mem : u ∈ P_span :=
          Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨i, hpti, hu⟩)
        rw [hbot, Submodule.mem_bot] at hu_mem
        exact (hfaces i).zero_notMem (hu_mem ▸ hu)
      have hall_seg : ∀ i, IsSegmentFace (F i) := fun i ↦
        (isPointFace_or_isSegmentFace_of_isUnitSphereFace hdim (hfaces i)).resolve_left (hno_pt i)
      have hS_univ : S = Finset.univ := Finset.filter_true_of_mem fun i _ ↦ hall_seg i
      have hcard_n : S.card = n := by rw [hS_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hfin_ne_one : Module.finrank ℝ P_span ≠ 1 := by
      intro h1
      have hpt_ex : ∃ i₀, IsPointFace (F i₀) := by
        by_contra hno
        push Not at hno
        have hempty : (⋃ (i) (_ : IsPointFace (F i)), F i) = ∅ := by
          ext x
          simp only [Set.mem_iUnion, exists_prop, hno, false_and, exists_false,
            Set.mem_empty_iff_false]
        have hbot : P_span = ⊥ := by
          dsimp [P_span]
          rw [hempty, Submodule.span_empty]
        have : Module.finrank ℝ P_span = 0 := by rw [hbot, finrank_bot]
        omega
      obtain ⟨p, -, hseg⟩ :=
        exists_injective_isNondegenerateSegment_of_consistent_pointFace_span_eq_one
          hdim (by omega) hF hpt_ex h1
      exact hseg.not_subsingleton (hall p)
    change Module.finrank ℝ P_span = 2
    omega
  · intro hcond p
    by_contra hnot_sub
    obtain ⟨F, hF, L, hL, hsub⟩ :=
      (exists_tuple_not_subsingleton_fermatTorricelli_odd_iff hn hodd).mp ⟨p, hnot_sub⟩
    have hunion_le : Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i) ≤ L := by
      rw [Submodule.span_le]
      rintro x hx
      obtain ⟨i, hpti, hxi⟩ := Set.mem_iUnion₂.mp hx
      have heq : Submodule.span ℝ (F i) = L :=
        (Submodule.eq_of_le_of_finrank_eq (hsub i)
          (hL.trans (isPointFace_iff.mp hpti).2.symm)).symm
      exact heq ▸ Submodule.subset_span hxi
    have hfin_le : Module.finrank ℝ (Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i)) ≤ 1 :=
      (Submodule.finrank_mono hunion_le).trans_eq hL
    have hfin_eq : Module.finrank ℝ (Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i)) = 2 :=
      (hcond F hF).2
    omega

/-- **Theorem 3.8 (`\label{thm:criterianx2}`, odd `n ≥ 3`, `Finset` form)**. -/
theorem forall_finset_subsingleton_fermatTorricelli_plane_odd_iff
    (hdim : Module.finrank ℝ X = 2) {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (∀ A : Finset X, A.card = n → (fermatTorricelliFinset A).Subsingleton) ↔
      ∀ F : Fin n → Set X, IsConsistentFaceFamily F →
        (@Finset.filter _ (fun i ↦ IsSegmentFace (F i)) (Classical.decPred _) Finset.univ).card ≤
            n - 2 ∧
          Module.finrank ℝ (Submodule.span ℝ (⋃ (i) (_ : IsPointFace (F i)), F i)) = 2 := by
  rw [← forall_tuple_subsingleton_fermatTorricelli_plane_odd_iff hdim hn hodd]
  refine ⟨fun hall p ↦ ?_, fun hall A hcard ↦ ?_⟩
  · by_contra hnot
    obtain ⟨A, hcard, hA⟩ :=
      (exists_finset_not_subsingleton_fermatTorricelli_odd_iff hn hodd).mpr
        ((exists_tuple_not_subsingleton_fermatTorricelli_odd_iff hn hodd).mp ⟨p, hnot⟩)
    exact hA (hall A hcard)
  · by_contra hnot
    obtain ⟨p, hp⟩ :=
      (exists_tuple_not_subsingleton_fermatTorricelli_odd_iff hn hodd).mpr
        ((exists_finset_not_subsingleton_fermatTorricelli_odd_iff hn hodd).mp ⟨A, hcard, hnot⟩)
    exact hp (hall p)

/-- In a normed plane `X`, every non-collinear `n`-tuple (`n ≥ 4` even) has a unique
Fermat--Torricelli point if and only if `X` is strictly convex. -/
theorem forall_tuple_subsingleton_fermatTorricelli_plane_even_iff
    (hdim : Module.finrank ℝ X = 2) {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (∀ p : Fin n → X, ¬ Collinear ℝ (Set.range p) → (fermatTorricelliSet p).Subsingleton) ↔
      StrictConvexSpace ℝ X := by
  refine ⟨fun hall ↦ ?_, fun _ p hp ↦ subsingleton_fermatTorricelliSet_of_not_collinear hp⟩
  by_contra hnot
  rw [strictConvexSpace_iff_forall_isUnitSphereFace_subsingleton] at hnot
  push Not at hnot
  obtain ⟨F, hF, hF_not_sub⟩ := hnot
  have hseg : IsSegmentFace F := by
    rcases isPointFace_or_isSegmentFace_of_isUnitSphereFace hdim hF with hpt | hseg
    · obtain ⟨-, u, -, hFu⟩ := isPointFace_iff_exists_singleton.mp hpt
      exact absurd (hFu ▸ Set.subsingleton_singleton) hF_not_sub.not_subsingleton
    · exact hseg
  have hnot_all : ¬ ∀ G, IsUnitSphereFace X G → G.Subsingleton := fun h ↦
    not_isPointFace_of_isSegmentFace hseg <| by
      obtain ⟨u, hu⟩ := hF.nonempty
      exact isPointFace_iff_exists_singleton.mpr
        ⟨hF, u, hF.subset_sphere hu, (h F hF).eq_singleton_of_mem hu⟩
  exact hnot_all (strictConvexSpace_iff_forall_isUnitSphereFace_subsingleton.mp
    ((forall_tuple_subsingleton_fermatTorricelli_even_iff hn heven).mp hall))

/-- `Finset` form of `forall_tuple_subsingleton_fermatTorricelli_plane_even_iff`. -/
theorem forall_finset_subsingleton_fermatTorricelli_plane_even_iff
    (hdim : Module.finrank ℝ X = 2) {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (∀ A : Finset X, A.card = n → ¬ Collinear ℝ (A : Set X) →
      (fermatTorricelliFinset A).Subsingleton) ↔ StrictConvexSpace ℝ X := by
  rw [← forall_tuple_subsingleton_fermatTorricelli_plane_even_iff hdim hn heven]
  exact (forall_finset_subsingleton_fermatTorricelli_even_iff hn heven).trans
    (forall_tuple_subsingleton_fermatTorricelli_even_iff hn heven).symm

end Theorem38

end Papers.arxiv_2304_00550
