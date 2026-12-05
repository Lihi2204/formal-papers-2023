module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bin Chen and Yu Han, "Contractibility of the solution sets for set optimization problems",
arXiv:2311.15185 (v1), https://arxiv.org/abs/2311.15185v1. Original paper copyright (c) 2023
Bin Chen and Yu Han, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2311_15185/README.md. -/
public import PaperLib.Optimization.Conic.ReflexiveCone
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Preliminaries for Contractibility in Set Optimization

Foundational cone geometry, set relations, contractibility and starshapedness, cone minimal/maximal
points, set optimization solution sets, generalized cone-convexlikeness, set-valued
cone-semicontinuity, and weak/strict solution set comparison lemmas in normed vector spaces.

## Main declarations

- `negCone`, `Papers.arxiv_2311_15185.IsConeProper`,
  `Papers.arxiv_2311_15185.IsConeConvex`,
  `Papers.arxiv_2311_15185.IsConeClosed`, `Papers.arxiv_2311_15185.IsConeBounded`,
  `Papers.arxiv_2311_15185.IsConeCompact`.
- `Papers.arxiv_2311_15185.IsConeBase`, `Papers.arxiv_2311_15185.dualBase`,
  `Papers.arxiv_2311_15185.weakDualBase`,
  `Papers.arxiv_2311_15185.isConeBase_dualBase`,
  `Papers.arxiv_2311_15185.isCompact_weakDualBase`.
- `Papers.arxiv_2311_15185.coneUpperSection`, `Papers.arxiv_2311_15185.SetLeH`,
  `Papers.arxiv_2311_15185.SetLeL`,
  `Papers.arxiv_2311_15185.SetLeU`, `Papers.arxiv_2311_15185.SetLeP`,
  `Papers.arxiv_2311_15185.SetLtL`, `Papers.arxiv_2311_15185.SetLtU`,
  `Papers.arxiv_2311_15185.SetLtP`.
- `Papers.arxiv_2311_15185.IsArcwiseConnectedSet`, `Papers.arxiv_2311_15185.IsContractibleSet`,
  `Papers.arxiv_2311_15185.starKernel`,
  `Papers.arxiv_2311_15185.IsStarshaped`, `Papers.arxiv_2311_15185.coneMinPoints`,
  `Papers.arxiv_2311_15185.coneMaxPoints`,
  `Papers.arxiv_2311_15185.coneWeakMinPoints`, `Papers.arxiv_2311_15185.coneWeakMaxPoints`.
- `Papers.arxiv_2311_15185.lMinimalSolSet`, `Papers.arxiv_2311_15185.lWeakMinimalSolSet`,
  `Papers.arxiv_2311_15185.uMinimalSolSet`,
  `Papers.arxiv_2311_15185.uWeakMinimalSolSet`, `Papers.arxiv_2311_15185.pMinimalSolSet`,
  `Papers.arxiv_2311_15185.pWeakMinimalSolSet`, generalized cone-convexlikeness
  (`Papers.arxiv_2311_15185.IsStrictlyQuasiLConeConvexlikeOn`, etc.), cone-continuity
  (`Papers.arxiv_2311_15185.IsConeContinuousOn`),
  `Papers.arxiv_2311_15185.mem_lWeakMinimalSolSet_iff`,
  `Papers.arxiv_2311_15185.mem_uWeakMinimalSolSet_iff`,
  `Papers.arxiv_2311_15185.lWeakMinimalSolSet_eq_lMinimalSolSet`,
  `Papers.arxiv_2311_15185.uWeakMinimalSolSet_eq_uMinimalSolSet`.

## Source correspondence

Corresponds to Section 2 of `main.tex`:
- Lines 103–128: `negCone`, `zero_notMem_interior_of_isRegular`, `ne_univ_of_isRegular`,
  `neg_notMem_of_mem_interior_of_isRegular`, `add_interior_subset_interior`,
  `interior_add_subset_interior`, `interior_add_cone_eq`, `interior_sub_cone_eq`, `IsConeProper`,
  `IsConeConvex`, `IsConeClosed`, `IsConeBounded`, `IsConeCompact`, `IsConeCompact.isConeBounded`,
  `IsConeCompact.isConeClosed`, `IsConeBounded.isConeProper`, `IsConeBase`, `dualBase`,
  `apply_pos_of_mem_strongDual_of_mem_interior`, `exists_norm_le_of_mem_dualBase`,
  `isConeBase_dualBase`, `weakDualBase`, `nonempty_weakDualBase`, `convex_weakDualBase`,
  `isCompact_weakDualBase`, `coneUpperSection`, `convex_coneUpperSection`,
  `coneUpperSection_nonempty_of_isConeBounded_neg`, `SetLeH`, `SetLeL`, `SetLeU`, `SetLeP`,
  `setLeP_iff_ite`, `SetLtL`, `SetLtU`, `SetLtP`, `SetLeH.trans`, `SetLeP.refl`, `SetLeP.trans`.
- Lines 130–230, , , , ,
  :
  `IsArcwiseConnectedSet`, `isArcwiseConnectedSet_iff_isPathConnected`, `IsContractibleSet`,
  `isContractibleSet_iff_contractibleSpace`, `starKernel`, `IsStarshaped`,
  `mem_starKernel_iff_mem_and_starConvex`, `isStarshaped_of_convex`,
  `IsArcwiseConnectedSet.image_subtype`, `isPathConnected_image_of_continuousOn`, `coneMinPoints`,
  `coneMaxPoints`, `coneWeakMinPoints`, `coneWeakMaxPoints`,
  `coneMinPoints_subset_coneWeakMinPoints`, `coneMaxPoints_subset_coneWeakMaxPoints`,
  `coneMinPoints_nonempty_of_isConeCompact`, `coneMaxPoints_nonempty_of_isConeCompact`,
  `lMinimalSolSet`, `lWeakMinimalSolSet`, `uMinimalSolSet`, `uWeakMinimalSolSet`, `pMinimalSolSet`,
  `pWeakMinimalSolSet`, `IsNaturallyQuasiConeConvexOn`, `IsStrictlyNaturallyQuasiConeConvexOn`,
  `IsLConeConvexlikeOn`, `IsStrictlyLConeConvexlikeOn`, `IsStrictlyQuasiLConeConvexlikeOn`,
  `IsUConeConvexlikeOn`, `IsStrictlyUConeConvexlikeOn`, `IsStrictlyQuasiUConeConvexlikeOn`,
  `IsPConeConvexlikeOn`, `IsStrictlyPConeConvexlikeOn`, `IsStrictlyQuasiPConeConvexlikeOn`,
  `IsStrictlyNaturallyQuasiConeConvexOn.isStrictlyQuasiLConeConvexlikeOn`, `IsSetUSCWithinAt`,
  `IsConeUSCWithinAt`, `IsSetLSCWithinAt`, `IsConeLSCWithinAt`, `IsSetUSCAt`, `IsConeUSCAt`,
  `IsSetLSCAt`, `IsConeLSCAt`, `IsSetContinuousAt`, `IsConeContinuousAt`, `IsSetUSCOn`,
  `IsConeUSCOn`, `IsSetLSCOn`, `IsConeLSCOn`, `IsSetContinuousOn`, `IsConeContinuousOn`,
  `IsSetContinuousAt.isConeContinuousAt`, `IsSetContinuousOn.isConeContinuousOn`.
- , , , :
  `mem_lWeakMinimalSolSet_iff`, `mem_uWeakMinimalSolSet_iff`,
  `lWeakMinimalSolSet_eq_lMinimalSolSet`, `uWeakMinimalSolSet_eq_uMinimalSolSet`.

## Formalization Notes

None.-/

@[expose] public section

open scoped Pointwise Topology unitInterval

namespace Papers.arxiv_2311_15185

/-! ### Opposite proper cone and regular-cone interior calculus -/

section OppositeCone
variable {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [Module ℝ Y]

/-- The opposite proper cone `-C = {y | -y ∈ C}` obtained by pulling back `C` along negation. -/
def negCone (C : ProperCone ℝ Y) : ProperCone ℝ Y :=
  C.comap (-ContinuousLinearMap.id ℝ Y)
lemma negCone_def (C : ProperCone ℝ Y) :
    negCone C = C.comap (-ContinuousLinearMap.id ℝ Y) := rfl
@[simp, norm_cast] theorem coe_negCone (C : ProperCone ℝ Y) :
    (negCone C : Set Y) = -(C : Set Y) := by ext x; simp [negCone]
@[simp, grind =] theorem mem_negCone {C : ProperCone ℝ Y} {x : Y} :
    x ∈ negCone C ↔ -x ∈ C := .rfl
@[simp] theorem negCone_negCone (C : ProperCone ℝ Y) : negCone (negCone C) = C := by ext x; simp

/-- The topological interior of `negCone C` is `-interior (C : Set Y)`. -/
theorem interior_negCone (C : ProperCone ℝ Y) :
    interior (negCone C : Set Y) = -interior (C : Set Y) := by
  rw [coe_negCone C]; exact ((Homeomorph.neg Y).preimage_interior (C : Set Y)).symm

/-- `negCone C` is salient if and only if `C` is salient. -/
@[grind =] theorem isSalient_negCone {C : ProperCone ℝ Y} :
    (negCone C).IsSalient ↔ C.IsSalient := by
  simp only [ProperCone.isSalient_iff, mem_negCone, neg_neg]
  exact ⟨fun h x hx hnx ↦ h hnx hx, fun h x hnx hx ↦ h hx hnx⟩

/-- `negCone C` is solid if and only if `C` is solid. -/
@[grind =] theorem isSolid_negCone {C : ProperCone ℝ Y} :
    (negCone C).IsSolid ↔ C.IsSolid := by
  rw [ProperCone.isSolid_iff, ProperCone.isSolid_iff, interior_negCone C]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, Set.mem_neg.mp hx⟩, fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩⟩

/-- `negCone C` is regular if and only if `C` is regular. -/
@[grind =] theorem isRegular_negCone {C : ProperCone ℝ Y} :
    (negCone C).IsRegular ↔ C.IsRegular := by
  rw [ProperCone.isRegular_iff, ProperCone.isRegular_iff, isSalient_negCone, isSolid_negCone]
end OppositeCone

section RegularConeNormed
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Adding a proper cone to its own interior stays inside its interior. -/
theorem add_interior_subset_interior {C : ProperCone ℝ Y} :
    (C : Set Y) + interior (C : Set Y) ⊆ interior (C : Set Y) := by
  refine subset_interior_add_right.trans (interior_mono fun z hz ↦ ?_)
  rcases Set.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩; exact C.add_mem ha hb

/-- Adding the interior of a proper cone to the cone stays inside its interior. -/
theorem interior_add_subset_interior {C : ProperCone ℝ Y} :
    interior (C : Set Y) + (C : Set Y) ⊆ interior (C : Set Y) := by
  rw [add_comm]; exact add_interior_subset_interior

private lemma zero_notMem_interior_of_isSalient [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsSalient) : (0 : Y) ∉ interior (C : Set Y) := by
  intro h0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨y, hy0⟩ := exists_ne (0 : Y)
  have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let v : Y := (r / (2 * ‖y‖)) • y
  have hv_pos : 0 < r / (2 * ‖y‖) := by positivity
  have hv_norm : ‖v‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hv_pos.le]
    linarith [show r / (2 * ‖y‖) * ‖y‖ = r / 2 by field_simp]
  exact smul_ne_zero hv_pos.ne' hy0 (hC (hball (by simpa [Metric.mem_ball] using hv_norm))
    (hball (by simpa [Metric.mem_ball] using hv_norm)))

/-- In a nontrivial real normed space, `0 ∉ interior C` for any regular proper cone `C`. -/
theorem zero_notMem_interior_of_isRegular [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsRegular) : (0 : Y) ∉ interior (C : Set Y) :=
  zero_notMem_interior_of_isSalient hC.isSalient

/-- In a nontrivial real normed space, a regular proper cone is a proper subset of the space. -/
theorem ne_univ_of_isRegular [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsRegular) : (C : Set Y) ≠ Set.univ :=
  fun h ↦ zero_notMem_interior_of_isRegular hC (by simp [h])

/-- For a regular proper cone `C` in a nontrivial real normed space, `e ∈ interior C → -e ∉ C`. -/
theorem neg_notMem_of_mem_interior_of_isRegular [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) : -e ∉ C :=
  fun hne ↦ zero_notMem_interior_of_isRegular hC
    (by simpa using add_interior_subset_interior (Set.add_mem_add hne he))

private lemma smul_mem_interior_cone {C : ProperCone ℝ Y} {t : ℝ} (ht : 0 < t)
    {e : Y} (he : e ∈ interior (C : Set Y)) : t • e ∈ interior (C : Set Y) := by
  let φ : Y ≃ₜ Y := Homeomorph.smulOfNeZero t ht.ne'
  refine interior_mono ?_ (by rw [← φ.image_interior]; exact ⟨e, he, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩; exact C.smul_mem hy ht.le

/-- For a solid proper cone `C` and any subset `A ⊆ Y`, `interior (A + C) = A + interior C`. -/
theorem interior_add_cone_eq {C : ProperCone ℝ Y} (A : Set Y) (hC : C.IsSolid) :
    interior (A + (C : Set Y)) = A + interior (C : Set Y) := by
  refine Set.Subset.antisymm ?_ subset_interior_add_right
  intro y hy
  obtain ⟨e, he⟩ := hC
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  let t : ℝ := r / (2 * (‖e‖ + 1))
  have ht : 0 < t := by positivity
  have hmem : y - t • e ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le]
    have hden : 0 < ‖e‖ + 1 := by positivity
    calc
      t * ‖e‖ ≤ t * (‖e‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
      _ = r / 2 := by dsimp [t]; field_simp
      _ < r := half_lt_self hr
  rcases Set.mem_add.mp (hball hmem) with ⟨a, ha, c, hc, hac⟩
  refine Set.mem_add.mpr ⟨a, ha, c + t • e,
    add_interior_subset_interior (Set.add_mem_add hc (smul_mem_interior_cone ht he)), ?_⟩
  rw [← add_assoc, hac, sub_add_cancel]

/-- For a solid proper cone `C` and any subset `A ⊆ Y`, `interior (A - C) = A - interior C`. -/
theorem interior_sub_cone_eq {C : ProperCone ℝ Y} (A : Set Y) (hC : C.IsSolid) :
    interior (A - (C : Set Y)) = A - interior (C : Set Y) := by
  rw [show A - (C : Set Y) = A + (negCone C : Set Y) by rw [coe_negCone C, sub_eq_add_neg],
    interior_add_cone_eq A (isSolid_negCone.mpr hC), interior_negCone C, ← sub_eq_add_neg]
end RegularConeNormed

/-! ### Cone-relative set properties -/

section ConeSetPredicates
variable {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]

/-- A set `A ⊆ Y` is `C`-proper if `A + C ≠ univ`. -/
def IsConeProper (C : ProperCone ℝ Y) (A : Set Y) : Prop := A + (C : Set Y) ≠ Set.univ
@[simp, grind =] lemma isConeProper_iff {C : ProperCone ℝ Y} {A : Set Y} :
    IsConeProper C A ↔ A + (C : Set Y) ≠ Set.univ := .rfl

/-- A set `A ⊆ Y` is `C`-convex if `A + C` is convex over `ℝ`. -/
def IsConeConvex (C : ProperCone ℝ Y) (A : Set Y) : Prop := Convex ℝ (A + (C : Set Y))
@[simp, grind =] lemma isConeConvex_iff {C : ProperCone ℝ Y} {A : Set Y} :
    IsConeConvex C A ↔ Convex ℝ (A + (C : Set Y)) := .rfl

/-- A set `A ⊆ Y` is `C`-closed if `A + C` is closed in `Y`. -/
def IsConeClosed (C : ProperCone ℝ Y) (A : Set Y) : Prop := IsClosed (A + (C : Set Y))
@[simp, grind =] lemma isConeClosed_iff {C : ProperCone ℝ Y} {A : Set Y} :
    IsConeClosed C A ↔ IsClosed (A + (C : Set Y)) := .rfl

/-- A set `A ⊆ Y` is `C`-bounded if for every `U ∈ 𝓝 0`, `∃ t > 0, A ⊆ t • U + C`. -/
def IsConeBounded (C : ProperCone ℝ Y) (A : Set Y) : Prop :=
  ∀ U ∈ 𝓝 (0 : Y), ∃ t > (0 : ℝ), A ⊆ t • U + (C : Set Y)
lemma isConeBounded_iff {C : ProperCone ℝ Y} {A : Set Y} :
    IsConeBounded C A ↔ ∀ U ∈ 𝓝 (0 : Y), ∃ t > (0 : ℝ), A ⊆ t • U + (C : Set Y) := .rfl

/-- A set `A ⊆ Y` is `C`-compact if every open-set cover `{U + C | U ∈ s}` admits a finite
subcover. -/
def IsConeCompact (C : ProperCone ℝ Y) (A : Set Y) : Prop :=
  ∀ s : Set (Set Y), (∀ U ∈ s, IsOpen U) → A ⊆ ⋃ U ∈ s, (U + (C : Set Y)) →
    ∃ t : Finset (Set Y), ↑t ⊆ s ∧ A ⊆ ⋃ U ∈ t, (U + (C : Set Y))
lemma isConeCompact_iff {C : ProperCone ℝ Y} {A : Set Y} :
    IsConeCompact C A ↔ ∀ s : Set (Set Y), (∀ U ∈ s, IsOpen U) →
      A ⊆ ⋃ U ∈ s, (U + (C : Set Y)) → ∃ t : Finset (Set Y), ↑t ⊆ s ∧
        A ⊆ ⋃ U ∈ t, (U + (C : Set Y)) := .rfl

/-- Indexed open-cover elimination for a `C`-compact set `A`. -/
theorem IsConeCompact.elim_finite_subcover {ι : Type*} {C : ProperCone ℝ Y} {A : Set Y}
    (hA : IsConeCompact C A) (U : ι → Set Y) (hUo : ∀ i, IsOpen (U i))
    (hAU : A ⊆ ⋃ i, (U i + (C : Set Y))) : ∃ t : Finset ι, A ⊆ ⋃ i ∈ t, (U i + (C : Set Y)) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨∅, by simpa using hAU⟩
  · obtain ⟨s, hs_sub, hs_cov⟩ := hA (Set.range U) (by rintro _ ⟨i, rfl⟩; exact hUo i)
      (by rwa [Set.biUnion_range])
    choose idx hidx using fun V (hV : V ∈ s) ↦ hs_sub hV
    refine ⟨s.attach.image fun V ↦ idx V.1 V.2, hs_cov.trans fun y hy ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨V, hVs, hyV⟩
    exact Set.mem_iUnion₂.mpr ⟨idx V hVs,
      Finset.mem_image.mpr ⟨⟨V, hVs⟩, Finset.mem_attach _ _, rfl⟩, by rwa [hidx V hVs]⟩
end ConeSetPredicates

section ConeCompactNormed
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every `C`-compact set in a real normed space is `C`-bounded. -/
theorem IsConeCompact.isConeBounded {C : ProperCone ℝ Y} {A : Set Y}
    (hA : IsConeCompact C A) : IsConeBounded C A := by
  intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let V : ℕ → Set Y := fun n ↦ Metric.ball (0 : Y) (((n : ℝ) + 1) * r)
  have hcov : A ⊆ ⋃ n : ℕ, (V n + (C : Set Y)) := fun a _ ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (‖a‖ / r)
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_add.mpr ⟨a, ?_, 0, C.zero_mem, add_zero a⟩⟩
    rw [Metric.mem_ball, dist_zero_right]; linarith [(div_lt_iff₀ hr).mp hn]
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover V (fun _ ↦ Metric.isOpen_ball) hcov
  let N : ℕ := t.sup id
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ⟨(N : ℝ) + 1, hN_pos, ht.trans fun y hy ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hy with ⟨n, hnt, hyn⟩
  rcases Set.mem_add.mp hyn with ⟨u, hu, c, hc, rfl⟩
  have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast Finset.le_sup (f := id) hnt
  have hu_norm : ‖u‖ < ((N : ℝ) + 1) * r := by
    rw [Metric.mem_ball, dist_zero_right] at hu; nlinarith
  refine Set.mem_add.mpr ⟨u, Set.mem_smul_set.mpr ⟨((N : ℝ) + 1)⁻¹ • u, hball ?_,
    smul_inv_smul₀ hN_pos.ne' u⟩, c, hc, rfl⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  exact (inv_mul_lt_iff₀ hN_pos).mpr hu_norm

/-- Every `C`-compact set in a real normed space is `C`-closed. -/
theorem IsConeCompact.isConeClosed {C : ProperCone ℝ Y} {A : Set Y}
    (hA : IsConeCompact C A) : IsConeClosed C A := by
  rw [isConeClosed_iff, ← isOpen_compl_iff, Metric.isOpen_iff]
  intro y₀ hy₀
  have hex : ∀ a : ↥A, ∃ r > (0 : ℝ), Disjoint (Metric.ball (y₀ - a.1) (2 * r)) (C : Set Y) := by
    intro a
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp C.isClosed.isOpen_compl (y₀ - a.1) fun hmem ↦
      hy₀ (Set.mem_add.mpr ⟨a.1, a.2, y₀ - a.1, hmem, add_sub_cancel a.1 y₀⟩)
    refine ⟨δ / 2, half_pos hδ, Set.disjoint_left.mpr fun z hz hzC ↦ hsub ?_ hzC⟩
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hz
  choose rad hrad_pos hrad_disj using hex
  let U : ↥A → Set Y := fun a ↦ Metric.ball a.1 (rad a)
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover U (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Set.mem_add.mpr ⟨x, Metric.mem_ball_self (hrad_pos ⟨x, hx⟩),
      0, C.zero_mem, add_zero x⟩⟩
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp
    (isOpen_biInter_finset (s := t) fun a _ ↦ Metric.isOpen_ball (x := y₀) (ε := rad a)) y₀
    (Set.mem_iInter₂.mpr fun a _ ↦ Metric.mem_ball_self (hrad_pos a))
  refine ⟨ε, hε, fun w hw hwAC ↦ ?_⟩
  rcases Set.mem_add.mp hwAC with ⟨x, hxA, c₁, hc₁, rfl⟩
  rcases Set.mem_iUnion₂.mp (ht hxA) with ⟨a, hat, hxa⟩
  rcases Set.mem_add.mp hxa with ⟨u, hu, c₂, hc₂, rfl⟩
  have hw_ball : u + c₂ + c₁ ∈ Metric.ball y₀ (rad a) := Set.mem_iInter₂.mp (hεW hw) a hat
  have hc_ball : c₂ + c₁ ∈ Metric.ball (y₀ - a.1) (2 * rad a) := by
    rw [Metric.mem_ball, dist_eq_norm] at hw_ball hu ⊢
    rw [show c₂ + c₁ - (y₀ - a.1) = (u + c₂ + c₁ - y₀) - (u - a.1) by abel]
    linarith [norm_sub_le (u + c₂ + c₁ - y₀) (u - a.1)]
  exact Set.disjoint_left.mp (hrad_disj a) hc_ball (C.add_mem hc₂ hc₁)

/-- Every `C`-bounded set with respect to a regular proper cone `C` in a nontrivial real normed
space is `C`-proper. -/
theorem IsConeBounded.isConeProper [Nontrivial Y] {C : ProperCone ℝ Y} {A : Set Y}
    (hA : IsConeBounded C A) (hC : C.IsRegular) : IsConeProper C A := by
  intro huniv
  obtain ⟨e, he⟩ := hC.isSolid
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior e he
  obtain ⟨t, ht, hAt⟩ := hA (Metric.ball (0 : Y) r) (Metric.ball_mem_nhds 0 hr)
  have hmem : -(t • e) ∈ A + (C : Set Y) := by simp [huniv]
  rcases Set.mem_add.mp hmem with ⟨a, ha, c₁, hc₁, hac⟩
  rcases Set.mem_add.mp (hAt ha) with ⟨v, hv, c₂, hc₂, rfl⟩
  rcases Set.mem_smul_set.mp hv with ⟨u, hu, rfl⟩
  have hu_int : e + u ∈ interior (C : Set Y) := hball (by
    rw [Metric.mem_ball, dist_self_add_left]; simpa [Metric.mem_ball] using hu)
  have hsum : t • (e + u) + (c₂ + c₁) = 0 := by
    rw [smul_add, show t • e + t • u + (c₂ + c₁) = t • e + (t • u + c₂ + c₁) by abel, hac,
      add_neg_cancel]
  have hzero_eq : (0 : Y) = (e + u) + t⁻¹ • (c₂ + c₁) := by
    rw [← smul_zero t⁻¹, ← hsum, smul_add, inv_smul_smul₀ ht.ne']
  exact zero_notMem_interior_of_isRegular hC (hzero_eq ▸ interior_add_subset_interior
    (Set.add_mem_add hu_int (C.smul_mem (C.add_mem hc₂ hc₁) (inv_nonneg.mpr ht.le))))
end ConeCompactNormed

/-! ### Dual cone base $B_e^*$ and weak-star compactness -/

section ConeBase
variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E]

/-- A subset `B ⊆ E` is a base of a proper cone `K`. -/
def IsConeBase (K : ProperCone ℝ E) (B : Set E) : Prop :=
  B.Nonempty ∧ Convex ℝ B ∧ B ⊆ (K : Set E) ∧
    (∀ c ∈ K, c ≠ 0 → ∃ t > (0 : ℝ), ∃ b ∈ B, c = t • b) ∧ (0 : E) ∉ closure B
lemma isConeBase_iff {K : ProperCone ℝ E} {B : Set E} :
    IsConeBase K B ↔ B.Nonempty ∧ Convex ℝ B ∧ B ⊆ (K : Set E) ∧
      (∀ c ∈ K, c ≠ 0 → ∃ t > (0 : ℝ), ∃ b ∈ B, c = t • b) ∧ (0 : E) ∉ closure B := .rfl
end ConeBase

section DualBase
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The dual cone base `B_e^* = {f ∈ C^* | f e = 1}` in `StrongDual ℝ Y`. -/
def dualBase (C : ProperCone ℝ Y) (e : Y) : Set (StrongDual ℝ Y) :=
  {f : StrongDual ℝ Y | f ∈ C.strongDual ∧ f e = 1}
lemma dualBase_def (C : ProperCone ℝ Y) (e : Y) :
    dualBase C e = {f : StrongDual ℝ Y | f ∈ C.strongDual ∧ f e = 1} := rfl
@[simp, grind =] lemma mem_dualBase_iff {C : ProperCone ℝ Y} {e : Y} {f : StrongDual ℝ Y} :
    f ∈ dualBase C e ↔ f ∈ C.strongDual ∧ f e = 1 := .rfl

/-- Any nonzero functional `f ∈ C.strongDual` is strictly positive on `interior C`. -/
theorem apply_pos_of_mem_strongDual_of_mem_interior {C : ProperCone ℝ Y}
    {f : StrongDual ℝ Y} {c : Y} (hf : f ∈ C.strongDual) (hf0 : f ≠ 0)
    (hc : c ∈ interior (C : Set Y)) : 0 < f c := by
  have hex : ∃ y : Y, f y ≠ 0 := by by_contra! hall; exact hf0 (ContinuousLinearMap.ext hall)
  obtain ⟨y, hfy⟩ := hex
  let z : Y := if 0 < f y then y else -y
  have hfz : 0 < f z := by
    dsimp [z]; split_ifs with hpos; · exact hpos
    rw [map_neg, neg_pos]; exact lt_of_le_of_ne (le_of_not_gt hpos) hfy
  have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr fun hz0 ↦ by simp [hz0] at hfz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let t : ℝ := r / (2 * ‖z‖)
  have ht : 0 < t := by positivity
  have hnonneg : 0 ≤ f (c - t • z) := hf <| hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le]
    linarith [show t * ‖z‖ = r / 2 by dsimp [t]; field_simp])
  rw [map_sub, map_smul, smul_eq_mul, sub_nonneg] at hnonneg
  exact lt_of_lt_of_le (mul_pos ht hfz) hnonneg

/-- When `e ∈ interior C`, `dualBase C e` is uniformly bounded in operator norm. -/
theorem exists_norm_le_of_mem_dualBase {C : ProperCone ℝ Y} {e : Y}
    (he : e ∈ interior (C : Set Y)) : ∃ M > (0 : ℝ), ∀ f ∈ dualBase C e, ‖f‖ ≤ M := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  refine ⟨δ⁻¹, inv_pos.mpr hδ, fun f hf ↦ ?_⟩
  have hbd : ∀ w : Y, ‖w‖ = 1 → f w ≤ δ⁻¹ := fun w hw ↦ by
    have h0 : 0 ≤ f (e - δ • w) := hf.1 <| hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ.le, hw, mul_one]; exact half_lt_self hr)
    rw [map_sub, map_smul, smul_eq_mul, hf.2, sub_nonneg] at h0
    exact (le_inv_mul_iff₀ hδ).mpr (by linarith) |>.trans_eq (mul_one _)
  refine ContinuousLinearMap.opNorm_le_bound f (inv_nonneg.mpr hδ.le) fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hu_norm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have habs : ‖f (‖x‖⁻¹ • x)‖ ≤ δ⁻¹ := Real.norm_eq_abs _ ▸ abs_le.mpr
    ⟨by linarith [map_neg f (‖x‖⁻¹ • x) ▸ hbd (-(‖x‖⁻¹ • x)) (by rw [norm_neg, hu_norm])],
     hbd _ hu_norm⟩
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)] at habs
  exact (inv_mul_le_iff₀ hx_pos).mp habs |>.trans_eq (mul_comm _ _)

private lemma convex_dualBase (C : ProperCone ℝ Y) (e : Y) : Convex ℝ (dualBase C e) :=
  fun _ hf₁ _ hf₂ _ _ ha hb hab ↦
    ⟨C.strongDual.convex hf₁.1 hf₂.1 ha hb hab, by simp [hf₁.2, hf₂.2, hab]⟩

/-- For a regular cone `C` in a nontrivial real normed space and `e ∈ interior C`, `dualBase C e`
is a cone base of `C.strongDual`. -/
theorem isConeBase_dualBase [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) :
    IsConeBase C.strongDual (dualBase C e) := by
  have hclosed : IsClosed (dualBase C e) := C.strongDual.isClosed.inter
    (isClosed_eq (ContinuousLinearMap.apply ℝ ℝ e).continuous continuous_const)
  refine ⟨?_, convex_dualBase C e, fun _ hf ↦ hf.1, ?_, ?_⟩
  · obtain ⟨f, hfC, hfe_neg⟩ := C.hyperplane_separation_point
      (neg_notMem_of_mem_interior_of_isRegular hC he)
    rw [map_neg, neg_lt_zero] at hfe_neg
    refine ⟨(f e)⁻¹ • f, C.strongDual.smul_mem hfC (inv_nonneg.mpr hfe_neg.le), ?_⟩
    rw [smul_apply, smul_eq_mul, inv_mul_cancel₀ hfe_neg.ne']
  · intro f hf hf0
    have hfe : 0 < f e := apply_pos_of_mem_strongDual_of_mem_interior hf hf0 he
    refine ⟨f e, hfe, (f e)⁻¹ • f, ⟨C.strongDual.smul_mem hf (inv_nonneg.mpr hfe.le), ?_⟩,
      by rw [smul_inv_smul₀ hfe.ne']⟩
    rw [smul_apply, smul_eq_mul, inv_mul_cancel₀ hfe.ne']
  · rw [hclosed.closure_eq]; intro h0
    have h01 : (0 : ℝ) = 1 := by simpa using h0.2
    norm_num at h01

/-- The dual cone base `B_e^*` viewed in `WeakDual ℝ Y` with the weak-star topology. -/
def weakDualBase (C : ProperCone ℝ Y) (e : Y) : Set (WeakDual ℝ Y) :=
  {f : WeakDual ℝ Y | (f : StrongDual ℝ Y) ∈ dualBase C e}
lemma weakDualBase_def (C : ProperCone ℝ Y) (e : Y) :
    weakDualBase C e = {f : WeakDual ℝ Y | (f : StrongDual ℝ Y) ∈ dualBase C e} := rfl
@[simp, grind =] lemma mem_weakDualBase_iff {C : ProperCone ℝ Y} {e : Y} {f : WeakDual ℝ Y} :
    f ∈ weakDualBase C e ↔ (f : StrongDual ℝ Y) ∈ dualBase C e := .rfl

/-- For a regular cone `C` in a nontrivial normed space and `e ∈ interior C`, `weakDualBase C e` is
nonempty. -/
theorem nonempty_weakDualBase [Nontrivial Y] {C : ProperCone ℝ Y} {e : Y}
    (hC : C.IsRegular) (he : e ∈ interior (C : Set Y)) : (weakDualBase C e).Nonempty :=
  let ⟨f, hf⟩ := (isConeBase_dualBase hC he).1; ⟨StrongDual.toWeakDual f, hf⟩

/-- The weak-star dual base `weakDualBase C e` is convex over `ℝ`. -/
theorem convex_weakDualBase (C : ProperCone ℝ Y) (e : Y) : Convex ℝ (weakDualBase C e) :=
  (convex_dualBase C e).linear_preimage WeakDual.toStrongDual.toLinearMap

/-- By the Banach–Alaoglu theorem, `weakDualBase C e` is weak-star compact when `e ∈ interior C`. -/
theorem isCompact_weakDualBase {C : ProperCone ℝ Y} {e : Y}
    (he : e ∈ interior (C : Set Y)) : IsCompact (weakDualBase C e) := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_mem_dualBase he
  have hbdd : Bornology.IsBounded (weakDualBase C e) := by
    rw [show weakDualBase C e = WeakDual.toStrongDual ⁻¹' dualBase C e from rfl,
      WeakDual.isBounded_toStrongDual_preimage_iff_isBounded, isBounded_iff_forall_norm_le]
    exact ⟨M, hM⟩
  have heq : weakDualBase C e =
      (⋂ c : ↥(C : Set Y), {f : WeakDual ℝ Y | 0 ≤ f c.1}) ∩ {f : WeakDual ℝ Y | f e = 1} := by
    ext f; simp only [mem_weakDualBase_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall]; rfl
  refine WeakDual.isCompact_of_bounded_of_closed hbdd (heq ▸ ?_)
  exact (isClosed_iInter fun (c : ↥(C : Set Y)) ↦
    isClosed_Ici.preimage (WeakDual.eval_continuous c.1)).inter
    (isClosed_eq (WeakDual.eval_continuous e) continuous_const)
end DualBase

/-! ### Cone upper sections and set relations -/

section SetRelations
variable {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]

/-- The cone upper section `A_C = ⋂ a ∈ A, ({a} + C)` of a subset `A ⊆ Y`. -/
def coneUpperSection (C : ProperCone ℝ Y) (A : Set Y) : Set Y := ⋂ a ∈ A, ({a} + (C : Set Y))
lemma coneUpperSection_def (C : ProperCone ℝ Y) (A : Set Y) :
    coneUpperSection C A = ⋂ a ∈ A, ({a} + (C : Set Y)) := rfl
@[simp, grind =] lemma mem_coneUpperSection_iff {C : ProperCone ℝ Y} {A : Set Y} {y : Y} :
    y ∈ coneUpperSection C A ↔ ∀ a ∈ A, y - a ∈ C := by
  simp only [coneUpperSection, Set.mem_iInter]
  refine forall₂_congr fun a _ ↦ ⟨fun h ↦ ?_, fun h ↦
    Set.mem_add.mpr ⟨a, rfl, y - a, h, add_sub_cancel a y⟩⟩
  rcases Set.mem_add.mp h with ⟨u, hu, c, hc, rfl⟩
  rw [Set.mem_singleton_iff.mp hu, add_sub_cancel_left]; exact hc

/-- The cone upper section `coneUpperSection C A` is convex for any `A ⊆ Y`. -/
theorem convex_coneUpperSection (C : ProperCone ℝ Y) (A : Set Y) :
    Convex ℝ (coneUpperSection C A) := convex_iInter₂ fun a _ ↦ (convex_singleton a).add C.convex

/-- Set relation `A ≤^h B`: `(coneUpperSection C A ∩ B).Nonempty`. -/
def SetLeH (C : ProperCone ℝ Y) (A B : Set Y) : Prop := (coneUpperSection C A ∩ B).Nonempty
@[simp, grind =] lemma setLeH_iff {C : ProperCone ℝ Y} {A B : Set Y} :
    SetLeH C A B ↔ (coneUpperSection C A ∩ B).Nonempty := .rfl

/-- Lower set less relation `A ≤^l B`: `B ⊆ A + C`. -/
def SetLeL (C : ProperCone ℝ Y) (A B : Set Y) : Prop := B ⊆ A + (C : Set Y)
@[simp, grind =] lemma setLeL_iff {C : ProperCone ℝ Y} {A B : Set Y} :
    SetLeL C A B ↔ B ⊆ A + (C : Set Y) := .rfl

/-- Upper set less relation `A ≤^u B`: `A ⊆ B - C`. -/
def SetLeU (C : ProperCone ℝ Y) (A B : Set Y) : Prop := A ⊆ B - (C : Set Y)
@[simp, grind =] lemma setLeU_iff {C : ProperCone ℝ Y} {A B : Set Y} :
    SetLeU C A B ↔ A ⊆ B - (C : Set Y) := .rfl

/-- Set relation `A ≤^p B`: `A = B ∨ SetLeH C A B`. -/
def SetLeP (C : ProperCone ℝ Y) (A B : Set Y) : Prop := A = B ∨ SetLeH C A B
@[simp, grind =] lemma setLeP_iff {C : ProperCone ℝ Y} {A B : Set Y} :
    SetLeP C A B ↔ A = B ∨ SetLeH C A B := .rfl

/-- Case-split characterization of `SetLeP` matching the piecewise source definition. -/
theorem setLeP_iff_ite {C : ProperCone ℝ Y} {A B : Set Y} [Decidable (A = B)] :
    SetLeP C A B ↔ if A = B then True else SetLeH C A B := by
  by_cases h : A = B <;> simp [SetLeP, h]

/-- Weak lower set less relation `A ≪^l B`: `B ⊆ A + interior C`. -/
def SetLtL (C : ProperCone ℝ Y) (A B : Set Y) : Prop := B ⊆ A + interior (C : Set Y)
@[simp, grind =] lemma setLtL_iff {C : ProperCone ℝ Y} {A B : Set Y} :
    SetLtL C A B ↔ B ⊆ A + interior (C : Set Y) := .rfl

/-- Weak upper set less relation `A ≪^u B`: `A ⊆ B - interior C`. -/
def SetLtU (C : ProperCone ℝ Y) (A B : Set Y) : Prop := A ⊆ B - interior (C : Set Y)
@[simp, grind =] lemma setLtU_iff {C : ProperCone ℝ Y} {A B : Set Y} :
    SetLtU C A B ↔ A ⊆ B - interior (C : Set Y) := .rfl

/-- Weak `p`-set less relation `A ≪^p B`: `((coneUpperSection C A + interior C) ∩ B).Nonempty`. -/
def SetLtP (C : ProperCone ℝ Y) (A B : Set Y) : Prop :=
  ((coneUpperSection C A + interior (C : Set Y)) ∩ B).Nonempty
@[simp, grind =] lemma setLtP_iff {C : ProperCone ℝ Y} {A B : Set Y} :
    SetLtP C A B ↔ ((coneUpperSection C A + interior (C : Set Y)) ∩ B).Nonempty := .rfl

/-- The set relation `SetLeH` is transitive. -/
theorem SetLeH.trans {C : ProperCone ℝ Y} {A B D : Set Y}
    (hab : SetLeH C A B) (hbc : SetLeH C B D) : SetLeH C A D := by
  obtain ⟨x, hxA, hxB⟩ := hab; obtain ⟨y, hyB, hyD⟩ := hbc
  refine ⟨y, mem_coneUpperSection_iff.mpr fun a ha ↦ ?_, hyD⟩
  simpa [sub_add_sub_cancel] using
    C.add_mem (mem_coneUpperSection_iff.mp hyB x hxB) (mem_coneUpperSection_iff.mp hxA a ha)

/-- The set relation `SetLeP` is reflexive. -/
theorem SetLeP.refl {C : ProperCone ℝ Y} (A : Set Y) : SetLeP C A A := Or.inl rfl

/-- The set relation `SetLeP` is transitive. -/
theorem SetLeP.trans {C : ProperCone ℝ Y} {A B D : Set Y}
    (hab : SetLeP C A B) (hbc : SetLeP C B D) : SetLeP C A D := by
  rcases hab with rfl | hab; · exact hbc
  rcases hbc with rfl | hbc; · exact Or.inr hab
  exact Or.inr (hab.trans hbc)
end SetRelations

section ConeUpperSectionNormed
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If `C` is solid and `A` is `negCone C`-bounded, then `coneUpperSection C A` is nonempty. -/
theorem coneUpperSection_nonempty_of_isConeBounded_neg {C : ProperCone ℝ Y} {A : Set Y}
    (hC : C.IsSolid) (hA : IsConeBounded (negCone C) A) : (coneUpperSection C A).Nonempty := by
  obtain ⟨e, he⟩ := hC
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  obtain ⟨t, ht, hAt⟩ := hA (Metric.ball (0 : Y) r) (Metric.ball_mem_nhds 0 hr)
  refine ⟨t • e, mem_coneUpperSection_iff.mpr fun a ha ↦ ?_⟩
  rcases Set.mem_add.mp (hAt ha) with ⟨v, hv, d, hd, rfl⟩
  rcases Set.mem_smul_set.mp hv with ⟨u, hu, rfl⟩
  have heu : e - u ∈ C := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    simpa [Metric.mem_ball] using hu)
  rw [show t • e - (t • u + d) = t • (e - u) + -d by rw [smul_sub]; abel]
  exact C.add_mem (C.smul_mem heu ht.le) (mem_negCone.mp hd)
end ConeUpperSectionNormed

/-! ### Arcwise connectedness, contractibility, and starshaped sets -/

section ArcwiseAndContractible
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset `A ⊆ X` is *arcwise connected* if it is nonempty and every two points in `A` can be
joined by a continuous path `[0, 1] → A`. -/
def IsArcwiseConnectedSet (A : Set X) : Prop :=
  A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A, ∃ φ : C(unitInterval, A), (φ 0 : X) = x ∧ (φ 1 : X) = y
lemma isArcwiseConnectedSet_iff {A : Set X} : IsArcwiseConnectedSet A ↔
    A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A, ∃ φ : C(unitInterval, A), (φ 0 : X) = x ∧ (φ 1 : X) = y := .rfl
@[simp, grind =] theorem isArcwiseConnectedSet_iff_isPathConnected {A : Set X} :
    IsArcwiseConnectedSet A ↔ IsPathConnected A := by
  rw [IsArcwiseConnectedSet, isPathConnected_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  exact ⟨fun ⟨φ, h0, h1⟩ ↦ ⟨⟨⟨fun t ↦ (φ t : X), continuous_subtype_val.comp φ.continuous⟩, h0, h1⟩,
      fun t ↦ (φ t).2⟩,
    fun ⟨γ, hmem⟩ ↦ ⟨⟨fun t ↦ ⟨γ t, hmem t⟩, γ.continuous.subtype_mk hmem⟩, γ.source, γ.target⟩⟩

/-- A subset `A ⊆ X` is *contractible* if `A` is nonempty and admits `x₀ : A` and a continuous map
`H : A × [0, 1] → A` with `H (x, 1) = x` and `H (x, 0) = x₀` for all `x : A`. -/
def IsContractibleSet (A : Set X) : Prop :=
  A.Nonempty ∧ ∃ x₀ : A, ∃ H : C(A × unitInterval, A),
    (∀ x : A, H (x, 1) = x) ∧ (∀ x : A, H (x, 0) = x₀)
lemma isContractibleSet_iff {A : Set X} : IsContractibleSet A ↔ A.Nonempty ∧
    ∃ x₀ : A, ∃ H : C(A × unitInterval, A), (∀ x : A, H (x, 1) = x) ∧ (∀ x : A, H (x, 0) = x₀) :=
  .rfl
@[simp, grind =] theorem isContractibleSet_iff_contractibleSpace {A : Set X} :
    IsContractibleSet A ↔ ContractibleSpace ↥A := by
  rw [IsContractibleSet, contractible_iff_id_nullhomotopic]
  exact ⟨fun ⟨_, x₀, H, h1, h0⟩ ↦ ⟨x₀, ⟨ContinuousMap.Homotopy.symm
      ⟨⟨fun p : unitInterval × ↥A ↦ H (p.2, p.1), H.continuous.comp continuous_swap⟩, h0, h1⟩⟩⟩,
    fun ⟨x₀, ⟨F⟩⟩ ↦ ⟨⟨x₀.1, x₀.2⟩, x₀,
      ⟨fun p : ↥A × unitInterval ↦ F.symm (p.2, p.1), F.symm.continuous.comp continuous_swap⟩,
      fun x ↦ F.symm.apply_one x, fun x ↦ F.symm.apply_zero x⟩⟩

/-- The range of a continuous map `f : A → Y` on an arcwise connected set `A` is arcwise
connected. -/
theorem IsArcwiseConnectedSet.image_subtype {A : Set X} {f : ↥A → Y}
    (hA : IsArcwiseConnectedSet A) (hf : Continuous f) : IsArcwiseConnectedSet (Set.range f) := by
  rcases hA with ⟨⟨x₀, hx₀⟩, hjoin⟩
  refine ⟨⟨f ⟨x₀, hx₀⟩, ⟨x₀, hx₀⟩, rfl⟩, ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  obtain ⟨φ, h0, h1⟩ := hjoin a.1 a.2 b.1 b.2
  exact ⟨⟨fun t ↦ ⟨f (φ t), φ t, rfl⟩, (hf.comp φ.continuous).subtype_mk fun t ↦ ⟨φ t, rfl⟩⟩,
    congrArg f (Subtype.ext h0), congrArg f (Subtype.ext h1)⟩

/-- The image of a path-connected set `A` under a map `f` continuous on `A` is path-connected. -/
theorem isPathConnected_image_of_continuousOn {A : Set X} {f : X → Y}
    (hA : IsPathConnected A) (hf : ContinuousOn f A) : IsPathConnected (f '' A) := hA.image' hf
end ArcwiseAndContractible

section Starshaped
variable {X : Type*} [AddCommMonoid X] [Module ℝ X]

/-- The star kernel `star A` of a subset `A ⊆ X`. -/
def starKernel (A : Set X) : Set X :=
  {x ∈ A | ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ A, t • x + (1 - t) • y ∈ A}
lemma starKernel_def (A : Set X) :
    starKernel A = {x ∈ A | ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ A, t • x + (1 - t) • y ∈ A} := rfl
@[simp, grind =] lemma mem_starKernel_iff {A : Set X} {x : X} :
    x ∈ starKernel A ↔ x ∈ A ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ A, t • x + (1 - t) • y ∈ A := .rfl

/-- Membership in `starKernel A` is equivalent to `x ∈ A ∧ StarConvex ℝ x A`. -/
theorem mem_starKernel_iff_mem_and_starConvex {A : Set X} {x : X} :
    x ∈ starKernel A ↔ x ∈ A ∧ StarConvex ℝ x A := by
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy a b ha hb hab ↦ ?_⟩, fun ⟨hx, hstar⟩ ↦
    ⟨hx, fun t ht y hy ↦ hstar hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩⟩
  rw [eq_sub_of_add_eq' hab]; exact h a ⟨ha, by linarith⟩ y hy

/-- A subset `A ⊆ X` is *starshaped* if its star kernel `starKernel A` is nonempty. -/
def IsStarshaped (A : Set X) : Prop := (starKernel A).Nonempty
@[simp, grind =] lemma isStarshaped_iff {A : Set X} : IsStarshaped A ↔ (starKernel A).Nonempty :=
  .rfl

/-- Every nonempty convex set in a real module is starshaped. -/
theorem isStarshaped_of_convex {A : Set X} (hconv : Convex ℝ A) (hA : A.Nonempty) :
    IsStarshaped A :=
  let ⟨x, hx⟩ := hA; ⟨x, mem_starKernel_iff_mem_and_starConvex.mpr ⟨hx, hconv.starConvex hx⟩⟩
end Starshaped

/-! ### Cone minimal and maximal points -/

section ConeMinMaxPoints
variable {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]

/-- Minimal points `Min(A)` of `A` with respect to `C`: `{a ∈ A | (A - {a}) ∩ (-C) = {0}}`. -/
def coneMinPoints (C : ProperCone ℝ Y) (A : Set Y) : Set Y :=
  {a ∈ A | (A - {a}) ∩ -(C : Set Y) = {0}}
lemma coneMinPoints_def (C : ProperCone ℝ Y) (A : Set Y) :
    coneMinPoints C A = {a ∈ A | (A - {a}) ∩ -(C : Set Y) = {0}} := rfl
@[simp, grind =] lemma mem_coneMinPoints_iff {C : ProperCone ℝ Y} {A : Set Y} {a : Y} :
    a ∈ coneMinPoints C A ↔ a ∈ A ∧ (A - {a}) ∩ -(C : Set Y) = {0} := .rfl

/-- Maximal points `Max(A)` of `A` with respect to `C`: `{a ∈ A | (A - {a}) ∩ C = {0}}`. -/
def coneMaxPoints (C : ProperCone ℝ Y) (A : Set Y) : Set Y :=
  {a ∈ A | (A - {a}) ∩ (C : Set Y) = {0}}
lemma coneMaxPoints_def (C : ProperCone ℝ Y) (A : Set Y) :
    coneMaxPoints C A = {a ∈ A | (A - {a}) ∩ (C : Set Y) = {0}} := rfl
@[simp, grind =] lemma mem_coneMaxPoints_iff {C : ProperCone ℝ Y} {A : Set Y} {a : Y} :
    a ∈ coneMaxPoints C A ↔ a ∈ A ∧ (A - {a}) ∩ (C : Set Y) = {0} := .rfl

/-- Weak minimal points `WMin(A)`: `{a ∈ A | (A - {a}) ∩ (-interior C) = ∅}`. -/
def coneWeakMinPoints (C : ProperCone ℝ Y) (A : Set Y) : Set Y :=
  {a ∈ A | (A - {a}) ∩ -interior (C : Set Y) = ∅}
lemma coneWeakMinPoints_def (C : ProperCone ℝ Y) (A : Set Y) :
    coneWeakMinPoints C A = {a ∈ A | (A - {a}) ∩ -interior (C : Set Y) = ∅} := rfl
@[simp, grind =] lemma mem_coneWeakMinPoints_iff {C : ProperCone ℝ Y} {A : Set Y} {a : Y} :
    a ∈ coneWeakMinPoints C A ↔ a ∈ A ∧ (A - {a}) ∩ -interior (C : Set Y) = ∅ := .rfl

/-- Weak maximal points `WMax(A)`: `{a ∈ A | (A - {a}) ∩ interior C = ∅}`. -/
def coneWeakMaxPoints (C : ProperCone ℝ Y) (A : Set Y) : Set Y :=
  {a ∈ A | (A - {a}) ∩ interior (C : Set Y) = ∅}
lemma coneWeakMaxPoints_def (C : ProperCone ℝ Y) (A : Set Y) :
    coneWeakMaxPoints C A = {a ∈ A | (A - {a}) ∩ interior (C : Set Y) = ∅} := rfl
@[simp, grind =] lemma mem_coneWeakMaxPoints_iff {C : ProperCone ℝ Y} {A : Set Y} {a : Y} :
    a ∈ coneWeakMaxPoints C A ↔ a ∈ A ∧ (A - {a}) ∩ interior (C : Set Y) = ∅ := .rfl
end ConeMinMaxPoints

section ConeMinMaxNormed
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma coneMaxPoints_eq_coneMinPoints_neg (C : ProperCone ℝ Y) (A : Set Y) :
    coneMaxPoints C A = coneMinPoints (negCone C) A := by ext a; simp

private lemma coneWeakMaxPoints_eq_coneWeakMinPoints_neg (C : ProperCone ℝ Y) (A : Set Y) :
    coneWeakMaxPoints C A = coneWeakMinPoints (negCone C) A := by
  ext a; rw [mem_coneWeakMaxPoints_iff, mem_coneWeakMinPoints_iff, interior_negCone C, neg_neg]

/-- Every minimal point of `A` with respect to a salient cone `C` in a nontrivial real normed space
is a weak minimal point of `A`. -/
theorem coneMinPoints_subset_coneWeakMinPoints [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsSalient) {A : Set Y} : coneMinPoints C A ⊆ coneWeakMinPoints C A := by
  rintro a ⟨ha, hmin⟩
  refine ⟨ha, Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzA, hzint⟩ ↦ ?_⟩
  have hzC : z ∈ (A - {a}) ∩ -(C : Set Y) := ⟨hzA, Set.neg_subset_neg.mpr interior_subset hzint⟩
  rw [hmin, Set.mem_singleton_iff] at hzC; subst hzC
  exact zero_notMem_interior_of_isSalient hC (by simpa using hzint)

/-- Every maximal point of `A` with respect to a salient cone `C` in a nontrivial real normed space
is a weak maximal point of `A`. -/
theorem coneMaxPoints_subset_coneWeakMaxPoints [Nontrivial Y] {C : ProperCone ℝ Y}
    (hC : C.IsSalient) {A : Set Y} : coneMaxPoints C A ⊆ coneWeakMaxPoints C A := by
  rw [coneMaxPoints_eq_coneMinPoints_neg, coneWeakMaxPoints_eq_coneWeakMinPoints_neg]
  exact coneMinPoints_subset_coneWeakMinPoints (isSalient_negCone.mpr hC)

private lemma exists_finset_max_of_isChain {α : Type*} (r : α → α → Prop)
    (hrefl : ∀ x, r x x) (htrans : ∀ {x y z}, r x y → r y z → r x z)
    {s : Finset α} (hs : s.Nonempty) (hchain : IsChain r (s : Set α)) :
    ∃ m ∈ s, ∀ x ∈ s, r x m := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ Finset.mem_singleton.mp hx ▸ hrefl a⟩
  | cons a t hat _ ih =>
    obtain ⟨m, hmt, hmax⟩ := ih (hchain.mono fun _ hx ↦ Finset.mem_cons.mpr (Or.inr hx))
    rcases eq_or_ne a m with heq | hne_am
    · refine ⟨m, Finset.mem_cons.mpr (Or.inr hmt), fun x hx ↦ ?_⟩
      rcases Finset.mem_cons.mp hx with rfl | hxt; · rw [heq]; exact hrefl m
      exact hmax x hxt
    · rcases hchain (Finset.mem_cons_self a t) (Finset.mem_cons.mpr (Or.inr hmt)) hne_am with
        ham | hma
      · refine ⟨m, Finset.mem_cons.mpr (Or.inr hmt), fun x hx ↦ ?_⟩
        rcases Finset.mem_cons.mp hx with rfl | hxt; · exact ham
        exact hmax x hxt
      · refine ⟨a, Finset.mem_cons_self a t, fun x hx ↦ ?_⟩
        rcases Finset.mem_cons.mp hx with rfl | hxt; · exact hrefl x
        exact htrans (hmax x hxt) hma

/-- If `C` is salient and `A` is nonempty and `C`-compact, then `coneMinPoints C A` is nonempty. -/
theorem coneMinPoints_nonempty_of_isConeCompact {C : ProperCone ℝ Y} {A : Set Y}
    (hC : C.IsSalient) (hAne : A.Nonempty) (hAcomp : IsConeCompact C A) :
    (coneMinPoints C A).Nonempty := by
  have : Nonempty ↥A := hAne.to_subtype
  let r : ↥A → ↥A → Prop := fun x y ↦ x.1 - y.1 ∈ C
  have hrefl : ∀ x : ↥A, r x x := fun x ↦ by simp [r]
  have htrans : ∀ {x y z : ↥A}, r x y → r y z → r x z := fun hxy hyz ↦ by
    simpa [r, sub_add_sub_cancel] using C.add_mem hxy hyz
  have hchains : ∀ c : Set ↥A, IsChain r c → c.Nonempty → ∃ ub : ↥A, ∀ x ∈ c, r x ub := by
    intro c hc _; by_contra! hno
    let U : ↥c → Set Y := fun x ↦ {z : Y | x.1.1 - z ∉ C}
    have hUC : ∀ x : ↥c, U x + (C : Set Y) ⊆ U x := fun x z hz hmem ↦ by
      rcases Set.mem_add.mp hz with ⟨u, hu, d, hd, rfl⟩
      exact hu (by simpa [sub_add_eq_sub_sub] using C.add_mem hmem hd)
    obtain ⟨t, ht⟩ := hAcomp.elim_finite_subcover U
      (fun _ ↦ C.isClosed.isOpen_compl.preimage (continuous_const.sub continuous_id)) fun a ha ↦
        let ⟨x, hxc, hxna⟩ := hno ⟨a, ha⟩
        Set.mem_iUnion.mpr ⟨⟨x, hxc⟩, Set.mem_add.mpr ⟨a, hxna, 0, C.zero_mem, add_zero a⟩⟩
    have ht_ne : t.Nonempty := by
      obtain ⟨a₀, ha₀⟩ := hAne; rcases Set.mem_iUnion₂.mp (ht ha₀) with ⟨x, hxt, _⟩; exact ⟨x, hxt⟩
    obtain ⟨m, _, hmax⟩ := exists_finset_max_of_isChain (fun x y : ↥c ↦ r x.1 y.1)
      (fun x ↦ hrefl x.1) (fun hxy hyz ↦ htrans hxy hyz) ht_ne
      (fun x _ y _ hne ↦ hc x.2 y.2 fun heq ↦ hne (Subtype.ext heq))
    rcases Set.mem_iUnion₂.mp (ht m.1.2) with ⟨x, hxt, hxm⟩
    exact (hUC x hxm) (hmax x hxt)
  obtain ⟨m, hm⟩ := exists_maximal_of_nonempty_chains_bounded hchains htrans
  refine ⟨m.1, m.2, Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hzA, hznC⟩
    rcases Set.mem_sub.mp hzA with ⟨b, hb, w, hw, rfl⟩
    rw [Set.mem_singleton_iff.mp hw] at hznC ⊢
    have hmb : m.1 - b ∈ C := by simpa using Set.mem_neg.mp hznC
    exact Set.mem_singleton_iff.mpr (hC (hm ⟨b, hb⟩ hmb) (by simpa using hmb))
  · rw [Set.singleton_subset_iff]
    exact ⟨Set.mem_sub.mpr ⟨m.1, m.2, m.1, rfl, sub_self m.1⟩, by simp⟩

/-- If `C` is salient and `A` is nonempty and `negCone C`-compact, then `coneMaxPoints C A` is
nonempty. -/
theorem coneMaxPoints_nonempty_of_isConeCompact {C : ProperCone ℝ Y} {A : Set Y}
    (hC : C.IsSalient) (hAne : A.Nonempty) (hAcomp : IsConeCompact (negCone C) A) :
    (coneMaxPoints C A).Nonempty := by
  rw [coneMaxPoints_eq_coneMinPoints_neg]
  exact coneMinPoints_nonempty_of_isConeCompact (isSalient_negCone.mpr hC) hAne hAcomp
end ConeMinMaxNormed

/-! ### Solution sets, generalized cone-convexity, and set-valued cone-continuity -/

section SolutionSetsAndConvexlike
variable {X Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]

/-- `l`-minimal solution set `E_l(F, K)` of `min_{x ∈ K} F(x)`. -/
def lMinimalSolSet (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) : Set X :=
  {x₀ ∈ K | ∀ x ∈ K, SetLeL C (F x) (F x₀) → SetLeL C (F x₀) (F x)}
lemma lMinimalSolSet_def (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) :
    lMinimalSolSet C F K = {x₀ ∈ K | ∀ x ∈ K, SetLeL C (F x) (F x₀) → SetLeL C (F x₀) (F x)} := rfl
@[simp, grind =] lemma mem_lMinimalSolSet {C : ProperCone ℝ Y} {F : X → Set Y} {K : Set X}
    {x₀ : X} : x₀ ∈ lMinimalSolSet C F K ↔
      x₀ ∈ K ∧ ∀ x ∈ K, SetLeL C (F x) (F x₀) → SetLeL C (F x₀) (F x) := .rfl

/-- Weak `l`-minimal solution set `W_l(F, K)` of `min_{x ∈ K} F(x)`. -/
def lWeakMinimalSolSet (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) : Set X :=
  {x₀ ∈ K | ∀ x ∈ K, SetLtL C (F x) (F x₀) → SetLtL C (F x₀) (F x)}
lemma lWeakMinimalSolSet_def (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) :
    lWeakMinimalSolSet C F K =
      {x₀ ∈ K | ∀ x ∈ K, SetLtL C (F x) (F x₀) → SetLtL C (F x₀) (F x)} := rfl
@[simp, grind =] lemma mem_lWeakMinimalSolSet {C : ProperCone ℝ Y} {F : X → Set Y} {K : Set X}
    {x₀ : X} : x₀ ∈ lWeakMinimalSolSet C F K ↔
      x₀ ∈ K ∧ ∀ x ∈ K, SetLtL C (F x) (F x₀) → SetLtL C (F x₀) (F x) := .rfl

/-- `u`-minimal solution set `E_u(F, K)` of `min_{x ∈ K} F(x)`. -/
def uMinimalSolSet (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) : Set X :=
  {x₀ ∈ K | ∀ x ∈ K, SetLeU C (F x) (F x₀) → SetLeU C (F x₀) (F x)}
lemma uMinimalSolSet_def (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) :
    uMinimalSolSet C F K = {x₀ ∈ K | ∀ x ∈ K, SetLeU C (F x) (F x₀) → SetLeU C (F x₀) (F x)} := rfl
@[simp, grind =] lemma mem_uMinimalSolSet {C : ProperCone ℝ Y} {F : X → Set Y} {K : Set X}
    {x₀ : X} : x₀ ∈ uMinimalSolSet C F K ↔
      x₀ ∈ K ∧ ∀ x ∈ K, SetLeU C (F x) (F x₀) → SetLeU C (F x₀) (F x) := .rfl

/-- Weak `u`-minimal solution set `W_u(F, K)` of `min_{x ∈ K} F(x)`. -/
def uWeakMinimalSolSet (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) : Set X :=
  {x₀ ∈ K | ∀ x ∈ K, SetLtU C (F x) (F x₀) → SetLtU C (F x₀) (F x)}
lemma uWeakMinimalSolSet_def (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) :
    uWeakMinimalSolSet C F K =
      {x₀ ∈ K | ∀ x ∈ K, SetLtU C (F x) (F x₀) → SetLtU C (F x₀) (F x)} := rfl
@[simp, grind =] lemma mem_uWeakMinimalSolSet {C : ProperCone ℝ Y} {F : X → Set Y} {K : Set X}
    {x₀ : X} : x₀ ∈ uWeakMinimalSolSet C F K ↔
      x₀ ∈ K ∧ ∀ x ∈ K, SetLtU C (F x) (F x₀) → SetLtU C (F x₀) (F x) := .rfl

/-- `p`-minimal solution set `E_p(F, K)` of `min_{x ∈ K} F(x)`. -/
def pMinimalSolSet (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) : Set X :=
  {x₀ ∈ K | ∀ x ∈ K, SetLeP C (F x) (F x₀) → SetLeP C (F x₀) (F x)}
lemma pMinimalSolSet_def (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) :
    pMinimalSolSet C F K = {x₀ ∈ K | ∀ x ∈ K, SetLeP C (F x) (F x₀) → SetLeP C (F x₀) (F x)} := rfl
@[simp, grind =] lemma mem_pMinimalSolSet {C : ProperCone ℝ Y} {F : X → Set Y} {K : Set X}
    {x₀ : X} : x₀ ∈ pMinimalSolSet C F K ↔
      x₀ ∈ K ∧ ∀ x ∈ K, SetLeP C (F x) (F x₀) → SetLeP C (F x₀) (F x) := .rfl

/-- Weak `p`-minimal solution set `W_p(F, K)` of `min_{x ∈ K} F(x)`. -/
def pWeakMinimalSolSet (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) : Set X :=
  {x₀ ∈ K | ∀ x ∈ K, SetLtP C (F x) (F x₀) → SetLtP C (F x₀) (F x)}
lemma pWeakMinimalSolSet_def (C : ProperCone ℝ Y) (F : X → Set Y) (K : Set X) :
    pWeakMinimalSolSet C F K =
      {x₀ ∈ K | ∀ x ∈ K, SetLtP C (F x) (F x₀) → SetLtP C (F x₀) (F x)} := rfl
@[simp, grind =] lemma mem_pWeakMinimalSolSet {C : ProperCone ℝ Y} {F : X → Set Y} {K : Set X}
    {x₀ : X} : x₀ ∈ pWeakMinimalSolSet C F K ↔
      x₀ ∈ K ∧ ∀ x ∈ K, SetLtP C (F x) (F x₀) → SetLtP C (F x₀) (F x) := .rfl

/-- A set-valued map `Φ` is `l`-`C`-convexlike on `D`. -/
def IsLConeConvexlikeOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (D : Set X) : Prop :=
  ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x₃ ∈ D, SetLeL C (Φ x₃) (t • Φ x₁ + (1 - t) • Φ x₂)
lemma isLConeConvexlikeOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {D : Set X} :
    IsLConeConvexlikeOn C Φ D ↔ ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ x₃ ∈ D, SetLeL C (Φ x₃) (t • Φ x₁ + (1 - t) • Φ x₂) := .rfl

/-- A set-valued map `Φ` is strictly `l`-`C`-convexlike on `D`. -/
def IsStrictlyLConeConvexlikeOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (D : Set X) : Prop :=
  ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ → ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x₃ ∈ D,
    SetLtL C (Φ x₃) (t • Φ x₁ + (1 - t) • Φ x₂)
lemma isStrictlyLConeConvexlikeOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {D : Set X} :
    IsStrictlyLConeConvexlikeOn C Φ D ↔ ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ x₃ ∈ D, SetLtL C (Φ x₃) (t • Φ x₁ + (1 - t) • Φ x₂) := .rfl

/-- A set-valued map `Φ` is strictly quasi `l`-`C`-convexlike on `D`. -/
def IsStrictlyQuasiLConeConvexlikeOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (D : Set X) : Prop :=
  ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ → ∃ x₃ ∈ D, ∃ t₀ ∈ Set.Icc (0 : ℝ) 1,
    SetLtL C (Φ x₃) (t₀ • Φ x₁ + (1 - t₀) • Φ x₂)
lemma isStrictlyQuasiLConeConvexlikeOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {D : Set X} :
    IsStrictlyQuasiLConeConvexlikeOn C Φ D ↔ ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ →
      ∃ x₃ ∈ D, ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, SetLtL C (Φ x₃) (t₀ • Φ x₁ + (1 - t₀) • Φ x₂) := .rfl

/-- A set-valued map `Φ` is `u`-`C`-convexlike on `D`. -/
def IsUConeConvexlikeOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (D : Set X) : Prop :=
  ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x₃ ∈ D, SetLeU C (Φ x₃) (t • Φ x₁ + (1 - t) • Φ x₂)
lemma isUConeConvexlikeOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {D : Set X} :
    IsUConeConvexlikeOn C Φ D ↔ ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ x₃ ∈ D, SetLeU C (Φ x₃) (t • Φ x₁ + (1 - t) • Φ x₂) := .rfl

/-- A set-valued map `Φ` is strictly `u`-`C`-convexlike on `D`. -/
def IsStrictlyUConeConvexlikeOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (D : Set X) : Prop :=
  ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ → ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x₃ ∈ D,
    SetLtU C (Φ x₃) (t • Φ x₁ + (1 - t) • Φ x₂)
lemma isStrictlyUConeConvexlikeOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {D : Set X} :
    IsStrictlyUConeConvexlikeOn C Φ D ↔ ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ x₃ ∈ D, SetLtU C (Φ x₃) (t • Φ x₁ + (1 - t) • Φ x₂) := .rfl

/-- A set-valued map `Φ` is strictly quasi `u`-`C`-convexlike on `D`. -/
def IsStrictlyQuasiUConeConvexlikeOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (D : Set X) : Prop :=
  ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ → ∃ x₃ ∈ D, ∃ t₀ ∈ Set.Icc (0 : ℝ) 1,
    SetLtU C (Φ x₃) (t₀ • Φ x₁ + (1 - t₀) • Φ x₂)
lemma isStrictlyQuasiUConeConvexlikeOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {D : Set X} :
    IsStrictlyQuasiUConeConvexlikeOn C Φ D ↔ ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ →
      ∃ x₃ ∈ D, ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, SetLtU C (Φ x₃) (t₀ • Φ x₁ + (1 - t₀) • Φ x₂) := .rfl

/-- A set-valued map `Φ` is `p`-`C`-convexlike on `D`. -/
def IsPConeConvexlikeOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (D : Set X) : Prop :=
  ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x₃ ∈ D, SetLeP C (Φ x₃) (t • Φ x₁ + (1 - t) • Φ x₂)
lemma isPConeConvexlikeOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {D : Set X} :
    IsPConeConvexlikeOn C Φ D ↔ ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ x₃ ∈ D, SetLeP C (Φ x₃) (t • Φ x₁ + (1 - t) • Φ x₂) := .rfl

/-- A set-valued map `Φ` is strictly `p`-`C`-convexlike on `D`. -/
def IsStrictlyPConeConvexlikeOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (D : Set X) : Prop :=
  ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ → ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x₃ ∈ D,
    SetLtP C (Φ x₃) (t • Φ x₁ + (1 - t) • Φ x₂)
lemma isStrictlyPConeConvexlikeOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {D : Set X} :
    IsStrictlyPConeConvexlikeOn C Φ D ↔ ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ x₃ ∈ D, SetLtP C (Φ x₃) (t • Φ x₁ + (1 - t) • Φ x₂) := .rfl

/-- A set-valued map `Φ` is strictly quasi `p`-`C`-convexlike on `D`. -/
def IsStrictlyQuasiPConeConvexlikeOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (D : Set X) : Prop :=
  ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ → ∃ x₃ ∈ D, ∃ t₀ ∈ Set.Icc (0 : ℝ) 1,
    SetLtP C (Φ x₃) (t₀ • Φ x₁ + (1 - t₀) • Φ x₂)
lemma isStrictlyQuasiPConeConvexlikeOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {D : Set X} :
    IsStrictlyQuasiPConeConvexlikeOn C Φ D ↔ ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ →
      ∃ x₃ ∈ D, ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, SetLtP C (Φ x₃) (t₀ • Φ x₁ + (1 - t₀) • Φ x₂) := .rfl
end SolutionSetsAndConvexlike

section NaturallyQuasiConeConvex
variable {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
  [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]

/-- A set-valued map `Φ` is *naturally quasi `C`-convex* on `D`. -/
def IsNaturallyQuasiConeConvexOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (D : Set X) : Prop :=
  ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ r ∈ Set.Icc (0 : ℝ) 1,
    r • Φ x₁ + (1 - r) • Φ x₂ ⊆ Φ (t • x₁ + (1 - t) • x₂) + (C : Set Y)
lemma isNaturallyQuasiConeConvexOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {D : Set X} :
    IsNaturallyQuasiConeConvexOn C Φ D ↔ ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ r ∈ Set.Icc (0 : ℝ) 1,
        r • Φ x₁ + (1 - r) • Φ x₂ ⊆ Φ (t • x₁ + (1 - t) • x₂) + (C : Set Y) := .rfl

/-- A set-valued map `Φ` is *strictly naturally quasi `C`-convex* on `D`. -/
def IsStrictlyNaturallyQuasiConeConvexOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (D : Set X) : Prop :=
  ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ → ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ r ∈ Set.Icc (0 : ℝ) 1,
    r • Φ x₁ + (1 - r) • Φ x₂ ⊆ Φ (t • x₁ + (1 - t) • x₂) + interior (C : Set Y)
lemma isStrictlyNaturallyQuasiConeConvexOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {D : Set X} :
    IsStrictlyNaturallyQuasiConeConvexOn C Φ D ↔ ∀ x₁ ∈ D, ∀ x₂ ∈ D, x₁ ≠ x₂ →
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ r ∈ Set.Icc (0 : ℝ) 1,
        r • Φ x₁ + (1 - r) • Φ x₂ ⊆ Φ (t • x₁ + (1 - t) • x₂) + interior (C : Set Y) := .rfl

/-- Every set-valued map that is strictly naturally quasi `C`-convex on a convex set `D` is strictly
quasi `l`-`C`-convexlike on `D`. -/
theorem IsStrictlyNaturallyQuasiConeConvexOn.isStrictlyQuasiLConeConvexlikeOn
    {C : ProperCone ℝ Y} {Φ : X → Set Y} {D : Set X}
    (hΦ : IsStrictlyNaturallyQuasiConeConvexOn C Φ D) (hD : Convex ℝ D) :
    IsStrictlyQuasiLConeConvexlikeOn C Φ D := fun x₁ hx₁ x₂ hx₂ hne ↦
  let ⟨r, hr, hsub⟩ := hΦ x₁ hx₁ x₂ hx₂ hne (1 / 2) ⟨by norm_num, by norm_num⟩
  ⟨(1 / 2 : ℝ) • x₁ + (1 - 1 / 2 : ℝ) • x₂,
    hD hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num), r, hr, hsub⟩
end NaturallyQuasiConeConvex

/-! ### Set-valued and cone-valued semicontinuity and continuity -/

section SetValuedContinuity
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Upper semicontinuity of `Φ` within `T` at `u₀`. -/
def IsSetUSCWithinAt (Φ : X → Set Y) (T : Set X) (u₀ : X) : Prop :=
  ∀ V ∈ 𝓝ˢ (Φ u₀), ∀ᶠ u in 𝓝[T] u₀, Φ u ⊆ V
lemma isSetUSCWithinAt_iff {Φ : X → Set Y} {T : Set X} {u₀ : X} :
    IsSetUSCWithinAt Φ T u₀ ↔ ∀ V ∈ 𝓝ˢ (Φ u₀), ∀ᶠ u in 𝓝[T] u₀, Φ u ⊆ V := .rfl

/-- Lower semicontinuity of `Φ` within `T` at `u₀`. -/
def IsSetLSCWithinAt (Φ : X → Set Y) (T : Set X) (u₀ : X) : Prop :=
  ∀ y ∈ Φ u₀, ∀ V ∈ 𝓝 y, ∀ᶠ u in 𝓝[T] u₀, (Φ u ∩ V).Nonempty
lemma isSetLSCWithinAt_iff {Φ : X → Set Y} {T : Set X} {u₀ : X} :
    IsSetLSCWithinAt Φ T u₀ ↔ ∀ y ∈ Φ u₀, ∀ V ∈ 𝓝 y, ∀ᶠ u in 𝓝[T] u₀, (Φ u ∩ V).Nonempty := .rfl

/-- Ambient upper semicontinuity of `Φ` at `u₀`. -/
def IsSetUSCAt (Φ : X → Set Y) (u₀ : X) : Prop := ∀ V ∈ 𝓝ˢ (Φ u₀), ∀ᶠ u in 𝓝 u₀, Φ u ⊆ V
lemma isSetUSCAt_iff {Φ : X → Set Y} {u₀ : X} :
    IsSetUSCAt Φ u₀ ↔ ∀ V ∈ 𝓝ˢ (Φ u₀), ∀ᶠ u in 𝓝 u₀, Φ u ⊆ V := .rfl

/-- Ambient lower semicontinuity of `Φ` at `u₀`. -/
def IsSetLSCAt (Φ : X → Set Y) (u₀ : X) : Prop :=
  ∀ y ∈ Φ u₀, ∀ V ∈ 𝓝 y, ∀ᶠ u in 𝓝 u₀, (Φ u ∩ V).Nonempty
lemma isSetLSCAt_iff {Φ : X → Set Y} {u₀ : X} :
    IsSetLSCAt Φ u₀ ↔ ∀ y ∈ Φ u₀, ∀ V ∈ 𝓝 y, ∀ᶠ u in 𝓝 u₀, (Φ u ∩ V).Nonempty := .rfl

/-- Ambient set-valued continuity of `Φ` at `u₀`. -/
def IsSetContinuousAt (Φ : X → Set Y) (u₀ : X) : Prop := IsSetUSCAt Φ u₀ ∧ IsSetLSCAt Φ u₀
@[simp, grind =] lemma isSetContinuousAt_iff {Φ : X → Set Y} {u₀ : X} :
    IsSetContinuousAt Φ u₀ ↔ IsSetUSCAt Φ u₀ ∧ IsSetLSCAt Φ u₀ := .rfl

/-- Upper semicontinuity of `Φ` on `T ⊆ X`. -/
def IsSetUSCOn (Φ : X → Set Y) (T : Set X) : Prop := ∀ u₀ ∈ T, IsSetUSCWithinAt Φ T u₀
lemma isSetUSCOn_iff {Φ : X → Set Y} {T : Set X} :
    IsSetUSCOn Φ T ↔ ∀ u₀ ∈ T, IsSetUSCWithinAt Φ T u₀ := .rfl

/-- Lower semicontinuity of `Φ` on `T ⊆ X`. -/
def IsSetLSCOn (Φ : X → Set Y) (T : Set X) : Prop := ∀ u₀ ∈ T, IsSetLSCWithinAt Φ T u₀
lemma isSetLSCOn_iff {Φ : X → Set Y} {T : Set X} :
    IsSetLSCOn Φ T ↔ ∀ u₀ ∈ T, IsSetLSCWithinAt Φ T u₀ := .rfl

/-- Set-valued continuity of `Φ` on `T ⊆ X`. -/
def IsSetContinuousOn (Φ : X → Set Y) (T : Set X) : Prop := IsSetUSCOn Φ T ∧ IsSetLSCOn Φ T
@[simp, grind =] lemma isSetContinuousOn_iff {Φ : X → Set Y} {T : Set X} :
    IsSetContinuousOn Φ T ↔ IsSetUSCOn Φ T ∧ IsSetLSCOn Φ T := .rfl
end SetValuedContinuity

section ConeValuedContinuity
variable {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y] [TopologicalSpace Y] [Module ℝ Y]

/-- `C`-upper semicontinuity of `Φ` within `T` at `u₀`. -/
def IsConeUSCWithinAt (C : ProperCone ℝ Y) (Φ : X → Set Y) (T : Set X) (u₀ : X) : Prop :=
  ∀ V ∈ 𝓝ˢ (Φ u₀), ∀ᶠ u in 𝓝[T] u₀, Φ u ⊆ V + (C : Set Y)
lemma isConeUSCWithinAt_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {T : Set X} {u₀ : X} :
    IsConeUSCWithinAt C Φ T u₀ ↔ ∀ V ∈ 𝓝ˢ (Φ u₀), ∀ᶠ u in 𝓝[T] u₀, Φ u ⊆ V + (C : Set Y) := .rfl

/-- `C`-lower semicontinuity of `Φ` within `T` at `u₀`. -/
def IsConeLSCWithinAt (C : ProperCone ℝ Y) (Φ : X → Set Y) (T : Set X) (u₀ : X) : Prop :=
  ∀ y ∈ Φ u₀, ∀ V ∈ 𝓝 y, ∀ᶠ u in 𝓝[T] u₀, (Φ u ∩ (V - (C : Set Y))).Nonempty
lemma isConeLSCWithinAt_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {T : Set X} {u₀ : X} :
    IsConeLSCWithinAt C Φ T u₀ ↔
      ∀ y ∈ Φ u₀, ∀ V ∈ 𝓝 y, ∀ᶠ u in 𝓝[T] u₀, (Φ u ∩ (V - (C : Set Y))).Nonempty := .rfl

/-- Ambient `C`-upper semicontinuity of `Φ` at `u₀`. -/
def IsConeUSCAt (C : ProperCone ℝ Y) (Φ : X → Set Y) (u₀ : X) : Prop :=
  ∀ V ∈ 𝓝ˢ (Φ u₀), ∀ᶠ u in 𝓝 u₀, Φ u ⊆ V + (C : Set Y)
lemma isConeUSCAt_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {u₀ : X} :
    IsConeUSCAt C Φ u₀ ↔ ∀ V ∈ 𝓝ˢ (Φ u₀), ∀ᶠ u in 𝓝 u₀, Φ u ⊆ V + (C : Set Y) := .rfl

/-- Ambient `C`-lower semicontinuity of `Φ` at `u₀`. -/
def IsConeLSCAt (C : ProperCone ℝ Y) (Φ : X → Set Y) (u₀ : X) : Prop :=
  ∀ y ∈ Φ u₀, ∀ V ∈ 𝓝 y, ∀ᶠ u in 𝓝 u₀, (Φ u ∩ (V - (C : Set Y))).Nonempty
lemma isConeLSCAt_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {u₀ : X} :
    IsConeLSCAt C Φ u₀ ↔
      ∀ y ∈ Φ u₀, ∀ V ∈ 𝓝 y, ∀ᶠ u in 𝓝 u₀, (Φ u ∩ (V - (C : Set Y))).Nonempty := .rfl

/-- Ambient `C`-continuity of `Φ` at `u₀`. -/
def IsConeContinuousAt (C : ProperCone ℝ Y) (Φ : X → Set Y) (u₀ : X) : Prop :=
  IsConeUSCAt C Φ u₀ ∧ IsConeLSCAt C Φ u₀
@[simp, grind =] lemma isConeContinuousAt_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {u₀ : X} :
    IsConeContinuousAt C Φ u₀ ↔ IsConeUSCAt C Φ u₀ ∧ IsConeLSCAt C Φ u₀ := .rfl

/-- `C`-upper semicontinuity of `Φ` on `T ⊆ X`. -/
def IsConeUSCOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (T : Set X) : Prop :=
  ∀ u₀ ∈ T, IsConeUSCWithinAt C Φ T u₀
lemma isConeUSCOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {T : Set X} :
    IsConeUSCOn C Φ T ↔ ∀ u₀ ∈ T, IsConeUSCWithinAt C Φ T u₀ := .rfl

/-- `C`-lower semicontinuity of `Φ` on `T ⊆ X`. -/
def IsConeLSCOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (T : Set X) : Prop :=
  ∀ u₀ ∈ T, IsConeLSCWithinAt C Φ T u₀
lemma isConeLSCOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {T : Set X} :
    IsConeLSCOn C Φ T ↔ ∀ u₀ ∈ T, IsConeLSCWithinAt C Φ T u₀ := .rfl

/-- `C`-continuity of `Φ` on `T ⊆ X`. -/
def IsConeContinuousOn (C : ProperCone ℝ Y) (Φ : X → Set Y) (T : Set X) : Prop :=
  IsConeUSCOn C Φ T ∧ IsConeLSCOn C Φ T
@[simp, grind =] lemma isConeContinuousOn_iff {C : ProperCone ℝ Y} {Φ : X → Set Y} {T : Set X} :
    IsConeContinuousOn C Φ T ↔ IsConeUSCOn C Φ T ∧ IsConeLSCOn C Φ T := .rfl

/-- Ambient set-valued continuity at `u₀` implies ambient `C`-continuity at `u₀`. -/
theorem IsSetContinuousAt.isConeContinuousAt {Φ : X → Set Y} {u₀ : X}
    (h : IsSetContinuousAt Φ u₀) (C : ProperCone ℝ Y) : IsConeContinuousAt C Φ u₀ :=
  ⟨fun V hV ↦ (h.1 V hV).mono fun _ hu y hy ↦ Set.mem_add.mpr ⟨y, hu hy, 0, C.zero_mem, add_zero y⟩,
   fun y hy V hV ↦ (h.2 y hy V hV).mono fun _ ⟨z, hzΦ, hzV⟩ ↦
     ⟨z, hzΦ, Set.mem_sub.mpr ⟨z, hzV, 0, C.zero_mem, sub_zero z⟩⟩⟩

/-- Set-valued continuity on `T` implies `C`-continuity on `T`. -/
theorem IsSetContinuousOn.isConeContinuousOn {Φ : X → Set Y} {T : Set X}
    (h : IsSetContinuousOn Φ T) (C : ProperCone ℝ Y) : IsConeContinuousOn C Φ T :=
  ⟨fun u₀ hu₀ V hV ↦ (h.1 u₀ hu₀ V hV).mono fun _ hu y hy ↦
     Set.mem_add.mpr ⟨y, hu hy, 0, C.zero_mem, add_zero y⟩,
   fun u₀ hu₀ y hy V hV ↦ (h.2 u₀ hu₀ y hy V hV).mono fun _ ⟨z, hzΦ, hzV⟩ ↦
     ⟨z, hzΦ, Set.mem_sub.mpr ⟨z, hzV, 0, C.zero_mem, sub_zero z⟩⟩⟩
end ConeValuedContinuity

/-! ### Weak minimal solution characterizations and equality with minimal solution sets -/

section WeakAndMinimalSolutionComparison
variable {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma not_subset_self_add_interior_of_isConeCompact [Nontrivial Y]
    {C : ProperCone ℝ Y} (hC : C.IsSalient) {A : Set Y}
    (hne : A.Nonempty) (hcomp : IsConeCompact C A) : ¬ (A ⊆ A + interior (C : Set Y)) := by
  intro hsub
  obtain ⟨a₀, ha₀⟩ := coneMinPoints_nonempty_of_isConeCompact hC hne hcomp
  have ha₀w : a₀ ∈ coneWeakMinPoints C A := coneMinPoints_subset_coneWeakMinPoints hC ha₀
  rcases Set.mem_add.mp (hsub ha₀.1) with ⟨b, hb, c, hc, hbc⟩
  have hmem : b - a₀ ∈ (A - {a₀}) ∩ -interior (C : Set Y) :=
    ⟨Set.mem_sub.mpr ⟨b, hb, a₀, rfl, rfl⟩,
     by rw [Set.mem_neg, neg_sub, ← eq_sub_iff_add_eq'.mpr hbc]; exact hc⟩
  rw [ha₀w.2] at hmem; exact hmem

private lemma not_subset_self_sub_interior_of_isConeCompact [Nontrivial Y]
    {C : ProperCone ℝ Y} (hC : C.IsSalient) {A : Set Y}
    (hne : A.Nonempty) (hcomp : IsConeCompact (negCone C) A) : ¬ (A ⊆ A - interior (C : Set Y)) :=
    by
  rw [sub_eq_add_neg, ← interior_negCone C]
  exact not_subset_self_add_interior_of_isConeCompact (isSalient_negCone.mpr hC) hne hcomp

/-- If `x₀ ∈ K` and `F x₀` is nonempty and `C`-compact, then `x₀ ∈ lWeakMinimalSolSet C F K` if and
only if no `y ∈ K` satisfies `SetLtL C (F y) (F x₀)`. -/
theorem mem_lWeakMinimalSolSet_iff [Nontrivial Y] {C : ProperCone ℝ Y}
    {F : X → Set Y} {K : Set X} {x₀ : X} (hC : C.IsSalient)
    (hx₀ : x₀ ∈ K) (hne : (F x₀).Nonempty) (hcomp : IsConeCompact C (F x₀)) :
    x₀ ∈ lWeakMinimalSolSet C F K ↔ ¬ ∃ y ∈ K, SetLtL C (F y) (F x₀) := by
  refine ⟨fun hw ⟨y, hy, hlt⟩ ↦ ?_, fun hno ↦ ⟨hx₀, fun x hx hlt ↦ (hno ⟨x, hx, hlt⟩).elim⟩⟩
  refine not_subset_self_add_interior_of_isConeCompact hC hne hcomp fun a ha ↦ ?_
  rcases Set.mem_add.mp (hlt ha) with ⟨b, hb, c₁, hc₁, rfl⟩
  rcases Set.mem_add.mp (hw.2 y hy hlt hb) with ⟨a₁, ha₁, c₂, hc₂, rfl⟩
  exact Set.mem_add.mpr ⟨a₁, ha₁, c₂ + c₁,
    interior_add_subset_interior (Set.add_mem_add hc₂ (interior_subset hc₁)),
    (add_assoc a₁ c₂ c₁).symm⟩

/-- If `x₀ ∈ K` and `F x₀` is nonempty and `negCone C`-compact, then `x₀ ∈ uWeakMinimalSolSet C F K`
if
and only if no `y ∈ K` satisfies `SetLtU C (F y) (F x₀)`. -/
theorem mem_uWeakMinimalSolSet_iff [Nontrivial Y] {C : ProperCone ℝ Y}
    {F : X → Set Y} {K : Set X} {x₀ : X} (hC : C.IsSalient)
    (hx₀ : x₀ ∈ K) (hne : (F x₀).Nonempty) (hcomp : IsConeCompact (negCone C) (F x₀)) :
    x₀ ∈ uWeakMinimalSolSet C F K ↔ ¬ ∃ y ∈ K, SetLtU C (F y) (F x₀) := by
  refine ⟨fun hw ⟨y, hy, hlt⟩ ↦ ?_, fun hno ↦ ⟨hx₀, fun x hx hlt ↦ (hno ⟨x, hx, hlt⟩).elim⟩⟩
  refine not_subset_self_sub_interior_of_isConeCompact hC hne hcomp fun a ha ↦ ?_
  rcases Set.mem_sub.mp (hw.2 y hy hlt ha) with ⟨b, hb, c₁, hc₁, rfl⟩
  rcases Set.mem_sub.mp (hlt hb) with ⟨a₁, ha₁, c₂, hc₂, rfl⟩
  exact Set.mem_sub.mpr ⟨a₁, ha₁, c₂ + c₁,
    interior_add_subset_interior (Set.add_mem_add hc₂ (interior_subset hc₁)), by abel⟩

/-- If `F` is strictly quasi `l`-`C`-convexlike on `K` with nonempty `C`-compact values, then the
weak `l`-minimal solution set coincides with the `l`-minimal solution set. -/
theorem lWeakMinimalSolSet_eq_lMinimalSolSet [Nontrivial Y] {C : ProperCone ℝ Y}
    {F : X → Set Y} {K : Set X} (hC : C.IsSalient)
    (hconv : IsStrictlyQuasiLConeConvexlikeOn C F K)
    (hne : ∀ x ∈ K, (F x).Nonempty) (hcomp : ∀ x ∈ K, IsConeCompact C (F x)) :
    lWeakMinimalSolSet C F K = lMinimalSolSet C F K := by
  refine Set.Subset.antisymm ?_ fun x₀ hx₀ ↦ ?_
  · intro x₀ hx₀
    refine ⟨hx₀.1, fun x hx hle ↦ ?_⟩
    rcases eq_or_ne x x₀ with rfl | hxne
    · exact fun a ha ↦ Set.mem_add.mpr ⟨a, ha, 0, C.zero_mem, add_zero a⟩
    · exfalso
      obtain ⟨z₀, hz₀, t, ht, hlt⟩ := hconv x hx x₀ hx₀.1 hxne
      have hlt_z₀ : SetLtL C (F z₀) (F x₀) := fun u hu ↦ by
        rcases Set.mem_add.mp (hle hu) with ⟨v, hv, c₀, hc₀, rfl⟩
        rcases Set.mem_add.mp (hlt (Set.add_mem_add (Set.smul_mem_smul_set hv)
          (Set.smul_mem_smul_set hu))) with ⟨w, hw, d, hd, hwd⟩
        refine Set.mem_add.mpr ⟨w, hw, d + t • c₀,
          interior_add_subset_interior (Set.add_mem_add hd (C.smul_mem hc₀ ht.1)), ?_⟩
        calc
          w + (d + t • c₀) = (w + d) + t • c₀ := (add_assoc w d (t • c₀)).symm
          _ = (t • v + (1 - t) • (v + c₀)) + t • c₀ := by rw [hwd]
          _ = v + c₀ := by rw [smul_add, sub_smul, sub_smul, one_smul, one_smul]; abel
      exact (mem_lWeakMinimalSolSet_iff hC hx₀.1 (hne x₀ hx₀.1) (hcomp x₀ hx₀.1)).mp hx₀
        ⟨z₀, hz₀, hlt_z₀⟩
  · rw [mem_lWeakMinimalSolSet_iff hC hx₀.1 (hne x₀ hx₀.1) (hcomp x₀ hx₀.1)]
    rintro ⟨y, hy, hlt⟩
    refine not_subset_self_add_interior_of_isConeCompact hC (hne x₀ hx₀.1) (hcomp x₀ hx₀.1)
      fun a ha ↦ ?_
    rcases Set.mem_add.mp (hlt ha) with ⟨b, hb, c₁, hc₁, rfl⟩
    rcases Set.mem_add.mp (hx₀.2 y hy (hlt.trans (Set.add_subset_add_left interior_subset)) hb) with
      ⟨a₁, ha₁, c₂, hc₂, rfl⟩
    exact Set.mem_add.mpr ⟨a₁, ha₁, c₂ + c₁,
      add_interior_subset_interior (Set.add_mem_add hc₂ hc₁), (add_assoc a₁ c₂ c₁).symm⟩

/-- If `F` is strictly quasi `u`-`C`-convexlike on `K` with nonempty, `negCone C`-convex, and
`negCone C`-compact values, then the weak `u`-minimal solution set coincides with the `u`-minimal
solution set. -/
theorem uWeakMinimalSolSet_eq_uMinimalSolSet [Nontrivial Y] {C : ProperCone ℝ Y}
    {F : X → Set Y} {K : Set X} (hC : C.IsSalient)
    (hconv : IsStrictlyQuasiUConeConvexlikeOn C F K)
    (hne : ∀ x ∈ K, (F x).Nonempty)
    (hcconv : ∀ x ∈ K, IsConeConvex (negCone C) (F x))
    (hcomp : ∀ x ∈ K, IsConeCompact (negCone C) (F x)) :
    uWeakMinimalSolSet C F K = uMinimalSolSet C F K := by
  refine Set.Subset.antisymm ?_ fun x₀ hx₀ ↦ ?_
  · intro x₀ hx₀
    refine ⟨hx₀.1, fun y₀ hy₀ hle ↦ ?_⟩
    rcases eq_or_ne y₀ x₀ with rfl | hyx
    · exact fun a ha ↦ Set.mem_sub.mpr ⟨a, ha, 0, C.zero_mem, sub_zero a⟩
    · exfalso
      obtain ⟨z₀, hz₀, t, ht, hlt⟩ := hconv y₀ hy₀ x₀ hx₀.1 hyx
      have hlt_z₀ : SetLtU C (F z₀) (F x₀) := fun u hu ↦ by
        rcases Set.mem_sub.mp (hlt hu) with ⟨m, hm, c₀, hc₀, rfl⟩
        rcases Set.mem_add.mp hm with ⟨v, hv, h, hh, rfl⟩
        rcases Set.mem_smul_set.mp hv with ⟨v₀, hv₀, rfl⟩
        rcases Set.mem_smul_set.mp hh with ⟨h₀, hh₀, rfl⟩
        rcases Set.mem_sub.mp (hle hv₀) with ⟨s₀, hs₀, c₁, hc₁, rfl⟩
        have hseg : t • s₀ + (1 - t) • h₀ ∈ F x₀ + (negCone C : Set Y) :=
          (hcconv x₀ hx₀.1) (Set.mem_add.mpr ⟨s₀, hs₀, 0, (negCone C).zero_mem, add_zero s₀⟩)
            (Set.mem_add.mpr ⟨h₀, hh₀, 0, (negCone C).zero_mem, add_zero h₀⟩) ht.1
            (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
        rcases Set.mem_add.mp hseg with ⟨a₀, ha₀, d₂, hd₂, hseg_eq⟩
        refine Set.mem_sub.mpr ⟨a₀, ha₀, -d₂ + t • c₁ + c₀,
          add_interior_subset_interior (Set.add_mem_add
            (C.add_mem (mem_negCone.mp hd₂) (C.smul_mem hc₁ ht.1)) hc₀), ?_⟩
        calc
          a₀ - (-d₂ + t • c₁ + c₀) = (a₀ + d₂) - t • c₁ - c₀ := by abel
          _ = (t • s₀ + (1 - t) • h₀) - t • c₁ - c₀ := by rw [hseg_eq]
          _ = t • (s₀ - c₁) + (1 - t) • h₀ - c₀ := by rw [smul_sub]; abel
      exact (mem_uWeakMinimalSolSet_iff hC hx₀.1 (hne x₀ hx₀.1) (hcomp x₀ hx₀.1)).mp hx₀
        ⟨z₀, hz₀, hlt_z₀⟩
  · rw [mem_uWeakMinimalSolSet_iff hC hx₀.1 (hne x₀ hx₀.1) (hcomp x₀ hx₀.1)]
    rintro ⟨y, hy, hlt⟩
    refine not_subset_self_sub_interior_of_isConeCompact hC (hne x₀ hx₀.1) (hcomp x₀ hx₀.1)
      fun a ha ↦ ?_
    rcases Set.mem_sub.mp (hx₀.2 y hy (hlt.trans (Set.sub_subset_sub_left interior_subset)) ha) with
      ⟨b, hb, c₁, hc₁, rfl⟩
    rcases Set.mem_sub.mp (hlt hb) with ⟨a₁, ha₁, c₂, hc₂, rfl⟩
    exact Set.mem_sub.mpr ⟨a₁, ha₁, c₂ + c₁,
      interior_add_subset_interior (Set.add_mem_add hc₂ hc₁), by abel⟩
end WeakAndMinimalSolutionComparison

end Papers.arxiv_2311_15185
