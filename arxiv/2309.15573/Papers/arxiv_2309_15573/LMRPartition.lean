module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Potapov, Jason Ralph, Theofilos
   Triommatis, "The Maximum Cover with Rotating Field of View", arXiv:2309.15573 (v1),
   https://arxiv.org/abs/2309.15573. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_15573/README.md.
-/

public import Papers.arxiv_2309_15573.VertexPartition

/-!
# LMR Decomposition and Finite Breakpoint Cell Partition (`arXiv:2309.15573v1`)

Formalization of the LMR decomposition (`def:LMR_ex`, `lemma:LMR_exist`, `remark:M_equal`) and
repaired finite (`≤ 2n`) angular breakpoint cell partition of Section 4
(`archive.tex:1379-1455`) of *The Maximum Cover with Rotating Field of View* (`arXiv:2309.15573v1`):

* **`def:LMR_ex`, `lemma:LMR_exist`, and `remark:M_equal`**: `hitIndices`, `lmrLeft`, `lmrRight`,
  `lmrMiddle`, `IsLMRDecomposition`, `lmr_union_eq`, `lmr_existence_and_uniqueness`,
  `interArea_eq_lmr_sum`, and `remark_M_equal_on_open_cell`.
* **Repaired finite breakpoint partition**: `sortedLMRBreakpoints` (`≤ 2 * n`) on whose open cells
  `hitIndices` and `volume.real (lmrMiddle ...)` are constant.

## Main declarations

* `hitIndices`, `lmrLeft`, `lmrRight`, `lmrMiddle`, `IsLMRDecomposition`, `lmr_union_eq`,
  `lmr_existence_and_uniqueness`, `interArea_eq_lmr_sum`, `remark_M_equal_on_open_cell`.
* `sortedLMRBreakpoints`, `mem_sortedLMRBreakpoints_iff`, `sortedLT_sortedLMRBreakpoints`,
  `sortedLMRBreakpoints_length_le`, `hitIndices_const_on_open_cell`,
  `lmrMiddle_volume_const_on_open_cell`.

## Source correspondence

* `archive.tex` (`arXiv:2309.15573v1`):
  - Section 4 (`def:LMR_ex`, L1379-1395): `hitIndices`, `lmrLeft`, `lmrRight`, `lmrMiddle`,
    `IsLMRDecomposition`.
  - Section 4 (`lemma:LMR_exist`, L1397-1407): `lmr_existence_and_uniqueness`,
    `interArea_eq_lmr_sum`.
  - Section 4 (`remark:M_equal`, L1422-1431): `remark_M_equal_on_open_cell`.
  - Section 4 (Corollaries 2 & 3 repaired, L1443-1452): `sortedLMRBreakpoints`,
    `sortedLMRBreakpoints_length_le`, `hitIndices_const_on_open_cell`,
    `lmrMiddle_volume_const_on_open_cell`.

## Formalization Notes

* `remark:M_equal` (`archive.tex:1422-1431`) asserts `M₁ = M₂ = ⋃_{k=j+1}^{i-1} S_k` under the
  literal relation `def:LMR_Famillies`; this fails set-theoretically on shared boundary rays
  (where only `openVertexSection k ⊆ lmrMiddle` holds while `volume.real (lmrMiddle)` still
  matches the middle-section sum) and fails globally under literal `def:LMR_Famillies` (refuted in
  `LMRDisproofs.lean`).
-/

public section

namespace Papers.arxiv_2309_15573

open EuclideanGeometry MeasureTheory Polygon Set
open scoped Real EuclideanGeometry

/-! ### Section 1: LMR Decomposition (`def:LMR_ex`, `lemma:LMR_exist`, `remark:M_equal`) -/

section LMRDecomposition

/-- Indices `q : Fin m` whose section `S q` has nonempty intersection with `K`. -/
noncomputable def hitIndices {α : Type*} {m : ℕ} (S : Fin m → Set α) (K : Set α) : Finset (Fin m) :=
  @Finset.filter _ (fun q ↦ (S q ∩ K).Nonempty) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `hitIndices`. -/
theorem hitIndices_def {α : Type*} {m : ℕ} (S : Fin m → Set α) (K : Set α) : hitIndices S K =
    @Finset.filter _ (fun q ↦ (S q ∩ K).Nonempty) (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `hitIndices`. -/
@[simp, grind =] theorem mem_hitIndices_iff {α : Type*} {m : ℕ} {S : Fin m → Set α}
    {K : Set α} {q : Fin m} : q ∈ hitIndices S K ↔ (S q ∩ K).Nonempty := by simp [hitIndices_def]

/-- Left LMR component `L = K ∩ S (max H)` (`def:LMR_ex`, `archive.tex:1387`), `∅` if `H = ∅`. -/
noncomputable def lmrLeft {α : Type*} {m : ℕ} (S : Fin m → Set α) (K : Set α) : Set α :=
  if h : (hitIndices S K).Nonempty then K ∩ S ((hitIndices S K).max' h) else ∅

/-- Definitional unfolding of `lmrLeft`. -/
theorem lmrLeft_def {α : Type*} {m : ℕ} (S : Fin m → Set α) (K : Set α) : lmrLeft S K =
    if h : (hitIndices S K).Nonempty then K ∩ S ((hitIndices S K).max' h) else ∅ := by rfl

/-- Membership characterization for `lmrLeft`. -/
@[simp, grind =] theorem mem_lmrLeft_iff {α : Type*} {m : ℕ} {S : Fin m → Set α}
    {K : Set α} {x : α} : x ∈ lmrLeft S K ↔
      ∃ h : (hitIndices S K).Nonempty, x ∈ K ∧ x ∈ S ((hitIndices S K).max' h) := by
  rw [lmrLeft_def]; split_ifs with h
  exacts [⟨fun hx ↦ ⟨h, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩, by simp [h]]

/-- Right LMR component `R = K ∩ S (min H)` if `min H ≠ max H` else `∅` (`archive.tex:1390`). -/
noncomputable def lmrRight {α : Type*} {m : ℕ} (S : Fin m → Set α) (K : Set α) : Set α :=
  if h : (hitIndices S K).Nonempty then
    if (hitIndices S K).min' h = (hitIndices S K).max' h then ∅ else K ∩ S ((hitIndices S K).min' h)
  else ∅

/-- Definitional unfolding of `lmrRight`. -/
theorem lmrRight_def {α : Type*} {m : ℕ} (S : Fin m → Set α) (K : Set α) : lmrRight S K =
    if h : (hitIndices S K).Nonempty then
      if (hitIndices S K).min' h = (hitIndices S K).max' h then ∅
      else K ∩ S ((hitIndices S K).min' h)
    else ∅ := by rfl

/-- Membership characterization for `lmrRight`. -/
@[simp, grind =] theorem mem_lmrRight_iff {α : Type*} {m : ℕ} {S : Fin m → Set α}
    {K : Set α} {x : α} : x ∈ lmrRight S K ↔
      ∃ h : (hitIndices S K).Nonempty, (hitIndices S K).min' h ≠ (hitIndices S K).max' h ∧
        x ∈ K ∧ x ∈ S ((hitIndices S K).min' h) := by
  rw [lmrRight_def]; split_ifs with h heq
  exacts [by simp [h, heq], ⟨fun hx ↦ ⟨h, heq, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩, by simp [h]]

/-- Middle LMR component `M = K \ (L ∪ R)` (`archive.tex:1392`), `∅` if `H = ∅`. -/
noncomputable def lmrMiddle {α : Type*} {m : ℕ} (S : Fin m → Set α) (K : Set α) : Set α :=
  if (hitIndices S K).Nonempty then K \ (lmrLeft S K ∪ lmrRight S K) else ∅

/-- Definitional unfolding of `lmrMiddle`. -/
theorem lmrMiddle_def {α : Type*} {m : ℕ} (S : Fin m → Set α) (K : Set α) : lmrMiddle S K =
    if (hitIndices S K).Nonempty then K \ (lmrLeft S K ∪ lmrRight S K) else ∅ := by rfl

/-- Membership characterization for `lmrMiddle`. -/
@[simp, grind =] theorem mem_lmrMiddle_iff {α : Type*} {m : ℕ} {S : Fin m → Set α}
    {K : Set α} {x : α} : x ∈ lmrMiddle S K ↔
      ∃ h : (hitIndices S K).Nonempty, x ∈ K ∧ x ∉ S ((hitIndices S K).max' h) ∧
        ((hitIndices S K).min' h = (hitIndices S K).max' h ∨
          x ∉ S ((hitIndices S K).min' h)) := by
  rw [lmrMiddle_def]; split_ifs with h
  · simp only [mem_sdiff, mem_union, mem_lmrLeft_iff, mem_lmrRight_iff, not_or, not_exists, not_and]
    refine ⟨fun ⟨hxK, hL, hR⟩ ↦ ⟨h, hxK, fun hS ↦ hL h hxK hS, ?_⟩,
      fun ⟨_, hxK, hm, hn⟩ ↦ ⟨hxK, fun _ _ ↦ hm, fun _ ne _ hS ↦ hn.elim ne (· hS)⟩⟩
    by_cases he : (hitIndices S K).min' h = (hitIndices S K).max' h
    exacts [Or.inl he, Or.inr fun hS ↦ hR h he hxK hS]
  · simp [h]

/-- Specification of the canonical LMR triple `(L, M, R)` of `K` relative to `S` (`def:LMR_ex`). -/
def IsLMRDecomposition {α : Type*} {m : ℕ} (S : Fin m → Set α) (K L M R : Set α) : Prop :=
  ∃ h : (hitIndices S K).Nonempty, L = K ∩ S ((hitIndices S K).max' h) ∧
    R = (if (hitIndices S K).min' h = (hitIndices S K).max' h then ∅
      else K ∩ S ((hitIndices S K).min' h)) ∧ M = K \ (L ∪ R)

/-- Definitional unfolding of `IsLMRDecomposition`. -/
theorem isLMRDecomposition_def {α : Type*} {m : ℕ} (S : Fin m → Set α) (K L M R : Set α) :
    IsLMRDecomposition S K L M R ↔ ∃ h : (hitIndices S K).Nonempty,
      L = K ∩ S ((hitIndices S K).max' h) ∧ R = (if (hitIndices S K).min' h =
        (hitIndices S K).max' h then ∅ else K ∩ S ((hitIndices S K).min' h)) ∧
      M = K \ (L ∪ R) := by rfl

/-- Characterization of `IsLMRDecomposition`. -/
@[simp, grind =] theorem isLMRDecomposition_iff {α : Type*} {m : ℕ} {S : Fin m → Set α}
    {K L M R : Set α} : IsLMRDecomposition S K L M R ↔ ∃ h : (hitIndices S K).Nonempty,
      L = K ∩ S ((hitIndices S K).max' h) ∧ R = (if (hitIndices S K).min' h =
        (hitIndices S K).max' h then ∅ else K ∩ S ((hitIndices S K).min' h)) ∧
      M = K \ (L ∪ R) := by exact Iff.rfl

private lemma hitIndices_nonempty_of_cover {α : Type*} {m : ℕ} {S : Fin m → Set α}
    {K : Set α} (hcov : K ⊆ ⋃ q, S q) (hK : K.Nonempty) : (hitIndices S K).Nonempty :=
  let ⟨x, hx⟩ := hK; let ⟨q, hq⟩ := mem_iUnion.mp (hcov hx); ⟨q, mem_hitIndices_iff.mpr ⟨x, hq, hx⟩⟩

/-- Covering identity `K = lmrLeft S K ∪ lmrMiddle S K ∪ lmrRight S K` whenever `K ⊆ ⋃ q, S q`. -/
theorem lmr_union_eq {α : Type*} {m : ℕ} {S : Fin m → Set α} {K : Set α} (hcov : K ⊆ ⋃ q, S q) :
    K = lmrLeft S K ∪ lmrMiddle S K ∪ lmrRight S K := by
  by_cases hK : K.Nonempty
  · have hH := hitIndices_nonempty_of_cover hcov hK
    ext x; simp only [mem_union, mem_lmrLeft_iff, mem_lmrMiddle_iff, mem_lmrRight_iff]
    refine ⟨fun hx ↦ ?_, by rintro ((⟨_, h, _⟩ | ⟨_, h, _⟩) | ⟨_, _, h, _⟩) <;> exact h⟩
    by_cases hM : x ∈ S ((hitIndices S K).max' hH); · exact Or.inl (Or.inl ⟨hH, hx, hM⟩)
    by_cases he : (hitIndices S K).min' hH = (hitIndices S K).max' hH
    · exact Or.inl (Or.inr ⟨hH, hx, hM, Or.inl he⟩)
    by_cases hm : x ∈ S ((hitIndices S K).min' hH)
    exacts [Or.inr ⟨hH, he, hx, hm⟩, Or.inl (Or.inr ⟨hH, hx, hM, Or.inr hm⟩)]
  · rw [Set.not_nonempty_iff_eq_empty.mp hK]; ext x; simp

/-- Existence and uniqueness of the LMR decomposition (`lemma:LMR_exist`, `archive.tex:1398-1400`)
for any nonempty `K ⊆ ⋃ q, S q`. -/
theorem lmr_existence_and_uniqueness {α : Type*} {m : ℕ} {S : Fin m → Set α} {K : Set α}
    (hcov : K ⊆ ⋃ q, S q) (hK : K.Nonempty) : ∃! p : Set α × Set α × Set α,
      IsLMRDecomposition S K p.1 p.2.1 p.2.2 ∧ p.1 ∪ p.2.1 ∪ p.2.2 = K := by
  have hH := hitIndices_nonempty_of_cover hcov hK
  refine ⟨(lmrLeft S K, lmrMiddle S K, lmrRight S K), ⟨⟨hH, by rw [lmrLeft_def, dite_eq_left hH],
    by rw [lmrRight_def, dite_eq_left hH], by rw [lmrMiddle_def, ite_eq_left hH]⟩,
    (lmr_union_eq hcov).symm⟩, ?_⟩
  rintro ⟨L, M, R⟩ ⟨⟨hH', hL, hR, hM⟩, _⟩; dsimp only at hL hR hM
  have hLeq : L = lmrLeft S K := by rw [hL, lmrLeft_def, dite_eq_left hH']
  have hReq : R = lmrRight S K := by rw [hR, lmrRight_def, dite_eq_left hH']
  simp [hLeq, hReq, show M = lmrMiddle S K by rw [hM, hLeq, hReq, lmrMiddle_def, ite_eq_left hH']]

/-- Exact planar area additivity over the LMR decomposition for `0 < φ < π`. -/
theorem interArea_eq_lmr_sum {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {θ φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) :
    let S := closedVertexSection poly C hconv hC
    let K := poly.hull ℝ ∩ openSector C θ φ
    interArea (poly.hull ℝ) C θ φ =
      volume.real (lmrLeft S K) + volume.real (lmrMiddle S K) + volume.real (lmrRight S K) := by
  intro S K
  have hcov : K ⊆ ⋃ q, S q :=
    inter_subset_left.trans (iUnion_closedVertexSection_eq poly C hconv hC).symm.subset
  rw [interArea_def, show poly.hull ℝ ∩ openSector C θ φ = K from rfl]
  by_cases hH : (hitIndices S K).Nonempty
  · have hKm := poly.isCompact_hull.isClosed.measurableSet.inter
      (measurableSet_openSector C hφ0 hφπ (θ := θ))
    have hL : lmrLeft S K = K ∩ S ((hitIndices S K).max' hH) := by rw [lmrLeft_def, dite_eq_left hH]
    have hR : lmrRight S K = if (hitIndices S K).min' hH = (hitIndices S K).max' hH then ∅
        else K ∩ S ((hitIndices S K).min' hH) := by rw [lmrRight_def, dite_eq_left hH]
    have hM : lmrMiddle S K = K \ (lmrLeft S K ∪ lmrRight S K) := by
      rw [lmrMiddle_def, ite_eq_left hH]
    have hRm : MeasurableSet (lmrRight S K) := hR ▸ by
      split_ifs; exacts [.empty, hKm.inter (measurableSet_closedVertexSection _ _ _ _ _)]
    have hMm : MeasurableSet (lmrMiddle S K) :=
      hM ▸ hKm.diff ((hL ▸ hKm.inter (measurableSet_closedVertexSection _ _ _ _ _)).union hRm)
    have hae : AEDisjoint volume (lmrLeft S K ∪ lmrMiddle S K) (lmrRight S K) := by
      change volume ((lmrLeft S K ∪ lmrMiddle S K) ∩ lmrRight S K) = 0
      rw [union_inter_distrib_right, (Set.disjoint_left.mpr fun _ hm hr ↦
          (mem_lmrMiddle_iff.mp hm).2.2.2.elim (mem_lmrRight_iff.mp hr).2.1
            (· (mem_lmrRight_iff.mp hr).2.2.2)).inter_eq,
        union_empty, hL, hR]
      split_ifs with heq
      · simp
      · exact measure_mono_null (inter_subset_inter inter_subset_right inter_subset_right)
          (volume_inter_closedVertexSection_eq_zero poly C hconv hC (Ne.symm heq))
    have hfin : ∀ T ⊆ K, volume T ≠ ⊤ := fun _ hT ↦
      ((measure_mono (hT.trans inter_subset_left)).trans_lt poly.isCompact_hull.measure_lt_top).ne
    conv_lhs => rw [lmr_union_eq hcov]
    rw [measureReal_union₀ hRm.nullMeasurableSet hae
        (hfin _ (union_subset (fun _ h ↦ (mem_lmrLeft_iff.mp h).2.1)
          (fun _ h ↦ (mem_lmrMiddle_iff.mp h).2.1)))
        (hfin _ fun _ h ↦ (mem_lmrRight_iff.mp h).2.2.1),
      measureReal_union₀ hMm.nullMeasurableSet
        (Set.disjoint_left.mpr fun _ hl hm ↦
          (mem_lmrMiddle_iff.mp hm).2.2.1 (mem_lmrLeft_iff.mp hl).2.2).aedisjoint
        (hfin _ fun _ h ↦ (mem_lmrLeft_iff.mp h).2.1)
        (hfin _ fun _ h ↦ (mem_lmrMiddle_iff.mp h).2.1)]
  · rw [show lmrLeft S K = ∅ by rw [lmrLeft_def, dite_eq_right hH],
      show lmrMiddle S K = ∅ by rw [lmrMiddle_def, ite_eq_right hH],
      show lmrRight S K = ∅ by rw [lmrRight_def, dite_eq_right hH],
      show K = ∅ from by_contra fun hne ↦
        hH (hitIndices_nonempty_of_cover hcov (Set.nonempty_iff_ne_empty.mpr hne)),
      measureReal_empty, add_zero, add_zero]

private lemma mem_openSector_of_mem_closedSector_between {C x x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    {θ φ θ₀ : ℝ} (hx₁ : x₁ ∈ openSector C θ φ) (hx₂ : x₂ ∈ openSector C θ φ)
    (hx₁C : x₁ ≠ C) (hx₂C : x₂ ≠ C) (hxC : x ≠ C)
    (hx_cone : x ∈ closedSector C
      (θ₀ + ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x₁ - C)))
      (ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x₂ - C)) -
        ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x₁ - C)))) :
    x ∈ openSector C θ φ := by
  obtain ⟨a, b, ha, hb, hx_eq⟩ := mem_closedSector_iff.mp hx_cone
  rw [add_assoc, add_sub_cancel] at hx_eq
  obtain ⟨c₁, d₁, hc1, hd1, hx₁_eq⟩ := mem_openSector_iff.mp hx₁
  obtain ⟨c₂, d₂, hc2, hd2, hx₂_eq⟩ := mem_openSector_iff.mp hx₂
  have hn1 := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hx₁C))
  have hn2 := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hx₂C))
  have hab : 0 < a ∨ 0 < b := by_contra fun h0 ↦ by
    push Not at h0
    rw [le_antisymm h0.1 ha, le_antisymm h0.2 hb, zero_smul, zero_smul, add_zero,
      sub_eq_zero] at hx_eq; exact hxC hx_eq
  refine mem_openSector_iff.mpr ⟨(a * ‖x₁ - C‖⁻¹) * c₁ + (b * ‖x₂ - C‖⁻¹) * c₂,
    (a * ‖x₁ - C‖⁻¹) * d₁ + (b * ‖x₂ - C‖⁻¹) * d₂,
    by rcases hab with h | h <;> positivity, by rcases hab with h | h <;> positivity, ?_⟩
  rw [hx_eq, ((inv_smul_eq_iff₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx₁C))).mpr
      (sub_eq_norm_smul_unitDir C x₁ θ₀)).symm,
    ((inv_smul_eq_iff₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx₂C))).mpr
      (sub_eq_norm_smul_unitDir C x₂ θ₀)).symm, smul_smul, smul_smul, hx₁_eq, hx₂_eq]; module

/-- **Remark 1 (`remark:M_equal`, `archive.tex:1422-1431`)**: when `j = min H < max H = i`, every
intermediate section `S k` (`j < k < i`) lies in `openSector C θ φ`, `openVertexSection k ⊆
lmrMiddle`, and `volume.real (lmrMiddle) = ∑ k ∈ Finset.Ioo j i, volume.real (S k)`. -/
theorem remark_M_equal_on_open_cell {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {θ φ : ℝ}
    (hH : (hitIndices (closedVertexSection poly C hconv hC)
      (poly.hull ℝ ∩ openSector C θ φ)).Nonempty)
    (hlt : (hitIndices (closedVertexSection poly C hconv hC)
      (poly.hull ℝ ∩ openSector C θ φ)).min' hH <
      (hitIndices (closedVertexSection poly C hconv hC)
        (poly.hull ℝ ∩ openSector C θ φ)).max' hH) :
    let S := closedVertexSection poly C hconv hC
    let K := poly.hull ℝ ∩ openSector C θ φ
    let H := hitIndices S K
    (∀ k : Fin ((sortedVertexAngles poly C hconv hC).length - 1),
      H.min' hH < k → k < H.max' hH →
      closedVertexSection poly C hconv hC k ⊆ openSector C θ φ ∧
        openVertexSection poly C hconv hC k ⊆ lmrMiddle S K) ∧
      volume.real (lmrMiddle S K) =
        ∑ k ∈ Finset.Ioo (H.min' hH) (H.max' hH),
          volume.real (closedVertexSection poly C hconv hC k) := by
  intro S K H; set j := H.min' hH; set i := H.max' hH; let θ₀ := exteriorRefAngle poly C hconv hC
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C))
  have hslt := sortedLT_sortedVertexAngles poly C hconv hC
  obtain ⟨x₁, hx₁S, hx₁K⟩ := mem_hitIndices_iff.mp (H.min'_mem hH)
  obtain ⟨x₂, hx₂S, hx₂K⟩ := mem_hitIndices_iff.mp (H.max'_mem hH)
  have hsub : ∀ k : Fin ((sortedVertexAngles poly C hconv hC).length - 1), j < k → k < i →
      S k ⊆ openSector C θ φ ∧ openVertexSection poly C hconv hC k ⊆ lmrMiddle S K := by
    intro k hjk hki; have hbk := sortedVertexAngles_section_bounds poly C hconv hC k
    have hj1k := (hslt.getElem_le_getElem_iff (hi := Nat.add_lt_of_lt_sub j.isLt)
      (hj := lt_of_lt_of_le k.isLt (Nat.sub_le _ 1))).mpr hjk
    have hk1i := (hslt.getElem_le_getElem_iff (hi := Nat.add_lt_of_lt_sub k.isLt)
      (hj := lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))).mpr hki
    have hψ₁₂ : ψ x₁ < ψ x₂ := by
      linarith [(mem_closedVertexSection_ccw hx₁S).2, hj1k, hbk.2.2.1, hk1i,
        (mem_closedVertexSection_ccw hx₂S).1]
    have hS_sub : S k ⊆ openSector C θ φ := fun x hxS ↦
      mem_openSector_of_mem_closedSector_between hx₁K.2 hx₂K.2 (ne_of_mem_hull hC hx₁K.1)
        (ne_of_mem_hull hC hx₂K.1) (ne_of_mem_hull hC (mem_closedVertexSection_iff.mp hxS).2) <|
        (mem_sector_rel_iff_ccwAngle (ne_of_mem_hull hC (mem_closedVertexSection_iff.mp hxS).2)
          (ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hx₁K.1)
          (ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hx₂K.1) hψ₁₂
          (ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC
            (mem_closedVertexSection_iff.mp hxS).2)).1.mpr
          ⟨by linarith [(mem_closedVertexSection_ccw hx₁S).2, hj1k,
              (mem_closedVertexSection_ccw hxS).1],
           by linarith [(mem_closedVertexSection_ccw hxS).2, hk1i,
              (mem_closedVertexSection_ccw hx₂S).1]⟩
    refine ⟨hS_sub, fun x hxO ↦ ?_⟩; rw [mem_openVertexSection_iff] at hxO
    have hψx := (mem_sector_rel_iff_ccwAngle (ne_of_mem_hull hC hxO.2) hbk.1 hbk.2.1 hbk.2.2.1
      (ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hxO.2)).2.mp hxO.1
    exact mem_lmrMiddle_iff.mpr ⟨hH, ⟨hxO.2, hS_sub (mem_closedVertexSection_iff.mpr
      ⟨openSector_subset_closedSector _ _ _ hxO.1, hxO.2⟩)⟩,
      fun hxi ↦ by linarith [hψx.2, hk1i, (mem_closedVertexSection_ccw hxi).1],
      Or.inr fun hxj ↦ by linarith [(mem_closedVertexSection_ccw hxj).2, hj1k, hψx.1]⟩
  refine ⟨hsub, ?_⟩
  have hM_sub : lmrMiddle S K ⊆ ⋃ k ∈ Finset.Ioo j i, S k := by
    intro x hxM; rcases mem_lmrMiddle_iff.mp hxM with ⟨_, hxK, hxni, hnj⟩
    obtain ⟨k, hxk⟩ := mem_iUnion.mp ((iUnion_closedVertexSection_eq poly C hconv hC).symm ▸ hxK.1)
    have hkH : k ∈ H := mem_hitIndices_iff.mpr ⟨x, hxk, hxK⟩
    exact mem_biUnion (Finset.mem_Ioo.mpr
      ⟨lt_of_le_of_ne (H.min'_le k hkH) fun he ↦ hnj.elim hlt.ne (fun h ↦ h
        (by rwa [show (hitIndices S K).min' _ = k from he])),
       lt_of_le_of_ne (H.le_max' k hkH) fun he ↦ hxni
        (by rwa [show (hitIndices S K).max' _ = k from he.symm])⟩)
      hxk
  have hbi : volume (⋃ k ∈ Finset.Ioo j i, S k \ openVertexSection poly C hconv hC k) = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k _ ↦ by
      have hbk := sortedVertexAngles_section_bounds poly C hconv hC k
      refine measure_mono_null ?_
        (volume_closedSector_sdiff_openSector C (θ := θ₀ + (sortedVertexAngles poly C hconv
          hC)[k.1]'(lt_of_lt_of_le k.isLt (Nat.sub_le _ 1))) hbk.2.2.2.1 hbk.2.2.2.2)
      intro x hx
      exact ⟨(mem_closedVertexSection_iff.mp hx.1).1,
        fun ho ↦ hx.2 (mem_openVertexSection_iff.mpr ⟨ho, (mem_closedVertexSection_iff.mp hx.1).2⟩)⟩
  have hvol : volume (lmrMiddle S K) = volume (⋃ k ∈ Finset.Ioo j i, S k) := by
    refine le_antisymm (measure_mono hM_sub) <| (measure_sdiff_null hbi).symm.trans_le <|
      measure_mono fun x hx ↦ ?_
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx.1
    exact (hsub k (Finset.mem_Ioo.mp hk).1 (Finset.mem_Ioo.mp hk).2).2 <|
      by_contra fun hxo ↦ hx.2 (mem_iUnion₂.mpr ⟨k, hk, hxk, hxo⟩)
  rw [measureReal_def, hvol, ← measureReal_def, measureReal_biUnion_finset₀
    (fun a _ b _ hab ↦ volume_inter_closedVertexSection_eq_zero poly C hconv hC hab)
    (fun k _ ↦ (measurableSet_closedVertexSection poly C hconv hC k).nullMeasurableSet)
    fun k _ ↦ measure_closedVertexSection_ne_top poly C hconv hC k]

end LMRDecomposition

/-! ### Section 2: Repaired Finite Breakpoint Partition (`≤ 2n` Breakpoints) -/

section BreakpointPartition

/-- Sorted deduplicated list of angular breakpoints `{θ₀ + ψ_r} ∪ {θ₀ + ψ_r - φ}` (`≤ 2 * n`). -/
noncomputable def sortedLMRBreakpoints {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (φ : ℝ) : List ℝ :=
  ((Finset.univ.image fun k : Fin n ↦ exteriorRefAngle poly C hconv hC +
      ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (poly k - C))) ∪
    (Finset.univ.image fun k : Fin n ↦ exteriorRefAngle poly C hconv hC +
      ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (poly k - C)) - φ)).sort (· ≤ ·)

/-- Definitional unfolding of `sortedLMRBreakpoints`. -/
theorem sortedLMRBreakpoints_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (φ : ℝ) : sortedLMRBreakpoints poly C hconv hC φ =
      ((Finset.univ.image fun k : Fin n ↦ exteriorRefAngle poly C hconv hC +
          ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
            (planeToComplexL2 (poly k - C))) ∪
        (Finset.univ.image fun k : Fin n ↦ exteriorRefAngle poly C hconv hC +
          ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
            (planeToComplexL2 (poly k - C)) - φ)).sort (· ≤ ·) := by rfl

/-- Membership characterization for `sortedLMRBreakpoints`. -/
@[simp, grind =] theorem mem_sortedLMRBreakpoints_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {C : EuclideanSpace ℝ (Fin 2)}
    {hconv : poly.IsStrictlyPosConvex stdPlaneOrientation} {hC : C ∉ poly.hull ℝ} {φ b : ℝ} :
    b ∈ sortedLMRBreakpoints poly C hconv hC φ ↔ ∃ k : Fin n,
      b = exteriorRefAngle poly C hconv hC +
          ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
            (planeToComplexL2 (poly k - C)) ∨
        b = exteriorRefAngle poly C hconv hC +
          ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
            (planeToComplexL2 (poly k - C)) - φ := by
  rw [sortedLMRBreakpoints_def, Finset.mem_sort, Finset.mem_union,
    Finset.mem_image, Finset.mem_image]
  exact ⟨by rintro (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) <;> exact ⟨k, by simp⟩,
    by rintro ⟨k, rfl | rfl⟩; exacts [Or.inl ⟨k, Finset.mem_univ _, rfl⟩,
      Or.inr ⟨k, Finset.mem_univ _, rfl⟩]⟩

/-- `sortedLMRBreakpoints` is strictly increasing (`List.SortedLT`). -/
theorem sortedLT_sortedLMRBreakpoints {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (φ : ℝ) : (sortedLMRBreakpoints poly C hconv hC φ).SortedLT :=
  Finset.sortedLT_sort _

/-- `sortedLMRBreakpoints` has length at most `2 * n` (`archive.tex:1447-1449`). -/
theorem sortedLMRBreakpoints_length_le {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (φ : ℝ) : (sortedLMRBreakpoints poly C hconv hC φ).length ≤ 2 * n := by
  rw [sortedLMRBreakpoints_def, Finset.length_sort]
  exact (Finset.card_union_le _ _).trans <| by
    simpa [two_mul] using add_le_add (Finset.card_image_le.trans_eq (Finset.card_fin n))
      (Finset.card_image_le.trans_eq (Finset.card_fin n))

/-- `sortedLMRBreakpoints` has length at least `2` when `0 < φ < π`. -/
theorem two_le_sortedLMRBreakpoints_length {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφ0 : 0 < φ) :
    2 ≤ (sortedLMRBreakpoints poly C hconv hC φ).length := by
  have h2 := two_le_sortedVertexAngles_length poly C hconv hC
  obtain ⟨k₁, hk₁⟩ := mem_sortedVertexAngles_iff.mp
    (List.getElem_mem (l := sortedVertexAngles poly C hconv hC) (n := 0) (by omega))
  obtain ⟨k₂, hk₂⟩ := mem_sortedVertexAngles_iff.mp
    (List.getElem_mem (l := sortedVertexAngles poly C hconv hC)
      (n := (sortedVertexAngles poly C hconv hC).length - 1) (by omega))
  have hlt : (sortedVertexAngles poly C hconv hC)[0]'(by omega) <
      (sortedVertexAngles poly C hconv hC)[(sortedVertexAngles poly C hconv hC).length -
        1]'(by omega) :=
    ((sortedLT_sortedVertexAngles poly C hconv hC).getElem_lt_getElem_iff
      (hi := by omega) (hj := by omega)).mpr (by omega)
  let θ₀ := exteriorRefAngle poly C hconv hC
  let b₁ : ℝ := θ₀ + ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (poly k₁ - C)) - φ
  let b₂ : ℝ := θ₀ + ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (poly k₂ - C))
  have hb1 : b₁ ∈ sortedLMRBreakpoints poly C hconv hC φ :=
    mem_sortedLMRBreakpoints_iff.mpr ⟨k₁, Or.inr rfl⟩
  have hb2 : b₂ ∈ sortedLMRBreakpoints poly C hconv hC φ :=
    mem_sortedLMRBreakpoints_iff.mpr ⟨k₂, Or.inl rfl⟩
  have hne : b₁ ≠ b₂ := by dsimp [b₁, b₂]; rw [hk₁, hk₂]; linarith
  have hsub : ({b₁, b₂} : Finset ℝ) ⊆ (sortedLMRBreakpoints poly C hconv hC φ).toFinset := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
  have hcard : 2 ≤ (sortedLMRBreakpoints poly C hconv hC φ).toFinset.card := by
    simpa [hne] using Finset.card_le_card hsub
  exact hcard.trans (List.toFinset_card_le _)

private lemma sin_pos_mem_Ioo_zero_pi {x : ℝ} (hx : x ∈ Ioo (-π) (2 * π)) (hs : 0 < Real.sin x) :
    x ∈ Ioo 0 π := by
  refine ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
  · have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr (not_lt.mp h)) (by linarith [hx.1])
    rw [Real.sin_neg] at this; linarith
  · have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (not_lt.mp h)) (by linarith [hx.2])
    rw [Real.sin_sub_pi] at this; linarith

/-- Sector membership equivalence via `exteriorRefAngle` and `ccwAngle` on
`(θ₀ - π, θ₀ + π)`. -/
theorem mem_openSector_iff_mem_Ioo_exteriorRefAngle {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    {θ φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π)
    (hθ : θ ∈ Ioo (exteriorRefAngle poly C hconv hC - π) (exteriorRefAngle poly C hconv hC + π))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ poly.hull ℝ) :
    x ∈ openSector C θ φ ↔ exteriorRefAngle poly C hconv hC +
      ccwAngle (planeToComplexL2 (unitDir (exteriorRefAngle poly C hconv hC)))
        (planeToComplexL2 (x - C)) ∈ Ioo θ (θ + φ) := by
  set θ₀ := exteriorRefAngle poly C hconv hC
  have hψ := ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hx
  rw [mem_openSector_iff_areaForm hφ0 hφπ]; conv_lhs => rw [sub_eq_norm_smul_unitDir C x θ₀]
  simp only [map_smul, LinearMap.smul_apply, areaForm_unitDir_unitDir, smul_eq_mul, mem_Ioo,
    mul_pos_iff_of_pos_left (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_hull hC hx)))]
  refine ⟨fun ⟨hs1, hs2⟩ ↦ ?_, fun ⟨_, _⟩ ↦
    ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
     Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩⟩
  have h12 := sin_pos_mem_Ioo_zero_pi ⟨by linarith [hψ.1, hθ.2], by linarith [hψ.2, hθ.1]⟩ hs1
  have h2 := (sin_pos_iff_pos_of_mem_Ioo_neg_pi_pi
    ⟨by linarith [h12.2, hφ0], by linarith [h12.1, hφπ]⟩).mp hs2
  exact ⟨by linarith [h12.1], by linarith⟩

/-- Open-cell breakpoint order-splitting helper. -/
theorem open_cell_breakpoint_split {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) {a : ℕ}
    (ha : a + 1 < (sortedLMRBreakpoints poly C hconv hC φ).length)
    {θ : ℝ} (hθ : θ ∈ Ioo ((sortedLMRBreakpoints poly C hconv hC φ)[a]'(by omega))
      ((sortedLMRBreakpoints poly C hconv hC φ)[a + 1]'ha)) :
    θ ∈ Ioo (exteriorRefAngle poly C hconv hC - π) (exteriorRefAngle poly C hconv hC + π) ∧
      ∀ c ∈ sortedLMRBreakpoints poly C hconv hC φ,
        (c < θ ↔ c ≤ (sortedLMRBreakpoints poly C hconv hC φ)[a]'(by omega)) ∧
        (θ < c ↔ (sortedLMRBreakpoints poly C hconv hC φ)[a + 1]'ha ≤ c) := by
  have hbd : ∀ b ∈ sortedLMRBreakpoints poly C hconv hC φ,
      b ∈ Ioo (exteriorRefAngle poly C hconv hC - π)
        (exteriorRefAngle poly C hconv hC + π) := fun b hb ↦ by
    obtain ⟨k, rfl | rfl⟩ := mem_sortedLMRBreakpoints_iff.mp hb <;>
      have hk := ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC (poly.apply_mem_hull ℝ k)
    exacts [⟨by linarith [hk.1, Real.pi_pos], by linarith [hk.2]⟩,
      ⟨by linarith [hk.1, hφπ], by linarith [hk.2, hφ0]⟩]
  have hslt := sortedLT_sortedLMRBreakpoints poly C hconv hC φ
  refine ⟨⟨(hbd _ (List.getElem_mem (by omega))).1.trans hθ.1,
      hθ.2.trans (hbd _ (List.getElem_mem ha)).2⟩, fun c hc ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  rcases le_or_gt k a with hka | hak
  · have hle := (hslt.getElem_le_getElem_iff (hi := hk) (hj := by omega)).mpr hka
    exact ⟨⟨fun _ ↦ hle, (·.trans_lt hθ.1)⟩,
      ⟨fun _ ↦ by linarith [hθ.1, hle], fun _ ↦ by linarith [hθ.1, hθ.2, hle]⟩⟩
  · have hle := (hslt.getElem_le_getElem_iff (hi := ha) (hj := hk)).mpr hak
    exact ⟨⟨fun _ ↦ by linarith [hθ.2, hle], fun _ ↦ by linarith [hθ.1, hθ.2, hle]⟩,
      ⟨fun _ ↦ hle, hθ.2.trans_le⟩⟩

/-- On every open interval `Ioo b[a] b[a + 1]` between adjacent breakpoints of
`sortedLMRBreakpoints poly C hconv hC φ`, `hitIndices` is constant in `θ`. -/
theorem hitIndices_const_on_open_cell {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) {a : ℕ}
    (ha : a + 1 < (sortedLMRBreakpoints poly C hconv hC φ).length) {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Ioo ((sortedLMRBreakpoints poly C hconv hC φ)[a]'(by omega))
      ((sortedLMRBreakpoints poly C hconv hC φ)[a + 1]'ha))
    (hθ₂ : θ₂ ∈ Ioo ((sortedLMRBreakpoints poly C hconv hC φ)[a]'(by omega))
      ((sortedLMRBreakpoints poly C hconv hC φ)[a + 1]'ha)) :
    hitIndices (closedVertexSection poly C hconv hC) (poly.hull ℝ ∩ openSector C θ₁ φ) =
      hitIndices (closedVertexSection poly C hconv hC) (poly.hull ℝ ∩ openSector C θ₂ φ) := by
  set θ₀ := exteriorRefAngle poly C hconv hC; set ang := sortedVertexAngles poly C hconv hC
  have hs1 := open_cell_breakpoint_split poly C hconv hC hφ0 hφπ ha hθ₁
  have hs2 := open_cell_breakpoint_split poly C hconv hC hφ0 hφπ ha hθ₂
  have hchar : ∀ {θ : ℝ}, θ ∈ Ioo (θ₀ - π) (θ₀ + π) → ∀ q : Fin (ang.length - 1),
      q ∈ hitIndices (closedVertexSection poly C hconv hC) (poly.hull ℝ ∩ openSector C θ φ) ↔
        θ₀ + ang[q.1]'(lt_of_lt_of_le q.isLt (Nat.sub_le _ 1)) - φ < θ ∧
        θ < θ₀ + ang[q.1 + 1]'(Nat.add_lt_of_lt_sub q.isLt) := by
    intro θ hθm q; rw [mem_hitIndices_iff]; constructor
    · rintro ⟨x, hxS, hxH, hxO⟩
      have ho :=
        (mem_openSector_iff_mem_Ioo_exteriorRefAngle poly C hconv hC hφ0 hφπ hθm hxH).mp hxO
      exact ⟨by linarith [(mem_closedVertexSection_ccw hxS).1, ho.2],
        by linarith [(mem_closedVertexSection_ccw hxS).2, ho.1]⟩
    · rintro ⟨hlo, hhi⟩; have h2 := two_le_sortedVertexAngles_length poly C hconv hC
      have hbq := sortedVertexAngles_section_bounds poly C hconv hC q
      have hslt := sortedLT_sortedVertexAngles poly C hconv hC
      let a₀ := ang[q.1]'(lt_of_lt_of_le q.isLt (Nat.sub_le _ 1))
      let b₀ := ang[q.1 + 1]'(Nat.add_lt_of_lt_sub q.isLt)
      let l := max a₀ (θ - θ₀); let r := min b₀ (θ - θ₀ + φ); let γ := (l + r) / 2
      have hlr : l < r :=
        lt_min (max_lt hbq.2.2.1 (by linarith)) (max_lt (by linarith) (by linarith))
      have hbd : a₀ ≤ l ∧ θ - θ₀ ≤ l ∧ r ≤ b₀ ∧ r ≤ θ - θ₀ + φ :=
        ⟨le_max_left _ _, le_max_right _ _, min_le_left _ _, min_le_right _ _⟩
      obtain ⟨x, hx_int, hx_ang⟩ := exists_mem_interior_hull_on_ray poly C hconv hC (α := γ)
        (lt_of_le_of_lt ((hslt.getElem_le_getElem_iff (hi := by omega)
          (hj := lt_of_lt_of_le q.isLt (Nat.sub_le _ 1))).mpr (Nat.zero_le q.1))
          (by dsimp [γ]; linarith [hbd.1]))
        (lt_of_lt_of_le (by dsimp [γ]; linarith [hbd.2.2.1])
          ((hslt.getElem_le_getElem_iff (hi := Nat.add_lt_of_lt_sub q.isLt)
          (hj := by omega)).mpr (Nat.le_sub_one_of_lt (Nat.add_lt_of_lt_sub q.isLt))))
      have hxH := interior_subset hx_int
      exact ⟨x, mem_closedVertexSection_iff.mpr
          ⟨(mem_sector_rel_iff_ccwAngle (ne_of_mem_hull hC hxH) hbq.1 hbq.2.1 hbq.2.2.1
            (ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hxH)).1.mpr
            (hx_ang ▸ ⟨by dsimp [γ]; linarith [hbd.1], by dsimp [γ]; linarith [hbd.2.2.1]⟩), hxH⟩,
        hxH, (mem_openSector_iff_mem_Ioo_exteriorRefAngle poly C hconv hC hφ0 hφπ hθm hxH).mpr
          (hx_ang ▸ ⟨by dsimp [γ]; linarith [hbd.2.1], by dsimp [γ]; linarith [hbd.2.2.2]⟩)⟩
  ext q; rw [hchar hs1.1 q, hchar hs2.1 q]
  obtain ⟨k₁, hk₁⟩ := mem_sortedVertexAngles_iff.mp
    (List.getElem_mem (lt_of_lt_of_le q.isLt (Nat.sub_le _ 1)))
  obtain ⟨k₂, hk₂⟩ := mem_sortedVertexAngles_iff.mp (List.getElem_mem (Nat.add_lt_of_lt_sub q.isLt))
  rw [(hs1.2 _ (mem_sortedLMRBreakpoints_iff.mpr ⟨k₁, Or.inr (by rw [← hk₁])⟩)).1,
    ← (hs2.2 _ (mem_sortedLMRBreakpoints_iff.mpr ⟨k₁, Or.inr (by rw [← hk₁])⟩)).1,
    (hs1.2 _ (mem_sortedLMRBreakpoints_iff.mpr ⟨k₂, Or.inl (by rw [← hk₂])⟩)).2,
    ← (hs2.2 _ (mem_sortedLMRBreakpoints_iff.mpr ⟨k₂, Or.inl (by rw [← hk₂])⟩)).2]

/-- On every open interval `Ioo b[a] b[a + 1]` between adjacent breakpoints of
`sortedLMRBreakpoints poly C hconv hC φ`, `volume.real (lmrMiddle ...)` is constant in `θ`. -/
theorem lmrMiddle_volume_const_on_open_cell {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) {a : ℕ}
    (ha : a + 1 < (sortedLMRBreakpoints poly C hconv hC φ).length) {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Ioo ((sortedLMRBreakpoints poly C hconv hC φ)[a]'(by omega))
      ((sortedLMRBreakpoints poly C hconv hC φ)[a + 1]'ha))
    (hθ₂ : θ₂ ∈ Ioo ((sortedLMRBreakpoints poly C hconv hC φ)[a]'(by omega))
      ((sortedLMRBreakpoints poly C hconv hC φ)[a + 1]'ha)) :
    volume.real (lmrMiddle (closedVertexSection poly C hconv hC)
      (poly.hull ℝ ∩ openSector C θ₁ φ)) =
    volume.real (lmrMiddle (closedVertexSection poly C hconv hC)
      (poly.hull ℝ ∩ openSector C θ₂ φ)) := by
  set S := closedVertexSection poly C hconv hC
  set K₁ := poly.hull ℝ ∩ openSector C θ₁ φ; set K₂ := poly.hull ℝ ∩ openSector C θ₂ φ
  have hHeq := hitIndices_const_on_open_cell poly C hconv hC hφ0 hφπ ha hθ₁ hθ₂
  by_cases hH₁ : (hitIndices S K₁).Nonempty
  · have hH₂ : (hitIndices S K₂).Nonempty := hHeq ▸ hH₁
    have hmin : (hitIndices S K₁).min' hH₁ = (hitIndices S K₂).min' hH₂ := by congr 1
    have hmax : (hitIndices S K₁).max' hH₁ = (hitIndices S K₂).max' hH₂ := by congr 1
    rcases eq_or_lt_of_le ((hitIndices S K₁).min'_le _ ((hitIndices S K₁).max'_mem hH₁)) with
        heq | hlt
    · have hempty : ∀ {K}, K ⊆ poly.hull ℝ → ∀ hH : (hitIndices S K).Nonempty,
          (hitIndices S K).min' hH = (hitIndices S K).max' hH → lmrMiddle S K = ∅ :=
        fun {K} hK hH he ↦ eq_empty_iff_forall_notMem.mpr fun x hxM ↦ by
          obtain ⟨_, hxK, hmx, _⟩ := mem_lmrMiddle_iff.mp hxM
          obtain ⟨r, hr⟩ :=
            mem_iUnion.mp ((iUnion_closedVertexSection_eq poly C hconv hC).symm ▸ hK hxK)
          have hrH : r ∈ hitIndices S K := mem_hitIndices_iff.mpr ⟨x, hr, hxK⟩
          exact hmx ((le_antisymm ((hitIndices S K).le_max' r hrH)
            (he ▸ (hitIndices S K).min'_le r hrH)) ▸ hr)
      rw [hempty inter_subset_left hH₁ heq,
        hempty inter_subset_left hH₂ (by rw [← hmin, ← hmax, heq])]
    · rw [(remark_M_equal_on_open_cell poly C hconv hC hH₁ hlt).2,
        (remark_M_equal_on_open_cell poly C hconv hC hH₂ (by rw [← hmin, ← hmax]; exact hlt)).2,
        hmin, hmax]
  · have hH₂ : ¬ (hitIndices S K₂).Nonempty := hHeq ▸ hH₁; simp [lmrMiddle_def, hH₁, hH₂]

end BreakpointPartition

end Papers.arxiv_2309_15573
